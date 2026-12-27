import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s15812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6493947546356924235790) (lf 57349) (lf 57349)) (lf 15906250925) (lf 15772442795) (lf 1026927929504596020)) (node (node (lf 94568470126730) (lf 11006148640) (lf 94568470126730) (lf 94568470126730)) (lf 93696104730989123072213014) (lf 1040503) (lf 105564659515436)) (node (node (lf 6862900449933387776138) (lf 15838576734) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953575599) (lf 3195149) (lf 1117018059967430756)) (node (lf 11745435815) (lf 1745053) (lf 3285391) (lf 792708304429383688))) (node (node (node (lf 1597603) (lf 9530507278) (lf 1597603) (lf 1597603)) (lf 105015240155279) (lf 1648379043718676526) (lf 1035953271707844708)) (node (node (lf 14161240211) (lf 8590655520) (lf 14161240211) (lf 14161240211)) (lf 4362543157) (lf 8523849851) (lf 16643981424)) (node (lf 10537312397) (lf 106115624272048) (lf 3277083) (lf 1112516660705427468)) (node (lf 97318121808009) (lf 59930430971941) (lf 3309953) (lf 127552476479496))) (node (node (node (lf 1006706695) (lf 96766955749396) (lf 1006706695) (lf 1006706695)) (lf 62125695688745) (lf 70926084186217) (lf 95667712540696)) (node (node (lf 7822230220957683957892) (lf 1062939680603734052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11585104751532957909018) (lf 2072821) (lf 963853890657894424)) (node (lf 35736342732825) (lf 1925339) (lf 3326251) (lf 12013879338)) (node (lf 129204361732267) (lf 9076870068535266394278) (lf 16913031292) (lf 1071933684510359564))) (node (node (node (lf 1188972293469052932) (lf 8707601877799440515098) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 483379) (lf 9224480056518695862450) (lf 138548935098396)) (node (node (lf 48930482233353) (lf 129754184122416) (lf 48930482233353) (lf 48930482233353)) (lf 12953428125) (lf 70927023743041) (lf 9150611973642008690728)) (node (lf 55528357437477) (lf 135254360342678) (lf 3227975) (lf 1466496)) (node (lf 26941055082509) (lf 128108608659625) (lf 1144021519011135528) (lf 130851279847436)))) (node (node (node (node (lf 286727) (lf 78071231414286) (lf 286727) (lf 286727)) (lf 130303739076749) (lf 68727060930661) (lf 1135014320561684532)) (node (node (lf 148437157003279) (lf 1044931877552914464) (lf 148437157003279) (lf 148437157003279)) (lf 1515671) (lf 2023655) (lf 126455380754476)) (node (node (lf 1286173) (lf 15570305128) (lf 1286173) (lf 1286173)) (lf 12819325087) (lf 3162383) (lf 1144050653250650224)) (node (lf 15503515811) (lf 192420910907422) (lf 3252619) (lf 74775380885512))) (node (node (node (lf 2483101701) (lf 8707556838504631844884) (lf 2483101701) (lf 2483101701)) (lf 131403384971407) (lf 140203773485231) (lf 1117019164512288870)) (node (node (lf 46731190542357) (lf 8707628904894762926116) (lf 46731190542357) (lf 46731190542357)) (lf 12953526453) (lf 16980599019) (lf 139654620758136)) (node (lf 1302559) (lf 1630279) (lf 3211553) (lf 16577052686)) (node (lf 128104447385737) (lf 130307766132901) (lf 10604339230) (lf 74773099642888))) (node (node (node (lf 9597689991) (lf 9932881940) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126824) (lf 111830139851395718072385586) (lf 116558433779736)) (node (node (lf 10671562903) (lf 108863060230186) (lf 10671562903) (lf 10671562903)) (lf 9224227823600260169882) (lf 69827243663455) (lf 9150611964845915668504)) (node (lf 1297071879269629976) (lf 14430150867) (lf 3309873) (lf 13289021510)) (node (lf 129205167022243) (lf 1908841) (lf 1116999920441557020) (lf 90169349013516))) (node (node (node (lf 11342520453) (lf 792718203121172506) (lf 11342520453) (lf 11342520453)) (lf 1466515) (lf 8389566517) (lf 138549069316126)) (node (node (lf 828746454143238280) (lf 13288276038) (lf 828746454143238280) (lf 828746454143238280)) (lf 16980025517) (lf 70926621089857) (lf 1134999473396514856)) (node (lf 95119098552483) (lf 1549287205854937112) (lf 3277145) (lf 630578720528236552)) (node (lf 97318390292645) (lf 16712016101) (lf 1035935128222482476) (lf 8707754992490189996044)))) (node (node (node (node (lf 1204357) (lf 96766553096206) (lf 1204357) (lf 1204357)) (lf 26941189349391) (lf 138554371817700) (lf 107215269527616)) (node (node (lf 95667109314694) (lf 15570108448) (lf 95667109314694) (lf 95667109314694)) (lf 1466519) (lf 70926621024345) (lf 105564793733166)) (node (node (lf 18143888187405) (lf 1062958372301406278) (lf 18143888187405) (lf 18143888187405)) (lf 17114325151) (lf 3293455) (lf 135799081533452)) (node (lf 57727649128485) (lf 1594330349893869602) (lf 3187075) (lf 6494019600652427411464))) (node (node (node (lf 9463472261) (lf 1044916484389994516) (lf 9463472261) (lf 9463472261)) (lf 8781442908838841073806) (lf 139654017630382) (lf 139651063988336)) (node (node (lf 99516071190675) (lf 11006574628) (lf 99516071190675) (lf 99516071190675)) (lf 12953526441) (lf 16846250171) (lf 6420241640352802766872)) (node (lf 52228882915343) (lf 15503777927) (lf 3227941) (lf 12013748250)) (node (lf 6789194545579406164104) (lf 1099005867797004452) (lf 12886040640) (lf 639588121490604044))) (node (node (node (lf 11208351879) (lf 9933160468) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 2007219) (lf 138548666662936)) (node (node (lf 10671546503) (lf 129753781469226) (lf 10671546503) (lf 10671546503)) (lf 16980123835) (lf 1148555360443678910) (lf 756690506821730332)) (node (lf 11208532131) (lf 1744981) (lf 3522869) (lf 1466462)) (node (lf 8633913991695749628042) (lf 66528037642343) (lf 878297596123529256) (lf 8707628891700623392780))) (node (node (node (lf 1171595) (lf 127553684439066) (lf 1171595) (lf 1171595)) (lf 11363716797751741530132) (lf 16712114389) (lf 105564391079976)) (node (node (lf 101165338624136) (lf 130855172161606) (lf 101165338624136) (lf 101165338624136)) (lf 1135012671697354908) (lf 3318163) (lf 1116998268758130752)) (node (lf 6641602578041397330052) (lf 1794203) (lf 3293535) (lf 78074452492296)) (node (lf 130303739125925) (lf 1117020816129425576) (lf 1144021519279570988) (lf 1044912086343942156)))) (node (node (node (node (lf 1335431) (lf 9530228750) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 138554371768492) (lf 1117009268907638868)) (node (node (lf 1812111379) (lf 6308954144) (lf 1812111379) (lf 1812111379)) (lf 1368215) (lf 1121531563521933496) (lf 138551351017536)) (node (lf 10537361557) (lf 70922862469153) (lf 3490073) (lf 16577036300)) (node (lf 92919941079177) (lf 15772475619) (lf 3441021) (lf 792708307516522504))) (node (node (node (lf 11074117765) (lf 90169885884436) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 62129856946225) (lf 85772107743256)) (node (node (lf 117110136316053) (lf 130852890460196) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 16980599021) (lf 7084333434206809341976)) (node (lf 104464276209814) (lf 1908873) (lf 3195179) (lf 1466400)) (node (lf 1400875) (lf 61029942616135) (lf 1597552) (lf 693631314737446924))) (node (node (node (lf 9740061028098481635332) (lf 10335027226) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 105564995961004) (lf 2056403) (lf 94568469331996)) (node (node (lf 18143619751945) (lf 108863462883376) (lf 18143619751945) (lf 18143619751945)) (lf 16980074653) (lf 70927023841393) (lf 864783494948585512)) (node (lf 15235113123) (lf 134154714497172) (lf 3350935) (lf 15839158380)) (node (lf 59926672416811) (lf 62129454227497) (lf 1035935127954047016) (lf 9395961868))) (node (node (node (lf 1206988891270258692) (lf 84668704292890) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 12148056213) (lf 16443547861) (lf 138549740404776)) (node (node (lf 1270046982769172498) (lf 15838576728) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 8523358271) (lf 3211529) (lf 1117010363386036310)) (node (lf 8412526040113556504708) (lf 2072795) (lf 3309923) (lf 8781316786604770230280)) (node (lf 11879686309) (lf 15906726059) (lf 1116999921649516590) (lf 1062926485121908748))))) (node (node (node (node (node (lf 155653) (lf 84671925010446) (lf 155653) (lf 155653)) (lf 130304007577741) (lf 16846250155) (lf 1035935128759353396)) (node (node (lf 1171471) (lf 11408850976) (lf 1171471) (lf 1171471)) (lf 1515699) (lf 974951) (lf 116559775957036)) (node (node (lf 8043492070650799079562) (lf 15972810846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953575583) (lf 3244301) (lf 1117019159479058534)) (node (lf 11342766215) (lf 2072733) (lf 3309935) (lf 9127067656))) (node (node (node (lf 7158066364012550996100) (lf 78071634526222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 131403519221903) (lf 1648386740367253550) (lf 125357412712548)) (node (node (lf 7748434236364146507923) (lf 8590704672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639449) (lf 8389615675) (lf 16912449648)) (node (lf 10537312397) (lf 1630403) (lf 3326235) (lf 1112519959240359948)) (node (lf 128104984289445) (lf 130307766132963) (lf 13087473688) (lf 129751499767816))) (node (node (node (lf 4764803079) (lf 792714904183635988) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 62129722695729) (lf 98966247473176)) (node (node (lf 7822230220957885309060) (lf 96768432144426) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550758555) (lf 2072813) (lf 9371909843336049639448)) (node (lf 1297054836638056472) (lf 1794187) (lf 3178801) (lf 16577282090)) (node (lf 129205167038635) (lf 9076843046387410583718) (lf 1116999920173121560) (lf 76974404141068))) (node (node (node (lf 92919001325703) (lf 93468823470106) (lf 92919001325703) (lf 92919001325703)) (lf 1482931) (lf 8389599349) (lf 139648446742556)) (node (node (lf 84628054252200188107210772) (lf 130853695766576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980123821) (lf 70926889590897) (lf 1035920280788975656)) (node (lf 55528894308389) (lf 135254360244374) (lf 3260743) (lf 2023552)) (node (lf 59926672416805) (lf 16712016103) (lf 878300894926897196) (lf 9396289548)))) (node (node (node (node (lf 286739) (lf 1044913185855111182) (lf 286739) (lf 286739)) (lf 15906218125) (lf 8389501029) (lf 1144021519816441908)) (node (node (lf 1215997190170861574) (lf 13288128544) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 2023609) (lf 2023639) (lf 11543642156)) (node (node (lf 18143888236565) (lf 130857722298476) (lf 18143888236565) (lf 18143888236565)) (lf 17114325179) (lf 3211535) (lf 1144052852273938544)) (node (lf 15503581351) (lf 192422991355934) (lf 3408249) (lf 6493992579054663139336))) (node (node (node (lf 1409392645) (lf 8781343814799604269076) (lf 1409392645) (lf 1409392645)) (lf 131403384938639) (lf 139654017663206) (lf 1135033563021803622)) (node (node (lf 46732801187861) (lf 96768029491236) (lf 46732801187861) (lf 46732801187861)) (lf 12416622761) (lf 17114816747) (lf 139654889193596)) (node (lf 18144022454287) (lf 179227241136199) (lf 3244321) (lf 12013699092)) (node (lf 101716705222793) (lf 134706081079461) (lf 11275427880) (lf 78074720927756))) (node (node (node (lf 10134560903) (lf 127553281785876) (lf 10134560903) (lf 10134560903)) (lf 11216124835161333678124) (lf 2023669) (lf 125354526933016)) (node (node (lf 10268893319) (lf 11409227818) (lf 10268893319) (lf 10268893319)) (lf 12953542837) (lf 115457138711704186634747966) (lf 1035911484695953432)) (node (lf 1335331) (lf 14698602707) (lf 3375413) (lf 16577511494)) (node (lf 6862972516324592599178) (lf 62129454243941) (lf 1135014318951071772) (lf 8707601870102859120652))) (node (node (node (lf 11342651529) (lf 108861986488346) (lf 11342651529) (lf 11342651529)) (lf 31339638464533) (lf 7852564533) (lf 139648580960286)) (node (node (lf 84122707067016) (lf 13288325190) (lf 84122707067016) (lf 84122707067016)) (lf 16980025501) (lf 14167680482238152966208) (lf 1144006672785473576)) (node (lf 99517145063587) (lf 1549304248486510616) (lf 3211615) (lf 630578720930889736)) (node (lf 11879686315) (lf 136904835899561) (lf 107213927350316) (lf 8781541968785162420236)))) (node (node (node (node (lf 1335429) (lf 792711606051405838) (lf 1335429) (lf 1335429)) (lf 61026184060971) (lf 130307833233580) (lf 1116999922857476160)) (node (node (lf 95668115988618) (lf 15838576672) (lf 95668115988618) (lf 95668115988618)) (lf 1564839) (lf 113643749955258445950943288) (lf 11677859886)) (node (node (lf 1279039888305635348) (lf 129750962896984) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1581121) (lf 3326223) (lf 9395658764)) (node (lf 57727112224777) (lf 15504023779) (lf 3219847) (lf 93467615510536))) (node (node (node (lf 10000343173) (lf 1062930883167911956) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715651726) (lf 1144045712696983726) (lf 1135043458626453624)) (node (node (lf 117108257235091) (lf 11006623780) (lf 117108257235091) (lf 117108257235091)) (lf 12953526425) (lf 16846119099) (lf 8412490000317058220056)) (node (lf 87421577519247) (lf 1035945575395639430) (lf 3309861) (lf 16577151002)) (node (lf 8560118009301034123428) (lf 1099008066820260004) (lf 13087801408) (lf 81373255860236))) (node (node (node (lf 13355835527) (lf 1062930883168370708) (lf 13355835527) (lf 13355835527)) (lf 106114751766697) (lf 2023651) (lf 139648178307096)) (node (node (lf 14429708439) (lf 130853293113386) (lf 14429708439) (lf 14429708439)) (lf 12550840493) (lf 140204511772862) (lf 1116979577060458526)) (node (lf 11476967587) (lf 48933972369429) (lf 3359031) (lf 2023518)) (node (lf 1417261) (lf 62129454243881) (lf 878300894658461736) (lf 96766418878476))) (node (node (node (lf 1269899) (lf 129752707727386) (lf 1269899) (lf 1269899)) (lf 93091568007182266614972436) (lf 16712114357) (lf 126455112319016)) (node (node (lf 1269787) (lf 13288603718) (lf 1269787) (lf 1269787)) (lf 1135012671697289372) (lf 3514795) (lf 9298276011418640646208)) (node (lf 8412526040113757855906) (lf 14698569883) (lf 3318163) (lf 6051198663690790535176)) (node (lf 11611234445) (lf 16040960235) (lf 878307492130979886) (lf 1062926485121859596)))) (node (node (node (node (lf 1597575) (lf 127552879132686) (lf 1597575) (lf 1597575)) (lf 105015240155307) (lf 1957999) (lf 1144030866671910996)) (node (node (lf 10134659219) (lf 127550328864800) (lf 10134659219) (lf 10134659219)) (lf 2023591) (lf 136905708437688) (lf 139650862661696)) (node (lf 10537361549) (lf 11806492703664705568816) (lf 3162395) (lf 1112497969007476748)) (node (lf 97318121824393) (lf 15504007331) (lf 3539325) (lf 108860778528776))) (node (node (node (lf 11074183301) (lf 738671708655091732) (lf 11074183301) (lf 11074183301)) (lf 26941189365801) (lf 70926084202601) (lf 86871619387416)) (node (node (lf 6641530511650192507012) (lf 11006902308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622809) (lf 2072827) (lf 864774698855563288)) (node (lf 104464276209806) (lf 15570878600) (lf 3244331) (lf 2023456)) (node (lf 1342097980676988962) (lf 108203214782563847118798886) (lf 16644137080) (lf 8781343810401557757964))) (node (node (node (lf 1188963496369373188) (lf 84668301180954) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 105564995961000) (lf 2056371) (lf 105563585773596)) (node (node (lf 48930482233365) (lf 11811881008) (lf 48930482233365) (lf 48930482233365)) (lf 12953493677) (lf 70927023841345) (lf 8486466136592473571368)) (node (lf 8338730055520019054755) (lf 52232775721031) (lf 3375425) (lf 16577822828)) (node (lf 24741897609229) (lf 66527500738601) (lf 107213658914856) (lf 9396011020))) (node (node (node (lf 774704907278172292) (lf 1062934181703254042) (lf 774704907278172292) (lf 774704907278172292)) (lf 16443154597) (lf 16443547829) (lf 139649252048936)) (node (node (lf 87421711769747) (lf 15972810840) (lf 87421711769747) (lf 87421711769747)) (lf 4228341791) (lf 3227913) (lf 1144031961552912470)) (node (lf 8412526040113757855876) (lf 1794205) (lf 3359079) (lf 84671522357256)) (node (lf 97318390243469) (lf 16040943843) (lf 1135014320159031342) (lf 1071933684510867468))))) (node (node (node (node (node (lf 286725) (lf 693632413846421518) (lf 286725) (lf 286725)) (lf 11611185293) (lf 9224444023324234498218) (lf 107214464221236)) (node (node (lf 148436083138566) (lf 11811553312) (lf 148436083138566) (lf 148436083138566)) (lf 1564857) (lf 2040055) (lf 117659287601196)) (node (node (lf 8043618172539944263818) (lf 1048670) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 17114341567) (lf 3260685) (lf 1144040757645934694)) (node (lf 15503532199) (lf 138553096568988) (lf 3342703) (lf 74773099184136))) (node (node (node (lf 872488965) (lf 84672327663636) (lf 872488965) (lf 872488965)) (lf 96218744414351) (lf 1648386740300070958) (lf 1117018065000661092)) (node (node (lf 1220629) (lf 6494019616045590200356) (lf 1220629) (lf 1220629)) (lf 8120639541) (lf 8523833403) (lf 17046683760)) (node (lf 1286293) (lf 1728707) (lf 3490077) (lf 135799082319884)) (node (lf 101716168319113) (lf 130307497681061) (lf 10470121500) (lf 130851011411976))) (node (node (node (lf 4764852231) (lf 108861583835156) (lf 4764852231) (lf 4764852231)) (lf 62125695672361) (lf 70926084186161) (lf 102264782405656)) (node (node (lf 5838675991) (lf 792726998811541546) (lf 5838675991) (lf 5838675991)) (lf 16845856939) (lf 2089087) (lf 8486529178191163850776)) (node (lf 10625612834976808796184) (lf 128657491771530) (lf 3211569) (lf 12013928496)) (node (lf 129204361715875) (lf 9076870068535266164902) (lf 878296495806578716) (lf 6272631652368769122316))) (node (node (node (lf 10268778631) (lf 96767358402586) (lf 10268778631) (lf 10268778631)) (lf 1532083) (lf 8121131093) (lf 10604118046)) (node (node (lf 84122774184073) (lf 11812208688) (lf 84122774184073) (lf 84122774184073)) (lf 16980123805) (lf 70926889590849) (lf 9150620980841263448104)) (node (lf 55528894341157) (lf 66526426882073) (lf 3293511) (lf 135805256335464)) (node (lf 59926672416781) (lf 136904835915945) (lf 878307491996762156) (lf 891789697939456012)))) (node (node (node (node (lf 1161947396767268868) (lf 90169483231246) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8707655931444491223180) (lf 68726792429613) (lf 107214866874426)) (node (node (lf 96217938911367) (lf 720928) (lf 96217938911367) (lf 96217938911367)) (lf 1564851) (lf 2039929) (lf 136350985551916)) (node (node (lf 18143888236557) (lf 15838740588) (lf 18143888236557) (lf 18143888236557)) (lf 12819226783) (lf 3244303) (lf 12013600776)) (node (lf 1384489) (lf 1576329145188270110) (lf 3424633) (lf 90169080578056))) (node (node (node (lf 2483134469) (lf 9932374036) (lf 2483134469) (lf 2483134469)) (lf 7010555477762724118670) (lf 131407344877742) (lf 136352529055856)) (node (node (lf 83417800140907063963435012) (lf 8707655926492527198244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416622745) (lf 17114816731) (lf 6420169582758764707864)) (node (lf 52229017165851) (lf 179226167271430) (lf 3277089) (lf 16577101844)) (node (lf 128105521225897) (lf 1099008067021611234) (lf 13087604776) (lf 7305550241306580729868))) (node (node (node (lf 11208302727) (lf 129752305074196) (lf 11208302727) (lf 11208302727)) (lf 97318524526761) (lf 2056437) (lf 10201464856)) (node (node (lf 14429659287) (lf 11409276970) (lf 14429659287) (lf 14429659287)) (lf 12953542829) (lf 140204578824383) (lf 9150620972045170425880)) (node (lf 2885984291) (lf 14698569875) (lf 3391797) (lf 1466456)) (node (lf 8633859947400709554314) (lf 66527500755045) (lf 107212987826206) (lf 6494019602851450667020))) (node (node (node (lf 756688309476966532) (lf 10335485978) (lf 756688309476966532) (lf 756688309476966532)) (lf 11363446580124630417428) (lf 16980582645) (lf 94569274638376)) (node (node (lf 101165338640532) (lf 127556637229126) (lf 101165338640532) (lf 101165338640532)) (lf 864793395117523100) (lf 3195139) (lf 963864885774172204)) (node (lf 99517413531813) (lf 1794259) (lf 3244383) (lf 8559919828922833928200)) (node (lf 130304007577771) (lf 15638241449) (lf 1116999921515298860) (lf 891789700623810572)))) (node (node (node (node (lf 1597573) (lf 108861181181966) (lf 1597573) (lf 1597573)) (lf 61026184060943) (lf 138554371817644) (lf 1135014321366990912)) (node (node (lf 783713206178758790) (lf 15972810784) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564823) (lf 113643491687329514818043960) (lf 12885819456)) (node (lf 86322065875085) (lf 35738356162593) (lf 3195157) (lf 12013633548)) (node (lf 57727649128457) (lf 15772459235) (lf 3375485) (lf 96766150443016))) (node (node (node (lf 11074084997) (lf 1071938082556870676) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 62129856946281) (lf 1144050657881211000)) (node (node (lf 99516071190661) (lf 127554355527716) (lf 99516071190661) (lf 99516071190661)) (lf 16711688377) (lf 9372081034554964132026) (lf 774702706307989528)) (node (lf 105014032031887) (lf 1908935) (lf 3375401) (lf 135800692178976)) (node (lf 8560081976655523119240) (lf 1099008067021611172) (lf 15302418532) (lf 8781316788803793485836))) (node (node (node (lf 13355901063) (lf 1071938082557329428) (lf 13355901063) (lf 13355901063)) (lf 864788446912544936) (lf 2023635) (lf 86871887822876)) (node (node (lf 7895918115861830975622) (lf 11409555498) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980074677) (lf 140204243271870) (lf 6420241649148895789096)) (node (lf 15235063971) (lf 14295916693) (lf 3359035) (lf 15570722920)) (node (lf 26941055131685) (lf 66527500754985) (lf 878307491728326696) (lf 8707655913298387664908))) (node (node (node (lf 1400971) (lf 130852219371546) (lf 1400971) (lf 1400971)) (lf 12416622757) (lf 16980549861) (lf 11275206696)) (node (node (lf 32437673631771) (lf 770136) (lf 32437673631771) (lf 32437673631771)) (lf 1135009372759752860) (lf 3547567) (lf 1035945569556414550)) (node (lf 8412490009117514285188) (lf 16846119067) (lf 3342687) (lf 81372987424776)) (node (lf 15906218155) (lf 15906726115) (lf 1035935128356700206) (lf 1071933684510818316)))) (node (node (node (node (lf 1335443) (lf 129751902421006) (lf 1335443) (lf 1335443)) (lf 97318524510351) (lf 69826572574823) (lf 1035945575126450262)) (node (node (lf 10403094675) (lf 129749620555808) (lf 10403094675) (lf 10403094675)) (lf 2023575) (lf 1121531563521933496) (lf 15435956326)) (node (lf 10537361549) (lf 12953575601) (lf 3195163) (lf 135799081992204)) (node (lf 128104984289447) (lf 15772442787) (lf 3359103) (lf 9127526408))) (node (node (node (lf 738671712145571973) (lf 93468420816916) (lf 738671712145571973) (lf 738671712145571973)) (lf 62125695688749) (lf 62129856913457) (lf 92369177608216)) (node (node (lf 7822122132367603810436) (lf 90166262431780) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 16980549869) (lf 9150449835259330035736)) (node (lf 104464276177038) (lf 1794243) (lf 3260715) (lf 12013830180)) (node (lf 1342104577880973346) (lf 131407143526599) (lf 16644595832) (lf 9395503116))) (node (node (node (lf 1188972292462395396) (lf 90170288537626) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 105564995944616) (lf 1859795) (lf 10469900316)) (node (node (lf 48929945329673) (lf 11811930160) (lf 48929945329673) (lf 48929945329673)) (lf 12953493661) (lf 70927023808625) (lf 8486529186987256873000)) (node (lf 1351717) (lf 48934106488855) (lf 3162439) (lf 15973376110)) (node (lf 59926403964965) (lf 66528037642281) (lf 1116999921246863400) (lf 127552744914956))) (node (node (node (lf 85771370446980) (lf 84670985994266) (lf 85771370446980) (lf 85771370446980)) (lf 16443154581) (lf 16443416757) (lf 95669054717996)) (node (node (lf 102815008776339) (lf 1048664) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 3293449) (lf 1035953266137808996)) (node (lf 6912548903) (lf 16980336853) (lf 3211631) (lf 693629115311538184)) (node (lf 130304007577765) (lf 16846282987) (lf 1144021519413788718) (lf 76974404648972))))) (node (node (node (node (node (lf 155655) (lf 9529720846) (lf 155655) (lf 155655)) (lf 15906218149) (lf 1941613) (lf 1116999922052169780)) (node (node (lf 148437156880390) (lf 96763331870752) (lf 148437156880390) (lf 148437156880390)) (lf 1515687) (lf 2089207) (lf 125355869110316)) (node (node (lf 8043618171440365453450) (lf 129757942218856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12819325103) (lf 3293453) (lf 1135043453861691504)) (node (lf 11745419427) (lf 192422991355990) (lf 3424627) (lf 1044909887320227848))) (node (node (node (lf 1409359877) (lf 693635712381304852) (lf 1409359877) (lf 1409359877)) (lf 105015105904783) (lf 131407411994799) (lf 126456924340326)) (node (node (lf 29139004497941) (lf 93469494558756) (lf 29139004497941) (lf 29139004497941)) (lf 8120639513) (lf 17114833147) (lf 138555109113976)) (node (lf 1286285) (lf 1859779) (lf 3178785) (lf 12013649934)) (node (lf 128105521160357) (lf 134706081112293) (lf 13087506460) (lf 9127854088))) (node (node (node (lf 4765048839) (lf 9932832788) (lf 4765048839) (lf 4765048839)) (lf 62126769446953) (lf 70926084153393) (lf 105563317338136)) (node (node (lf 10268893331) (lf 8707655929791062081578) (lf 10268893331) (lf 10268893331)) (lf 16845856923) (lf 70927023726687) (lf 1026904285441196056)) (node (lf 1297071879269629980) (lf 892941) (lf 3244337) (lf 16577331248)) (node (lf 129205167055019) (lf 9076870067985174806694) (lf 107212853608476) (lf 6493992581253686394892))) (node (node (node (lf 10268778629) (lf 792718202718519322) (lf 10268778629) (lf 10268778629)) (lf 1466531) (lf 8121131061) (lf 136350046027806)) (node (node (lf 101715094446217) (lf 96763332198448) (lf 101715094446217) (lf 101715094446217)) (lf 12148121757) (lf 70926889525313) (lf 1116985074618597416)) (node (lf 88255274378863047984037892) (lf 66526426865689) (lf 3342663) (lf 76974940848136)) (node (lf 59926403915789) (lf 15638257833) (lf 1026927928967725100) (lf 891789698342109196)))) (node (node (node (node (lf 1106053) (lf 93468018163726) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 139104127590573) (lf 954870336271843392)) (node (node (lf 86871016292486) (lf 770080) (lf 86871016292486) (lf 86871016292486)) (lf 1466535) (lf 66528306077785) (lf 139649520484396)) (node (node (lf 15944730714125) (lf 15972958318) (lf 15944730714125) (lf 15944730714125)) (lf 17114325167) (lf 3260687) (lf 16577003528)) (node (lf 26940786647049) (lf 6913040483) (lf 3449251) (lf 738665111585325064))) (node (node (node (lf 2483200005) (lf 81369766297620) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715651750) (lf 139654017663150) (lf 138551552344176)) (node (node (lf 83418980732527781374738436) (lf 108862657576996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711622837) (lf 17114816699) (lf 8412471985918548705304)) (node (lf 52229017165839) (lf 179227241013254) (lf 3195173) (lf 1112518860265586708)) (node (lf 128104984289417) (lf 1062977070778040484) (lf 13087637548) (lf 639588119208902668))) (node (node (node (lf 10134610055) (lf 130851816718356) (lf 10134610055) (lf 10134610055)) (lf 106114751783085) (lf 2007267) (lf 136349643374616)) (node (node (lf 10671546515) (lf 127554758180906) (lf 10671546515) (lf 10671546515)) (lf 12953542813) (lf 140204511772910) (lf 1116976278525575192)) (node (lf 6644129827) (lf 8043744303020015894674) (lf 3506485) (lf 2023512)) (node (lf 8633913990596238000266) (lf 57731273498665) (lf 878296496611885096) (lf 93467883945996))) (node (node (node (lf 1155211) (lf 10335535130) (lf 1155211) (lf 1155211)) (lf 11363716797751741530148) (lf 16712114405) (lf 95668786282536)) (node (node (lf 101165338640520) (lf 129755660517446) (lf 101165338640520) (lf 101165338640520)) (lf 1135012671697354924) (lf 3219847) (lf 1026915280557473836)) (node (lf 125905692598437) (lf 2056411) (lf 3277151) (lf 630578723212591112)) (node (lf 11611234469) (lf 16712016041) (lf 1135014320024813612) (lf 76972122898444)))) (node (node (node (node (lf 1204359) (lf 9530179598) (lf 1204359) (lf 1204359)) (lf 61026049810447) (lf 1135037413930598572) (lf 1144021520621748288)) (node (node (lf 1204243) (lf 1048608) (lf 1204243) (lf 1204243)) (lf 2023615) (lf 136905708437736) (lf 136352327729216)) (node (lf 10537361557) (lf 35737953509409) (lf 3227925) (lf 9396215820)) (node (lf 89464347826477860678582308) (lf 15369789603) (lf 3416479) (lf 792708307113869320))) (node (node (node (lf 10000375941) (lf 81372450652180) (lf 10000375941) (lf 10000375941)) (lf 8781505959233624260750) (lf 70926084202605) (lf 1144052856904466556)) (node (node (lf 117108257235077) (lf 129753378816036) (lf 117108257235077) (lf 117108257235077)) (lf 12416524441) (lf 1711438235534573684) (lf 9297933715856727310360)) (node (lf 87421510402190) (lf 1630345) (lf 3162411) (lf 135801094881312)) (node (lf 8560118009301034107016) (lf 1892455) (lf 1138800) (lf 84671790792716))) (node (node (node (lf 1122313) (lf 81372451110932) (lf 1122313) (lf 1122313)) (lf 97318457409704) (lf 2056419) (lf 92369446043676)) (node (node (lf 1253401) (lf 1062942977796276266) (lf 1253401) (lf 1253401)) (lf 16980074669) (lf 70927023841401) (lf 774711502401011752)) (node (lf 15235080355) (lf 16443416725) (lf 3440955) (lf 16577790056)) (node (lf 26941055131661) (lf 66528037642341) (lf 1026927928699289640) (lf 108861046964236))) (node (node (node (lf 1155085) (lf 10335813658) (lf 1155085) (lf 1155085)) (lf 101716973625493) (lf 16980549813) (lf 136350717116456)) (node (node (lf 1270031589472165906) (lf 15570108504) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1135012671294636188) (lf 3178761) (lf 9150621006130030886998)) (node (lf 8412526037914533249156) (lf 1794261) (lf 3514795) (lf 666607517547266056)) (node (lf 130303739125901) (lf 16846266603) (lf 107214061568046) (lf 76974404599820)))) (node (node (node (node (lf 1597587) (lf 130851414065166) (lf 1597587) (lf 1597587)) (lf 97318524477583) (lf 69826438291503) (lf 117657073221718)) (node (node (lf 14161191059) (lf 130849266401312) (lf 14161191059) (lf 14161191059)) (lf 9076653869361316282518) (lf 136905708339384) (lf 136354877866086)) (node (lf 1286299) (lf 12953526449) (lf 3244315) (lf 135799082041356)) (node (lf 101716705222821) (lf 1876069) (lf 3383707) (lf 9127575560))) (node (node (node (lf 1105927) (lf 765693306419363860) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 70926084202545) (lf 94568200896536)) (node (node (lf 7822230220957885309074) (lf 1062939679261392932) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11585104751532957909034) (lf 16980549869) (lf 9371810764144247308312)) (node (lf 35736342749213) (lf 1925315) (lf 3309867) (lf 16577232932)) (node (lf 102816082665643) (lf 9076870068535266394310) (lf 16912572540) (lf 76971719786508))) (node (node (node (lf 1188972293469052934) (lf 738675007189975066) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 434227) (lf 1859763) (lf 136349911810076)) (node (node (lf 31338296188937) (lf 127555160834096) (lf 31338296188937) (lf 31338296188937)) (lf 16980123829) (lf 70927023808577) (lf 1026913081534218280)) (node (lf 29140078370853) (lf 135254360342726) (lf 3211591) (lf 16577839214)) (node (lf 59926403964941) (lf 15638257893) (lf 1135014319756378152) (lf 129751768203276))) (node (node (node (lf 94567463469188) (lf 1071941381092261914) (lf 94567463469188) (lf 94567463469188)) (lf 9002839869819446395028) (lf 991351) (lf 98967589650476)) (node (node (lf 120409073901723) (lf 15570108510) (lf 120409073901723) (lf 120409073901723)) (lf 12953575611) (lf 3178765) (lf 9150621013826612281444)) (node (lf 11342766243) (lf 2072789) (lf 3260783) (lf 693629115714191368)) (node (lf 11879686285) (lf 16040943787) (lf 878307492533633076) (lf 81373390077966))))))
set_option maxRecDepth 524288 in
private def p15812 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7a40ba49cb842e022225ec4bd06ae0e1202dc0e10082016a4e4c0d900b5271e0c0822e938b084404349c3806201f2104c209007201ea4e0c473055e126a4dfc35b0655086610c81cc937b04c4044416b82d6008a195c3b9065526ee1fb89b987ea1182384c4910e1126de04c810f12b505660ac83b0936b076c2c949b38a9209224d8c35b0659164e0a68592935f261c23083f7068926b62d0850900b1030e4ab8920817f030c00880be93570fe40f681cc9303261c4c084609353043c4c849a78262021227fc02d029a01e427f8926932b08444d1850b0a0224bc4ca807892a70e9c4a949a587260f024d1c211124124b610b892c9343014c4cfc21d12710d261a48360933b054c0e7499b871226662b78562932f157427b4995800a06ea068c0cf01a2008a4c9c91b0109264604c80f6926324c40454975829a06ea4aec4f70aba0cb23e3c04b00d9168602089288b27085c0dd432f87720cba2c7c5830ac9162601a81a100d9161e04e81028b03088c49c4579808202122bbc053012915ce098895b000e02120cdc19b03560a7a249c053011d120e03a895c871f120c1c741fb83aa1f1a037c06f03f511fe23f8492892b11fc24a44cb8902132a136c25f04d909be12f826e84e7097c139455980ea25d2224c58f089115062ac85408a47156429145138ab2144a006c593001914be2c9852e8a4b15dc29243918ae60e422b4c5730b4115862c0856889db16242b044498b0e11221c8c57907210036276800c830b12240c24233890e08ca2a6c4890a99251e2438946893b01cc24e493b890a24ea49bc485126d25062428940836f12240db410580e60412080c0730201041e0398106839f01d40e741cb80ea072a199c32306650256038809480ab0c8c02a44cf890e133a164c2650591134624384d083a301d40e841cd80ea0732081c07302050d3e192834e810301bc040407b80de01ea24cc4850931125e242849689ab121c26a40a384d2028a24dc48509350f0e24483c2878f12241e343bf89120efa1e0c48907810f1624483c482b7099c0ad409380e2024a047c071011d01f6037807c8777122c1dd435f89160d7a1b0c48b06c10d8e24583628ab707c42ad43b587d60ed24a1c06f1285263e211898d871615fe2bf856f8b0215ba384c4c70e11261e1b789869317087c14f45838ae6160a4b1c4c70845012e025804d053d14d603a89628457009c06e805a832f14d40cb417b808625ea0b9c17b002605ca048c07100a208ac048498982660a7a4c3c36d08c114762c9851c930b13e4280c5930a01260e0b781b493030c941a2497f895a1b92113c227053d25f6024803300d925ee070805a92f311841fe8327068925de1a484608b230694073806c8a37146c2c881448a2b03840a144fb8b261452030c58909f6017e030800100bd145e2c4851692eb0c9c20083448b2316442934973809224e21fec3fd07f6118213bc17704ee0a7a4b8c01f068925be193846087ff0ffc1a2496d82a605c24b5c019127114b62c0852c8a6f14dc2c8854292cb01bc4b2496980e6027424e496780e22596024808e92c70ffc0e84961804a0172290c5810a41257e1348267004515262b9854892bb0fe41a2438f82fa0e3a257c2b701dd0c2e243830b095d24f604285bf80b61426284859109ed16ee2df85ba924b121449e48c78a0622b602e88698b1213ea24fc485093d167e24289248b3b01d40388301118d0b062ce859f0b2a12da130c26101ea0b02409c2610581200645685a900e601c440088690256204a400c07300e204b4097880092b704c407b4959852a0c8249ec3ef1279255e2b085890a19252e042800701ed15562cf85548b4b16944a585a892ab04c442c4185830a0f0a412c82d0f660434412482b821a20aa4a9c3a308c1254609d8270914b1214452494f86060c822a8c30f085913d627a855084e3097c138494d890e129c267494b827e16c22dfc5bf09ca16c2463c321050e08b2456c07300e204da2c6c58f0b1904ee269858a826f04dc14a813a8b2f121423982af093115361c983c289a7165c2a644af895e134a452c46d09311466170825689e713cc28c47d584ca121c257846084ff098c13f47cd8f8e231c0f387cc8f8f076c0ee87d4857f098415f457b915a1f1c0ef88a48a6b15ec2cf85348e0f0d1c3d14233894e1342118c231052608ca2adc3f90aa701d40a981cc893b0dc408143b5890a11bc24e42818502154c2ad43af891206241cd83c081e30ebc22783b481d703c414480ea8de31bc438384db0e11252623c83ac928f0c142694945807214e203fc06f041200e403f4943806e048c03e4941856a127a49fc485127b0ae424f41b7830a0f120dac1b5050e06da24ec2b9093924ee15d849e927301c4048493788de125a29cc06f00fd13be2778539037507ee0fd807e926b04ac29fc045010913c6278853e92670fcc1a245338ae614ca498c915037524be2c98538925b0104043492b808a24a610a8086922b245429c4927842606ea492c46d0935248e15983208abb16442ae45538b3e154a27fc5370b2213fa490c045010d247e188891d894e1b9248dc5910a1124662c8851a922f147448ac5930a1514c62c485308dcb121c26943cf879e1c0c1ec86e4879f0f2c1e786e6877703341b0419d835a067414f405580aa0cca1c7c38f0775) (q (ReplayFast.packedGroup 6 0x1a543528abf860a135255ec12d0715081601c820492bb13041fe4115822a2572173c2e702ed2aee14a8299045d09ce131826702ed081610289fe827704ec1394ab984c6099c228845f075a05da55bc29302712ad615e81bc956708a449c4aad86ae118208bc117020d16462c88aac95630d6c1c44a3982a628e2113c0230136089a07ec0cf01f928e60f78a38955f07744ba4aad951604e2555c307045d2aa606983488b2300d40248591032d2a9e278853313f609044ba49c58a6621a44e241478632051a523c37107090e260968388944f07cc161811b144e291c03d4309813a045c5124105823a0dc408240fd861203f409c4aa586e22772551c04900a60cea550c17305be097254fc34108292a46028898a93c71224245897d80a60cca29ac201035f130c20c41ab87f207b4209406980d2281c110821f09260c8c024807100662a2c4be895f01ce278c5488489066501a603481ab035e281c110821f09260c8c235804900e2257c548833309120ebc29a4a9d840229ba54dc26304ca0bd254cc26904ca041a54bc09d022e00ec13c80c0952b005401081709527113422b83b09523122c069829e87e312241f84a8f88260ec423a84148e0b0ee421d84c70e0914d60248071033601a429a4a8d863e0972545c0e512f92a2621d84c70d492a1e06480ec933f09e40b945938092267a27fc2170b250e760eb84fe84df0a9413741c9873a07220a8c03502a109ce233827290270bf440941f187f207c223ec2ad08f903e648b80f88d571aa434d84e50d552a16064813c95070c641254a81898613ea0e4c4b10392101253fc47b075915462a8842a947300ec51c4969823225a227dc371023e0e12057c0070a5213ec0574a7d86b60e2253dc3a902e929e61dc86fc94ef036c0a145318a6214ea53ac0b1004529ce1bc8344810b0104042496f864a25ba4f6c10b13d9271602c800902cd01764e2805c94e300dc03d49c589ee246c4e249d7822227a2235c0490b0110a60f0807884df09bc09d859a84e310a41a240e388d609c2062c0c501c52266234827084df119c137487988da125a2c9c9d70b2520be14c8236904f04bc43c482390460434087882e9047209c088885a90132264404812d10452266098812b113129be2618414932b075c4ca4a6d925601144ab832e94d7144c2ba45438112150c1254a69824e01f2533c279144909d601a8275034a05c2532c1271385298e0a68926941b0dc45064a618982118252dc371023e296a52fc0dd00bd297613a81a702e1296e161810494b3046c03d4a578b42085452ac5430491108e263842288670cfc2194a53807201f2528c31305ed293e01c82050a71293615b80ef053206c24c8c10b1321292e0c788b689df053412484ef0a8929260a681db08420efc0dd44238846021a523c011020d2916022832e9487088c50344238a22160c2114585806a27322a0c421077f15042c2439387260efa0e5c1cb003a041a520c00f0a7128fe0188538947b0214263812f0a1e15bc1c54a3b823a270a51cc27902e105460cc815102e1263e1d583a508c125c604789390252083c4c74273854a09ca13dc07306ea0b1c4b841f183e226720aac17502e6055413d8460946f082c04049f7942a01144fb8566946b010c519c35b13360cb2518c1f30a7128be1d48418945b02841a749ef81c218fa0cfc31f033e09724edc323068926a614a828501dd264e02189b092e325c408346b793b601b22bcc1310af11ad609280be8d670c4426a40b7901a20741d0881a816702dc05980228b7f01044c9805c88fb02e423e40c78196031c0114573808216fc04345219232246c2b943a38746261a282c02b1352043c290850500f111f623e827e8a6b033c01144cb861a0c2429a42c189420b0426544098d6e1ad420486b28b37119c4f744f589ea166a515c489090e10aa514c04100b9289e1a0807b0026073a512c03b0175288e1a387b2937b26f4510c91712b5287e1ef854c943b0d1c48343ff80ea0ffa07fc34101fe074250dc03104052866263838a942f049c0ff8080942b0d6c509c045065928461fc81ce941f0d6c4ef4961831a2582506c2c3020d282e26a84cf050a113424d4a098046257c0c3829e902712944094a0780a624e2265c4a109951156225845506b128161f9841494070474040406f807201ba4f5c3f30821161e4f58586812f025c24e4a01806e27fe091807a9393009c4e449b986e2041a4c9c99309ed0fc624283f08953106420984a9137127f622e8404801b053400649fb829a059a4fcc2490112150e48d854293e3278c12680c912f903de28e892f13e203da4fbc513010927a607089e893eb2594186897293e7085404449f1801606ea4f7c2a508fd248610b892093db02641c749eb8612041a101c2030a710c6e2b0856285030a0418d49e98082274a28fc4ed0a3d278e024898b0336278a4f3c133026a066c4f2c29f13c7039c4be49e181a60d8a4efc10d025a0e242b5856d0a3a13b407b80070659262e047898b127126ee1aa89ba8b1301242c44227844a089a4c5c30d1315277608c895d813a041a0bdc17b00860d6c4ae4989850a04e21c7c12d01ed065e09a898882fb05f40cb838e93b700640bb49d9842e26d44ebc91501112756191893293a704bc04289d18286273e296850e810b04bc04249cd82a6) (ReplayFast.packedGroup 6 0x19c4121866e80bb010402e442187a20f743394255846e09521e0c927042614dc124426784ce099450843a3922a2aba1ccc0d90c7509a6092839882030a34148826504d204f4080439989862a6a1c6c22307e610b21b0c11f06c10e1e105807a86c30dc454c435d817a0ab406041438a4e050a08bc09d058e045a1a9c1250da10d261b0832f88b227f2195c349070907ae1cc83c0819b07ac06642f9874e0e8a0dbc1b707260ebc0ba4281804207241a2426b825a2bd44f6425f825a28d2126c35b1326131c10fc5630ade0e1a0f3c1db12e9072e01b89fe82e307fc50140cd86e2047c0e54047808e0334235875e808f079c066804708d61d74485897302e22a2a0f3c0cd008e11ac03783470fc1033606689e30e961214244848b008e068419c874f0eae0ee436d835b0ea50336066804703ce0cdc03787d683cf0334023833912ce01bc0f340f78a3a2642066c0cd008e06844b98967066e087c11087490b222a2c1a388ee819b0d1c0668047034200d413583c901ee25cc0b88a8b120105c602381a104bd03de0b881fd157103361a3826b0652011c0d08589019a25cc4b380f7043e08843a6824d11f109ae02381a112e6259c19c821f04421d54483824d8b222a2a07bc32908d60f244b9821f078a011c2c4896701920ee40d08035009201c41ad861d12be262c15d86da808f11ac023875f008e278c3a58973043a1d0c19c820f0e7e1214229844b09121d5c1d880f70e32286c51f875b049a2c0a07bc3b9149210ec3b1404781ee011c235833711e1053e0a789ec81ef11ac02380f715fe1f8207bc46b008e22e42358973043a234c0ed89670252083c4ba853d0ade23ec53e8902808f011c07b8145866e1d2207bc0710092117c147846b06520f1c07b803312be164c4b98741028a250c38a41458e7a117c228826303b60ce43aa83b1077217a43018621049a058c2ec40f78e7a0a3c22f846b06520f1c2288291009225cc07b8715143600c451f875907660ce4126875500da2b7458140f792e608743a089670252083c0ed89750a7a15bc3b0874d0ea201a6263835b0719011e0238afb008e051403488eb008e051403487d7028a09ac0238069111622bc435810d025a25cc107821d1192076c07b856b0716131c479426b808e25cc4b3821f13cd097e10f822113c905160a289670672079e09487dd0fb210d43ed4145808e01a4235897312ce0ce410e821f044204a44f883c513ce0d1c0f381450e6e24020f3c8f7112221c450788fe828b0ee4344814503b610d44584145886a232a056c56f14f9011e57f833912e6083c10e80470f9e1c4c38b87b30f921f743de814d066e1f643eb81450fb5011e4b381290672011c45a8337116222bc21a88b2808f25cc10e820f0672011c05683371192076c4ba892f0afa23cc57b88ea815b0cdc476404792e608741078339008e224444183b903b6150421d8896808f25cc19c8afd12ce04a410e820f03ce097c02381d303b6234446588cd06b6277c57c8862808f0ee411c80471196150421d88fc808f0ee413589750a8214ec29e892f0876145c276852d0afa0cac19789bf084a0d74003804710920444056426b886a233212fc8cf11ee076c4ba853d0ade29f447f414f8712148c2ba414581b60ee44df835b0abe15942b1851d125e160c2b089ed037a1084212836b06d2204c1eb84c9091e0d4c2ab814f089102b624080db015a097c135814505f20a022a0c54112e910d61ad8a7d13320caa0f3c43512e608740eec1dd0f92077c45341dd83ce07743e74435880e0ce40788a7912e609342f38b01086a0e843774a79866e0ce42f3840701e22c14543846b12e6087c1e28b01074210d437e8a790d8e0ee406d888a960b0d1c3ec4a8792ce2a1c15d833912e6179c235821f078a101c0788b0116070e8421a86df0dfa0f543804b01868e1f7253cc84b108a0e8453c45e7868e1f222f1c5e302c6179a57fc03103fe14e2066c0cd06c52a361008a8c95fb2bf43d9802f0f912bf6016802b107127fe0ff89fe95f725cc4b38a3f044227c24d5c3b9086a108237bc21d13551bd626386fa8db71b6c37a83dd0ded2a3e193833f151d2be6261853509f611e45794af78876258a57ac51d0ad60e2a545ca8b12cd2bce20a841907ea0ec239bc3390e6d2a2e2c481a103fa0324577825c93cb2a2c4f24829821a044441447378402049439b4a61819204e216cc2d505b202ea25dc4bb14c12bc60f581cc880b113c2024aef856603b2576c27905d92bae02089c895d30a6414380ec95cf0fe454e4aa183fa068c1d48aa1145d2b8e1438ae283970b0c0e54ae593b60cea571c285046d2a7e1a083848e6f130c29a8a9d153e0fd425e83b08e6b1cd40ed873695c30b5406044178986105a56fc13114312b7615d80ec82ef270424d846f02ed2b6e182842e95b30a7414580ec82e3098c1338170941b047c5064ad78b3e126c238838484ef00ec1398019009e09da56ac31f04b52b161318ac495a7135c1374531955e14c44fd458583421612568c367092924f6020893c8863121c2184013803a004c0604acf8a1a13b450a4391876e10920a3c10d025a051a184c2790611053e0a78390948f04645234acd869e0ff2565c2c315492a0e2228a829593062c1e24ac7821a0e3a562c2a9053d22a60f081d711512b0e28e838e9583))) (q (q (ReplayFast.packedGroup 6 0xc9425d84fa8a671f442d187e303a614cc03c8347005a243410388ba8a67168c3f1857512121f2c47287630ec2074c19f85070a66245c10381f5097222ec46a802d032227ec1cf8410922f14dc2dc45758fa2168c3f18897064623cc0e983390f4e23f401280430aea1322469c01b127122e64ab89348fa3168c3f18763112e1d840868111117221dc428896f0fa20d5c27d48b98b461f8c44b833f0212043413d8876900b168c40248a992a610423e5c2010f9515ce012857290c70f441e985dc90b70f742ec45d78c46175c1ee86248b4729943d388971286214405280d901d6168a413c2d30175209600a853905c201f2409c4bb070920264868805868e1f8a3e8c327064a1d843b184ba8f9b11d41d647cb868e24321b4c28912b10c6e18d83688027049400947c580e60dc44ea475b87521f723acc18b0a9a10aa39bc8e30e2f07ec40f453b8a761a2a38ac68b0cda090433e471385260f0c2a8470b8626091c212427582a607bc13a47038bf613942fc449586060c04049446588ca2b42137c3dd02be09ba09dc0e101b204ec24a4565804e1592254c8250dfa1ef408587b6831710ac0c5842e87370fcc215435586aa0d5c4bc41fb8422085446940b181620e6c3e881fb0f9502c61cd80b08833081c20c40d78986035a235c2070951035e53784bd01ad004e13c801308d51c061fc81f514dd13be0f0821109dd1bfe248836a8dfb044408788588727078432d432986520ee41c987028b2712e420a446b840e11aa25fc2a50b2512e625c84bf12dd07ce09381f301011bce0c780290bcd1a7e28485a08d130c0c09e466387e6125a251c11906e225a415f813c8873078c0c7843884c3128c13040f9826203e42bc465d944215e2301c6031451150608f89b884cf07941338892858b100c1628540813f027c01d812504f20d54060426783a6198c13383f900ea19740f0888103e20eac1d2873b058a2602331c1d7110519760eb81d30cb91986186822e8cbb220c1fc8416897b0d0425e89ba8cb710f40ca8a568caf0c3409c46038a12021a2f3c0411452142449444398872295a2bdc0c701d9155e1f98a9c871b088c503838c89a3195c32e82470cb5089e01d822688e70ad4224445788e20aec24d42af88e60abc13f4421818e01921ddc4ab129a10521d1c127146d05160a287390ea21d14023872713ee1d32135c4c704d50e5e4da891512590d2e10a8522868708441d189a28657108433b41838bce1a820b5c84d0fbe0444449415782ae230c0ef87d282af07640f287ce81732bcc0784065855a03b405c804b08f60b6c16e82df055a09e4077806501ae0d0c1d98327072e060a0aac4d70cf5035e54f8a6e816b10b426840b18af6078c0ec87c4809705ac19c82ad009602c4076404b85ba0b7c02583bb06960caa025c16b00961214244875700d60f3a025c0b905ba0b7c025830512fe0e12025c2ad009609f4076406391220444425404b85be0b7405c834302d62a7c16d82cb055a035c1318661064e018c13f80b5154a280424d815500960c0c180806502ad0e6e2ab857a82af0c9c011809507360ccc1e787dd112223fc476887110360434301404b864e098c562804b02ae008a0aac17f158a0c740d9406388ae0c9c22e803502aa018c1a1c343070919864c3868882d70ab40774063806a018c0b540b9855a02e407642fb85362a42130c2fb04c1197e330866309ae197a34ec30302711a261a784b508c1179e1ea869c8843108433a43db87a61a7a1ecc39f07b20f6c1eb85da87b3177431683d90c490f3e2f383cf0e021a2437f46f180a224e2377c051011d14861a387da830702d453a417f830605fa0a1c12b0a42050a373c9190a4e29da057c12f13a602bc53b438d87e60244111838d143e024c217891f0821125e24b893708da10421b2c12f13e503161b280c482ff05fc01144ab8956133a11ac18104691b8e03889328dc3124c047804f06c51b7e404885b104e201236ec30b062204dc09e897f019e041a02cc02900b10b9e10b82e68db704b45588a330ad6001c56146d186460cea0c4c18911211a261e986e08bcf179c34486df079a1b8a344c3db07aa1bf22f3c3dd07a20f5c36e418991260e84440415b83120e6c0ad41218242179a339c9a914c11886012817a8c3b26dc48b85788c0701144e945e9825e29da2f3c20b14e1166e1ef89a48b27119c4a8859a8b0f137c27086e68af71f342bd44c5831e065445a445f898a117a0cfc1f9033d0bf60ea8a62857f02742c3427385fa0afa0aac27302a91646255834480c314340ca80608b1f036428b458983aa2a9a0b3c1e302cd0f0621e83c08afb10ac2a8897e8aeb26144bd4565832a16fa07bc0f70a15155e0f288a88a8307bc4ce453b848e19b229bc537120e243422388e08a6f14dc46f844111c914de222844312110b9e522858f135505d61738174837f0bdc0df82f088bf14ec378853708bd14ee26e84e109b21bca29bc4e909be1394385452394aa021a28bc12f127914560218993132e08aa213c427031607aa08bc375022d123e24784fa837b24540de44c9804a01e2252c18907360f0a247c125013a2b84552422780e2054c113448186b6266c509446b807609e40bc40cb8192032c047445f89ae1a62186c939061a023a15fc4a5057d11660968514889311c424d44258cea) (ReplayFast.packedGroup 6 0x8400a828b05060ad415982a914ba018c41280bd067e008400a801f0162073c16782c3030902f62f785ed09c617aa031c327064a12ea025c5b9003e012c172833d05a2041c19f80e30042073c41280b50a66018c22087df112621cc08685a680c7241c3ee88cf00c6077c2e2404b928214cc3e5804b05ba14cc4a080e3104a02d4193862f0c5a02f426b83ad0c6211344a3404b8a66250419e801f0096041c06a862f0c5a135c185863081ab25043e8404b8a6625042e48825016a0c9c00a801f02ca012c16580bb01822524368806b02bd02f60b085ea809714cc0718a9b0b460cfc19e82f504fa25bc25a85b9060a02d413c80f10a66168c00a801f0a6e035405e804b01ca1b4206ac015064a006c00f832308fa1b44023806d0dba0d7c06a819a81c7250441280b50a660cf41938015003e0b6c17082cd05c6041c2e48165014a02ec06082b31292038c29b825302bf057c031c0630fb9038e29986050c5e18b4306862309ae0a9407186310a960c142aa832104c224cc09b85cc82cb209425441618c5e188c010801502f20cfc20687df116e05840f081db02ca238446885d304a22bc2119ca950fbe234445b816103b6173a0afc3d90bad018e44887550eae018c0868871022e15d41ab896e816b02d40af87550eae14cc25c82330b95090e180822e82bf0cfc0af841107d20cfc0af8411074e1054121839b12a214cc192827b07a60edc4a981f507850f4e1218951051a0c821e1c33f052e0a6c3a18a2b0ebe08bc10988a4876f0cfc20a82cd067a12d4182832084f70cfc20a82430a66005400f828b05060acc154896f05c2082c13d8185817612a42e4415f830a06341e183b704860b7c1cd818507a617ac302815f0e7a1cfc25c43d3848a16ba1e1c2e304850ede010801514f5090e12185b287370cfc1cd841112a21d1c3a284b882c3178c0af81610c010e6e4a887470e8a12e429980b512a2237c17f8951016a237c19283a70a660cfc19e8327003e0fa420a87d10c5a18bc26b86310faa082c17087d30b8e041c432810d1109090e261833f082202d44a8824311be130c189853305ff0fa44024243830a091c2dc4233867e0c9c20a8411040e25620c2c243030a12142cf8283097106160c282ff0a6608cc494418585fe17540c285330c2208cc1f789168467090c119830f1239090e17f81850a66090c1e9880484870bfc1db853284670bfc29982330baa090c2ef84e70bb5090e299895105fe08cc2ea839b090a174423685db09c2090c2f0874512e50e6e2ea85dd09d2176a119c3c305fe0614299839b0be608cc1e98702846714cc1ea85fd090e0cfc25c828d046617dc21684e907ca17e21eac4e10bed0e6e17f818512a214cc19f839b07aa24f424284b9085e1d143a082130eb90f564a8801b090e0f5425c80950e8a1d04108872687ab0cfc1ea83e708590f56188823287370bfc0c289510a66006c1cd83d3077202541ea83eb0c66137c359863687d714cc27284db0d6618d21eac5330c2a184c26b86b30c2d0f4e19f83eb08210ee639b83b903f6085c46143b9901e084c408439b867e10b41f0841085ff0e6c0c285ad05fe0ee416682b112a20cfc19e832506420a3418284b511510e6e17f83b9041607d410389510a66122414b829b090e1d1c1cd875f087e1cfc3a1822f0e32234c277872887730cfc20a42ff8b5a0614171833f07da104a0c2c533030a0ee41ea8313056a0ac417f83d30bbd0f562998805094e0ede2ed85d509ce177a17fc5db056218420c2c0b50eaa1d5c25c8185016a254446f8533067e126420a8411100a0edc149862705fd0f0e19f802103ea073217fc5d9067e008400d8301060a0c0c17f85d10bc210cc04a81d1083e1c5a0c2c327064606141e182870772177c29985db09320f4e27185dc877302d43aa8757097102d61e4833f092e254429985b9088e1d141e485a3016a12e440240b58792254429985b9088e10ec47183b9016a0c9c19183b7050e0ac41e1885b0c510ee619f832706461c4a1dbc951064102d620783d3091a14cc1e485a3081e0f4c1ea83b712a20cfc05a844707a21d141dc86130c4a10b415881810b26189e0b781b2816b14cc1e485a3081e0f4c1ea83b712a2188c316861109220ac405a874d097102d6299833f082a18bc0b784d7152606cc3188293030202d22d1c33f0c4d0f5643183d50c590f4e1e48499094e0ad430883d30ba9103e1e4833f092e103c246c3cd079618b2207c31312a214cc246840e894f0ae424c440f87920c9431688050c4a111c48b840f0e8a1d1c2d1448d86260f242998325091a13a424884df100a188c318840f090e129c547874d131d25e62438973894e25ba4afc8d91192075c3eb47038e0617ca1dcc32311c60ee446c495988de0ec21eac3d50bb522962fb85f909c617ea24cc33f114a126423784108c4f1d5c3138a2b0ebd189e191874b09120ee421d862692a30cfc54e493d922e18c431684df0c212016402862f0c5a139430849338036093c49c45cb8f9616e22e4c5cb0b8e138c2e44929922e18c426f862c922f245c27084e90c69246648c84e109ce18da48cc63109b618ba48bc61709ba184a402c8050c2a138c309480589d2139c31947d18a661f2e2de84e30b8114ce402890d0ec61d8429985928b472a3c253898e8b270cfc2c94575864e)) (q (ReplayFast.packedGroup 6 0x278437040b5832a02d452f432982fa109c19943278a1208aa0ccc965147e27d451d819902710c9610080d6864704a44b48306861708c434942fb8af229ac56f4241848208f2134c6d90b0e1baa120c94d045908fe212823f0e16090211fc695047e1a4a11ac34106de0db44c7841080f7156c03d8234822f0d8408b4265821a050a06fc46701bd035e13480d6831709940c54173926e05ca08ac48b02290a3e14782fa8277106c19440df81be04ea06bc12501ad0bee14c82fa8483090434841998092023c1868071006a0a2414e80cb01a205a43e34065806a0a64143819902a201943e3418b89660d3423040b18162062a0b9c597127e05ca183c3071032223c095886e860f0b7c403812d100508f6183823d09ce13a4353423d8d2e138c34c423b8e2a08f433a823b0d2509be26c826e847b091411e866e845b08b418584e909c21aa2185c6a109be1a92183c6a30d42139434a41558cf2055433b43058622055a116c6950d2e137434d418b831608b4217430388be1aaa17fc0410c0506ce0248047012206cc17cc657011d0bd616482f085d714a4293851d1236252a172c211025e150a12cc201063e09620d9c049061a0a2406581b30f8d05fe0bf81b2817b00c405e42e1841629ba0fbc1f7034d0b7e097895485bb011416e40ad825e02b428742dd959e269a168c5ab0b6e091c2d842cf80e60274011418383060f741ed42af8eb22a4c37282930a9a1542153c66112710a96261841885430d5c4dd4117813e2a5c08b8aac852f0db44c7427f87e609ee039837102f909de2ad87ce84e30dc40c24263899e12ac1b7817c84c3034409e42538dee08744b54251804e145a0d3c3f914dd03de49a812b01ed02d64d984fc801b00bc00640138986081c0098417024a093c13c82f7097a069c05a424f840e267a112c2250ef5052e0a58ab483bb0fcc0e68a2b05f20772119c1ab05f2058a0fac3f903ea105a113c21305fa0efc4b14225944e1e4a0bdc02902f5077e0f6841483bb130c2084015802a29ca068c01501a1074600a8420839f00542bd417f802a05fa063c015018d073600a86e2835b005411341a3802a26ba0cdc01504e102ce00a80b2830b00541ff4181802a28220bec0150689008e00a802282f3081c51740e581ca1f1a0bbc1ad15a905d6244843082cb29042c040e581ca01920b1c01509050586427883d136a1ffa08ac47912ed040e0918a0106e2027401b811502060afc09e80c9104d057e1c0837f05ed05662618a4682af00544bf85910dc9043e1a388e0820f07342a9815881eb009446384c881c70d1c3eb40d5896e13d444c40c5913a036442940bd82360e1a05ac297064102a60c0893880f708c418381f080c708943784021854e031200fc2a708c9006e0288276802b14cc00a801b1232057a00dc16100350056010801b02ae042400a801f00c6030422b80ba80c701ec00d81570212018a03dc01b02ae042419e846d12f20a0c56b4063867a0c941c2847106b100864e0801b8a66172c05480630036055c084801500420ba403d4021803e055c084833d05aa041c254401b816a0b540ab8109003614cc19f8021002a0ba413c80bd00f6073c06a84df0bc902f6131847712f20cfc010801505d209e403d81cf01aa17c2031c1570212005400f80e3003602f42ff801b02ae0dfc30780ab00c502f629984df09d20dfc0ab833d02120c9c192801f0982018c05e8487123e1f5425d81030e62173407a860c817b186c055860a80c70c9c19280628153055c0848327002a0c9400f837f0c3202a430380c10156018e39680628153055c1bf8619021202d419e8327064a007c13182d5020e02f408785c301521cb425d410f88ee098c0848327064a0ab413f84bb14a61ccc396810f0e3102f6084833f00420054174827900f602f20abc01b0a66169c0ab83831009055e49285330b4e05840ab801b016a0c9c010801502ea11bc17f83ac82af169c0ab8163024a0aba0b1c15702be169c29985bd09ca0bac2e040bd817a17b20abc01b0a66055c40283830b4d055e0ab8161890a0c9c19284bb0506167a0abc15702c218240b189250bbd058e0af82a1016a14cc0b188b702ca22d41f1862f0c56091c21b817c82cb14cc220862e82c3055c0af80b50a660584273860502c6102c45b416182be14cc27389250bb5055e2d383830b6a02d40ab85bd0a66057c27285c082bf006c2d94157864e11bc1d940bd839e0352031c72b0975012e0ab88e111a2075c3ef401b8b72018c00d804b016a0cfc19e8021002a007c41282e305a20b9416f80bd039e041c06a85c50952038e1bf80c080c7018c4e087d081ab077446887df03b622da05ec1a3152902c61808ada80c714cc3e580b1056a018c00d804b016a14cc19f8021002a0ce424d844d08de251c05e83ef02ee03541278539059e073c11981dd086e102447d889501c21e9206ac519003502f619f83e3085502c6058804b067203aa058c12500c70cf43e884730709006e299833d002a007c03182e105b60b34171810700360c8415a82b30b9202ec0b24095910a2194085884080370cfc010801b06020c1418181d1085e02541dc85f70bfa13642fd4063816a14cc19f83270042006c191806306420a4c180830506060734217809507720f1c2fb85fd0bea107447184451215018e02580b50a66) (ReplayFast.packedGroup 6 0x222c041800105b2156c10780c3818629121b9c88b0a2a223a16cc09900dd0a6e3c183391121062e1a3806e82a300ec03a83f9035607c40ef89db07560e940c582d881cb08dc14d80e502a101be191808300de0182191c083010d0bee3d087a707661e7a152c3a905490a3e01a838685030d042be4277850e0a3a119c373145908964838a6d11dd08660ca85e683ef0fe40d581ed043102e606e8572800300040fb80b911021bcc44240b9817200020fbc22b0e7202e439d8881072e220c1a38233112502e619c878280030004448822b017200944408193064616fa05cc8910172072e19b8782817308ac09f88811116291405c855e82631e543d081e1042a064421e83af0f2627e40b1879f06e204c43bd4001800208ac3c18881072e220c3808098837b22bc28a88b2817324bc4da80b880030ce409f8001110208ac3c1839701731c04441400181722204448822b110a085421e819104ce0ebc00089f91106224c0b18371060d02e60de813f09862a04100853508f202e20dec22b105a216437e8337074d04fe1158099868e224a04bc347109900361158061010e299404b8103142e22c4513800d0f3a16841db850b01b206f2006c11d10861e5c4628041042e003204bca65013200dc50081d3116204fc0908a31039610e443d809711ad072e3be812b07d504fe0e588da813304fc50b80990eee210c21c85a110a6142c0fb81bd925e0bf441f4099844a06f410a877d0132042c4de87a8844b1e5c43380990216197447341bd81b20eda09fc85f10761e3c04c810b0cba22f2043c22b00c229941408103142e03ac13b813f008203841db8841144e106c08e88c3077200360de808702520034285413f942e03ac13b841b05f6289c1188215023a03cc3ba822501b607540de86b10d5a04a409f8105059a1ae217dca270f2206f40978798837b047427f81bd03a60af452c8011137109de13b88ab064e20e213bc27708361e2c5138231042a1902140ca6505f600dc50081cb03a60fa414080e1076e0fc409584ff07010fc60e588648503299417d803707d228040e98a3105020fae27f879287d328040e981cb0f1a22ac10a85a10a2204842a488b7150622ea17dc0eb05f50ede0148041031e26b217dc13705f603841dac3070c750bee3ba80db0c760a06097812b0efd09de07080db0ee5059e45c8a4480cb04bc1b289cf14ed018611581670f561f64030833506950186032827700c1022e21e808a84ef0a04550828103fa019420d83bb04ee1fdc3f88a890fdd09de0fe82fb0e3209da17dc76b0eda106c1dd817307661dba13bc04104ee021c286886915d6035c3d9428185021eaa030c76701c21f4c3ee80610b410a06032841b076a0b9c14087db0f6e0bec3f142e780820b9c48d80850fb50a06039837104c20a0455243b580ca1d9a1a5c7d713ee1f6a173c4f70ece27243d941d18b2e0ed44b640c7818e03ba032c33900ca1eaa09dc12f0695022e18c8491098e13aa032c33707d600d420d81a1066e0ce40e881fd04ba095c0db8941157e083c032813b01161eb43d787050f6104ee3f287ef0e0a1fda032c1fd0342095c12e830104720514390875b00ca06ac11b408b879e022c3f383b30fd9022e0228a450ace144c045812f0ffa10ec248813a83a31eac19c81d1066e0b9c3ee41d1847205140d0803500ea07a40a983b712da097412b84530552074418087c685cf0b9c3eb416784560fa43d581670ed21fbc042850f0ade04bc50c87f6869704ac3dc41678ece1f2407080290a2e1f6a000c191087a078c0b3800106950fae1f587d682cf064410a843d03c6059a1f5c7d314da1f721f4c7ab04560ce41f587d90fba0fa43ed43eb866e1f5a173c7cf05ce1f7a1f4c12f08690f665228957124108ae11583350f7a0f641f48806874f0e9c44543e9867222344a183e7910a20b4193878287b31ef419c83d8874f20b41d3888e87b3222c44681cb105a223c28a8782852f1f4c37987c884571ef41f3829710161e1c11580a507b108ae40587870082226c4188a1704561a7c444429787ce1ef414b8a010396201c0e988850cb61e0a14bca17100e22143c1829710590f660e588890de60f6445a43e794ca1ef2193c041064e16820b3c34b049200240b38544876710ec384407b80f628e218fc20f0ab60ee20b3c52f02cd09d6225845307660fc212ac1a1006a01b407681f90342011c1438285063e09d412a43e591e2011440f43db852a20ba1eac1110bd10ebe0c883d484330ebc10c89a487b3081441843d5829a07541e043d395760be214bc195052d0b1616280e101ba20d2162c85501b2227a14bc0270bcd06f610b89cb029a06f20fac1f502c60b1414b43c7949e1e3204bc12b09fd003604b800c87870364070883a877f00a4013883885e712ec17943b7939a29fc4b643ad85322ada10dca5b141a086c067813c83bf0fe40ef433f89620eb2062c0c501c20cfa13bc20f042e09da1d6c4b302f900be0c883a1005e14c21d3c099142a147c4ad439b93b2230a1c3c93b138224fc49b86b686170ee4185438586b61bd20a7c35b029d0e0651888c286df0364070884686bf278c3a54345823e0dc41a2434d826e0c1c332426184c225a21a2c969057e2a14184426186e201cc01d8119057e098219fc0dd1065035623480d482cf06441d08166867b)))) (q (q (ReplayFast.packedGroup 6 0x4429c4085800600040178075024e270c02d8a2701d608e40418231000207ec35c8319121d01d6017808a80cb000402c80db0f76050c3fd4061825604bc43f40598222042c3dd402f80b20184041802f024a017c032806f810604dc1838655069604343bd886b0c4221ba032c083005e017c00180650fbe05143d14065868e020c09b813b066a1f74221866480c30ce4017808300be000c11c80830a6e0d3202fc36100e901664a1802f80c200bc001884900be1dd402080e1010a27a4286810910d2294c41c818f00b1017e19b805e80c300bc511884c805f00bc03080db0f4609444804061805e0184075800301b6020c0328371030a01bc19a80ad119a1e4c28a88c8815b076410880ad016a23ac1a180ae816b01040978931029a02be52781bc815b1e6c1a183c680df0dc40c280db00de233c221864c80df0764108806f0f4223fc020812f149e24c40a688b480df07642218029016a0f1a030c02f010603ac06d806100cb04dc1da4061805e03ac06d811f0c720444037402f81b600bc4e1833714760424030402f805e036c480816b025e019419b88ee805f2994017406181060c1c03288eb028621aa017c33701c627dc290402983b200ba001c061000602b4527879511ba22ac07080290a2d02b65328061800601843e9409792061e941df851681170184044c0010fc101d60398371023225a455282bf027a0b1c542829d06aa02fc16a8a468007285c0308003066e0d2a009c35b0025000e03a806101061d9c07087db025e27a404285170212143c00180290a5a1f240a48313068a1edc07c82bd03f22bb203ac06100df0b9c3b3406593a214fa030c34700c20cdc0a84061868e1e8c07080250a2e240202fc84913ee211202dc2c501b61de2009c32d0ac615841b5400180c2004c041800100b6017c152889114da0cdc44540618026020c09f405b8026016c3c1405f802601bc4424013802601dc02f40138106016c04b806100ea004c08880650f3e044438088cd132a0cdc47540138026212400980750106018404b841b06ca142c288892f0ad20224425808b10a10226261870102f2058441c407580de2374041806100de004c420811101b6025c20d812f04ca17a44e988650a4e01141b8891b11b2022403a83b8812f004c04180cd00c2025c0888065068e2402043c0db015d004e0618121010e004c0728a6d125602b447f40e5810e004c06180e50106106c037810f00f623b4464895f11d610f4172820704f204942618a50821f021c041806101ca05cc0b340e5866e021c06180130106018410a805b00de106c098878d00f608c407287928027030c02d806f02a60ea408783a90e1a004a0a9c33902a505ce0418061010e04bc1b2850b0a1e14042b78173030629f4457418386ca143c2b7812f13b229f4464417382e622bc5658ab110b905ce01681e100f2043453e8acb10d5059e47588b3125600b40f0850b0a0224bc03c82fd021a2334565886e82a7030c041806100b61c04180410f8352093a03ac07507f2276a072c1d7040e19f2061c0c3040a030c03b83228187021c02d80c30f460ce419b82248187020c1a3806081731c1c3b34087810e016c03787950246270a043c06f00b6106c04180cd0f2a02e418f80e511be030c04340e58e8a0ea400940b980de016c04180610f2a0ce446f80e501722192072c8ab12d22b2c094839a819b01bc041810f00c102e60b38087866e236202dc083017208ac066805a80bf020c527808680b7038405c806f0836020c14b87d30b420c9c285850d0f6624bc434805b00be00140c68a390f9e249c122830a819b293c19180b980ae01bc041802501720004442809907ce08642f38891031a0ea412740b980de009407085170ae6085446e406f81ca02e41e480cd02a601bc1a387a303fa106c1dd817305f502e606680e501721e8419a879b13ee1e7a066c06f0172038406682170ae5052e130814b1549033603780b9019a038401285171199033603780cd0305054e0378153031602e41a381a1072e24b439f88b70a1e080429680d710720f5445941a18e86234410080d7107a275c466418b819a054c03781838172062c573814590e604344f48900819b020c10d80cc81cb015c0a9818b066e020c20d8183009a06dc19c8906809b08e40a281a103fa039412b825d07b60c7412a804d046d06de47783d911a1060e19c8035034207a44b68337036e060c48381f1059609720c1c1e90b0a00d40e881a103060caa0a9c06f01720b640a983390601054e16c8153116a01bc05c88cf06e623fa1c0c921122a26d216cc2d90e0201bc19c870685b31c040378a1d02a70b6403780b902a60cdc180c78d0f2600b44ec89b503b604a409584f10ef6141c4b4807902221dd20a9c15305b20f2420d83f903da0cdc24b83bb05f50b660a982d90e0201bc05c830111d623241b9c12f13b10c0605c89f707b2233216cc1530e02229c1ec88ae82a701bc38383370172062c0a8c8ef13ee240205cc083000202e416c81fd0e76035a063c337007601d40a98151033e031a072c03b0342095c12e8ae306020392076c82d11220cd41b940b980de03b416c808300020e04441821701710e062ad820f017302e441640ed85360b641c08083000207f420d87830e7200d40d0825704ba2b8c1ed83010e7603b43e343818396) (q (ReplayFast.packedGroup 6 0x15ac21b892f01f21e8a005c08700a61e6c01f879f0f4e1e74263800a81ff021c19a84930252281c3cf87a1041e1e9c263843b131a258a07bc783010e1dec07b8767021a1e7c3d3879d098e2af42b585710ada14742c184ed071e001c4d8879b00a6281c24982f9041e034c1c8805481f3021c12c819f041e08743c681e70f2503de3bd878312861e7c3d3826b0ee903b61ad821f137d039626384370d4900661148ab30126006402784cb01fe04e2071c3470fa5035e1878156816b0fcc0e680910502005405a40cd87a624e2063c88f1122225c4458705112902d650f841081470a9c0278139045e024a03fc0a30112285c1058a3f010e048410581a7083608c403f800d041628fc05683b9016a02c402681d5031e037436a8a4d0d6100f601e81af013e0eac0d140b793da04b428d4001800202da061c0010e5102f600087268177000440140b58002203a058c001101902be00087aa815b00043ff409780022082044c001103d021e00087708107000440d407b887e089a037c6e713d9019600b800f0175018630f82630df5017e00083471039016e000880680b3000440c404d8002205a022c0011029009e000881c801b0004408400b86b6087c4d8400181060004013800b149e003201ec45d089e0e94235400b80ca000601e8027008a06e420d800b0002020c1a388f9066e013447483811161011600088cb068e1c0447c400b810e000446d8001111a009c02c83650a1624bc28e8501042a04bc02280010106017c03088b1108e016c0dd814b00162b1c436405b800201141b2850b0a0204bc03088b10836016a030c04500022764020810d108e232c565886c80bf106c022800103c2075c458805b8002020c0308846808300b4214403d807a0164013805b0002010446d805f154222c202fc001072e1c0446540418002010410a82a5116207840c78523087e23f202dc02700b6106c000808311ee01bc458805f11b6196c0eb806180f6232a02fc001004e01bc458874f00b6010420d81fd00c20eec0fb80c700bd01be00088f7004a0e5c0c988cb07f20e4c46d81ab03da077c23a8107041e0bfa02dc04500b5009e000802711f50116037802b010e163c022803c810f000447a4045866e0114037c00111190116000802711f601bc022800111ea000451e88fc810b10dc4b1407395821a94189894d141608f2030c001119623dc47a88fd042e10ec211405f91ea23f4474870511ed00160ca805f000a0f0202fc213087a065412483c10a8e002445640278002223403087d911ea04bc013808300be21b408682eb00e6236c0a388fc80e7155c00088f900c22c12037c00111d1019600087d880c3250c013c065004e0fcc000884711ea018430e827b10d90186000884700c20196000879d00022234423802707e609ec43680f7066e23a2030c0010106009c1f9827b0dbe04dc02b80eb05c200041cc87be80b7000442340278002211c02d8027000222342c788f480b700f400088f9068e000453287d880b300041a388f8807b00043ce402f86b60c6c4c940038f12037441b40018002000c44a803d005e000c041888f1122016c081833500b2216202dc05b000600f4076405d949e220202dc03d00060a6a01ec02f1286016c01e800300ba020c183882d0aca221202ec271105a22144418027032a017202dca17005d00f60018783005e270c09181091476000c42c81cb074d00be0008003112a000c017803d10b2000c447805985ba222a017c33500b60cec00188910106016c017800300c204dc02c85570cc60194012806f110e228c24884470d4101be16f85bf0cca0f743334065810604dc3c287810f120b7c223866480c31f1402c405b807a000c0418337111e0c1c240888a80b3000c04c403d86e201cc0be83f300060264017c7bd000700bc0018065066a0004030887511e2240c29f8a6b156100be0328003000201840418137121e16a4332802f04c619aa017c4dd09b2199c43c86688007000c01e8121005d00f60418065026e000c1f9803d06f605f418385a8807b00f404b806500dd00f619a808300ca04dc04b800307e628ac01785570986035c09287010822081c54980ad0b4a2b941bb8281077a0ec413e86b505e226a4164402f805e049c01e8089007a0004427803d005e042419b8086805f000401e802f00ca270c02d80eb010900be032803d010604dc0008061005e195402c882a807b000c01e80a387e60b8203ac075082100f604b800300ca0fcc2ab84c30e0229bc2088207007a028c1f683df085610b4140819b1002167416840a3810604dc19d8983152602b4051837b02fa0b4440040a38b4a028a056c9470161028e549817d06da0a041de833102b60ec4011847b01460a541b482f480eb01d43ac409780060cdc19c83f314de081c26182af082101d6372828105261532032c075000604840008065015a01d4001805b000204741048096815b000c05e807580ea020c08c81010006128c14e808b86e201cc0be82a102b10226000808912061e944eb884e810f000404180db12060f944e9407580060194000807512060004427802b0222021c1a88a8080eb0224032c27f000500be00080650f69000e03a8943000601d409389c301d60004017805b010b020c09b80610c75000e03a8127000608e4041808506d21a24082849d059a) (ReplayFast.packedGroup 6 0x19341c186510402098c31f865303b6136445d404d911a00040398335071a011c005888f111622541268896800f001c039873b064a20b2006c00104ee01cc1c6805b066a0032003c00104ee01cc1c6805b008e001c5508054800f0134458804d00fe22cc0008043021a011c005802508b214a4295851d10d2001c563407f80b62172026c00104ee01cc1c6805b008e013402a8077800201cc19a82530086011c00588c9119a1884465404d80ee000402181db00b6011c005886d021a013426440778002016c03980470016010c0ed8077004a25ec01f808f0ce608044f740778002011c005804300e6009403b805b09f213dc280855d00f212a403f8324809b010c0ed85070a0613c44348975041e013203fc001008e002c3a7875313260d7a039c043068e000403f80530b02242c19a8907121a01cc4804007800e25ea03fc8f90002010c03b80ba809b00040218047001624e403f803f12c1010e0218001009a0212021c001010a088c04981290b0200fc1c68a4300861fcc3f48a330ff1021650b80430fbe000413b805b008e021402ac33b001b0004029849305f200340698054810b0cd43eb8001010a0cd402d804700161f6c05687b71326158c2b7835b071209343e14085942e1f62006c0450b3607ac00640438086285c3ed407f8002016c03f40438002285c0218a430fc2000404287e28087285c3eb8001015e285c023800b00861ef43ec812d146502be50b805b0f6d02b6000805b008e002c3dd87c10fd6097c3fa408d87862202043c0dd111901fe49c825b0126013c34e407185122622034c4930001016e000809700e2011c005805b14860cf4034828308b61ce43a6874901de1b943a8876101c2030a034c05b00d20004111809704ee05d40388177053d01a60008a4300fd004e021801280b70004022805b012e01a402380eb095e03bc159825b04ba09ec4b48aa5011a072416b80b3148d016e043807109aa025c03480ad015e285c19a8363017a03944478001008e002c070805b1205039600080bd008e002c072889501c223c4061c04306b6004c36084dd0d8502f600080bb808e002c449890111de18843ef40af815a01c426a806911f223ec07288f4815b23f40438905142e0cd44798001008e002c44b86210fc5025e000804f0266023a043c001010e124c03f4087800204cc000827b00d209dc023833b010e26841a44087800209ec19d81eb12f901a6000807104ee011c1c68069010e09ec29a8a8106c20fd40f5811506762a8c199408780020dd40434089879e2422041c3cb07ae1b3203fc047067501c60008221026a024a034c001066a0cf45508253071a011c0058071011e04cc034828b090e03bc0b8853507da01fc38e871b0e221c7c391872506b60384076407f8002080412e8371150211544ee82cb0986011c005874f00fe27bc39d407f890e121439a80e10c9e194c32686510c8609bc31e4069800201c4047813304ee0cd455080690002011c041800a80e300045508335008e002c03f807101071cf439c87490e9a05ec3a8407f8002003c101804700161d3c000873b0ea60d7c310871880e30004027827700d30a7c0ce8a8c80bf242402f80691181017e1d088ba80b710dc32640598c9a191c123863c809b07fc0b2404580e20002006c0150821000602d800d009a02f4061805f00fe02bc000805906b6277c04580ba801b00340228335010500360568089009a017c2ab805f07e609ec1e48663026e003404b8307088e124436940ad883603e4022405f8002017c05640b1866e002a056c943015d009e085802c8003016c000802700fe02bc05680b10016044402c804d0c4200b402280bb0f8a03e2058c02700fe02bc0888059009a02c41f9827b005a02ea058c0db0672020c0448337008a0d6c4df85630ac21bfc04b40018002020c19c804d00b20004041800b068e02bc52780b1066a05ec0224001868e02bc1e48407015a016402680db0206002c0758a17149e003400080f1036a131435741039476270c19b80bb02121b6c02241018d8a0f4436440ff860616ec0ab40f9866a022402c8083012e01ce263843b00e503de1868181127103b626386c2817311342024085898e124c5038129041e0e2c2bf8084816f0cfc164408787ee01c40be407b86ee2aa4194406f87461f8a034c3a11219000e02b800301b2038442b400380062282030c015046900b6096806e8053131c076400b80520e8c3b3800b0f4a021c0e6838d0f2a0fcc3cf870f0e1a0dc403481dd09861c0453787830ef61e8420882350f2604b4086839f13061e342828041005a06443ba85070b120d4a014c79f00521dec05c89430eea1e0c0858a170f2a1e743d380db063202da014c00b0f4a09c43d1879f010e1e4c05c81711286293c08d87950eea1e3403e81d9029a003c04789390252083c0dd80290a7a1e842b783350f3629f43ce400b8f3e01843b3800b0f2a07cc52787930f1a01ec3d3406180c203da034c70f0e1a07940eb81e10f461e4c0fa878c80c3002c3ca837100c207940eb87a302c61e4a030c70706e2002c3ca87830e1e1c3404581630eea1e4c088802b00f2141c2a48061087e1e9a030c00b0f2a084c12583190f4d002e07f879b0e1e021c386800b011e09dc07b8197026604a43cf841b0f4e131c1b1879d142e0d6c034876700c2))) (q (q (ReplayFast.packedGroup 6 0x130c143812b009a0eb4181844915010036261800c804b1c042618069013602c402b80b5009a0532006c061009a015a004c01300121c0446a40098012003405880b5121d00360048897005e130c00680530ec6243c097827f13d608d443b839f1176043447e80e100490036004802f121e04fc4844009912e0024015800d10ed00ae017876301162142006c009005e04341ce876310a2003445d40098836075c380802b022201e4283850309e221a449380091392012404d80850242055c02781390276013408f84d080c304540a1837100c101d61f7823e80bb03fc1818311061e0524266810f07e601d40974057808e045418180830cc6127c24b83f90139010e15d8094803300640c24037826a02ea018c135008500be148802f00920d840a1402f851a116c37282830522025414680bb08a2126c098874d0e721d8407083190d7e1aec26e86bc800700bc018833500d2000c009894301260dbc326844511e6214447e85151209000e01880690026000c0c7805c8007293c44b803100060244034803700fe0ae4158828905160a0c14280ff06fe01ea01bc031002600bc2228003008e0cd40a9804b04ea1b5c093807d0022003c0428037026e1a7401cc2cd0a8100de37586d904d2136c1f186e9050210ac260837f0e722b32001c03100d229a400780370072020c090809d027602f40a480bb009e015c0098003031e2202001c67b0c7a19c400184df09b619dc2cf8678817b00c4034801314d200dc027800f0106027402b8121027600e405d80c30632000c05e863c8187004c3388647031e0f0a05ec18f117500c60188a4f128601b400984c501e2024c05e81890d5e021e043882c817b01b400984c506de18f203bc077001500be0178031806229a2017c013149e292c01789430126031431e402f949e0144036807f05120a2c141802f06a201ee19a812700fa054c0078157028609ec27d823312b900be527805100fe0ac415c806d066a250c03d80c5008e0dfc1818913122200bc482407b949e014403f82b712860314324404b8096074c4a2801300f6078c0ec88a680f7012c0e98013128a23440ea88b680ab012403d805481730aac0b6807e816f05bc1f0806c81670a2406780c901a2002c0b4814a815b025c048829e815303843de40a38566025204ec287050a034a04dc0490105015e02b80e8812b015c077409380ae03aa03fc057015101b602b8092801701b4005407b81ce002a03bc1a5001501ae035800a80cf019c00540318062002a019c033001500d601a800a80930124005405b80b6004a002c005002500a604e802880db012403640698672002a029c1950025010e15880ba808302e41978358805b133c20184ad01b900a600b809b0285004e01680ad01f204a40098339001604040768153008e038431080c300fe250c0754013816604a407c8101092200a400580e1002500a602180b3008204a40808491005a02b401481230092041408c89e101da012c1ad86f90dda0a3c0574043816601040948101092203e407b81311286039406d80130016051c0188a3b0289004e080802d015a004c076404181b200a40818129086e040401680ad01da054c0238384805303e408083a300fe03b401680ad0c420d6c0058339016604a401489df01b209fc05e402d805a250c0208335008e01dc094894300fe03dc098808b025e0fcc331801506f602f432f810d01f10106076805301b20cd40598129098e10ec083402d805a039407c810101b6042c13d806909860cdc19a80eb016601042138879008501a60298069012a13ec19a807b021502560348053024201c40948151066a127c07f402d820202f407280ed01f20254016407781c6040a030c0dd025e0fe40ab4045816e0bc2020c3950f99009601281e100ee0102003c04500c1000600380a30001033600380cd0001006600c8000816f011405b40e3800e038a06bc04501ad055e00382a7000101ee022807a816b000402280b482a70cf40004151800e253a0a6c0070485052e022800702fd05260228262828f06640004145836600020a1c2f9000104fe0ee80008097001c025413d800e248a04ac007012904ee00389c6826f001c1b44135892a000200ac0450029034602280d0826701140e74131800e1d12031c063000104be0e68000825b1b84000412b8dde0002094c00711c9048e00385368197032c0004121861a000208ec0071555046e0d680008037006c00041199566000208acaa30001043e2bb80008217281c000410792e20002048c091000104164b380008207001c4704101800e236a07cc007110903de003874681db001c46e40e5800e210206ec04502f9036600388e281a7001c11740bd800e219205dc007064102ce00388de815f001c10640ad800e2362054c0070361012602480008127001c0da4023808a008a047c093000102160478000810724e4000407f800e1f4a029c053000101de28389c50a0501ce0008ac90de20f1202dc1e10cd90156000804501ed013e00080070532013c153405180020144054404d800e0a1c1498320808f0114000830501ae024a021c0430d961b3c1e686c68087020c080403d8912121c1e783030ec9003602282070079001e0008007008e003419d4007800201140398aa10086016c00386fd014a0e34023800b01d6013406c80770c72) (ReplayFast.packedGroup 5 0x63c02d8051006201fc036868105ee0a1415c83c90d1a12fc26f891d0d1d00460018081000e002432c800d0cfe029c151826d0a9e149408980f309e6002c00882f70982005424d868d02be02fc34183671045005600a866d05721a34010868500e204b200ac6810026091c3454011854609b4269858b0a9e13cc0018031006e19b415a80530d1a008400f86850d062aa4096400d8006004c0a08681026a00c405d866d056a0aa4029818f0d1a037c33f4007800e18fa004c0030012002e05487d880130004001801304ce07940f080e1018a002445f40078026001c122864c800f0204009863d000e07943de80130062191c18c87e2800f18f431c800101021f7c00088930096004c08881e1021a001c4148861001309e40148a24800f00bc0008371141a0b0c56585590062028439782f2800701a400180cb00920484042809b005e000400380b100ce01ac0a98a6101ae24ec09e827b084e00240ab83fb00160074006848f00aa0dfc4a4803c801b24ec1168ad906e200bc08f800d0466204a006c00112920222005c2cf0266008c56c82ad01fa03ec05084bb05e100260c382cf15d1000e0248121013600040038003001204ec005800d006a02ba004c09b01ae02c402480850002001c0258003001209ec3ac842b028601c42528137093e0344116803500be02bc3434009809202140008007000600340578009006a02cc0a1400d8002012c091868a80130d0404d80d7009204840178001000e000c057811f001a2b5c01b80ad045a1d8a003c0490012050c09b808500e202c40038049010a033c14e8153024200bc034849f01fe00541bc837f08020d3c25d4009813609ec0e3800900221502004c0490232001c04d827b038e2a941b88559038a025c090802f00460284004800b124a00c4120400995ba2bbc56c84bb01fd001e003809b0002002413d81c114062022006c03500ed00264828049024202140a18a6100e20a7406780b1001223cc47e8851029e21da004c09b005e0124019811b00d2052c005400780d2012408c8149016201cc0634001800201bc0068009004a0e8c00087bd0fb203843808007124a004c02c804f0085003600482b5006d00261d18001004a1ef43ec80e10986002409b80a3008e194c32784d70ca1002626183030292001e01784c3027e198c02e400180120094009802f0986011c00083f3025e28144f5813f0cc610ac5158007016e13140aa4001801200ac01280130e02130c027800d054a055c00b803f026a00c40a68001007208ea01fc157007e013c023830300ea2704492809d023a0bc41778095021204940e9805901ea063c046402b808e)) (q (ReplayFast.packedGroup 4 0x2984014800f011e0d740e081bf000f0df406e4005800e0014004800d0016250c00080190052299c057400d86de000a005c0071286000400680af005a2b2c0318003000a250c005800901c2001c0088065017e020c1bb81c101b9004600982e901720b6c4e0830309a2043443e400d800e07bc184827900ca0332004c0090f7a000404c4009800a000c4a18086800b00240028007001a004c17186470022193c1f78058802319342748896801b21e432788910006014c31e806d02de192c1eb864c8013001400386510006011c329800d0012191a006c4db112d001600381d30006004c02386530012191c18c8315062e004432884a1001a0b4c4e086450c9e118c16084b70b3216542c6855508fe0014139400d808e194c00886510942000c00980070012191c18b83190c72190c06a80ab0c920ddc00680dc8023000c0098007008e194c0048647063218e4174837f0c8602fc32480ab10a1003602386530ca212840018013000e00243238317062a0c64000864305e211a406a81c30582029420d80408013004c0188037056a0b6c171863d0c9e190c3288053031e2b4a003c081000e002432c80110006002c00a800d0002220413c834701890056009815d031e016c02882ab00fd00460018081000e002c00980090cb219fc053801102ba) (ReplayFast.packedGroup 3 0x30002001409387d8800b00040028003024e049408f87b30f6e009c3ed4001800a00041a388f90006049408f884d10e6009c48040058002224c0028127000500161a387bc8007002400280030196025415b82ad050a024c05182ed05ee002c565802902862984007808f06ba071c003400b80260004025853b0d01002600280030196025415682850516028c049894300020024057809f0076002c006802901810036017835707fa037413d837d0089002e00180cb012a0adc14282870516024c06981570036023c530827b072a045a004c0050006032c04a82ad050a028c0498acb0286)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15812 : (runProg 6 (evenMask 217) (s15812,get4 s15812 0) p15812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h103 h104 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u104 Z2463 104) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2472 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2475 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2476 104) 110) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s15812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7056,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u94 Z1136 94),(R u101 Z2745 101),Z4448⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z7401 u34 34) u80 80) u98 98),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u27 Z1377 27),(R u57 (R u27 Z3012 27) 57),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z665,(R (R (R Z7760 u34 34) u98 98) u111 111),Z665,Z665⟩,(R u91 Z1584 91),Z3373,(R Z5857 u120 120)⟩,⟨(R u91 Z967 91),(R u112 (R u110 Z2368 110) 112),Z3823,(R Z6781 u80 80)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z7136 u34 34) u98 98) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,(R (R Z2829 u39 39) u53 53),Z4676⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7473 u80 80) u108 108) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1395 27),(R u57 Z3106 57),(R (R (R Z4898 u8 8) u72 72) u120 120)⟩,⟨(R u94 Z714 94),(R (R Z1657 u80 80) u128 128),Z3446,Z6088⟩,⟨Z1027,Z2554,Z3891,(R (R Z6844 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7228 u34 34) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1208,Z2870,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z510,(R Z7565 u128 128),Z510,Z510⟩,(R Z1470 u30 30),(R u110 (R u94 Z3203 94) 110),(R Z5032 u120 120)⟩,⟨Z789,(R u101 Z1901 101),Z3525,(R (R Z6410 u34 34) u98 98)⟩,⟨Z1072,Z2642,(R (R Z4044 u8 8) u72 72),(R Z6944 u80 80)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z7317,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u57 (R u27 Z1267 27) 57),(R u121 Z2945 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z583,(R (R Z7649 u34 34) u98 98),Z583,Z583⟩,(R u94 Z1540 94),Z3273,Z5405⟩,⟨Z896,(R (R Z2219 u108 108) u111 111),Z3645,(R (R (R Z6566 u34 34) u98 98) u128 128)⟩,⟨Z1107,Z2677,Z4312,(R (R Z6999 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7075 u80 80) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1140,Z2764,Z4464⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z7430 u80 80),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,(R u91 Z1381 91),(R u121 (R u91 Z3040 91) 121),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z671,(R (R (R Z7765 u34 34) u98 98) u128 128),Z671,Z671⟩,(R u91 Z1591 91),Z3382,(R Z5870 u120 120)⟩,⟨(R u91 Z977 91),(R (R (R Z2404 u39 39) u45 45) u48 48),Z3854,(R (R Z6792 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7185,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1190,Z2847,Z4700⟩,⟨⟨Z472,Z7498,Z472,Z472⟩,(R u91 Z1421 91),(R u121 Z3136 121),(R (R Z4902 u8 8) u72 72)⟩,⟨Z724,Z1765,Z3470,(R (R Z6132 u34 34) u98 98)⟩,⟨Z1031,Z2580,(R (R Z3982 u8 8) u72 72),(R (R Z6864 u108 108) u111 111)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7252 u34 34) u98 98) u111 111),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1224 u8 8),(R u57 Z2929 57),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z7588 u34 34) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1499,Z3225,Z5044⟩,⟨(R (R Z802 u8 8) u48 48),(R u121 Z2093 121),Z3550,(R (R Z6534 u34 34) u98 98)⟩,⟨Z1086,Z2647,Z4180,(R (R Z6949 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z7338 u111 111),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 (R u91 Z1296 91) 121),(R u57 Z2953 57),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z7734 u34 34) u98 98) u108 108),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u94 Z1544 94),Z3282,(R Z5413 u120 120)⟩,⟨Z910,(R (R Z2245 u36 36) u48 48),Z3729,(R Z6724 u108 108)⟩,⟨Z1122,(R u100 Z2687 100),Z4352,Z7006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7108 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1151,(R (R Z2800 u102 102) u120 120),(R Z4540 u120 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z7449 u34 34) u80 80) u98 98),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u91 Z1385 91),Z3069,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z682,(R Z7795 u128 128),Z682,Z682⟩,(R u91 Z1598 91),Z3388,(R Z6044 u80 80)⟩,⟨Z1002,(R (R Z2511 u33 33) u53 53),Z3866,Z6806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7198 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,(R (R Z2857 u103 103) u120 120),(R Z4720 u120 120)⟩,⟨⟨Z488,(R (R (R Z7524 u34 34) u98 98) u108 108),Z488,Z488⟩,(R u91 Z1425 91),(R u121 Z3149 121),Z4952⟩,⟨Z739,(R u100 Z1801 100),Z3491,(R (R Z6254 u34 34) u98 98)⟩,⟨Z1036,(R Z2591 u98 98),(R (R Z4006 u8 8) u72 72),(R Z6900 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7256 u34 34) u98 98) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1232,(R u121 Z2934 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R Z7594 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u94 Z1530 94),(R Z3259 u128 128),(R Z5084 u120 120)⟩,⟨(R u65 Z859 65),Z2117,Z3570,(R (R (R Z6550 u34 34) u98 98) u111 111)⟩,⟨Z1094,Z2652,Z4260,Z6968⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z7358 u34 34) u98 98),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1330 u30 30),(R u121 Z2975 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7739 u34 34) u98 98),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u94 Z1549 94),Z3326,(R Z5747 u120 120)⟩,⟨Z930,(R u110 (R u101 Z2311 101) 110),Z3755,(R (R Z6738 u34 34) u98 98)⟩,⟨Z1128,(R Z2695 u120 120),Z4368,(R Z7018 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7132 u34 34) u98 98) u111 111),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1175,(R (R Z2805 u102 102) u120 120),Z4612⟩,⟨⟨(R u1 Z411 1),(R (R (R Z7469 u80 80) u108 108) u111 111),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1390 91),(R Z3100 u128 128),(R (R Z4857 u8 8) u72 72)⟩,⟨(R u110 Z704 110),Z1626,Z3437,(R (R Z6064 u34 34) u98 98)⟩,⟨Z1018,(R u121 Z2525 121),Z3876,(R Z6824 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7205 u34 34) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1201,Z2863,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z501,(R (R Z7529 u34 34) u98 98),Z501,Z501⟩,(R u91 Z1429 91),(R u94 Z3193 94),Z4968⟩,⟨(R (R Z773 u80 80) u111 111),(R u104 (R u100 Z1863 100) 104),Z3519,(R (R (R Z6310 u34 34) u80 80) u98 98)⟩,⟨Z1042,Z2600,(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z6927 u111 111)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z7297 u34 34) u80 80) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R Z1251 u72 72) u120 120),(R u121 Z2940 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z576,(R (R Z7643 u34 34) u98 98),Z576,Z576⟩,(R u94 Z1536 94),Z3266,(R Z5369 u120 120)⟩,⟨(R u65 Z875 65),(R (R Z2167 u98 98) u108 108),Z3613,(R (R Z6558 u34 34) u98 98)⟩,⟨Z1099,Z2660,Z4296,(R (R (R Z6994 u34 34) u98 98) u108 108)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z7378 u108 108) u111 111),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,(R u94 Z1350 94),(R u121 Z2980 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R (R Z7751 u34 34) u98 98) u108 108),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,(R u27 Z1560 27),Z3352,(R Z5832 u120 120)⟩,⟨Z934,(R u112 (R u110 Z2358 110) 112),Z3773,Z6762⟩,⟨(R u94 Z1132 94),(R u101 Z2736 101),Z4412,(R Z7028 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7058 u34 34) u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1137,(R u101 Z2746 101),Z4452⟩,⟨⟨Z300,(R (R (R Z7413 u34 34) u80 80) u98 98),Z300,Z300⟩,(R u91 Z1378 91),(R u57 (R u27 Z3014 27) 57),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z666,(R (R (R Z7761 u34 34) u98 98) u111 111),Z666,Z666⟩,(R u91 Z1585 91),Z3375,(R Z5863 u120 120)⟩,⟨(R u91 Z970 91),(R u112 (R u110 Z2371 110) 112),Z3824,(R (R (R Z6783 u34 34) u80 80) u98 98)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7153 u108 108) u111 111),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1184,(R (R Z2830 u39 39) u53 53),(R Z4680 u120 120)⟩,⟨⟨Z455,(R (R (R Z7482 u80 80) u111 111) u128 128),Z455,Z455⟩,(R u27 Z1397 27),(R u57 Z3112 57),(R (R (R Z4899 u8 8) u72 72) u120 120)⟩,⟨(R u110 Z715 110),(R u101 (R u65 Z1698 65) 101),Z3449,Z6096⟩,⟨Z1028,Z2568,(R (R Z3976 u8 8) u72 72),(R (R Z6845 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7231 u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1210,Z2872,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z511,(R (R Z7568 u34 34) u98 98),Z511,Z511⟩,(R u94 Z1481 94),(R u110 (R u94 Z3204 94) 110),Z5035⟩,⟨(R (R Z799 u8 8) u48 48),(R u101 Z1902 101),Z3545,(R (R Z6412 u34 34) u98 98)⟩,⟨Z1077,Z2644,Z4112,(R (R Z6945 u80 80) u128 128)⟩⟩,⟨⟨⟨Z175,(R (R Z7322 u34 34) u98 98),Z175,Z175⟩,(R u121 (R u91 Z1284 91) 121),(R u57 Z2947 57),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z588,(R (R Z7650 u34 34) u98 98),Z588,Z588⟩,(R u94 Z1541 94),Z3275,(R Z5408 u120 120)⟩,⟨Z898,(R (R Z2221 u108 108) u111 111),Z3647,(R (R (R Z6568 u34 34) u98 98) u128 128)⟩,⟨Z1108,(R u100 Z2681 100),Z4320,(R (R (R Z7000 u34 34) u98 98) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7078 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u94 Z1141 94),(R u38 Z2770 38),Z4468⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R (R Z7444 u34 34) u80 80) u98 98),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R u91 Z1382 91),(R u121 (R u91 Z3041 91) 121),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨Z672,(R (R Z7766 u34 34) u98 98),Z672,Z672⟩,(R u91 Z1592 91),Z3384,(R Z5871 u120 120)⟩,⟨(R u91 Z980 91),(R (R (R Z2406 u39 39) u45 45) u48 48),Z3859,Z6794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7186,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1193,(R (R Z2853 u103 103) u120 120),Z4704⟩,⟨⟨Z478,(R (R Z7502 u34 34) u98 98),Z478,Z478⟩,(R u91 Z1422 91),(R u121 Z3142 121),(R (R Z4903 u8 8) u72 72)⟩,⟨Z726,(R (R (R Z1786 u33 33) u36 36) u39 39),Z3471,(R (R Z6194 u34 34) u98 98)⟩,⟨Z1032,Z2585,(R (R Z3986 u8 8) u72 72),(R (R Z6891 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7253 u34 34) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1225 u8 8),(R u121 Z2930 121),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z7590 u34 34) u98 98) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u94 Z1527 94),Z3233,(R Z5047 u120 120)⟩,⟨Z830,(R u121 Z2102 121),Z3563,(R (R Z6536 u34 34) u98 98)⟩,⟨Z1089,Z2648,Z4184,Z6956⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z7353 u34 34) u98 98),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1321,(R u57 Z2955 57),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z7736 u34 34) u98 98) u111 111),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u94 Z1545 94),(R Z3289 u48 48),(R Z5414 u120 120)⟩,⟨Z911,(R (R Z2248 u36 36) u48 48),Z3752,(R Z6726 u111 111)⟩,⟨(R u94 Z1123 94),Z2688,(R Z4356 u120 120),Z7007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7113 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1152,(R (R Z2802 u102 102) u120 120),Z4544⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z7450 u34 34) u80 80) u98 98),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u91 Z1387 91),Z3074,(R (R (R Z4822 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z7831 u108 108) u128 128),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,Z1606,Z3390,(R (R Z6061 u34 34) u98 98)⟩,⟨Z1005,(R u121 Z2516 121),Z3868,(R (R Z6808 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7199 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,(R Z2858 u103 103),Z4724⟩,⟨⟨Z489,(R (R (R Z7526 u34 34) u98 98) u111 111),Z489,Z489⟩,(R u91 Z1426 91),(R u121 Z3150 121),Z4960⟩,⟨Z761,(R Z1817 u103 103),Z3495,(R (R Z6256 u34 34) u98 98)⟩,⟨Z1037,(R Z2592 u98 98),(R (R Z4008 u8 8) u72 72),(R (R Z6907 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7275 u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1238,(R u121 Z2936 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7595 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u94 Z1531 94),(R (R Z3260 u111 111) u128 128),(R Z5307 u120 120)⟩,⟨(R u65 Z862 65),Z2121,Z3572,(R (R (R Z6552 u34 34) u98 98) u111 111)⟩,⟨Z1095,Z2654,Z4264,(R (R Z6972 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z7359 u34 34) u98 98),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1331,(R u121 Z2976 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z618,(R (R (R Z7740 u34 34) u98 98) u128 128),Z618,Z618⟩,(R u94 Z1550 94),Z3337,Z5750⟩,⟨Z931,(R u101 Z2320 101),Z3756,Z6750⟩,⟨(R u94 Z1129 94),(R u101 Z2729 101),Z4380,(R Z7019 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7133 u34 34) u98 98),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1176,Z2806,Z4620⟩,⟨⟨(R u65 Z434 65),(R (R Z7470 u80 80) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1391 91),(R (R Z3101 u108 108) u128 128),(R (R Z4858 u8 8) u72 72)⟩,⟨(R u94 Z705 94),(R Z1628 u30 30),Z3441,Z6068⟩,⟨Z1021,(R u121 Z2529 121),Z3879,(R (R Z6839 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7208 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1202,Z2864,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z506,(R (R (R Z7530 u34 34) u98 98) u128 128),Z506,Z506⟩,(R u91 Z1430 91),(R u110 (R u94 Z3194 94) 110),(R Z5008 u120 120)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R u100 (R Z1868 u98 98) 100) u108 108),Z3521,(R (R (R Z6312 u34 34) u80 80) u98 98)⟩,⟨(R (R Z1065 u5 5) u53 53),Z2616,(R (R Z4038 u8 8) u72 72),Z6930⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z7300 u80 80) u108 108),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R (R Z1252 u72 72) u120 120),(R u121 Z2941 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z578,(R (R (R Z7645 u34 34) u98 98) u108 108),Z578,Z578⟩,(R u94 Z1537 94),Z3268,Z5392⟩,⟨Z878,Z2175,Z3614,(R (R Z6560 u34 34) u98 98)⟩,⟨Z1101,Z2662,(R Z4300 u120 120),(R (R (R Z6996 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z7380 u108 108),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u94 Z1351 94),(R u121 Z2981 121),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z645,(R (R (R Z7752 u34 34) u98 98) u108 108),Z645,Z645⟩,(R u27 Z1565 27),Z3353,(R Z5834 u120 120)⟩,⟨Z935,(R u112 (R u110 Z2359 110) 112),Z3784,(R (R Z6769 u34 34) u98 98)⟩,⟨Z1133,(R u101 Z2738 101),Z4416,(R Z7029 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7061 u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u94 Z1138 94),Z2748,(R Z4456 u120 120)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z7424 u34 34) u80 80) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,(R u91 Z1379 91),(R u121 (R u91 Z3029 91) 121),(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z668,(R (R (R (R Z7762 u34 34) u98 98) u111 111) u128 128),Z668,Z668⟩,(R u91 Z1586 91),Z3376,(R Z5865 u120 120)⟩,⟨(R u91 Z971 91),(R u110 (R Z2380 u102 102) 110),Z3825,(R (R Z6788 u80 80) u111 111)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7178 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1186,(R (R Z2832 u39 39) u53 53),Z4684⟩,⟨⟨Z459,Z7489,Z459,Z459⟩,(R u27 Z1398 27),(R u57 Z3118 57),(R (R (R Z4900 u8 8) u72 72) u120 120)⟩,⟨(R u110 (R u94 Z716 94) 110),(R u101 (R u65 Z1703 65) 101),Z3456,(R Z6100 u128 128)⟩,⟨Z1029,Z2574,(R (R Z3978 u8 8) u72 72),(R (R Z6846 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7248 u34 34) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1214,Z2874,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),(R Z7571 u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u94 Z1482 94),Z3211,Z5042⟩,⟨(R Z800 u48 48),(R (R (R u101 Z1904 101) u102 102) u103 103),Z3546,(R (R Z6454 u34 34) u98 98)⟩,⟨Z1081,Z2645,Z4132,Z6946⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z7333 u34 34) u98 98),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u121 (R u91 Z1293 91) 121),(R u57 Z2949 57),(R (R (R Z4780 u8 8) u72 72) u120 120)⟩,⟨⟨Z593,(R (R (R Z7651 u34 34) u98 98) u128 128),Z593,Z593⟩,(R u94 Z1542 94),Z3277,Z5409⟩,⟨Z901,Z2233,Z3649,(R Z6700 u128 128)⟩,⟨Z1111,Z2682,Z4328,(R Z7002 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z7085 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1144,Z2771,(R Z4500 u120 120)⟩,⟨⟨Z343,(R (R (R (R Z7446 u34 34) u80 80) u98 98) u108 108),Z343,Z343⟩,(R u91 Z1383 91),Z3052,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z673,(R (R (R Z7767 u34 34) u98 98) u128 128),Z673,Z673⟩,(R u91 Z1596 91),Z3385,(R (R Z5990 u34 34) u98 98)⟩,⟨Z989,(R (R Z2407 u39 39) u48 48),Z3860,(R (R Z6796 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7192 u34 34) u80 80) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1195,(R (R Z2855 u103 103) u120 120),(R Z4712 u120 120)⟩,⟨⟨Z480,Z7509,Z480,Z480⟩,(R u91 Z1423 91),(R u121 Z3143 121),Z4907⟩,⟨Z728,(R (R (R Z1787 u33 33) u36 36) u39 39),Z3472,(R (R Z6196 u34 34) u98 98)⟩,⟨Z1033,(R Z2588 u98 98),(R (R Z3988 u8 8) u72 72),Z6892⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7254 u34 34) u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1228,(R u121 Z2931 121),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7592 u34 34) u98 98) u111 111),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u94 Z1528 94),Z3252,Z5048⟩,⟨(R u1 Z836 1),(R u121 Z2109 121),Z3564,(R (R (R Z6542 u34 34) u98 98) u108 108)⟩,⟨Z1091,Z2649,(R Z4240 u120 120),Z6959⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z7355 u34 34) u98 98) u108 108),(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1328 u30 30),(R u121 Z2973 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z7737 u34 34) u98 98),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u94 Z1547 94),Z3319,(R Z5484 u120 120)⟩,⟨Z920,(R u110 (R u101 Z2307 101) 110),Z3753,Z6727⟩,⟨Z1125,(R u100 Z2689 100),Z4360,(R Z7008 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7128 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1158,(R (R Z2803 u102 102) u120 120),Z4548⟩,⟨⟨(R Z352 u103 103),(R (R (R Z7451 u34 34) u80 80) u98 98),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u91 Z1388 91),Z3076,(R (R (R Z4855 u8 8) u72 72) u120 120)⟩,⟨Z702,Z1614,Z3413,(R (R Z6062 u34 34) u98 98)⟩,⟨Z1008,(R u121 Z2519 121),Z3873,(R (R Z6819 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7200 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1199,Z2860,Z4728⟩,⟨⟨Z499,(R (R Z7527 u34 34) u98 98),Z499,Z499⟩,(R u91 Z1427 91),Z3155,(R Z4962 u120 120)⟩,⟨Z764,(R u104 (R u100 Z1850 100) 104),Z3508,(R Z6296 u80 80)⟩,⟨Z1038,(R Z2593 u98 98),(R (R Z4028 u8 8) u72 72),Z6915⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7276 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1248 u72 72),(R u121 Z2937 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z560,(R (R (R Z7596 u34 34) u98 98) u128 128),Z560,Z560⟩,(R u94 Z1533 94),(R (R Z3262 u111 111) u128 128),Z5313⟩,⟨(R u65 Z866 65),(R u110 Z2150 110),Z3589,(R (R Z6554 u34 34) u98 98)⟩,⟨Z1096,Z2656,Z4272,Z6979⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z7360 u34 34) u98 98),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,(R u94 Z1344 94),(R u121 Z2977 121),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨Z621,(R (R (R (R Z7749 u34 34) u98 98) u108 108) u111 111),Z621,Z621⟩,(R u94 Z1551 94),Z3339,(R Z5828 u120 120)⟩,⟨Z932,(R u101 Z2322 101),Z3757,(R (R Z6754 u34 34) u98 98)⟩,⟨(R u94 Z1130 94),(R u101 Z2732 101),Z4404,(R Z7020 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7134 u34 34) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1177,Z2811,Z4632⟩,⟨⟨(R u65 Z437 65),(R (R Z7471 u80 80) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1392 91),(R Z3102 u108 108),(R (R (R Z4894 u8 8) u72 72) u120 120)⟩,⟨(R u110 Z706 110),(R u94 Z1634 94),Z3443,(R Z6076 u108 108)⟩,⟨Z1022,(R u121 Z2532 121),Z3880,(R (R (R Z6841 u34 34) u98 98) u108 108)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z7217 u34 34) u98 98),(R Z87 u98 98),(R Z87 u98 98)⟩,Z1205,Z2866,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z507,(R (R Z7547 u108 108) u111 111),Z507,Z507⟩,Z1447,(R u110 Z3201 110),Z5009⟩,⟨(R (R Z775 u80 80) u111 111),(R u101 Z1898 101),Z3522,(R (R Z6362 u34 34) u98 98)⟩,⟨(R (R Z1068 u5 5) u53 53),Z2632,(R (R Z4040 u8 8) u72 72),(R (R (R Z6936 u34 34) u80 80) u98 98)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7310 u34 34) u98 98),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R (R Z1253 u72 72) u120 120),(R u121 Z2942 121),(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨Z580,(R (R (R Z7647 u34 34) u98 98) u111 111),Z580,Z580⟩,(R u94 Z1538 94),Z3269,Z5403⟩,⟨Z883,Z2179,Z3642,(R (R Z6562 u34 34) u98 98)⟩,⟨Z1102,Z2665,Z4304,(R (R Z6997 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z7382 u108 108) u128 128),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u94 Z1352 94),(R u121 Z2982 121),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z656,(R (R (R (R Z7753 u34 34) u98 98) u108 108) u128 128),Z656,Z656⟩,(R u27 Z1566 27),Z3357,(R Z5853 u120 120)⟩,⟨(R u27 Z945 27),(R u110 Z2361 110),Z3820,(R Z6772 u108 108)⟩,⟨Z1134,(R u101 Z2740 101),Z4420,(R (R Z7030 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7072 u34 34) u80 80) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u94 Z1139 94),Z2753,Z4460⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z7429 u80 80) u111 111),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,(R u91 Z1380 91),(R u121 (R u91 Z3038 91) 121),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z669,(R (R Z7763 u34 34) u98 98),Z669,Z669⟩,(R u91 Z1590 91),Z3378,(R Z5869 u120 120)⟩,⟨(R u91 Z973 91),(R (R (R Z2403 u39 39) u45 45) u48 48),Z3837,(R Z6789 u80 80)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7181 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1188,Z2845,(R Z4696 u120 120)⟩,⟨⟨Z471,(R (R Z7491 u34 34) u98 98),Z471,Z471⟩,(R u27 Z1404 27),(R u121 Z3132 121),(R (R Z4901 u8 8) u72 72)⟩,⟨(R u110 (R u94 Z717 94) 110),(R u101 (R u65 Z1704 65) 101),Z3469,(R (R Z6130 u34 34) u98 98)⟩,⟨Z1030,Z2578,(R (R Z3980 u8 8) u72 72),(R (R (R Z6847 u34 34) u98 98) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z7250 u34 34) u98 98) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,Z2877,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),Z7575,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u94 Z1483 94),Z3219,(R Z5043 u120 120)⟩,⟨(R (R Z801 u8 8) u48 48),(R u38 (R u37 Z1915 37) 38),Z3547,(R (R Z6456 u34 34) u98 98)⟩,⟨Z1083,Z2646,(R Z4176 u120 120),Z6947⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z7336 u108 108),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u121 (R u91 Z1295 91) 121),(R u57 Z2950 57),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z605,(R (R Z7668 u108 108) u111 111),Z605,Z605⟩,(R u94 Z1543 94),Z3279,(R Z5412 u120 120)⟩,⟨Z906,Z2239,Z3651,(R (R Z6721 u34 34) u98 98)⟩,⟨Z1114,(R u100 Z2683 100),Z4348,(R Z7004 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7097 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1148,Z2797,Z4520⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R (R Z7448 u34 34) u80 80) u98 98) u111 111),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u91 Z1384 91),Z3066,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z676,(R (R (R Z7768 u34 34) u98 98) u128 128),Z676,Z676⟩,(R u91 Z1597 91),Z3386,(R (R Z5992 u34 34) u98 98)⟩,⟨Z1001,(R u57 Z2490 57),Z3861,(R Z6799 u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7195 u80 80) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1196,(R (R Z2856 u103 103) u120 120),(R Z4716 u120 120)⟩,⟨⟨Z481,(R (R Z7522 u34 34) u98 98),Z481,Z481⟩,(R u91 Z1424 91),(R u121 Z3144 121),Z4946⟩,⟨Z733,(R (R (R Z1788 u33 33) u36 36) u39 39),Z3489,Z6224⟩,⟨Z1034,(R Z2590 u98 98),(R (R Z3992 u8 8) u72 72),(R Z6896 u111 111)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7255 u34 34) u98 98),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1229,(R u121 Z2932 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z7593 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u94 Z1529 94),(R (R Z3258 u111 111) u128 128),(R Z5051 u120 120)⟩,⟨(R u1 Z849 1),Z2112,Z3569,(R (R (R Z6544 u34 34) u98 98) u108 108)⟩,⟨Z1093,Z2651,Z4256,(R (R Z6961 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z7357 u34 34) u98 98) u111 111),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1329 u30 30),(R u121 Z2974 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7738 u34 34) u98 98),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u94 Z1548 94),Z3320,(R Z5495 u120 120)⟩,⟨Z922,(R u110 (R u101 Z2310 101) 110),Z3754,(R Z6730 u128 128)⟩,⟨(R u94 Z1126 94),(R u100 Z2693 100),Z4364,(R (R Z7017 u108 108) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7130 u34 34) u98 98) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1164,(R Z2804 u102 102),Z4552⟩,⟨⟨Z406,(R (R (R (R Z7452 u34 34) u80 80) u98 98) u128 128),Z406,Z406⟩,(R u91 Z1389 91),(R (R Z3099 u108 108) u128 128),(R (R Z4856 u8 8) u72 72)⟩,⟨(R u94 Z703 94),Z1623,Z3415,(R (R Z6063 u34 34) u98 98)⟩,⟨Z1011,(R u121 Z2523 121),Z3875,(R Z6822 u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7201 u80 80) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1200,Z2861,Z4732⟩,⟨⟨Z500,(R (R Z7528 u34 34) u98 98),Z500,Z500⟩,(R u91 Z1428 91),(R (R Z3181 u30 30) u46 46),Z4964⟩,⟨(R (R Z772 u80 80) u111 111),(R u104 (R u100 Z1851 100) 104),Z3517,(R Z6300 u80 80)⟩,⟨Z1041,Z2594,(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z6922 u34 34) u98 98)⟩⟩,⟨⟨⟨Z141,(R (R Z7277 u108 108) u128 128),Z141,Z141⟩,(R (R Z1250 u72 72) u120 120),(R u121 Z2939 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z565,(R Z7615 u108 108),Z565,Z565⟩,(R u94 Z1535 94),Z3265,(R Z5323 u120 120)⟩,⟨(R u65 Z872 65),(R u110 Z2162 110),Z3593,(R (R Z6556 u34 34) u98 98)⟩,⟨Z1098,Z2658,Z4292,(R (R Z6992 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7361 u34 34) u98 98) u128 128),Z247,Z247⟩,Z1347,(R u121 Z2979 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R (R Z7750 u34 34) u98 98) u108 108),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,(R u94 Z1552 94),Z3351,Z5829⟩,⟨Z933,(R u112 (R u110 Z2356 110) 112),Z3763,(R Z6757 u108 108)⟩,⟨Z1131,(R u101 Z2734 101),(R Z4408 u120 120),(R (R Z7021 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7135 u34 34) u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2824,(R Z4634 u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z7472 u80 80) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1393 91),(R (R Z3103 u108 108) u128 128),(R (R Z4895 u8 8) u72 72)⟩,⟨(R u110 (R u94 Z707 94) 110),(R u94 Z1643 94),Z3445,(R Z6084 u111 111)⟩,⟨Z1026,Z2541,Z3881,(R (R (R Z6843 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨Z88,(R Z7220 u108 108),Z88,Z88⟩,Z1206,Z2868,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z508,(R Z7549 u108 108),Z508,Z508⟩,(R Z1469 u30 30),(R u94 Z3202 94),Z5011⟩,⟨Z780,(R u101 Z1899 101),Z3524,(R (R Z6364 u34 34) u98 98)⟩,⟨Z1070,Z2641,(R (R Z4042 u8 8) u72 72),(R (R Z6939 u80 80) u108 108)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z7313 u108 108),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u57 (R u27 Z1258 27) 57),(R u121 Z2943 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z582,(R (R Z7648 u34 34) u98 98),Z582,Z582⟩,(R u94 Z1539 94),Z3271,(R Z5404 u120 120)⟩,⟨Z894,(R (R Z2217 u108 108) u111 111),Z3644,(R (R Z6564 u34 34) u98 98)⟩,⟨Z1105,(R u100 Z2676 100),Z4308,(R (R Z6998 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z7390 u111 111),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1357,(R u57 (R u27 Z3003 27) 57),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z660,(R (R (R Z7759 u34 34) u98 98) u111 111),Z660,Z660⟩,(R u91 Z1580 91),Z3372,Z5854⟩,⟨(R u91 Z964 91),(R u112 (R u110 Z2367 110) 112),Z3822,(R Z6774 u111 111)⟩,⟨(R u94 Z1135 94),(R u101 Z2742 101),Z4428,(R (R Z7043 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15812 ok15812)
