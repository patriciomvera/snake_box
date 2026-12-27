import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37381 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14020102025498824900700) (lf 8707854071681992327180) (lf 286725)) (node (lf 106113677910169) (lf 1008913529116033048) (lf 8781695110963702595632) (lf 106113677910169)) (node (lf 11806492703664302850080) (lf 8486529180390187106332) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 70925010329693) (lf 2023504) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 774704907278172292) (lf 3293443) (lf 990869989521817614) (lf 774704907278172292)) (node (lf 57727649128485) (lf 878297596391964716) (lf 8781641079862801956934) (lf 57727649128485)) (node (lf 15570903238) (lf 9150611973642008690728) (lf 15570903238) (lf 15570903238)) (node (lf 108203214755541699262988326) (lf 999880487445102600) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7822230220957885309074) (lf 3408183) (lf 96767358402586) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 1035935129564659776) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 9298276008120105762874) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 5906235400) (lf 15906676909) (lf 15906676909))) (node (node (lf 10478164982626875768844) (lf 3490145) (lf 96768029491236) (lf 10478164982626875768844)) (node (lf 1564823) (lf 8265105198911463276568) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 12013142024) (lf 6376087635) (lf 6376087635)) (node (lf 8121131093) (lf 720652912099065868) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1335435) (lf 115457138711704186634747998) (lf 84671925010446) (lf 1335435)) (node (lf 11208532131) (lf 954848892238331932) (lf 14764703824) (lf 11208532131)) (node (lf 581699) (lf 9297933719155262193694) (lf 581699) (lf 581699)) (node (lf 106390194929469984315408416) (lf 120958292295748) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 1006739465) (lf 3326221) (lf 720657309608706068) (lf 1006739465)) (node (lf 128105521225897) (lf 1144008872681259052) (lf 1071984262045827160) (lf 128105521225897)) (node (lf 1679499) (lf 8412616112101741101100) (lf 1679499) (lf 1679499)) (node (lf 57731273269289) (lf 87965493886984) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10671546503) (lf 3522881) (lf 8781541976481743814682) (lf 10671546503)) (node (lf 4362477613) (lf 963886881576763476) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 9150620998433449492552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040943791) (lf 1062971565098647560) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302559) (lf 3260781) (lf 891802890871013412) (lf 1302559)) (node (lf 8120639513) (lf 7379454319987958022172) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 135799081926668) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 8781388846397831544844) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 70927023808609) (lf 738668409583337486) (lf 10000375941)) (node (lf 125906229436579) (lf 878300893987373086) (lf 127558247841886) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 9298167906335885885470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139264581) (lf 9395339272) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 3288604681) (lf 3326235) (lf 9932668948) (lf 3288604681)) (node (lf 3288703013) (lf 878304193998700596) (lf 3288703013) (lf 3288703013)) (node (lf 6241755205) (lf 9298276000423524368428) (lf 6241755205) (lf 6241755205)) (node (lf 15638241481) (lf 1071946878649925640) (lf 15638241481) (lf 15638241481))) (node (node (lf 101165338640532) (lf 3260747) (lf 8117360113933724549152) (lf 101165338640532)) (node (lf 1466531) (lf 1117010368419266646) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 9150621006130030886998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248886961) (lf 8707502790911056789516) (lf 17248886961) (lf 17248886961))) (node (node (lf 122606352326799) (lf 3408249) (lf 8191345250811324891172) (lf 122606352326799)) (node (lf 104466155454618) (lf 6862972507520915324956) (lf 104466155454618) (lf 104466155454618)) (node (lf 9298167940976811344076) (lf 16577151002) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 113643749955258445145505848) (lf 9395961868) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13356032135) (lf 17249067201) (lf 120955809267726) (lf 13356032135)) (node (lf 6912548903) (lf 878300894658461736) (lf 127550328864836) (lf 6912548903)) (node (lf 44535120453641) (lf 8486340035802906968104) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132963) (lf 9529573384) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 83417800140907063963435012) (lf 3522857) (lf 8781541973183208931348) (lf 83417800140907063963435012)) (node (lf 129754184655012) (lf 1008908580441292858) (lf 129754184655012) (lf 129754184655012)) (node (lf 7449731143) (lf 9371846811632964010042) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 15570108424) (lf 15906726115) (lf 15906726115))) (node (node (lf 8043618171440365453450) (lf 3424599) (lf 990879885126303776) (lf 8043618171440365453450)) (node (lf 466983) (lf 1135032463510175844) (lf 466983) (lf 466983)) (node (lf 66526426882073) (lf 78068748238856) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056437) (lf 6493947545257412608012) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749209) (lf 3441023) (lf 891809488611885104) (lf 35736342749209)) (node (lf 12953575599) (lf 8412616103305648078876) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424395685918) (lf 12013928496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980598971) (lf 8191246158425383026700) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548899) (lf 141304224719085) (lf 9445732841830971326476) (lf 548899)) (node (lf 123705863938201) (lf 1116999920173121560) (lf 14764703812) (lf 123705863938201)) (node (lf 106115288670369) (lf 9150620974244193681436) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010329681) (lf 14899634270) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 9445723835731228196878) (lf 7527046286980775231620)) (node (lf 89462576903014139050622984) (lf 878307491996762156) (lf 127550328864848) (lf 89462576903014139050622984)) (node (lf 745549) (lf 9298275998224501112872) (lf 745549) (lf 745549)) (node (lf 131407143526599) (lf 10334978056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1237015) (lf 3522871) (lf 8781442897289941483546) (lf 1237015)) (node (lf 1071961176731410574) (lf 954873085252239432) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 9150539933640156676168) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 129749620490248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86322065875085) (lf 3424613) (lf 792723700276658212) (lf 86322065875085)) (node (lf 2023575) (lf 6346391615862070296604) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 135805256138760) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 8707583855704349605900) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597603) (lf 141304358887647) (lf 6051252710184853962766) (lf 1597603)) (node (lf 29139809902627) (lf 1008913529384468508) (lf 15972810832) (lf 29139809902627)) (node (lf 55531042054213) (lf 8264979101420431556638) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474209) (lf 108863664291910) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 2214715401) (lf 3277077) (lf 8707583860102396117012) (lf 2214715401)) (node (lf 1044936279962468516) (lf 900827139535339566) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695883) (lf 9371846803936382615596) (lf 1695883) (lf 1695883)) (node (lf 66527500509225) (lf 1062937480237678600) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 48930482233365) (lf 3227973) (lf 999883785980543002) (lf 48930482233365)) (node (lf 106114751783081) (lf 1026937276360065108) (lf 106114751783081) (lf 106114751783081)) (node (lf 134155184283858) (lf 9372062992111659581512) (lf 134155184283858) (lf 134155184283858)) (node (lf 131407411994799) (lf 5682236762817187397644) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52229017165839) (lf 3211631) (lf 1062939679261229092) (lf 52229017165839)) (node (lf 16711622837) (lf 8486258964412544385052) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726983244) (lf 1044933529236733964) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974951) (lf 7305703363693911605260) (lf 974951) (lf 974951)))) (node (node (node (lf 1006706695) (lf 70926889590849) (lf 96766553096206) (lf 1006706695)) (node (lf 125906229469349) (lf 954870333990141982) (lf 130857722298476) (lf 125906229469349)) (node (lf 118210990497927) (lf 9372080983420424912926) (lf 118210990497927) (lf 118210990497927)) (node (lf 59930430971973) (lf 76971719622664) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1204243) (lf 3359007) (lf 122055723565076) (lf 1204243)) (node (lf 7315234853) (lf 963877534721294388) (lf 7315234853) (lf 7315234853)) (node (lf 6241755149) (lf 9150422825756193669166) (lf 6241755149) (lf 6241755149)) (node (lf 16712016073) (lf 96762392346632) (lf 16712016073) (lf 16712016073))) (node (node (lf 32437673631771) (lf 3211601) (lf 10737975328) (lf 32437673631771)) (node (lf 11363446580124630417428) (lf 1026943873429831776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108003719927611542) (lf 9298194964217533874272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753462198448) (lf 6051198665889813790732) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 122606218043535) (lf 3506553) (lf 11811815472) (lf 122606218043535)) (node (lf 1564735) (lf 9150368772665060474908) (lf 1564735) (lf 1564735)) (node (lf 9298154428528259072156) (lf 12013797408) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284664) (lf 129751768203276) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2751668233) (lf 141304224751809) (lf 130851414065166) (lf 2751668233)) (node (lf 11342766215) (lf 954855489308098600) (lf 1071978764487606340) (lf 11342766215)) (node (lf 48933703852101) (lf 7822320299542938452008) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008067021611234) (lf 78071231266824) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 99516071190675) (lf 3260715) (lf 990873288056700948) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 1035935129162006586) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 9298113878533520130106) (lf 7449731087) (lf 7449731087)) (node (lf 1941613) (lf 108856349327368) (lf 1941613) (lf 1941613))) (node (node (lf 18143888236557) (lf 3211609) (lf 1071944679626932256) (lf 18143888236557)) (node (lf 516119) (lf 1135033563021803622) (lf 516119) (lf 516119)) (node (lf 66526426865737) (lf 84665818103816) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056439) (lf 693631314334793740) (lf 2056439) (lf 2056439))) (node (node (lf 53330676293663) (lf 125353654517827) (lf 8707755012281399296048) (lf 53330676293663)) (node (lf 12819325087) (lf 9371846795140289593372) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 98418102566960) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 9445624755439914237964) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131228) (lf 9445795892225754628108) (lf 1204357)) (node (lf 1008894837821505688) (lf 756690508633669660) (lf 15972810820) (lf 1008894837821505688)) (node (lf 869299194036617376) (lf 6862945487022662680606) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332555800609) (lf 15839158380) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5301985295) (lf 3211529) (lf 693635711039127572) (lf 5301985295)) (node (lf 89464347826477860678582280) (lf 1008900883859898412) (lf 999920069864292432) (lf 89464347826477860678582280)) (node (lf 876623) (lf 8264979109117012951084) (lf 876623) (lf 876623)) (node (lf 9076870068535266164902) (lf 990876586591076360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5838659603) (lf 3506491) (lf 120956614574106) (lf 5838659603)) (node (lf 26941189365801) (lf 1026930679290298440) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076869) (lf 8486511190180933402696) (lf 51133264076869) (lf 51133264076869)) (node (lf 69826438324271) (lf 122052099637256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121506840682645) (lf 3408231) (lf 11006410788) (lf 121506840682645)) (node (lf 3825639465) (lf 7895918118056491204636) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 1112477078286237708) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 90169349013516) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1409359877) (lf 9445881521099734106302) (lf 720654011073822734) (lf 1409359877)) (node (lf 55528894308389) (lf 1116978478823964700) (lf 15838576728) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 7822320294045380313118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668512) (lf 135804584968280) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 5436088335) (lf 3408153) (lf 738671707312914452) (lf 5436088335)) (node (lf 3959808045) (lf 1008913530592428078) (lf 3959808045) (lf 3959808045)) (node (lf 1794187) (lf 9371909854331165917228) (lf 1794187) (lf 1794187)) (node (lf 136904835916005) (lf 11006148616) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84628054144109948558278664) (lf 3162439) (lf 6493992592248802672672) (lf 84628054144109948558278664)) (node (lf 11879686313) (lf 1135023663659057236) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364884) (lf 8412724220483030745172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248936173) (lf 78074720927756) (lf 17248936173) (lf 17248936173))) (node (node (lf 86441664369572614550798358) (lf 3342703) (lf 8781541981979301953572) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 6862963500321660567580) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715324264476) (lf 792711603165724686) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023655) (lf 8191147079233580695564) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1543626759) (lf 14167680482238152835136) (lf 8117360104038119899150) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 1026927928028200990) (lf 108857557303364) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 8486276985408123666472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 1062926485121237000) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14161240211) (lf 3178789) (lf 140747421515796) (lf 14161240211)) (node (lf 59926672416781) (lf 1035935128759353396) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 9150539919346505515054) (lf 15906480269) (lf 15906480269)) (node (lf 9150634525732254580904) (lf 1062946276330831880) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10404368998033204142098) (lf 3293523) (lf 120957017227296) (lf 10404368998033204142098)) (node (lf 101716973625493) (lf 1135030260728823904) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 9371981942711529554020) (lf 48934106603593) (lf 48934106603593)) (node (lf 958563) (lf 7305577262904345001996) (lf 958563) (lf 958563))) (node (node (lf 8191210140627843104910) (lf 3375485) (lf 129754184122416) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 7822257242551085383708) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 135800424103968) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849851) (lf 76971183210508) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 79791760605869319544422404) (lf 17249018081) (lf 1071934784022282254) (lf 79791760605869319544422404)) (node (lf 11745419399) (lf 1008913530189774888) (lf 999907975236288582) (lf 11745419399)) (node (lf 48933166948361) (lf 9150485872852442087464) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099008066820260004) (lf 1152999578522468360) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117108525703317) (lf 3440943) (lf 720660608680460314) (lf 117108525703317)) (node (lf 26941189316623) (lf 1144016569262653498) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845519) (lf 9371909862027747311674) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944845590604) (lf 127550328700936) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 51129237069837) (lf 3277149) (lf 1062937480238137376) (lf 51129237069837)) (node (lf 1564857) (lf 1144052856904466556) (lf 1564857) (lf 1564857)) (node (lf 53332287234073) (lf 87968916439048) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056371) (lf 8707556834106585333772) (lf 2056371) (lf 2056371))) (node (node (lf 53330676293661) (lf 878296495538143256) (lf 1044931877553176624) (lf 53330676293661)) (node (lf 17114325151) (lf 9298113862040845713436) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 557107) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889558125) (lf 1062926485121794060) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1204359) (lf 1139548161054703836) (lf 81373390077966) (lf 1204359)) (node (lf 1335331) (lf 878300893853155356) (lf 120959567364166) (lf 1335331)) (node (lf 9445602264933327044768) (lf 9297915704756752678942) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70925010280529) (lf 5369266227) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 927828394254614662) (lf 3195149) (lf 8559982885914686996500) (lf 927828394254614662)) (node (lf 128104984289447) (lf 1035935128222482476) (lf 999920069864292440) (lf 128104984289447)) (node (lf 1695949) (lf 9150449846254446313516) (lf 1695949) (lf 1695949)) (node (lf 57731273498697) (lf 1153006175592333320) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10268893319) (lf 3408193) (lf 130852219371546) (lf 10268893319)) (node (lf 3288719401) (lf 1135017070347386952) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 8486529204579442917448) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503516619794991923246) (lf 999920069864292360) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 990879889489084564) (lf 3309929) (lf 122056797306916) (lf 990879889489084564)) (node (lf 4362543129) (lf 9297870667660967264284) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 98415686483980) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 738667310608580620) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 2105473) (lf 8707583856803861233678) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1144021518205829148) (lf 127558113624156) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 9150539910550412492830) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 693631310173929480) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435924489) (lf 3162395) (lf 96766955749396) (lf 5435924489)) (node (lf 1342130966965370924) (lf 1116999921649516590) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436448837) (lf 8486529189186280128556) (lf 5436448837) (lf 5436448837)) (node (lf 15638257833) (lf 90165859352584) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520954929301) (lf 3293511) (lf 96767761055776) (lf 88520954929301)) (node (lf 434227) (lf 1026938372113596502) (lf 434227) (lf 434227)) (node (lf 52232775721031) (lf 9298185950421209350228) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248936113) (lf 639588118806249484) (lf 17248936113) (lf 17248936113))) (node (node (lf 105014166282395) (lf 3506547) (lf 1062939679261327396) (lf 105014166282395)) (node (lf 1531963) (lf 8486276978811053899804) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 98415820701710) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943320) (lf 9445525676248111906828) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 10134610055) (lf 141304359002305) (lf 9530015758) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 1144001176099864606) (lf 5906235460) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 8486285992607378423848) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598382910851810972958756) (lf 693632409685573640) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 29139004497941) (lf 3375401) (lf 1044916484390289428) (lf 29139004497941)) (node (lf 130304007577765) (lf 878307492936286266) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 9371972905825460846638) (lf 6376005711) (lf 6376005711)) (node (lf 8255299691) (lf 655368) (lf 8255299691) (lf 8255299691))) (node (node (lf 102815008792731) (lf 3490133) (lf 130852622024736) (lf 102815008792731)) (node (lf 1098979476296319124) (lf 1035953271707844708) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769431) (lf 76969236594696) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 18144022470681) (lf 3539325) (lf 96762392510512) (lf 18144022470681)) (node (lf 4228243487) (lf 9297996768450533867548) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 12013830180) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833403) (lf 1062926485121695756) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1155085) (lf 9482770506747171569856) (lf 990869989521752078) (lf 1155085)) (node (lf 1384489) (lf 1116985075893731368) (lf 990900775847395398) (lf 1384489)) (node (lf 57729796874249) (lf 8486511172588747358248) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616135) (lf 9932275720) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136348821) (lf 3473717) (lf 738675005847797786) (lf 117110136348821)) (node (lf 97318524477583) (lf 963877535526600768) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223433) (lf 9298167921729048674362) (lf 6510223433) (lf 6510223433)) (node (lf 110016824868412175078228012) (lf 990900775847247880) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 51129237020685) (lf 3277151) (lf 9445723845626832846880) (lf 51129237020685)) (node (lf 1564851) (lf 9371846792941266337816) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 2023432) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 87970325725196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6510092321) (lf 878307490654584856) (lf 1071953475720118320) (lf 6510092321)) (node (lf 11806492703664705568816) (lf 8412724189696705167388) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9371950412022486253726) (lf 13289021510) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020102025499227619436) (lf 1062926485121859596) (lf 14020102025499227619436) (lf 14020102025499227619436)))))) (node (node (node (node (node (lf 155655) (lf 141304224768237) (lf 8560289126291302236172) (lf 155655)) (node (lf 123705863954585) (lf 1026904287253135384) (lf 13288128580) (lf 123705863954585)) (node (lf 106115691323553) (lf 9150611967044938924060) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 2023512) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 918820095354028164) (lf 3318163) (lf 999877188910776334) (lf 918820095354028164)) (node (lf 31338833158153) (lf 810742500255236140) (lf 8781650087062056714310) (lf 31338833158153)) (node (lf 15570903238) (lf 9150620980841263448104) (lf 15570903238) (lf 15570903238)) (node (lf 108203214782563847118569510) (lf 1062930883167813640) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7822230218758660702340) (lf 3424567) (lf 792718202718519322) (lf 7822230218758660702340)) (node (lf 855780697969049742) (lf 1116999922857476160) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102157552558725185994768402) (lf 9372062984415078187066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980484301) (lf 120952453726216) (lf 16980484301) (lf 16980484301))) (node (node (lf 88521223397525) (lf 3514795) (lf 792723698934480932) (lf 88521223397525)) (node (lf 2023615) (lf 9150548914451132366872) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 122057803939848) (lf 8255168603) (lf 8255168603)) (node (lf 8121131061) (lf 8117288045344570212364) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597579) (lf 115457138711704186634747966) (lf 693632413309550606) (lf 1597579)) (node (lf 15235063971) (lf 954870333855924252) (lf 14898937936) (lf 15235063971)) (node (lf 1630403) (lf 9371720695450234617886) (lf 1630403) (lf 1630403)) (node (lf 141302345490653) (lf 122057803939908) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 2214715405) (lf 3211535) (lf 720657310145576980) (lf 2214715405)) (node (lf 828759099802173604) (lf 1144021519279570988) (lf 8781650099156684619868) (lf 828759099802173604)) (node (lf 1695939) (lf 8486403088396713525292) (lf 1695939) (lf 1695939)) (node (lf 66527500738633) (lf 87966299193352) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429708439) (lf 3547567) (lf 84668301574170) (lf 14429708439)) (node (lf 4362477609) (lf 1008922874092453972) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726246480931749908) (lf 9298194951023394340936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718439) (lf 1071978764487606280) (lf 17114718439) (lf 17114718439))) (node (node (lf 18144022454295) (lf 3309933) (lf 90165322743844) (lf 18144022454295)) (node (lf 12953526453) (lf 7822176177757792567324) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 135799081992204) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 9445471633052583362572) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074117765) (lf 70927023808577) (lf 738668410120208398) (lf 11074117765)) (node (lf 99517413531813) (lf 837756401438113822) (lf 129757271130206) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 9298185920734395400222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520133) (lf 76970377445384) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5436088329) (lf 3391773) (lf 9932767252) (lf 5436088329)) (node (lf 3288702989) (lf 878307492533633076) (lf 3288702989) (lf 3288702989)) (node (lf 7315497029) (lf 9372062976718496792620) (lf 7315497029) (lf 7315497029)) (node (lf 15638241449) (lf 11811553288) (lf 15638241449) (lf 15638241449))) (node (node (lf 101165808427158) (lf 3293515) (lf 8560081971703559094304) (lf 101165808427158)) (node (lf 1466515) (lf 1135024766928781398) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 9150612004428334268512) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753462198504) (lf 9445372553860781031436) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 122608365609119) (lf 3424633) (lf 8781641061171104284708) (lf 122608365609119)) (node (lf 137451705688242) (lf 7822203199355556839452) (lf 137451705688242) (lf 137451705688242)) (node (lf 8265136760400524181660) (lf 98416626008090) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141303956185273) (lf 120955675049996) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 891803995751956615) (lf 141304358772929) (lf 122055320911886) (lf 891803995751956615)) (node (lf 6912598055) (lf 878304193193394216) (lf 129749620555844) (lf 6912598055)) (node (lf 57730333745223) (lf 9150422822457658785832) (lf 57730333745223) (lf 57730333745223)) (node (lf 134706081112293) (lf 78069889089544) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 990873288056635412) (lf 83418980732527781374738436)) (node (lf 1062946280693858444) (lf 1008913531397734458) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302181903) (lf 8265096210403906191418) (lf 5302181903) (lf 5302181903)) (node (lf 16846266603) (lf 15838576648) (lf 16846266603) (lf 16846266603))) (node (node (lf 8043618172539877081226) (lf 3473751) (lf 999887084515262496) (lf 8043618172539877081226)) (node (lf 466967) (lf 1144039659006836836) (lf 466967) (lf 466967)) (node (lf 53332287332425) (lf 98415820259336) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007267) (lf 84671790792716) (lf 2007267) (lf 2007267))) (node (node (lf 53328528793625) (lf 3506559) (lf 891809489148756016) (lf 53328528793625)) (node (lf 12953575583) (lf 8486403079600620503068) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862871) (lf 98418102403120) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 8560181039900245147660) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224719069) (lf 8707908114877520871436) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 1135014318682636312) (lf 14898937924) (lf 123708011454621)) (node (lf 141300197695665) (lf 9298275991627431346204) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 16577708126) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1171471) (lf 3547567) (lf 8707908115977032499214) (lf 1171471)) (node (lf 89464347826477860678582308) (lf 900827139401121836) (lf 129749620555856) (lf 89464347826477860678582308)) (node (lf 876621) (lf 9372062974519473537064) (lf 876621) (lf 876621)) (node (lf 9076870068535266394310) (lf 891797393312530440) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1677910035) (lf 3359035) (lf 10335322138) (lf 1677910035)) (node (lf 8781505959783715618958) (lf 963880284506996808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 9298113886230101524552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 130849266335752) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121506572230805) (lf 3457381) (lf 8117360116132747804708) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 6420178592157042720796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 140749501890568) (lf 14832853203) (lf 14832853203)) (node (lf 7852564565) (lf 8781370831999322030092) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7158066364012550996100) (lf 141304358756543) (lf 6493974567954688507918) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1026906486276390940) (lf 17180917840) (lf 29140078338083)) (node (lf 55531042086981) (lf 9150422816960100646942) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668572) (lf 127555362160720) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 3288457225) (lf 3293461) (lf 8781370836397368541204) (lf 3288457225)) (node (lf 1044936280432255142) (lf 954870335063883822) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1794243) (lf 8265096202707324796972) (lf 1794243) (lf 1794243)) (node (lf 13282128667113555558440) (lf 1071944679626637320) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945329673) (lf 3260741) (lf 8560280126788628873242) (lf 48929945329673)) (node (lf 11879702697) (lf 1035944475614822484) (lf 11879702697) (lf 11879702697)) (node (lf 120960574963860) (lf 9372081006510169096264) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773452463) (lf 5903597691702104670220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915351) (lf 3260783) (lf 1071946878650187812) (lf 52228882915351)) (node (lf 12953526441) (lf 9150341751067296202780) (lf 12953526441) (lf 12953526441)) (node (lf 105180088500219139439820828) (lf 1112518859728715788) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 974935) (lf 792710505600253964) (lf 974935) (lf 974935)))) (node (node (node (lf 1543577607) (lf 70926889394241) (lf 792711604306575374) (lf 1543577607)) (node (lf 99517413499013) (lf 963877533244899358) (lf 140753327095916) (lf 99517413499013)) (node (lf 127007083520135) (lf 7379472340983537303592) (lf 127007083520135) (lf 127007083520135)) (node (lf 59930430971941) (lf 990868890009567240) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1812111379) (lf 3408159) (lf 127553281785876) (lf 1812111379)) (node (lf 7315234829) (lf 1008913530995081268) (lf 7315234829) (lf 7315234829)) (node (lf 7315496973) (lf 8412616113201252728878) (lf 7315496973) (lf 7315496973)) (node (lf 16712016041) (lf 96762929217544) (lf 16712016041) (lf 16712016041))) (node (node (lf 50029859676187) (lf 3244369) (lf 108862389141536) (lf 50029859676187)) (node (lf 11363716797751741530148) (lf 1035951072684589152) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553853078) (lf 9298276029010826690656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753462165680) (lf 6493920523659648335884) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 7010483411371519295630) (lf 3539321) (lf 11811881008) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 9297942725255005323292) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976408625308) (lf 10738393120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1121531563521933496) (lf 130851279847436) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4899151881) (lf 17249050849) (lf 140747018862606) (lf 4899151881)) (node (lf 15503532199) (lf 954870334661230632) (lf 1071984262045827140) (lf 15503532199)) (node (lf 57729796874309) (lf 8265042157312772997160) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041039229092) (lf 990869989521211400) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117108257235091) (lf 3309867) (lf 8560280123490093989908) (lf 117108257235091)) (node (lf 1433647) (lf 1116994971498381370) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9371900854828492554298) (lf 14966972615) (lf 14966972615)) (node (lf 68726792478821) (lf 5369266184) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129505521691) (lf 3490139) (lf 1044923081460154400) (lf 51129505521691)) (node (lf 319511) (lf 1144040762276560998) (lf 319511) (lf 319511)) (node (lf 48933972287513) (lf 98416625664008) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023603) (lf 8117261023746805940236) (lf 2023603) (lf 2023603))) (node (node (lf 35736342732825) (lf 878287699444989976) (lf 8781541988576371720240) (lf 35736342732825)) (node (lf 17114325179) (lf 8265096193911231774748) (lf 17114325179) (lf 17114325179)) (node (lf 122609976598687) (lf 135801497911344) (lf 122609976598687) (lf 122609976598687)) (node (lf 2072701) (lf 76971720179724) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 1153060609606975724) (lf 9445804899425009385484) (lf 1335429)) (node (lf 1008911880453079196) (lf 878294296783290396) (lf 17180917828) (lf 1008911880453079196)) (node (lf 1153027620231119024) (lf 7822176178857304195102) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 70925010313297) (lf 15973376110) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 43433863536647) (lf 3227913) (lf 7305604288900155785236) (lf 43433863536647)) (node (lf 89464347826477860678565896) (lf 1008913530458210348) (lf 1153042459476590672) (lf 89464347826477860678565896)) (node (lf 876611) (lf 8412553061706957799468) (lf 876611) (lf 876611)) (node (lf 9076870067985174806694) (lf 999883785980035080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5838725143) (lf 3522875) (lf 122056126218266) (lf 5838725143)) (node (lf 35737416622125) (lf 1035937878545055816) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076821) (lf 9150593976835685220424) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826438291503) (lf 127550328864776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506840682637) (lf 3424615) (lf 11006509092) (lf 121506840682637)) (node (lf 3825639449) (lf 8264852999531353325596) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 1112485874379390988) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 738667309266403340) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483101701) (lf 9445881521099733975230) (lf 720654011610693646) (lf 2483101701)) (node (lf 55528894341157) (lf 1116999920441557020) (lf 15972810840) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 9298059819944828796958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589652128) (lf 135805256138840) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 5436219407) (lf 3424537) (lf 738671708118220820) (lf 5436219407)) (node (lf 3959791651) (lf 1026916381881040942) (lf 3959791651) (lf 3959791651)) (node (lf 1925259) (lf 8412724198492798189612) (lf 1925259) (lf 1925259)) (node (lf 128108608659657) (lf 90164517175304) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84628054252200188107210772) (lf 3211591) (lf 90170691190816) (lf 84628054252200188107210772)) (node (lf 12953460909) (lf 1135023667417153620) (lf 12953460909) (lf 12953460909)) (node (lf 134155184283796) (lf 8486511196778003169364) (lf 134155184283796) (lf 134155184283796)) (node (lf 16040960177) (lf 639588117464072204) (lf 16040960177) (lf 16040960177))) (node (node (lf 86441664369572614550798350) (lf 3482023) (lf 90165859713060) (lf 86441664369572614550798350)) (node (lf 16711622825) (lf 7379472334386467536924) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766813) (lf 806241099852414990) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 8560081960708442816524) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2617368583) (lf 141304359002361) (lf 8191147080333092323342) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 1035935127282958366) (lf 1044943972181000260) (lf 8412526040113757855906)) (node (lf 1646665) (lf 9150359772062875484200) (lf 1646665) (lf 1646665)) (node (lf 64328208785445) (lf 1071933684510195720) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7748434236364146507923) (lf 3227941) (lf 891794094777991188) (lf 7748434236364146507923)) (node (lf 59926403915789) (lf 1116999922052169780) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137707148) (lf 8412724199592309817390) (lf 129757137707148) (lf 129757137707148)) (node (lf 1925227) (lf 1071953475719790600) (lf 1925227) (lf 1925227))) (node (node (lf 10404369013426366930962) (lf 3375445) (lf 122056528871456) (lf 10404369013426366930962)) (node (lf 134702322458773) (lf 1135030264486920288) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882133) (lf 9298276031209849946212) (lf 66526426882133) (lf 66526426882133)) (node (lf 958547) (lf 666609716033650700) (lf 958547) (lf 958547))) (node (node (lf 8191210140627843072142) (lf 3391869) (lf 130853695766576) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 8264979100320919928860) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 135800424169504) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615723) (lf 76971720081420) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1155211) (lf 17249018049) (lf 891790796914212878) (lf 1155211)) (node (lf 15503581351) (lf 1026913083346157608) (lf 1044943972181082182) (lf 15503581351)) (node (lf 57729259970569) (lf 9298059825442386935848) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099008067021611172) (lf 693635708220506120) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 99516071190661) (lf 3375413) (lf 8560009910810986151962) (lf 99516071190661)) (node (lf 61026184060967) (lf 1144021520219095098) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966972559) (lf 8412724206189379584058) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845590572) (lf 129749620391944) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 18143888187405) (lf 3342685) (lf 1153009474127724576) (lf 18143888187405)) (node (lf 1515687) (lf 7379400274593406222360) (lf 1515687) (lf 1515687)) (node (lf 66526963769369) (lf 98417296834568) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 4362346521) (lf 878297595049787416) (lf 1062946276331094064) (lf 4362346521)) (node (lf 1581121) (lf 9371900838335818137628) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 1466436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889558109) (lf 990868890010189836) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1335431) (lf 1153060609204256988) (lf 666610814739972110) (lf 1335431)) (node (lf 303139) (lf 878307490923020316) (lf 122059079008326) (lf 303139)) (node (lf 1153027619828400288) (lf 7895981169550786134046) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332287299617) (lf 12013142084) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 927837190347636870) (lf 3244301) (lf 8781343814799604269076) (lf 927837190347636870)) (node (lf 101716705222821) (lf 1116987274916986924) (lf 1153042459476590680) (lf 101716705222821)) (node (lf 1679555) (lf 9298023798844391161900) (lf 1679555) (lf 1679555)) (node (lf 57731273498665) (lf 738678302235164680) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429659287) (lf 3440961) (lf 140747824168986) (lf 14429659287)) (node (lf 4362477615) (lf 1144024265844047944) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 9150611991234194735176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584176538449985582) (lf 1062970465587003400) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 990879889489084556) (lf 3178861) (lf 127554355527716) (lf 990879889489084556)) (node (lf 8120705081) (lf 9371657643955939688476) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 891811141905858572) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549845) (lf 8191093036038052151308) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630618117) (lf 70927023841401) (lf 6493992582353198022670) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 878294296917508126) (lf 129757136912476) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 9298113863140357341214) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 720652908340805640) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288604685) (lf 3244315) (lf 792714902841458708) (lf 3288604685)) (node (lf 1342130966965354530) (lf 1135014320159031342) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241787981) (lf 9150611975841031946284) (lf 6241787981) (lf 6241787981)) (node (lf 136904835915977) (lf 990882084149297160) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101715631349909) (lf 3162443) (lf 792721499911225376) (lf 101715631349909)) (node (lf 483379) (lf 1026938375871692886) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 9372081013107238862932) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248919785) (lf 8117206980551277395980) (lf 17248919785) (lf 17248919785))) (node (node (lf 122606352326811) (lf 3539315) (lf 1071946878650286116) (lf 122606352326811)) (node (lf 4228341787) (lf 9150359765465805717532) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218701) (lf 98415820800014) (lf 139103322218701) (lf 139103322218701)) (node (lf 113643749955258445950943288) (lf 9395798028) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11208351879) (lf 17249067257) (lf 108861181181966) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 1144021518340046878) (lf 122052099571780) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 7822257249148155150376) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678058756990325784612) (lf 720654007852449800) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 46731190542357) (lf 3408169) (lf 1062930883168206868) (lf 46731190542357)) (node (lf 130304007577741) (lf 900827140340645946) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 9371846808334429126708) (lf 7449747535) (lf 7449747535)) (node (lf 909419) (lf 720904) (lf 909419) (lf 909419))) (node (node (lf 6862900449933387776138) (lf 3539285) (lf 140748226822176) (lf 6862900449933387776138)) (node (lf 9002839869819446395028) (lf 1117018061242564708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 98415686025224) (lf 53332287348761) (lf 53332287348761)) (node (lf 679987) (lf 8707529812508821061644) (lf 679987) (lf 679987))) (node (node (lf 2214846493) (lf 3359103) (lf 96762929381424) (lf 2214846493)) (node (lf 8523341871) (lf 9371783744745506291740) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 98417297096740) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114833147) (lf 891789697402585100) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 3020136461) (lf 3162371) (lf 1044913185855504398) (lf 3020136461)) (node (lf 22542605918217) (lf 1116999921246863400) (lf 1044943972181147718) (lf 22542605918217)) (node (lf 57730333745161) (lf 9150593959243499175976) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808365639) (lf 81368424022024) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 117110136283269) (lf 3506485) (lf 7305649328194964455450) (lf 117110136283269)) (node (lf 105015240155279) (lf 1008913531800387648) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632502292552) (lf 9371954898024021098554) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13429788191944442740780) (lf 999907975236206600) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10477894764999764770828) (lf 3318163) (lf 8781650066171335786528) (lf 10477894764999764770828)) (node (lf 1466535) (lf 7896161310237346398232) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 12013043720) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 720652910756888588) (lf 2007157) (lf 2007157))) (node (node (lf 88521357631641) (lf 900827138058944536) (lf 8191345257408394657840) (lf 88521357631641)) (node (lf 11806492703664705568800) (lf 9150593952646429409308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843297) (lf 655411) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 1071933684510818316) (lf 14020102025499227619420) (lf 14020102025499227619420)))))) (node (node (node (node (node (lf 286739) (lf 141304224768221) (lf 8707863078881247084556) (lf 286739)) (node (lf 123708011454623) (lf 1026927927625547800) (lf 655428) (lf 123708011454623)) (node (lf 141300197744817) (lf 9298185919634883772444) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 14765416540) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918828891447050372) (lf 3326211) (lf 1044913185855569934) (lf 918828891447050372)) (node (lf 57727112224777) (lf 878300894926897196) (lf 120952453791824) (lf 57727112224777)) (node (lf 1900745) (lf 9298194933431208296488) (lf 1900745) (lf 1900745)) (node (lf 131407277777095) (lf 738675003700232200) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822230220957683957892) (lf 3473719) (lf 8117360110635189665818) (lf 7822230220957683957892)) (node (lf 1071961176731410598) (lf 1135014321366990912) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 9371846814931498893376) (lf 14430150867) (lf 14430150867)) (node (lf 16980484269) (lf 122052099571720) (lf 16980484269) (lf 16980484269))) (node (node (lf 88521223397517) (lf 3375461) (lf 7305703376888051138596) (lf 88521223397517)) (node (lf 1368215) (lf 9150593950447406153752) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 135804584968200) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 8191075021639542636556) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335443) (lf 115457138711704186634616894) (lf 693632413846421518) (lf 1335443)) (node (lf 1017911383462019235) (lf 963877533110681628) (lf 15570108496) (lf 1017911383462019235)) (node (lf 1728707) (lf 7822257243650597011486) (lf 1728707) (lf 1728707)) (node (lf 123710025212065) (lf 127555362160708) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3288457229) (lf 3178773) (lf 8117288049742616723476) (lf 3288457229)) (node (lf 8560118009301034123428) (lf 878300895061114926) (lf 9445732885811436437596) (lf 8560118009301034123428)) (node (lf 1794255) (lf 9150485875051465343020) (lf 1794255) (lf 1794255)) (node (lf 66527500738601) (lf 990879885126008840) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253401) (lf 3178821) (lf 990876586591518746) (lf 1253401)) (node (lf 106114751783085) (lf 1008922877850550356) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 9371981927318366765128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040911023) (lf 1071986461069115400) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022454287) (lf 3342701) (lf 90165859614756) (lf 18144022454287)) (node (lf 12416622761) (lf 8264898035527627112476) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 999897532962947084) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 96766418878476) (lf 991351) (lf 991351)))) (node (node (node (lf 11074183301) (lf 70927023611969) (lf 8560027918612425900046) (lf 11074183301)) (node (lf 125905692598437) (lf 878307491057238046) (lf 130856782774366) (lf 125905692598437)) (node (lf 113812943986823) (lf 9298275992726942973982) (lf 113812943986823) (lf 113812943986823)) (node (lf 59930162520101) (lf 891789696731021320) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 5436219401) (lf 3490077) (lf 9932832788) (lf 5436219401)) (node (lf 7315267629) (lf 900827139937992756) (lf 7315267629) (lf 7315267629)) (node (lf 5167947789) (lf 9372080991117006307372) (lf 5167947789) (lf 5167947789)) (node (lf 136904835899593) (lf 96761587040264) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101165808427156) (lf 3342667) (lf 8707655924293503942688) (lf 101165808427156)) (node (lf 1482805) (lf 1144031966183538774) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 9298185957018279116896) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153052362330144944) (lf 5682263784414951669772) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 105014032031887) (lf 3449251) (lf 11811717168) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 8264925057125391384604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344028) (lf 1112485875721568288) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284712) (lf 122055186694156) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2751537159) (lf 17249050873) (lf 127552879132686) (lf 2751537159)) (node (lf 11342766243) (lf 878307491728326696) (lf 1044957166320730180) (lf 11342766243)) (node (lf 48933166964745) (lf 9297996775047603634216) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 891790796242665480) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83418980840614172431630340) (lf 3195179) (lf 999880487445594132) (lf 83418980840614172431630340)) (node (lf 129754184654988) (lf 1026922978950807610) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449862223) (lf 8412670162993851039802) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 15972810760) (lf 16040943843) (lf 16040943843))) (node (node (lf 1286173) (lf 3490135) (lf 1044923081460056096) (lf 1286173)) (node (lf 516147) (lf 1144039662764933220) (lf 516147) (lf 516147)) (node (lf 66526963769429) (lf 78073311641608) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007251) (lf 693631312992616460) (lf 2007251) (lf 2007251))) (node (node (lf 4362346527) (lf 3539327) (lf 8117459201921619902512) (lf 4362346527)) (node (lf 17114341567) (lf 9150485866255372320796) (lf 17114341567) (lf 17114341567)) (node (lf 123710025162911) (lf 98418102501424) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 8707754992490189996044) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1106053) (lf 141304224653533) (lf 8781695091172493295628) (lf 1106053)) (node (lf 123708011454617) (lf 1144021517937393688) (lf 15570108484) (lf 123708011454617)) (node (lf 141300197695649) (lf 9372062967922403770396) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332555800657) (lf 15570722920) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3154370575) (lf 3383707) (lf 6493947549655459119124) (lf 3154370575)) (node (lf 89464347790445215167578120) (lf 954870334929666092) (lf 130849266401360) (lf 89464347790445215167578120)) (node (lf 647235) (lf 9372080988917983051816) (lf 647235) (lf 647235)) (node (lf 9076870068535266394278) (lf 84667764260872) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2080579607) (lf 3391803) (lf 10335420442) (lf 2080579607)) (node (lf 1071961176664227982) (lf 1008916280780783688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 140746078945288) (lf 1957999) (lf 1957999))) (node (node (lf 121506572230797) (lf 3539301) (lf 8191147092427720228900) (lf 121506572230797)) (node (lf 1515577) (lf 6862900449926877265948) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 806222408020246540) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 9445453618654073847820) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 140204578824415) (lf 87970459942926) (lf 1089541)) (node (lf 29140078370853) (lf 1026927927893983260) (lf 14764703832) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 9297996769550045495326) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564941984) (lf 129754385449040) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5435940873) (lf 3326229) (lf 6493992585651732906004) (lf 5435940873)) (node (lf 1044936280432255140) (lf 963877534318641198) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1925315) (lf 9150539918246993887276) (lf 1925315) (lf 1925315)) (node (lf 13282196222757233557544) (lf 1153009474127265800) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 48930482233353) (lf 3293509) (lf 8781641055673546145818) (lf 48930482233353)) (node (lf 12953460911) (lf 1117009265149542484) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364884) (lf 8265105231896812109908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372022478413690945710) (lf 6051171644292049518604) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52228882915343) (lf 3285391) (lf 891802891542118436) (lf 52228882915343)) (node (lf 12953526425) (lf 9297915703657241051164) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726917660) (lf 1153019920293822476) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2040055) (lf 792710506137124876) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2617319431) (lf 70926620958785) (lf 792711605111881742) (lf 2617319431)) (node (lf 125906229502117) (lf 1008913529518686238) (lf 140753461313646) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 8264916056523206393896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 999876089398525960) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3440927) (lf 129752305074196) (lf 10403094675)) (node (lf 26941055082509) (lf 1026919680415924276) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 9150485876150976970798) (lf 15906611405) (lf 15906611405)) (node (lf 15638012073) (lf 990888681219162120) (lf 15638012073) (lf 15638012073))) (node (node (lf 50031738724379) (lf 3260753) (lf 10738073632) (lf 50031738724379)) (node (lf 11363716797751741530132) (lf 1117015862219309152) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 9150621013826612281444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753327947952) (lf 81373255860236) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 8191075032088930599054) (lf 3187075) (lf 120958090969136) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 9371729701549977747484) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 16577200160) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186360) (lf 140746884644876) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4899282953) (lf 17249050817) (lf 1044913185855406094) (lf 4899282953)) (node (lf 11745419427) (lf 963877533915988008) (lf 1071986461069115460) (lf 11745419427)) (node (lf 44535120437257) (lf 8412616109902717845544) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040484) (lf 999877188910170120) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 117110136283283) (lf 3326251) (lf 87971265249306) (lf 117110136283283)) (node (lf 3288719375) (lf 1116999922454822970) (lf 3288719375) (lf 3288719375)) (node (lf 16040714439) (lf 8265105217603160948794) (lf 16040714439) (lf 16040714439)) (node (lf 68726792429645) (lf 5906137096) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 15944730714125) (lf 3178845) (lf 990879885126467616) (lf 15944730714125)) (node (lf 93696104730989123072213014) (lf 1135043458626453624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426865689) (lf 84670381506568) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056419) (lf 8191048000041778364428) (lf 2056419) (lf 2056419))) (node (node (lf 4362346525) (lf 878288798956634136) (lf 9445624775231123537968) (lf 4362346525)) (node (lf 12819226783) (lf 8412670146501176623132) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 990890336124108848) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889607277) (lf 990868890010124300) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 1597573) (lf 1153060609606975708) (lf 5682263785514463297550) (lf 1597573)) (node (lf 1008911880453079192) (lf 878296495806578716) (lf 13288210502) (lf 1008911880453079192)) (node (lf 1153027620231119008) (lf 8264898036627138740254) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332555735073) (lf 108863664209988) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9961593105864873598982) (lf 3326217) (lf 693635712381304852) (lf 9961593105864873598982)) (node (lf 97318121824421) (lf 1026915282369413164) (lf 1071978764487606352) (lf 97318121824421)) (node (lf 876635) (lf 9150422824656682041388) (lf 876635) (lf 876635)) (node (lf 1908841) (lf 1062934181702746120) (lf 1908841) (lf 1908841))) (node (node (lf 10268893331) (lf 3350935) (lf 127553684439066) (lf 10268893331)) (node (lf 3288719405) (lf 1117002668079775816) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 9298167929425630068808) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438094895) (lf 129749620555784) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 121506572181645) (lf 3457383) (lf 11006574628) (lf 121506572181645)) (node (lf 8120639541) (lf 8412426952121298173980) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 12013633548) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 7305649320498383061004) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630585349) (lf 9445881518900173848766) (lf 8117288046444081840142) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 1134992877333479452) (lf 17180917848) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 9371846796239801221150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6913040483) (lf 639588113840177160) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214699017) (lf 3473689) (lf 8117306064141126238228) (lf 2214699017)) (node (lf 1342104577880981538) (lf 1026927929101942830) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8634058124478226382986) (lf 9150593961442522431532) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16712016103) (lf 891802890870751240) (lf 16712016103) (lf 16712016103))) (node (node (lf 84628054252200188107210760) (lf 3227975) (lf 738678304382681120) (lf 84628054252200188107210760)) (node (lf 12953460905) (lf 1144030866671910996) (lf 12953460905) (lf 12953460905)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 17248936169) (lf 7305550241306580729868) (lf 17248936169) (lf 17248936169))) (node (node (lf 86441664369572614550765582) (lf 3359091) (lf 990882084149657636) (lf 86441664369572614550765582)) (node (lf 16711622809) (lf 7822194192156302082076) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928845) (lf 12013649934) (lf 123709890928845) (lf 123709890928845)) (node (lf 2039929) (lf 8707655913298387664908) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764852231) (lf 17249067261) (lf 8560081961807954444302) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 1116999920575774750) (lf 1062958370958917700) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 7379481348182792060968) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280644) (lf 1152998479010824200) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1220629) (lf 3309861) (lf 81369766592532) (lf 1220629)) (node (lf 11068532859376786243596) (lf 1135014320561684532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 557064) (lf 7449976939) (lf 7449976939))) (node (node (lf 10404369013426501148690) (lf 3391829) (lf 127554087092256) (lf 10404369013426501148690)) (node (lf 828761849185206420) (lf 1144037463741677664) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603545) (lf 9372063007504822370404) (lf 48934106603545) (lf 48934106603545)) (node (lf 958515) (lf 666609716570521612) (lf 958515) (lf 958515))) (node (node (lf 8191210140077751713934) (lf 3416479) (lf 140749300564016) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 8412553052910864777244) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 1112511164489383968) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 990868890010025996) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1171595) (lf 141303956119745) (lf 891790797451083790) (lf 1171595)) (node (lf 15503515783) (lf 1026927928699289640) (lf 1062958370958999622) (lf 15503515783)) (node (lf 57730333810761) (lf 9371846801737359360040) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 720657306387382280) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3391797) (lf 6493992588950267789338) (lf 117108257235077)) (node (lf 7449468943) (lf 900827140743299136) (lf 7449468943) (lf 7449468943)) (node (lf 16040714383) (lf 8486511182484352008250) (lf 16040714383) (lf 16040714383)) (node (lf 13429720636300764741676) (lf 108857020432392) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 51129505521685) (lf 3162463) (lf 8560280130087163756576) (lf 51129505521685)) (node (lf 1515671) (lf 8264898033328603856920) (lf 1515671) (lf 1515671)) (node (lf 66526426767385) (lf 98418102239240) (lf 66526426767385) (lf 66526426767385)) (node (lf 1859763) (lf 6051252709085342334988) (lf 1859763) (lf 1859763))) (node (node (lf 6509830169) (lf 878300893584719896) (lf 990888681219489840) (lf 6509830169)) (node (lf 70922862469153) (lf 8265105201110486532124) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371954918371161129118) (lf 974916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 999876089399148556) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 666610815545278478) (lf 1597575)) (node (lf 319523) (lf 900805696709787676) (lf 130855172161606) (lf 319523)) (node (lf 1597507) (lf 8264916051025648255006) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 12013207620) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 927837191354310794) (lf 3260685) (lf 87970862596116) (lf 927837191354310794)) (node (lf 128104984289445) (lf 1116999921515298860) (lf 1153043558988234840) (lf 128104984289445)) (node (lf 1794253) (lf 9371810775139363586092) (lf 1794253) (lf 1794253)) (node (lf 66527500755017) (lf 792721498568917000) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10671546515) (lf 3473729) (lf 990876586591420442) (lf 10671546515)) (node (lf 35737416605737) (lf 1144024264971190339) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762089264516544363790356) (lf 9298185943824139583560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584176538181550126) (lf 1071977664975962120) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 990878240020267148) (lf 3195245) (lf 129753378816036) (lf 990878240020267148)) (node (lf 3825541145) (lf 6346436651858344083484) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 1112497969007476748) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549813) (lf 8560027917512914272268) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630683653) (lf 70927023841377) (lf 90169483231246) (lf 4630683653)) (node (lf 99517145063587) (lf 878296495940796446) (lf 130856648556636) (lf 99517145063587)) (node (lf 56630687948871) (lf 9298122870339612098590) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 738667307118723080) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088333) (lf 3277083) (lf 792714904183635988) (lf 5436088333)) (node (lf 1342130966965370914) (lf 1144009972192886830) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7315529805) (lf 9371972904725949218860) (lf 7315529805) (lf 7315529805)) (node (lf 136904835915945) (lf 999889283538255880) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87971199107220) (lf 3195211) (lf 792721500716531744) (lf 87971199107220)) (node (lf 1482931) (lf 1035945575126450262) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15906709681) (lf 8190993956846249820172) (lf 15906709681) (lf 15906709681))) (node (node (lf 88521357582479) (lf 3252619) (lf 990882084149723172) (lf 88521357582479)) (node (lf 8254873627) (lf 9297933718055750565916) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218653) (lf 12013699092) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950812216) (lf 108861046964236) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13355835527) (lf 141304358969537) (lf 9530114062) (lf 13355835527)) (node (lf 1368103) (lf 878296496611885096) (lf 127550328799300) (lf 1368103)) (node (lf 48933703852103) (lf 8264979106917989695528) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076771388835266596) (lf 738668406630367240) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 46732801155093) (lf 3424553) (lf 891794095449096212) (lf 46732801155093)) (node (lf 130303739076749) (lf 954870335869190202) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 8486403096093294919738) (lf 5436465167) (lf 5436465167)) (node (lf 876643) (lf 14764703752) (lf 876643) (lf 876643))) (node (node (lf 8043492070650799079562) (lf 3359063) (lf 87966299488288) (lf 8043492070650799079562)) (node (lf 1098977826827436180) (lf 1117018065000661092) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882121) (lf 76973799997448) (lf 66526426882121) (lf 66526426882121)) (node (lf 111830139851395718072385586) (lf 9445399575458545303564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 35736342749213) (lf 3383707) (lf 1044931877553078320) (lf 35736342749213)) (node (lf 8523341855) (lf 7822320292945868685340) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 891811143516471332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599019) (lf 891789697939456012) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9887797121271134789636) (lf 3195139) (lf 1062927584633421838) (lf 9887797121271134789636)) (node (lf 26940786663433) (lf 1135014319756378152) (lf 1071965570348023878) (lf 26940786663433)) (node (lf 15570903238) (lf 9298167911833444024360) (lf 15570903238) (lf 15570903238)) (node (lf 108203214782563847118798918) (lf 81369766199304) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6641530511650192507012) (lf 3522869) (lf 738675006653104154) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 1026926277485690944) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 16980484331) (lf 1044943972181000200) (lf 16980484331) (lf 16980484331))) (node (node (lf 10478164982626875818004) (lf 3375457) (lf 8707908125872637149216) (lf 10478164982626875818004)) (node (lf 1466519) (lf 8265096191712208519192) (lf 1466519) (lf 1466519)) (node (lf 6241869907) (lf 108856349188104) (lf 6241869907) (lf 6241869907)) (node (lf 8389599349) (lf 7305631306099873546252) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677910173) (lf 954870333587488792) (lf 8781641067768174051376) (lf 106113677910173)) (node (lf 11806492703664705503264) (lf 9298167905236374257692) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332690051161) (lf 1466448) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020102025499227553884) (lf 1152998479011446796) (lf 14020102025499227553884) (lf 14020102025499227553884)))))) (node (node (node (node (node (lf 548883) (lf 139105067180253) (lf 8781650055176219508748) (lf 548883)) (node (lf 106113677893785) (lf 1035935126880305176) (lf 720964) (lf 106113677893785)) (node (lf 141300197744801) (lf 9371972895929856196636) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010329689) (lf 16577691740) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 918828892453707914) (lf 3416479) (lf 1152999578523074574) (lf 918828892453707914)) (node (lf 57727649128457) (lf 878304193461829676) (lf 122052099637328) (lf 57727649128457)) (node (lf 647245) (lf 9371981909726180720680) (lf 647245) (lf 647245)) (node (lf 128108608413863) (lf 792718200033984520) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230220957885309060) (lf 3506487) (lf 8191147086930162090010) (lf 7822230220957885309060)) (node (lf 1071953480082833550) (lf 1144021520621748288) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 8265096218100487585864) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 127550328799240) (lf 15906480301) (lf 15906480301))) (node (node (lf 121506840682651) (lf 3391845) (lf 792723699739787300) (lf 121506840682651)) (node (lf 2023591) (lf 6198817663272125448220) (lf 2023591) (lf 2023591)) (node (lf 104576584825608357357961242) (lf 127555362160648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566549) (lf 8560009903114404757516) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597587) (lf 115457138711701987074490430) (lf 8117261024846317568014) (lf 1597587)) (node (lf 1351717) (lf 1008892087766876188) (lf 15838576720) (lf 1351717)) (node (lf 1859779) (lf 7896044219945569435678) (lf 1859779) (lf 1859779)) (node (lf 141302345490593) (lf 140749501890628) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5435940877) (lf 3227925) (lf 8560009907512451268628) (lf 5435940877)) (node (lf 1044931881915957412) (lf 878307492130979886) (lf 8707908159957497610334) (lf 1044931881915957412)) (node (lf 1925327) (lf 9298059827641410191404) (lf 1925327) (lf 1925327)) (node (lf 57731139051561) (lf 1044923081459761160) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 18143619751945) (lf 3195205) (lf 1071941381092147226) (lf 18143619751945)) (node (lf 11879702701) (lf 1026937272601968724) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206549) (lf 9298276015816687157320) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114718383) (lf 5460875833932270125068) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165851) (lf 3162479) (lf 999889283538518052) (lf 52229017165851)) (node (lf 12416622745) (lf 8412471988117571960860) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 1112511163147206668) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 792710504794947596) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1105927) (lf 70926889590881) (lf 8707601871202370748430) (lf 1105927)) (node (lf 99517145063557) (lf 900827138461597726) (lf 140752387571806) (lf 99517145063557)) (node (lf 127008023060679) (lf 9372062969021915398174) (lf 127008023060679) (lf 127008023060679)) (node (lf 55531981545509) (lf 76971182751752) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5436219425) (lf 3522845) (lf 120956211920916) (lf 5436219425)) (node (lf 3020201997) (lf 954870335466537012) (lf 3020201997) (lf 3020201997)) (node (lf 7315628109) (lf 8264979110216524578862) (lf 7315628109) (lf 7315628109)) (node (lf 136904835899561) (lf 891809487940616200) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269787) (lf 3178833) (lf 8781442900588476366880) (lf 1269787)) (node (lf 31339638464533) (lf 1026943869671735392) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 9150621011627589025888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 130857723297968) (lf 5903624713299868942348) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 122606218076303) (lf 3473785) (lf 108863462883376) (lf 122606218076303)) (node (lf 137451504287898) (lf 8412499009715336232988) (lf 137451504287898) (lf 137451504287898)) (node (lf 9298167940976811278492) (lf 10737836064) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445854497302812360888) (lf 127552744914956) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4899020807) (lf 141304224751841) (lf 129751902421006) (lf 4899020807)) (node (lf 11745435815) (lf 900827139132686376) (lf 1062971565098647620) (lf 11745435815)) (node (lf 57729259986953) (lf 9371783751342576058408) (lf 57729259986953) (lf 57729259986953)) (node (lf 134705812644005) (lf 78070694395912) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83418980840616371454885892) (lf 3244331) (lf 1153002877057892372) (lf 83418980840616371454885892)) (node (lf 129753983254668) (lf 1026927929907249210) (lf 129753983254668) (lf 129753983254668)) (node (lf 6375989263) (lf 9150539925943575281722) (lf 6375989263) (lf 6375989263)) (node (lf 16846282987) (lf 17180917768) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143888236565) (lf 3539287) (lf 1062937480237973536) (lf 18143888236565)) (node (lf 516135) (lf 1117019164512288870) (lf 516135) (lf 516135)) (node (lf 53332287332377) (lf 98416222961672) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219))) (node (node (lf 6509830175) (lf 3309953) (lf 8560181059691454447664) (lf 6509830175)) (node (lf 12819325103) (lf 9298059818845317169180) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862815) (lf 135801497845808) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 8781541968785162420236) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1138821) (lf 139104664527069) (lf 8781713105571002810380) (lf 1138821)) (node (lf 864779649745649816) (lf 878288799225069596) (lf 15838576708) (lf 864779649745649816)) (node (lf 141300197630113) (lf 9372080982320913285148) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010313305) (lf 16577790056) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 5301854223) (lf 3178761) (lf 84672327663636) (lf 5301854223)) (node (lf 89464347826474012186542088) (lf 963877534184423468) (lf 140746079010896) (lf 89464347826474012186542088)) (node (lf 745551) (lf 9150368781461153497132) (lf 745551) (lf 745551)) (node (lf 9076843046387410583718) (lf 84668301131784) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5838675991) (lf 3440955) (lf 10335485978) (lf 5838675991)) (node (lf 1450033) (lf 1026930675532202056) (lf 1450033) (lf 1450033)) (node (lf 51132995624981) (lf 9371909869724328706120) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826438324327) (lf 120952453791752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 88521223348365) (lf 3359079) (lf 8707655926492527198244) (lf 88521223348365)) (node (lf 4362543157) (lf 7822131141761518780444) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 806229005090111500) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 6493992581253686394892) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 9445881521099734106334) (lf 720654010268516366) (lf 872488965)) (node (lf 55528357437477) (lf 1035913685531148316) (lf 15570108504) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 9371783745845017919518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 130853897093200) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288604687) (lf 3375385) (lf 90169885884436) (lf 3288604687)) (node (lf 3154485283) (lf 1008901983371526190) (lf 3154485283) (lf 3154485283)) (node (lf 1925339) (lf 8265105209906579554348) (lf 1925339) (lf 1925339)) (node (lf 15638257893) (lf 792723697592205320) (lf 15638257893) (lf 15638257893))) (node (node (lf 84626873552489231146975240) (lf 3342661) (lf 8781713113267584204826) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 1117009268907638868) (lf 106114751766697) (lf 106114751766697)) (node (lf 134154714497172) (lf 9150548947436481200212) (lf 134154714497172) (lf 134154714497172)) (node (lf 16040960233) (lf 6493893502061884063756) (lf 16040960233) (lf 16040960233))) (node (node (lf 86440483642843358226989070) (lf 3309935) (lf 8117459195324550135844) (lf 86440483642843358226989070)) (node (lf 16711688377) (lf 6420241642551826022428) (lf 16711688377) (lf 16711688377)) (node (lf 105181121517887267174711324) (lf 806234502782550030) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2089207) (lf 8117360102938608271372) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4764803079) (lf 14167680482238421467232) (lf 792711605648752654) (lf 4764803079)) (node (lf 125906229436549) (lf 1026907585788018718) (lf 108857020432452) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 8412490009113151242280) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 64328745918533) (lf 1044912086343319560) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10403111059) (lf 3490079) (lf 130851816718356) (lf 10403111059)) (node (lf 59926672416805) (lf 1026927929504596020) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 9371846805035894243374) (lf 14832738445) (lf 14832738445)) (node (lf 136904835670185) (lf 999895880608120840) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 50031738707987) (lf 3293521) (lf 10738139168) (lf 50031738707987)) (node (lf 93091568007182266614972436) (lf 1117015865977405536) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348821) (lf 9298194966416557129828) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007733) (lf 666609715228344332) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 122057602613296) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 7379508363183486566428) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701915) (lf 98417028759584) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056315) (lf 891789696731480076) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134926082057) (lf 141304224555201) (lf 1062927584633323534) (lf 40134926082057)) (node (lf 15503515811) (lf 1008898684836642856) (lf 108857557385286) (lf 15503515811)) (node (lf 57730333745221) (lf 8486403086197690269736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099005867797004452) (lf 1062927584632881160) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 99516339658901) (lf 3457325) (lf 720660607338283034) (lf 99516339658901)) (node (lf 7449485359) (lf 1135014320964337722) (lf 7449485359) (lf 7449485359)) (node (lf 13893165199) (lf 9150548933142830039098) (lf 13893165199) (lf 13893165199)) (node (lf 68726792429613) (lf 122052099473416) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51129237069845) (lf 3195229) (lf 999887084515426336) (lf 51129237069845)) (node (lf 1515699) (lf 1144050657881211000) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 87964353036296) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 8559982881516640485388) (lf 2056403) (lf 2056403))) (node (node (lf 6509830173) (lf 878294296514854936) (lf 990888681219424304) (lf 6509830173)) (node (lf 17114325167) (lf 9150539909450900865052) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 1112510066051481648) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727732019293) (lf 1044912086343876620) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 1138823) (lf 1153060609606910172) (lf 5903624714399380570126) (lf 1138823)) (node (lf 1008911880453062808) (lf 878297595318222876) (lf 13288276038) (lf 1008911880453062808)) (node (lf 1153027620231053472) (lf 9150341752166807830558) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 70925010313249) (lf 135802974158916) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 783713206178758790) (lf 3178765) (lf 8117261028144852451348) (lf 783713206178758790)) (node (lf 128104447402149) (lf 1026927928967725100) (lf 1153043558988234832) (lf 128104447402149)) (node (lf 12175328519692063703106) (lf 7379562415175108132908) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 66527500755045) (lf 1071941381091704840) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671562903) (lf 3375425) (lf 129752707727386) (lf 10671562903)) (node (lf 35737416622121) (lf 1117002671837872200) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 9371954905720602493000) (lf 51132995510293) (lf 51132995510293)) (node (lf 13503584176538450182222) (lf 130849266401288) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 720662262378037388) (lf 3539303) (lf 120957285662756) (lf 720662262378037388)) (node (lf 4362543145) (lf 9150296715071022415900) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 16577036300) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 738667310071709708) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 8560009904213916385294) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1135014318951071772) (lf 122060555403356) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 666609712007053320) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288440841) (lf 3490073) (lf 8781388850795878055956) (lf 3288440841)) (node (lf 1342130966160048162) (lf 1035935128356700206) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1679437) (lf 9371954890327439704108) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 90165322481672) (lf 15638257865) (lf 15638257865))) (node (node (lf 84628054252200188107194376) (lf 3260743) (lf 8707601881097975398432) (lf 84628054252200188107194376)) (node (lf 864788446912544936) (lf 1008923977362178134) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 52232775721043) (lf 9298167936022699835476) (lf 52232775721043) (lf 52232775721043)) (node (lf 16040927409) (lf 639588118269378572) (lf 16040927409) (lf 16040927409))) (node (node (lf 88521357615247) (lf 3391859) (lf 999889283538616356) (lf 88521357615247)) (node (lf 9150449853405299277976) (lf 8264916049926136627228) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 16577052686) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926621024345) (lf 8781442889593360089100) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 4764917767) (lf 141304359002337) (lf 8707655914397899292686) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 1135014319085289502) (lf 1071965570347876420) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 8412499016312405999656) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304280612) (lf 666610811518697480) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 29138736029715) (lf 3326245) (lf 990873288056537108) (lf 29138736029715)) (node (lf 97318390243469) (lf 1144021519816441908) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 9150611976940543574062) (lf 5436465223) (lf 5436465223)) (node (lf 893035) (lf 13288128520) (lf 893035) (lf 893035))) (node (node (lf 87421711769747) (lf 3473749) (lf 129753110380576) (lf 87421711769747)) (node (lf 1098979476296319140) (lf 1035953267949748324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348809) (lf 9298276032309361573990) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007699) (lf 8117234002149041668108) (lf 1007699) (lf 1007699))) (node (node (lf 1318945) (lf 3441021) (lf 891809487940780080) (lf 1318945)) (node (lf 8523341883) (lf 9150422815860589019164) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 1153057305031344160) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523833435) (lf 1044912086343778316) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1269899) (lf 17248821441) (lf 78071231807502) (lf 1269899)) (node (lf 8486285992611741450374) (lf 1035935127954047016) (lf 1071965570347958342) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 8265096200508301541416) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273482279) (lf 738671705165299720) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 117110136316053) (lf 3424565) (lf 90170288537626) (lf 117110136316053)) (node (lf 91277957943850287122137102) (lf 954870336271843392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223439) (lf 9150593969139103825978) (lf 6510223439) (lf 6510223439)) (node (lf 13429788191944845393964) (lf 108857557303304) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 51129505521677) (lf 3211615) (lf 8707854082677108604960) (lf 51129505521677)) (node (lf 2023609) (lf 7379508360984463310872) (lf 2023609) (lf 2023609)) (node (lf 103971162662587912732344344) (lf 1466376) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 6493974566855176880140) (lf 1728691) (lf 1728691))) (node (node (lf 53330676293657) (lf 878304192119652376) (lf 999895880608448560) (lf 53330676293657)) (node (lf 11806208975238511067168) (lf 9371909845535072895004) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9371954918370892693662) (lf 2023492) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727329366109) (lf 1044912086343942156) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1204363) (lf 70927023726687) (lf 6493947546356924235790) (lf 1204363)) (node (lf 811043) (lf 900827138327379996) (lf 720976) (lf 811043)) (node (lf 565315) (lf 9150359766565317345310) (lf 565315) (lf 565315)) (node (lf 106390194929471083827036192) (lf 16576610372) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 7600842271574514024582) (lf 3293453) (lf 720657308803399700) (lf 7600842271574514024582)) (node (lf 128105521160357) (lf 1135014320024813612) (lf 1062977062656868440) (lf 128105521160357)) (node (lf 1925325) (lf 7822320301741961707564) (lf 1925325) (lf 1925325)) (node (lf 66527500754985) (lf 10737680392) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429642899) (lf 3506497) (lf 1062934181703090202) (lf 14429642899)) (node (lf 3288703017) (lf 1144024269602144328) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 9371972920119112007752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943847) (lf 1044957166320730120) (lf 16040943847) (lf 16040943847))) (node (node (lf 990879889489035404) (lf 3244397) (lf 140748495257636) (lf 990879889489035404)) (node (lf 8120639529) (lf 6420223628153316507676) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 98415686582284) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 8707601870102859120652) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 70927023841345) (lf 738668408778031118) (lf 4630814725)) (node (lf 99517413499043) (lf 878297595452440606) (lf 140752253354076) (lf 99517413499043)) (node (lf 98531217821735768226848834) (lf 8412724190796216795166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 792710503452475400) (lf 1876069) (lf 1876069))) (node (node (lf 5436219405) (lf 3293467) (lf 8117360107336654782484) (lf 5436219405)) (node (lf 1417261) (lf 1144021519413788718) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 9150620983040286703660) (lf 5436448781) (lf 5436448781)) (node (lf 16712016101) (lf 1062939679260966920) (lf 16712016101) (lf 16712016101))) (node (node (lf 828750302635278484) (lf 3244363) (lf 792721501253402656) (lf 828750302635278484)) (node (lf 1532083) (lf 1117010364661170262) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 9298167937122211463254) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248919729) (lf 8559928838321111941132) (lf 17248919729) (lf 17248919729))) (node (node (lf 105014166282383) (lf 3375481) (lf 1071946878650351652) (lf 105014166282383)) (node (lf 11585104751532957909018) (lf 9371720694350722990108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053717661) (lf 12013748250) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643491687329514818043960) (lf 9395896332) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355901063) (lf 17249067233) (lf 9530179598) (lf 13355901063)) (node (lf 3154452519) (lf 878297596123529256) (lf 129749620490308) (lf 3154452519)) (node (lf 57729796874311) (lf 8412553059507934543912) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304034852) (lf 792711602964119560) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 46732801187861) (lf 3457321) (lf 8117459186528457113620) (lf 46732801187861)) (node (lf 96768634421388) (lf 963877535123947578) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989319) (lf 9298059835337991585850) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 14898937864) (lf 16040960235) (lf 16040960235))) (node (node (lf 8043618172539944263818) (lf 3408215) (lf 87966836359200) (lf 8043618172539944263818)) (node (lf 516153) (lf 1135032459752079460) (lf 516153) (lf 516153)) (node (lf 48934106505241) (lf 135799081369608) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023669) (lf 6051225687487578062860) (lf 2023669) (lf 2023669))) (node (node (lf 2214846489) (lf 3408255) (lf 1071953475719954480) (lf 2214846489)) (node (lf 12953575611) (lf 8265042150715703230492) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 98417297195044) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599003) (lf 8117459182130410602508) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 112711552835717) (lf 3227907) (lf 1152999578523009038) (lf 112711552835717)) (node (lf 26940786647049) (lf 1144021519011135528) (lf 8560280150977884684358) (lf 26940786647049)) (node (lf 1646790) (lf 8486529186987256873000) (lf 1646790) (lf 1646790)) (node (lf 108203214782563847118798886) (lf 990873288056143880) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822122132367603810436) (lf 3359031) (lf 8117306067439661121562) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 1026927930309902400) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9371972912422530613306) (lf 5839167571) (lf 5839167571)) (node (lf 16980484325) (lf 1071965570347876360) (lf 16980484325) (lf 16980484325))) (node (node (lf 10478164982626875817996) (lf 3440993) (lf 8781713116566119088160) (lf 10478164982626875817996)) (node (lf 1564839) (lf 9150539907251877609496) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 108863664209928) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 720652911562194956) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863954589) (lf 963877532842246168) (lf 8781650074967428808752) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 9371954881531346681884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332690051153) (lf 974928) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020088513050675347548) (lf 8191345237617185357836) (lf 14020088513050675347548) (lf 14020088513050675347548)))))))
set_option maxRecDepth 524288 in
private def p37381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc03a83e30246072a9dec6cb27794f161f2886108310efe19d8149077d4f0e19d83be94b301dc03a837506e2072a521c3cb07a2290c47e8a58a783245c9dfc9dd13b53cbe0398075277e3cbc05e904ca77f028c0588faaa77b1eb41d987c6955f0e0420c4a91955e0ac454853bb8416105a9dcc0cb02a14ede4e78926a76b05449668896a5f71b3c97d53b382464ec62828548a75f25d44e689469243248449189d891ef271447b53ad81ba0d32485c9dd121542460b89090a7573f5c9d4d06d014e49729d3c6b92749479e8f891e708aa47729d2c26b0d1d4d5648c83f6a66b0f849d248f5a13e3d3c0b49090910f221c47a834c8cc319843bc5331a6c20d3255ec7ad07662af2991c0d926aa0d328dcd32326624cd48dc845b059246b29d2c26706520c0a9d1c7ad0d8e1f1a8dcc0731fe20b1c8dc53a18f321bfc40853638f4a0e549b1430d87de1c9c133830ca73f1eb41d987910d961f1a9b4c79926d14e761d583e5066a104a9cdc0f70b854e663d2878125861efc4aed38712b94e5e1e683f6a59f0db496788d8a70b01b476c531380da4c4a47ec3eb2709222e44588fc869b0ce41a653958f5e1f6c417539393aa25529c8c0ad1e754e3e12f938d80da4dca9c5c07700e6082c0cb5389867a0e8c3ce8358a70f27744df5373873e1e949b948df9366237a9c2c077257b0cfc95e53838e0a205a9c0c91b138727144e1537f84ae0b9a9bec88913910d7619e835ca6f703740348e76a6f31c9c183537780ee4d6e19f935aa6eb1f6c409537385221efc9b8c8df1366271a9b7c0691cf14db619e83a306b14dae38282e4a6d31bfc4095367829243b29b2c39f0f4a0ce43c1822d26c71efc1a59361a696270299ec0bd2679074608b83e3039507360e6838103a1423e8478171218d20563ce8814a6bf222c490535d8c7219a2459c9c511654d6e1ef83c0a6b301a409a4995936626529abc7ad0f2e0ea43e35355a6a604ca4dac9d51161223644689b50eb94d4e9a588b0a6a303741188e76a69f18e4347534d92324d2e4ea88f4a6931f8c41948ff911a23fc1b65347923623764e288dc931f27744c752d7a5ae4b0a578c8b3138a246a55ec7910f8d2a8655e8aa105622bc29a2c77107154d0e1ce8291026a237c4d988b4a68336046cf933f814236ea99ec0a71cb54cee22a8d7ea6573b2476384551d8922de03a807326124caa444c889116d4ce675b84551d654cde19f87af0fc61de299ac0731fa20b2c92f533180e611b42308fcf05964952541ca83045e08b45664a83952a08c45414357867a0d5a1adc33d06b5463e039918f058e0b247da518f80e6463c1658f8ea65701d4039932b266a02fc998533580ea01cc72f9333814e38fa984d309014202b40558faaa66302cc71a532f9c9a029c736532d88763ba2995c07500e6399c994ce47014a3b22184c30917032e0405080ad1f2d4c9e4ee895ca64b1f6c418531f86124c7c1648e50a62701d40398ebf264a4c4c1658f08a62701d403980a708aa4c4a992cef5014e3992991c073263e3afa990c4f91dd54c7e16383089d7f391c72184551c890c260398e3d05963afa183c30706fe0c2298ec92b115326b4454531b8a0a14ba40dc58f02b90d5619e8354902f206c3b08816a62f0cfc3f083c6a0631ecc08d85050a8d2dfe3d6879316fd3cde19f83c09e571eb498b4a798f362062537ca6f016a030c79b4a6f9e5602e48184a6994de29e42b28a68a6330f341ff836d259e245a5c0cf2d0ce702e4820466d8f5a2e0220dc7b104de18f434641458cda1d8c339413d828a0dd409e441788360dc420b531787661e543e553158f3e19a2989d06f05963cca431c86307ca20ca988c3b105554c3e0a18141261b063c985c0730082020a4ccc3ad081708040a14405881610141c5488391062662984d309018a02e47975309a09a02dc79b530780e60b74268804301094c164cf9303937a24a2980c37f082515063d58540a5ff133c020819501052dd61d787cc91e331ec3d688f092d3249c4e7896891e32dd497b8c7a85ef0bdc1b688f1138a240a227c423089d4bf63d692fb87661f32299c3ab07620852295c52b0eca14ca5c2c7610ede14a25c1c2d701090ab61358690854f0a9c1b982ac96ff0ecc3e54b7d96fa2dfc5c1854f17094be607b852ea5ef0ed43e64b81876a1f2a5becb7b1702154c5be4b7b8ab215945bd52f580ea026a979c2730c721a32978c7930f894bbe4e688e2a5db107c2618649006a10c2975c4c30c921bd2974c3a30829227644e92e7935a25c2972c41f0986194401f843091d7220c47552e38dbe12d2970c03f083e10c411d92df925a23564bd88d491cb273c47252dd8db60bbc15b52db8f221f2296cc03f0502193411b52d78eba257c96ac9d5136d24c64e68930a5a71b5c37a52d186da23cc967c9dd11fd215e1f887db10ad4b364e688b8a597268c4bd889e91a726f446952c98c961bd2963c36306d20fea962c5a10f0e1fea4c0c98313014b0e27f853c90af1ebc2f3885710654b063d8826b07154afe1f592bd8fc60f1295dc3b12573046c0a052b7875a081c09f52b5879e07a41ff472b8f5e1cac959c2730d254ac61c7833904660d2a150c11b0a8d0a661508299071535063d487ab1a814abe1e583cd19914ab602f8450a5570e3c1fc52a98c6a19fa3dcc7a50f71) (ReplayFast.packedGroup 6 0x25a04fc075013d4ab621192ac905f1ebc41743c7867e0f1a41bc7af106d20c63d7883082bb01dc0ae450b884a142a043c073010d02260398088810301cc04047cb8f5a1f2a3e3c7ad0f8d1f163d687c4906b1ebc41a40d38686034a1acc33d06b11a3e3d8868ea5631ec495946938f621a4a345c7b10d1535063c692b08d1b1ec434646918f621a42226c423089908961a08224813301d404c408580e60212041c07301050a863d982a08a8b1ecc2a2454d8f6615322a3c7b30a8d152e3d9854a813713d404d476b8ed64f8a5bfc865273d290e1e78a428d8f1b1c5bf4c8d8f4a3502067d227019e3efc03984cf03264f9c0439205005a010c76c82bf083e130c8c986510dae50f44d6c471243d033e06792152392489c7008dfd0996267403a805d09de4bd404c82eb05f20bf40d081b703824f84914910d2446102436b82cb0b0a4bfc4d6821702763b64861802f191926b62fd86292456207c38d85df135625e64d68978991b05b464652ff82ca06448618037191b032c9da807c933b4b5482e48a1871604ec1a880fc8be313b425a458d8b1a50ba067d1c9244e4bfc7df92d520ba489c97f8fbf08423b64027802f240a116c4508165019e430c90f85f1124f01d464645f1a5fe3efc2658421221a0b2c36b85f10c4a488c2c28539092e110449e89cf126517c621085f1088224cc4e7899d124e24f437b842f092e1fac2bc850d0b8917c629a8539244613cc2c485f09253126425285c2819f05942658e011bfa05b488680cf0c5248ac90f94490a2a50e44d448a19db2013c97f8fbf005e481422d88a10996108421b9435137a24a449a842f088211fc90f85390a9e488c3128bdea86b132ca1a40cf80ea06dc40d82130032033c2018409012e513617c838a935f25ec4d748a1a5fe3efc26584210322430c165807d11422454497842f0a2a487aa25c465243d512603a81b71036006404c809709ea13cc175922924461b54a23c81f0e35511627985890c4a17c2114c0710452038297fc42125fd510e0228254a7cf01cc26793e6a8831b5438d543f815a3b0a97fd20500e64bfc26781930986430c04180871db200f402182bf08b6464c32886d7287b10c4a1dd3050de950e69db842ea86f115476a543591360b2c03e4895922a225296ac0a705ff028476c425b86da1d7496a890084a70a7c1c5401384b6004c129409b80ea016c17f809aa8671e6440c543187460eb407e542f8b161de2938d27109be138494a5427875a0e8c0814ea3816e3a8aa0fc8eb117d24261b689231211337e03a8595038e337aa08d3ff1ef23d8c0b58fc2a7ff4ffc0b4817722214ffe8a8817121d922664e788989c0b3814703838aa7fb091415353f3884a12d29f6d2090fea484a9f5c07727d54afe19f92bea5ef2bec5838841160525c64b889ad1255337ea0f815c991b06dc9f64c89991231f44208c8c91c75044471409d80ea02721e2c33f07d20f12390c7ad25ed027604c809d003a1c82619c33f07890f0e19f83c28b234fcc27084e309be135c18784d5284e41749119227245201d40e08ed9286250bc7df93fd013202742c8922100320034180922b102e4ffc79b87f5221a481423f845b1866052466f5431a7e6135c26a942709c6417426f922309c248a4913830f0922123c243942f1f7e4ff491082c50b2248ac3fa86f7134226b44b885ad0c1e487a2c8c1c10b2150be26b942d816e3b629f8d3f527e1164603a809900b2189c414940f0be616442a4c7b30a91264e4e28992a857084c10883ad082550a617582b6a84f4fcc26b8ed9284b03048a649b7936e1d72a11c11707da072aa10c01b04a9507e00c8098919f260c467541d80e64bfaa0dc6110b5550664ce89cf1291266608b8998a82f06fca0ac26706094ece3d993b2a8271ecc0918548914f26f4453497f938625fa45cc8b9282327344924961938a25829fec4cf00e6064c9fe93e8a7ab16249ea46e78dce12d29d8c7b327611b9e37386e50ef1503e0e092caa81b01d404e528384ae0d441c55271936a49dc2729270936b136c26c928292ab26d44aa53f3a7e64852965c62725951c8639084b4a8171f841e15409884e1de2a03c9cf280d4ffe0c293ff0105501e4ce86f6a80b0eb4208540387de0c12a00d2ef13354ffe24e815ca7fb021c02182e0a7f72454450496f939e25ba9fcc07527d2003404c53f78b1217d29fac5891052188c2fa53f3818a3b5a9f8c625099e064c2c485f50b86171c41693ef8f36204a9f6c0cd10354fae066859502b94fa6267807527cf064c04153e58f661ebc2f753e386f61dd434648bd935a22f2965c8290be94a5e203840d07154a4e96586f6a523183478845f1838217c22fed2910bfa181430692a48bfb4a4494985fd252d4a4630386190c1e4a429f0c1bd037e0e2a9efc2612551268e4bd89a28bef0ec40a145f38bee12942f953dd894e12bc2f8411f823e151a9a4c7af07d64d22419c7af10654f6e1d982aaa7b30cf407783a706b10f0619f83c0a7af3ddc0b89140a7ab18942e34945928a125a9e9d3b712910f061f483c0a7a30f9420947c98f5a1f229e7c07526694bee3d692fa912726f444953878f5a1b245ba47cd8f5a1f32797cf2f00ea40ac0398f77014e44f24edd38713b54f364e7899ca5b71eb496d534da69a0d329e5c3b525b54f262e891f6a78f)) (q (ReplayFast.packedGroup 6 0x127404c82ef25ba0064023805900b63b6438d800502ba4a5c22d910d042611040a886270bb2488aa39d227098e5154a32c90513355156a2a92268fef15fc2bd910d1312488a073d451287a41740048fbf13ce48542109227019e488426392290daa075c0c2818f221a430c2bf80cb128a241445688c1133624944b681510dee1bd43fb9205007a145c32880e301ce16ac217810d0ae20e4c1a5845b11f6222409a5451819e48840048fbf287a417491392290daa0afc9029451010e020424c800d0131514600494651f7d033e0048fbf287a417491392290daa133c0c980cf27d24fe476c9451005a010c27792052326485420f865108b64e92a34d469056d51c6482896d0b55167e26392ef11d6266c2cf8906a8df1bd49829458a87b48a4a1e946da39202ac76c543da44e517426386d500123efc115943d28da519aa1ed43d1db151b690282d7232651ae17a821b0ca20adca0086f4a8ab4baca2a9224a8d323b44a2543da44e1b54a2e80091f7e08ac263943d240a107c01a93a7244a51544cd899f120a4c0c2bc857f221a05749fa801121860204a2c82d70ca2464aa2ad227098e1bdc3fa8741245550f691386d528ba00247df822b098e06140c7910d218615fc01880cb240a107c28b8945120a22b44cd896d01c61bdca1e81250fea515410a422b84563b62a32c18f28ca00f4861422b80123efc15f9467240a012401a822aa8cf05940438081093a0044020815d218605bc886422b80123efc15f9205083e489c2639463115a51940438081093a0044020804302ba430c8c9910d0a2e032c073822b1109519620f9227098e00247df8185031e4434861857f0a2e2414492896d28b21bbc2d75463a40a107c4a285790afe44340c2815d00220202a2ed2211db202ac0675451857e0b3c04494358086464aa17c4e509d2488c0e0905ca853144490f53cb92f62642955c18327e9227e17a82b680134aac910922709960bfc82e82cb0012123c24884d5279607040db9223221a137c0b8921500ba50d40db910d0342227c44b88eb259a0544002942925e94f2e9e58009a44e0bfc82e82cb255648842658009034206dc8868171285e225ca1a542fa55648840b8922709961b5ca1c4009a44e4aac91082ff00112776a28922a801341744ee84cb25f248a4165800928ba430ca17807d02ca05c488680cd27ea056c3f7c4a50fce503417d83c280131b546fd8dff113e4fec4d189af11d61bdc37a87ef0fee518c175871b0e3218d415b82b900120f5c4a2857d0eba15fc48993c2a8c7025ca06805d09e6485491184210af62512a30c511085d517e110802a93cb244c4f2545d82f200dc03e545b8b2a2732a2cc5170869515e31c866aa8ab103c91554538fea1ce4915543d8bf650f2a28c5790af62734911459f8b3e1bda450c0451141513e4d78718a8734b342bf943902a151262bd8904a87b16ac289921ea873001c48241538afe032c0a9543580fa50be01d9204a85b19e4221540f8e3226bc49c540ba186060c88653f5819a05729efc81d0a6a17ca955d2ab09aa4f7c17f905d0382488c27284df2452485402e89dd27c70bf497a53dfa5564f2e17f905d13aa277266fccdf085d4ed605b91c8a7330bf4a065363827204ec1c552f985fa4b2e27a940ca587057c88652aba85a033a954c4ef00ba027a938c435085e192466fc453244a2e0e342844e96f7107c90249e789de017404c49dda85a47224eac4d5281a026417e805d2452138490a409d89ea02724e9c78326c5273e2a99398939b13c496549c589ea503a4dec7a927bd26ee3d192f8937301cc5c149b78ae62dea4dac7a925511a063d486808d071ea4341467d8f5219f233fc7a90cfd10be20f842e8867107c2194435883e10d2216c41f085910c620f84308a7b1eac29e49b38f564b0a3dec7a50f791f063d287c08f771e943dd47bf8f4a1efa29fc7ab0a7d20963d38824904f1e9c41348218f4e2082411c7a7104510fe210843e88871084221434986720d221a5c33906950d3e19c834e8883108422049a787964aaa493c183124d262e19f940a9307260c938498989e6337a4c1c4d71369248e27893f49227248c48948e192462382463c923118d24064e28900922b27144c44885922a2212476c91511d9235e48a88d69183245446048ad922a22b249dc9cf1275002e4e7800a8b0f260c2c34965930625924acc98312b123164c188c4930f26cc4c548ef936623ba4bdc9d5136d25d64ea89d292d727544c3490d93aa2432461c9d5118523264ee88c892a325ec4f3487f937a21fa49ac9bd126924164e6890490f7273443d4943939a269a4a0c9cd12e91d764dd875c927f26e43ae458792d6161a281c9510a05125e4a08496927b24fc24b493b927a125a483c943092d241649d849686db241c1b64903920a0db2480c90306d921f6480836c801721f40054885910a002a440c881001521fe43f800a90f721ec00553a7883e11cc3248035274b130ca1e53a3830a020c24e815ca73f1eb49e5538790e64e1a9cec7b1274914263d893a6823f142408f53258f5e4c929a7c3b327454bfe3d8934ea5e721849ce48638f5e218a40dc07710354bc63d692f096eb1eb45ba52ed8f624bca156c7b10559057e03b815e82b701dc0ad416180ee05820b1c07702c54ace23992ec88a3108c228409780ea) (ReplayFast.packedGroup 6 0x10bc2bf851728150abe91486db012641747df9205098a00ec20f8165001206440c390c3221a032c39e9225055e279c0d081c1285e488c15cc585128a23040a842af9db248142399229242a013c27086db083e1cf49128679088624cc49c800b135e0abc38c429f8af616aa090c9311249039e32684730861024e96a8fbe811f17744bc893680ff03e41ac4049858e464a004c049244201fc26a848f090e00247df922701ce4814047905d0ae20684a1781c1036e48a4911910d09be485402e93e30126430c090804105c20202090ce011bfa023c82e807f0ae250bc914809b037e489c243848f09aa012491080091f7e039c90281a1036e44340e0922309be485402e809321864d8c97a93e323920b1417593e10922010c1a881070a1a04844cd899f25de4c0c15b800124e10486913807f090e123c26a804924424814047905d0ae20684a179229036e44340e0922309be485402e809321864f8c8e482c5013612446fe8e0128aa4bac915829f2449024e01e851716f6024c45d86492606337a049c9dd16f5023ea36922700123efc07393b900fe139c911808f037644342749229240a01249108491091a121ca298091232600fc328821b02421be4049899b133e21ec46993030192032c11d843521860d1428680410209024602182d70101023e03f84e7244613a491480091f7e039c90280492442124424392272772023c861930b0082127404089cd24561fd4048812123260b5ca3641218ca2086c37c9401056d023e91380091f7e039c9dc807f09ce488c2749229240a01249108491091e121c28b808f23920bb409086512326010c041849d139a48ac3fa94551336268497792e7057216bc1dc816f2585023e0249221240a145c06a807f09d248a491394530e72205c047852b187515c62b8807e824300f4a3740e780123efc0c2910d031e430c06581650092488403f848f090e039c0d0822b11764b34453930312da481401e85170241039e03f80e720ba15c64ea89e70b224722073c0091f7e0614886818f2186032c0b28049244201fc2478487240a00f428b80e7045622ec96688a7260625b4090c0e3085e16ac2b8921e81cf023c03f4095905217ba024d205244e00247df84cf0326020c02191930ca2003404382bf283a430c03f8095285e48a476c803509aa1244246848705c2086c9f1905d09ce012491181bb27aa44343f580cb0df2268c440409580fe13540048fbf27f2417427484e72452039c911407fa44e00247df809520ba048490284c3083e01fc0e09223036e44342c286d72772251449e88d726061f0c8c9803f0ca2086c2189385046d1f0e09080091f7e025482e807f034206dc88681c1244616144519221240a107c91384c30dae125c45e8b7b21860104040930b0932241c4d1893d260624ec4d4894511da25e49dc81bd037e37f470082d723925154975922b244a4f2c0a8829f00b6026c97a922905d609cc96e87190dee169c2d28001085e1774229843b089e485214fc1bd037e4f8494b936306a21f0c14f83b6a79737f470080c9000a228496e809b24512dee065816f02a1228e91380091f7e025482e8121240a01fc0e09223036e44342c281a1099e4fa4a0e8087005a010c86182bf2326087e32880cb0986107c36b821b092e251449e88bd11ae4c0c0a8823b01be10d2090c07f012a41740e09223036e44342c280091f7e068491381930456488426388bd0dae2dec24b411d87160474090802a812b3b6403f81a128ba087c91384c70dae481420f893d260624ec45180492566025491280ab05ea472439b9228a7730afc1649435010108ae0b28185031e44349dc90c2843f15fc2bd910d0376488a0dcc1b902c20f0c4c5876f043b1d8429785c8819f064c267808680ff00247df92271bf637fc067870d28a2131c902841f28ee126403f905d25f2279c04c940d2392485400c800d008e3b64175845b274600d488686d7058a15fc49d8905045624cc4cd892505720adc220844325d610c421783bd043e087427f867f0c9e4f2a5c4c0410101277645c945880ff01fc76c422b898e4bbc475899b120e51544ee407fa44e1b5ca3b920528a2131c0048fbf28ea02ac8e49429045601fc02194671712518c8c9808d11da51ee10d82b6a853481401a922728a2131c06780091f7e020411582d723261944a3d9429086951ee263892d1346514c37c5477a8ee3b62a3cc9250afe2412a3bd2270dae481420f9451098e00247df803528ea51dc00880410086430c8c9865128b2249448285790afe0574886547780123efca289227098e481436b808328eb00d420f8165030a063c88690c30afe032c28b8945120a22b449280e300d610baa39c6852449515626387f50ded514691080091f7e3b64067859f20ba012407392230326133c913941d0106430c9028011005a010c20f84c31036464c88693f18b0a032c9f8543d815647229f8c6d7043622144a2459f89ea4fe2073c4f127e1033e0048fbf287a41740738165240a033c9109467057e1fdc4f392150842489c26392290daa24142cf899b124a1bdca2a85a723924b740008ed908b610ba073d22724521b540679221287a41740048fbf13ce4854210945101ce48143fb94732392131c6fe8e0112762514482893313522304476899b0dee1bd43fa86512456464c02180830932))) (q (q (ReplayFast.packedGroup 6 0x107c001914d242a013c22d80c1010602148e4818d05b60b5c88692272326032c261821b0ca2221449784308a6f032c29b52eb8fc64b661f58830812700f404952c392ea1fe2955c2db010949c60e385950132503425a801905f617c40b1505d9db23efe001914d01524172700c003284937fe288941a970719445c14dfb8246152a5c1c6d50de925a629c8577885e25a42bb499d8f3219aa4abc6d725d522fe2c288ad89ca2412301c0990c064bd2455c3a706b1228e28a800b263a10ba44bc8ad12e5224653386a5162d180e1f6944c853f180c14f4881831603340b047f79f7e000c8a680b51db11f9625a81610be31f941e1423b8192001408283450475167e120802a8a6f069c281c58502a110ce17582fd24520ef636d82b6877713d404c434789c250b211ac98712ad039627f853d0a3e4e4c4af404d87d61f8c1e1404b91fe23641484049884617c2005c515001500be030838a801704a40714009874e050a001c009009200bc6fe92250016488402682a724e241749f480030096003490a815509de279ca0b92f48017012401780091db237f4005845301ca4854938905d09de01744f392f5089e06fc902827308e651cc182415589da2e0a072d44b1db1002e024802f0012134476c8e0100164854938905d0fee279c98681a1036e430c902910d0a2e13045bd88b9085d002e024802f0012134476c8e01244a464c210804f24e24174005930d0106430c008800d240a145c04c84c104361294243815d112d01360048049005e37f44ce927120ba4fa400680030096485427789e725ea113c0df86850d0e0c12025c009009200bc912919309a2021c10d9205083e4c3486182bf27d2004476c8e011bfa4724027944b0016167c40d9229221a228c96e4003801200bc02484d1010e481420f930d21860afc76c8e01244a464c6fd8dff08a611fc4f381a1038206dc005921f24464434001804b009a14540958585046a22ac45f892d01ca10cc1a3878d0c8e140c0aa83bb077a096a281c5370a0508d60048049005e48948c9821b1bfa472447592dd0e5e48a2005c009009200bc912919309a2021c10d930d21860afc6fe91c904fe38040d081c1036e488c88680cb0b0a2204005887f11aa224445d823500e203640a8522589a20b740218088933b00bc76c8009009237f48e484d1244a0a1c955899d010e4c1c90291930c9a1c0463652ab801201240178dfd23923b649128e0109a2120c938905d09de0174043930725ea481415f919305d6086c96c88d111aa4bbc49682b70916039a938c02f1db200240248dfd28793806004802f09a20124016803301120b748c945f18dbe17c26fec4d105b6021a4cfc797133d337e07e87a301fd277631485c693ab13d49f1493789c219e421f489f81fa03fc2d7c7a306ad132629c8440820f1b6c10d889e805f3efc76c8107126e16bc76c8fbf005e13249da49a18d462eaa264c9a1099113a649d8976899348849128009242a013c23384e9084201243fb84c909c219e42218933139b1b6c49d402f9f7e3b642d78937276a00bc4d0c4ef00ba279c97a844f089a4f8c0e081bd05f2213e34687730a8d00be76c9225133a00bc90a804f240a131490a8009244a13a42108009099a012427086790db6110c4998939276e24ec4a8842f0af214342e185c90bf6189431487eb243e488c915881f0f6e213a4cfc3a90f91267623d921e92db009412a48d3a8860d6236ec535088116be7df8ed9090a041e2d793b48203041c00881008b5f1cf4004458d901e201c2c693f30ef1143e0db92aa89270f9c4c540938982024a17fc4ef25e90ad628a842e8457193421840938a2e10ba024c2ff0012024c98391931db2063c8618031032648840c2910d0afe032c02481650dd237f46fd8dff1c02086c469921509de01744f392f503420704175822b244622fc45d92cd11aa23ac4b682b5056e0eec1de848b09261b6c36e887f2452012c026809b27c64f848e4838d04fe21f411b823512ea1e344bd850f0b5e16ac30087f891a70bfc00493072326086c76c818f218600c40c99221030a443406592050982145c243409385fe41749028ed9012648a4469943c926f26747df48d38e660022451c8e7019621fa44bc0cb2219198e1f587e3106d0bfe76c8fbf240a0bfc9da46618cc61982246c6390d190bfe02481651db200bc262807d27f6107c004848d242a0bfc82e873313ce48a40e081b7285e1b6c911910d0b0a2512246c04902ca3b6401784c500fa225c4988009009e116c399922909c21232414d3e10132503402c82fb07151f0e04c8059071515c628285468093012476c42af8e7a19ba024c2af232601240c790c30062061488680cb032648842bf800909a20afc160821b23920214902800d083e130428b8487242a15c482e84ef13ce4f8c0d0922904561b6ca1788bd092d15c602482af23260b048e492050012024c274c7332451121e20f804f08b62214497842e855f012498380088127064c91084c109d21b6ca3a4049812601247df40939db23efc9da80090e6648a4049905d1db23efc90284c500760afc0048dfd1c021b6c1579221090e485402e89e709de4bd40fd81fd037e06f40db82f90716067414d835100260edc39f873d25e1121e00484e1009e116c2438933091b110c33c873d2449121e20f93b71276) (ReplayFast.packedGroup 6 0x11ac21853339f22029c81e5329a61251fc99993288d131a2422854c18f621ebc39654bf8f460d6a82bd0571f6a3d040598ff0a0af52fc8f980a720ad52fe05f80a520f952f61699180a9774744166919c9f3b3e74328900aa97352e473180c5209552e605980ad1d8952de3e8946d0ff625d44ef54b591161d724bed3bf12f94c6618b825f263152ce2398467249d4cce0599332a963136430284faa95f00f4a4b54ad85a20b3c7c844898f0612226edc90b13a1118e22f84629a7b31b4697cd2d1a5e118e23184671e0134be696926f08f63bd2696c45f08f211d477b4b7d8c92192c6ed49b796fa26dc696855b0aaa34d2696cd2f0ace34f24dbc56d136e158469654ab8daa136c48254a9834214d42f045cb8af6136449d45c58b8a12742e554a78fc21c0a2d8d2e70b6147260e391c9003a02629f1c16127c60572949c4cb252601f2a52c1871035015602a844096f715fc5bd4973918225caa51c13b0812085aa50c42f12e216aaa4fc4fb293b229c4a4549b86e60502a4cc4d1261506e60dc815ca92f12e421754958dae0aeaa49c04f0881524601a847105694aae26892aaa91f094412a86bf26ad523641a882f06e21d843e4548b8efe1ee2a44c45508b63c02a43c72504e61a32a42c06f0d5215d49b948638fb6178c43153478b2a057a3efd34707fd1f763ee87df0969520e1ed8822a9031a5c4da547fa61238d472f80bf1ccd0c0618081bf281951f626781930b8551de3c187bea8eb1f649e154738f0e169c3fd546f8416105217fc05d05fd51b63e88822a8cf1e1c1cc93aca8cb21541f787272649518e3c0856d02664df43de545d907e514e1e883faa8a31d843b285e30a8e0e04419544f8e4620d2a26c3cf07f5512e2a989b2a8871e042b6884324e21ef2690c06903e63a7a68dc5650f7931c63ce93d898df0374099470382b20f122ddc7030b76205a636cd1b18e231bc34b8c6c9a37346c352869f1a31346e690869b1a3550f61e7943590920e6c3de942fa7020feaa16c7db106550a62c484f109694536210914ca84b17fc27d4fc981723f22355c6ab110624e2a0dc2d70111505e30984faa817167437853fb8ca2467a9f9c5c30b9615e43f593dd920a266c37b49b9808626e2253c4a727ba17bc1f88830a7d7237c47c53cb85164f2c32b53e387d2262a3adc75b0a794f2e4b588daa4e34e041fc52278c460252910c0c30005486e0c98dfc812b13c404a5215892e4b9c2d4489b830606ec9fa487f858e086c03e887f1135481627981c1013147262799270934b24144a348d7859212f436b864b0dea08dc46b89a4a29b0d1c36a88e2a21b251c27d50c3901a170276cc4dd1db108de10d8236a0bb24d44a5505b8172000a7dfc9d500b626b215cc0cb05713b6626b84d909b6452c90e91c720b6486c700c1c125f137fe4a584fa935b4be417e93e108120a6c19b488f818639023fbc0b91dc11b9e05385f1815a3902001c0031db114de21186e682d713ac22740678b2a074a001d205135a000c8a680670fee17c4267922102d6443424e816502ea430c06681610772481401a84d1244e12dc36b8e012392223c8c9821b0ca20b2429b488f8fee019c0b280908be3019c0b287f726163efc44784ef0846019c001914d218605d49108167221a05943fb80830b1e1fdc03984b500ce0594008881b02c207142f8488f8006453403390c302ce44340ba92210b1e481401a81650fee485422d8dff0022010c0b0919307720304043888f239137fe033816501061fda45dc1c727d506563d088ba80cf3b6490287f70006453403384cf20ba37fc9104067832a1fdc9858066a447513c483505d8fee133c910849d032a4174033857f0af6443491181c727e94ee63f08c32a43f0b3c36a9465170506563fb8067032a48840c4910d0afe000c8a68ed9240a37fe6ff921ea5bf4b7c11b4957858a255a6ffc035098214442388dff12e210ba9dac3d305ed273627089cca70b180c0e4c1c901314bc62798098886b00fc3288434a4531b5c48248e3926a24f211dc4350a1a08ea45dc24d06ad229e36b893a8dcf13b437348a58dae0b1415b4893899e0634041429f8982145c0498971053d12261ca87ba857b06840a840e18c924e92033d0c3240a00f43fb8003229a3b6415e922100ce133c00880432326122406091c901c206342c78161010e0ee4447c2bf05b6489c26186510dae086c29bc2bb0453238c21840e19db2000c8a6848920ba430c902910d01c2013c90a89e70342487c005c0cb007a002a070d0c301963b64001914d09121fdc15e80670086464c00a800d2442133c82e8127240a00f420f8073045222ec4738537244613cc2c492f5096a0bac369821b056e21ec44788a500e208b407042298196224c453822910fd122676c89ad2409002e00588a3114a122496681508867130c21742bd9db2481486182bd135a024a15eced90006453406091c9240a430c28b84c120ba049c01e892d125623ac45492e701c60a7c06480050196488c88684f3038e1654a06939902c60bac91483b90db60af2033d05d1db2430c902803d083e1fdc001914d2442133c97884ef00ba0304041808525ea47240c682bf05b60b5c88692272326032c2618651043610cc473930310fe019c218531d8b8e170c3cd87dd0ef14bc63fb9221099e3b648619205007a)) (q (ReplayFast.packedGroup 6 0x1f2e3e58795164e12142b18b0e9e1b22dc7f58711168e00840078f2b16b63c3412b899f0f2e1d04a8c4f0d853a3c342428b0e9e5722dc7f58021001e15cc2ac856514062ce4593811b29da0cc412b4f0d8ade158c5ad8f2b164d39c62b9805f8f06017a5abc0731f2e0b247f847118e222d5c10582051456293c45b832515664ddc8118ae496af1c440eb8afd2a562acc1e6831b2a6229cc45b83971fd639c441c874110e221ac42f83ff16b62d7c5b1891b122e1df43e889c3277e1eec41286a90d3e2c3c5ab8483088e2ce42ec8561149e080c5014e7194e601cca998e71011a293c1018a0300d23c340538e549ce301cc03a8e711e8602e483f553395fa29cc0398021001e54cc5af884916b6267c9bf5533aa4a2b94a998a2b2a6b16f440b553384be0e5c18d83cd03ae0fdc48d88dd2046293c101885714062d8c034884305222d6c34a87910f89408e03b8075011a05248118e58aa630cc445b552b864e22da9e0d3c128d9408e03b807300ea3ca405c9022aa274b54730551180ee544a7d1c07305cd1c4645b8a95279e075c0398021001e54ac57e871114e6095498f8337072e080c1048a4f148628ac03d83f7122e242c9df95110b9a189ca988b6328e22d7c9cf8b5b108640441648fa2aa6323f4a328ae516be0524a96c7d527855446a888b6310be1c9ca94c3ef10695446a888ae50fb20efaa88c07707ce30cc3b787e105422d7c59c85d928e11c46a958a9500e601d41958ab30e22080c1048a4f2a5228aaa21c07b1e611c4657e83cd279e075c50183990e22293c1fb8917277e5444a218b5f2a5a2d8c47e952f85622b92a96c3cd00ee20fca3682b10e1a1c4c5728b5707d230cc13586b90eda1a32a21c39910d62dfc42b862b16b62d8c2db9443164d54462e685e70c4e17945b18b3928e22d7c5bf8b5b10861584a885471907e1c563e888248e232bf45018399079a4f3c0eb81a1021a023410781650e221c5431585cd036a233c48fc91f07ed1c5603a81910b722c9c82f90190a2a4162388c10d07320f342fd89e9107221c4435885f07fe2d6c5af8b63122e24643be87d1277e23244ba9443290620940d787fb0ff21c543888585098e51c2a95c335152a4f3c0398021001e01d412a931f231e081c100832d1456293c559952980f60234798531f952a280c0398021001e29cc12a8069263d4f3e18a8321063e2acc57e93cf14e5549e9c0805eaa4b01dc98b4823a77e208a578caf10261548e3de87fb12ea2702517c69f145d50d63be9434a2531f6441241a9835244a2a90c3a50f4209241ad551f8fb2175441240538f2e5462028c05100a62402a8ec3e308291f7e1cb87df0515546e1d48358aa330ea43e5551787521e5c1ab551580e6090c19882dea6db1e8c07c936c96471db43344a35946a2d442d38b22aa270f9c79b508380ee01cca8950338ede20c20d3d5152066069c8415515835a06948b75513832e08240ce80ef096212841d3835918e21e8c2e0551180e601d49478ffd014e421a598c16f1ed128d651a85a30b4a2cc251aca210b4228d2a87d30312793fae03980752a1e39247f580ad1e71543ea8780b9014e39a2a87d07701423c029e8c423084a534a42ec3af10ba4f429d1c1b7030a4e8c041801909320262a86c7950cd920ae41581c30be9542e13582a4aa130e1418252dd84364b72a83c4ad0e595416277805d13ce11340d085350bb9540e1c282a2a7f313cc0e093f8aa030e9c1aa471d80ba253c38e89af092a1c5a2e5c4bb0b9549b63608144a4ab495493694ff85fa0bfa4d2c9a509f51b7636e85f8a8430034a10540f935e1c6a4d8c4e1281e110a476c71911da26c2a7ec6390d1553ee09285fb042953e61d2835482ab01740aa471d89de253c4a389af1282177c2ed81a10a6a027c22882eb0cea1c72a7bc1ff13cd49a626d84d924d153d61ca834ea9e7136c25c809327a6505aa78c39d00d20a22a77c33b07aa2422a76c3a701ee0502a75c26129d318d4340546188e25182047c465009e14e40478440a9cf506437a54e5806a11b4a4b54e3899a12bc37e85c88887013c22154e1885e25c42d453b58132085402c805b252d4bb60918546a1871d8c2984c6f8d5e4bb24d9c1b713cd1d4e0e089e68a4b162431190c285774ed415d451d8a4a1d4c28e4363872631ba09bc113136504c609b8363026120863e8882080bf0e543de402f80be00baa6fc9cb0f7d537614594dba6e21efaa6bc4ff0a3d4a2e9f5834ea4bf1a949b94ef3a516497c78484691de54a2e94594d724c5497e238847724bd096e31a825aa9b30174277844ca9af11b42348f14a9ab0eb420a54d382361522a68c38106e2050aa67d361069d138e1f483c2804b009412b405589c60152845c56d0f021ef2837c5b70f362042822c5e707e220d281fd06f207e41143249046a0df41bc3268651211541be837864b20d905ae2a4816b0a8d53363d283a1021a2402a65c6cd090541f62a389b6a047408c0508e8c9cdf41f405c8e6ea19b433428a9230a99311dc2388465249d49bea64926f08da4942a64c45b08c24962072c5d301c9531e08989cea97f03dca5f54c588e2119492946fb887649ea17bc26305ed045608c811500551bce379848b0df536ce06280ad1b65530ea61846b08f235eaa61cd8708da3892a59cd2d29663baaa3fc4c30c92) (q (ReplayFast.packedGroup 6 0x11641a350838af6177283fc7a10cd1110e26b846108852e0e1678b82a0d74f4c27d429f82ea0a7a811c3ed06093f3633282549e570ed43e44ee7929213ea5adc5130b5508de22a92e480cb3b9c795915b20463f34032911b030a2d6c83581b72746004400680c982ba129404c4065a426019425c922a80cb01948ea80c52455019683f9083125a235490980352116467c064924b00ca1944164806d046d03268118fcd1e56456c90984d124364c34064508ba0463f34795915b2426010c04893e7031e032691f851721a1019683f9083125a2354492850d20463f34795915b242600d420f821b0ca20b2411b92e100ca0d1443d80c901964344020818f0209420e8118fcd1e56456c9098035000611b4062843123aa422c8688517247e133c90d89b92105422e8118fcd1e56456c909818f29320244841d3fb249541fe909803520fe10bc2389234a0ff408c7e69213006a107c492800308da03148ea9083233e41fc91f908b02ca37f4925865105921b5c9d2507f818a475483f906b20463f34795915b2426107c9f493f924360034923924b13aa1614a55924ca11741fc8358003018a475449592e7124a3cac8ad9213083e15fc2d584f70bfe241492386db09e607049cc924ca107408c7e68003018a475449592e7124a3cac8ad9213083e010c983809127ce492c0b2923f0dae15fc48284f70b5541fe056922aa08f13949115023817248aa7d1c0e900553cbe25a8f2d884a5022795c0c3245507160088015103607143f24b7781be2dda786c2dd0e1522ee0c488ba91af00cc46b4e5b8f2a1f12690c4210af6137c4824b638bce20ca233c4672299235e14288d69137165444d4b5fa5be10c25adc003015a3b9a4b4c12b12d12d1e2bd88ac81c3107c0704b3988ce0d1a593c20129a92c3e3e5936109112bf6066815a80c3108c030945e8993137c2644ae5823604fa144c7d105125172566c7d50ff52ace3c6834c952b01dc03994109507174c09b4a7380e601d47e180a720c129be3d180f7115529660779082949f1dfc3528a43873e1eea515c3a1211504c6034813094070f5ca8f49e980d604d2490c1e5289923f60878132910f1e0ca93487f80de0a423fcc25f051517de3c4834c89671e0c443428992421fe2028c6cb25f9007e45b801f0966128402885f70e161cfc14447cb8f060d2a144c00f00420954539807300ea0a2457e84cb15061c4699991928513003c010825514e601cc03a83f3066e000c144946526662d8c54188432a2e2d6a2fbc01f0bee2d7c39f873d0e660ccc57e871105130a240014711907e21245b18b5b0f8a1f343b08371106117de382801e89970e8c184c79d06ad0b9e43483af25b50a26039807503a341ac0538fcc815302e4a894051803e12cc25083310e162a541958ab300ee4c5ca97401f8612007c0e88afd00a207940f98a4f1406045c2fb4051851202a4184801f00a20cc40398021001e09641738f748953023481642e78042003c54a825909510a26184801f03a22bf4797831b15660144a958021001e2a5412c93cf231d02a6113807301520b9c54a40a9861202a20e8c0510042003c0e88a9504b21f2c054c2c7059201cc03a8f0d1ca202a47a041d1865e22da028c07500a22bf499a937715662b94a8a82b115290696077813e80a301dc0399515152a01440f981ed140628ac085c0ef032d01460398f790596455a00fc30900ee01cc0d2871115fa007c5278a4303ca014408580d5032e28ac7bc816d21d9042e0d2871115fa042c5af81e514e60e5c191807300ea0b9c11381d115ca23f4a888b63156620fc12f808d07fe246c46e8a6f051107460f28077161e43b484e814901de28aa085c1e500ee54945728b0f18e24d9c5154051861206940398021001e4dfa01cc0d50279007e18481a50e222bf403b807503a200e457288fd07d22d8c0e583d1022e007a01cc309034a1c4457e81d114b20f2c00f81170285007e03981a50042003c12b8acd067229cc3888afd072e0c8c4f4801f00ea280c0f980691c760fdc74d8d711d52396c2658039123601444598b27025e39d408580fd02ca21fa593c03901b2035c43f41d194b201cc5878117027e03bc51581ed03a24b547bc4b0f94e63484501471194e601dc0398021001e01d47d1822704ae4ddc1728ae5061e0c9419d8ab304be0f4c3888a4f278e0f8c0e58b390212045c3d58a03073a4b3ca784711811a07440ef81e703b62c9c50141d180ea40b20d2ca7300ee0084007807504aa4c7c58781a503a2293a0d2ca9500ee01cc03a8b470e223dd479681a51ebd2d1e54a8a83058e3c340f381db164f2d1c51580ef27152c3e54a93cf001e008412a918f263e2bf419b8b0f164e293c0f282c71e1b01cc5abc2c91f112c9e03b807528452c3e54a800f004209543e5c07300ea1c447ba8f2d01622d5a388c0750952028c165904689530b2c89b43099e1a0c245ad84a9076a0ecc98f44a986122d6c7868a95116e3fac3888b47002e12a43e58b27053a1b3c35e8b0f089e46e2593ca95002e12a453986c90d6a2c3c227931286133c3454a8feb0e222d1c0398021001e01d42b985590aca280c59c8b27023653b412c8f2b14e62a0c1844f2b8e222d1c7868feb0ae6280c2ac8b390aca2c9c54a807300ea4aec0788a2b00f6000c2f8c5f11e613c360398f0d05cd) (ReplayFast.packedGroup 6 0x12e420f88a51e22511c77348a5a7320bac25c86d7058a00042bc857f138a3a3c74c860d28aa506427d4001858a1b5c25c841f114e2414a3489491336249400084fb1f6e5502129d3e91db900969f493a30972107c902802509b2094ca23949c84a73c3cab58e90804b13d497a82eb013206f40d0920527d24e8c04d83011d2636146c18f1912ae3c7c16288b90f86094c4528e810c7e063c450835100495276a4e94249dcf229c3068ee6aadb136c26c8eff0ea63c8a7dccfb909b63c8aa1ecebd2a563c8a7dcc4b9083e3c8c7498f190daa0bbc2bf9531058a51a4492894727ba000427d8fb78b42525a6ffc5fb1bfd3c7e8118ebc92af255c78f4fb585de1b6c10d94689e9712e44b7c64d058250f249cc93908da11a47244939aa9e25bc49c84d709b23ea43a98fb0927325bc71f8fad1f6a553c49c8fb11e9639547d74f4b92de3eb4aa78fb51c7e24e47d884b929623ed449c8fb10972107c4a493b729223d2c4938f610b0a229a49cc4b912723ebc306906b249524e60e084f3288a18942c485350bea20747dc8fb71272524c3a98fa8927324e44d7944105d64e627dcc1c109e618942c485f5288a14d425c956d1f72186427d89471262524c7d48727255155b60e08922aad31b5c2c29515aa1e4b924b7c0c512dd357e4c3865692df553c7288e4912de392c6af8e3d0dae54524b7c4b9083e18342888e551c9a481402e8e4509ae13ec4a48947276e25bc98f8e37113624142bf8e389cab144430684b9083e52c44a4896f0b95357e7248d5b1abe12e4ab48019008e016402d805d1c8a135cab68933126a4edc4a5931f296213ec71b8e4d0c32064427985891caa20ac450556d899211047268535288955a672484b9083e55a471b89271c724814726956b89b252c42c2949caad312e498f9303129652c49028e4ca84b1364a12556790b24c92ab2c1b72949558e4a594b0aac341ac049555f94de0d643ce85c4aabb099c152555b87c2104aaa7d54f00054c162618431260a1be2aacc04f0991555e02e9548aaab1b54270893aaaa71304925555190ee105a723d54f1c8d553636a86510592453249fc5ff0af6527a2c3c587127d552eaa6954aaa9f552ca9f954d818644e2aa5d53f1d8516c62d8892aaa931134342c4510d0a1212a9fc0c52a7d551e28b851522d955168ba8093214d550e242844eaa831b5c16286f6aa7f031c74f553d8daa1bda4b7c495276e25bc21686eb0b5154ee4ca89c6aa7325ec4c889bcaa6f108c23e55338cea207439648a38196059c45155318afe4b82a97c60d0afe51d6a3a84faaa571b54a8a5527928e52c2a92c529020554261c09508a5a724b44d186f2914b1b5c969914d1336000497788a496bf19445af551f87c61042a8cc651297925de4538976aa2b00fc32882cf2299544e3dd9371051d544619e834104ad53d612194f8a6c34d848cf4577807a14542bb52d7807e08aa02bc05725ad53b617594c4a9d7045c1c554e3a82e251aa64d2e5125a23aca62c6d7059251ea4abc6490dae0b144ab8001229952fe9e992e4a97b1b548a654afa9624f4c98f495792ae5004452460b89b2182c27d54ab87ce0c12a2fc4ef28bd4e9627981c7274a058a969c2c525a55226923923f1de94f7636a93dca8ef161490f5023859e1b5c811521f883e487aa3ad2e1128d094e14b8252a047408ca00947aa8e33c2c238928c9e0b3c1423892869c8f391c7bf80c11f55408e32882cf0de93c1e4f3902305fd3bf677e8f0708b211cc77a4f07a4e6116c7834efd88da11ac22a8efca8df250c4cd48818b1e22022cfc24f0b3d25b6008896ca6ef0a6c1a88012913b067c9bb819a8b5b131401d81710b5a227403e41c980b207222d6c57f02e216b2a31c7af0f6607042fc482990520e1402d8602a8c301744f381bd0c05517e3d887b300ba1142a2ed11902e248f2a2dc4cd29c61c2aa2cd15102f242724c5c4db1037186427d421d836e249c2c781871036057c00c80d128b20f0c4c5821ca8b30bec0df8096a88f15fc2bd8e929173024c45c8b7aa547136c26c92a29dff136c26b8efe9df7135c26c8efaa87b086c5af43bd84360ef2a1dc4db09f5508e2709492a82f1364780c585120911be780847108de3c1a780d28908e63c02456c57b0db622b2a04c04f068d4fee26d84d725014f3e27981c701314f1e0c381b710364e9600c8098a73313cc0e0940ca71700540148250a6ff15242fc5377819a058a9b3c7a106ad1f0e9f087c2a69f1ecc091838aa66b250c4a3533389ca511a98fc515295d4c6608b8602a627045c09f4b5f807e2d7a144c83f05114bf61cb9318890f00d424348a3807a228a047c4df011d4b8625e94aaa5bf0e84a31526f8efa50f2926c4db282d002e0b3800a961f0e545874a3582ca28d2415c6271055492e01a9460a48f5324937523f88ae522223dc47b298948d616894bca4570e8ca374d1b8f02346a073c03301cd2e0e2618b82a42700f4a2c49d38672274a593c3e3164d2a0e2a78a828f970e543e551d587a251c2894c3d7225146e634d94eaa33f1e0ca7a468989da1a222ddc86b0b7510d62618434a3270e54a3b518f87ae51d2180c4f50601456e0dd945a82a705bc0a949bd8d3626f28a6c4c3287610c2433c867273d446e1d394bea1a3046c9d8411f8f66047a845c793269d234e4698012868f))))) (q (q (q (ReplayFast.packedGroup 6 0x325c78f4c319d821944972892d124a4c0c4d188eb1262252c6188ca71e4218247514f219e1649dcaac928c9e3f1b5c01d914d0ca23b02653d29501723c8a64bc2cb107237ac01d94bd0c7e19446538c971e373c1c78d4c9788fe20e46528c97103e32a4a46882f106a1b443b68ebd86fe1a4a653c03b297a194436a88391bd613143a989e705fe06fc1758835194a207c9998ca913520cb436493cd193a330c424953c994b46dc05c8ebc992f20e419a8051192e3294421884919524e546534f1d8c1213ea783c6251e0d3c6e75d80b923693b068dd80b91d813c5678d84c5083e3c5405c955921fa24cc2c295549e3702e48db4f15817246b2783d205288a07042c484f3273201642a485f505f640ca780d34b26a93be675c84571d693b3e2728ece9de71fd4a9e4ee7a6ae095a769c7a111553b3e3fa86d5098a107c300857b168e48544cd84291d9d3626a3c80929b0f36246c3838a9da315b43df4ecf8daa1bc2764c6510c92466a751c6f5092213ea74cc57b1dbd3a564cf82569d27194496992e48ce719cc72e4e8d842e045c1094e8b8daa4e9a743c6d52876502c9704e559bde41dc22b90729bdf11a422a907489cf139ca244deba5aa37aa6f6c6d7260937ae82d8e60889b01742264de99e1e115c77c4d85a1461444852482b8f4e1ea438b40018006000405c882b1d8530c6a769398905720ac00149c5816a3b224bec1910b8925de26f8f008db302ec7514223884e088c01545838db2160c48249738f3219c24b8c82512fa18722d5c4db0b55255605c80bd1d3924fe099895529ad24e61d1838a905702fc0004719a24611c474646dd8b0a411a2d4c05d09de113c15ac2ff04e63c1a064c0c9274500060008002829700f415a412b825605bc0714001aa9e24e4000846d08d23b2c22a846908da12e42d4814b0dba010c0648ef31d1e55b478b8f1128ee3ae236ec46d08d211540a585a908a612e420f93a31de63bdc747956d1e2e3c4402e84ef05fe113c2c286d505d619d491145dd804a25cc5bd45ab8daa1c622d4c45508d611a423684531e26055477b414b8ea63bda000d54f127212e420f8001006a3a1c06285a90296003402180c9240a25c426c85ab0bba033c74a8e928bbb0afc2ee91092a3243d22eec6d709b212e420f8f012a4d16ae20f910323f246242c286d52a29052e74380c50b5212e420f93a327d236149f493a31d0e03142d484b9083e13cc0e08753240a07249cc801900b60bac2d5814b24961834981894b09f6136c26b91ea8297107c25c82eb0b5611fc01a91fd1bde44146f693fb0daa052c986818f093a020415f914d0ca2462c450882b0e9116ae88191f923ea478c2bf84db0daa54c4aaa8947126626a427d94930e3617ec9ef45a9806a12e420f84f50b52003402180410192481404c92f503420bac36e84d90b5618142ee908d2ad242b22eed4910aee24b429a853911d65524a6291848b57440c8c485ab217916a625c85a9239e136449f86051caa4fa49d1809b060213d420f8def220a37b42c287c3138a15dc85f818f26c6094c0d089770bb915de0958576938b13d429a85392aae479249fd3e923ea15ec2ff84d9127d16a69f484b903821d4c23f8de91862492c288860d12564c0c973894b1bd64c3424e89c50b5137ae25c852b1a0e189c2d4c4fb091e135c2d487f523d930c69f493a301360c0427a84b91bde44146f691e50f86135c36b8e8b029700d420f852b217e14540959491019630c4492892b120a22a40a580e29bd313d40e4875303824fa49d1809b060212e420f91f51bd237ac88191e3071615fc26b86d7127a4c0c04990bd1d17063c9b182529d0f03148e84971883e46348ff910725ca194436a8925229a54c415f80cf23f52296049897100490af615e89e68193003400881b7030a032236ed4c9231916ae2c282c9043d164636b914c84a7026400c80fd0746083a012c57f0a2e05bc2d54001aa9e24e425c841f004a1644ab680011da63b2c129800d0086481475788a51d9d094e9d193e91d0e54bc7664001804a164425c8001001a010c0209205287a094ca588949276e4b9498f8e7684a73c5ca958eb88003164401284b9083e4e8c9f4825300023ee4a128e55128e3a3ca988f1680034e8cab684f303821d4c9029399008e016c17584b9083e0c141f780010af215fc4158e971d1e3a2c74c86dd1315094e9f493a30b22009425c841f1e3a3c3c74886d51da2094c78c4ed1a7d21644012956d0972107c27981c10ea648140e493991df2011c02d830506e20fbc1f086dd09f617ec10a85f5093a4c3a36ec949128e229c49885790db936167498d851d2b12e420f94251caa251c881953123f136168fb910723fe1834a988d849d2747d48fd92a3220a47f4302858528e9361626d910c8b23009425c8f252ada3c542c8800d0082481474194af1e41164625c841f27464fa474a8f1b0afe16424abd3d3292d164630686db1349009627a80251da21644006804325ea3abc17594c88b233b2c9d193e91d0e3b342bf860d0b22017476384d7127f12e420f949e8b23481472a8ece804b13d425c8ee3004a0034021920501324bd40db82eb0b223c7a452d4bf2961164625c841f0dae408c75c8e8504a7538ca5840258972107c9f48025008e01742c88253127e3c3c77c94b120ba1322129d3a304a6) (ReplayFast.packedGroup 6 0x115475d44678006048402b913308c23a5c8a443478976172c4a494248243000c1a392211cf2000c22a84b909c216b409092211db90486001812108ba118422a8eec8243000c09084b9068f030c76a4121a44239e49108ed5024248840a584cf068e021c16d8ee2868f052c910818d1d12228c76d4121a442052c02b80031daa04844a493b725ca4c7c75c4121899e182c09082bf010a003476f84f325ea0baca648eb082433aec75840578006052c98389b9093212dc24e84cf0c361c5c090805708aa11847504121a13e42a473a8f1b214d015e02b917722ce3aa4090917c80af108449b83471d4e3a846b88d6f0c92015c049892d124a268c74343478daa10841a391650cf21aac4d8893308ce0bac2e58f06868f108478d9545124a24c4a9888ad284643cc29a8346926f45d47528f1b22c11c5e30d909d0296186c4dc84cf00061c5c7528ea108aa53cc3a08eac8e2f000c0a5861b0e2e452423089b9099e127425b84990122024c49293031262252ca1194250a6a06641a3c34722a51c5e0a5861b1372133c8a8461b829626e4267849d096e126498380030c36030c27084211cf63a0c73f84550daa185427d8949128e172c49895311d0239cc1a393cf0a6a011c220461b8006030ca1b814b0006030c27089b9099e12dc76a8edd0b5b1854ab04121812604843554347838e0d1c9d24519874e557a1a3c04d0bf1052e0018f050b5a39bc0a58e3b1c6e11547278d5d1ab212e402b861b2875015e36d8679007a115425c84e1084225244a78947276e27344d78931292e10c498f85010e2e0d1c49b85190c821f5c2eb80568297030c22a84b91f0e502449993b7029539be2d68f051cde38ec71b845509723c8c4a493b7263e3922791c4e109f6186e30d8e489cdf030c78285ad08aa1c3425c8e6e9e4313cc9c24f059e0a390c0618f7b1e0b02f405c8ea09cdf1d0473745ad817a16b2779c4bd249a50647794b3988c23c14aac46ab809e2ce222dc45b0c9a19e414286ab28113c7e7e095591f89119e02784e108cd3bce2638ef29e374acc0909408838b133c03a88930b1e06340e24f078afe458c783940c9e2b0e7c1454f07838e43ba476c2c90dae192ca7384fa8c1712f430543bd8db623b41de4f05926a558a767c2c905963e4a760ca8504622a5a2a5c11b0a95072627981c89d7700fca8c4e97807e5532114c03f04520ef20a5cf4702963e02737cf8b1e8e3e043038f8c9bdb507ca3d4de989b613648034cb99972313c34f8cba9b0b05b48884d21858e466a2d9c5b30e15329e2078629042d05ce0b98177218d329621795471b09325e28a914e98630f0c0b14b478bca151a4d5c76926890a6e165829a9317058c0ce49899d1205b473c48a9a22e05c491d406780ce058214dc2c723390a5614d82950715038e049892b25ce22a428b88b9019600940d094fb01c5254605380a32141226605380a322d521462d88851113124e6163913690a3029c4284673858e19ca44cc5b11cdd21460508f089057267c3e4879304ad1fde19e834104a11f7e98c80988e3345448a58d2122a51b7696d87c90f2a1722327c0452a22006c02c92828c870cf449c45e1843652522d8c003017a01f42d6c0b91d3d16060e38e88898b02e499e446f814e397203ec58100fa1314237407d8b5a1ce403e45ad992e0b2c2c080030daa00ec07087f68b074f1c24c821c80fb01f4032458180fa1d04032447187a21f7a03ec00300fa131416580b900fa00ec36b8470898b11ac234846d1e2511c60708ee08693116c6c04155873e537203ec07d069237ac2388ecf0b22114c0aa864288e316443a9858280fb1cdc1a482cb00fa131423f87f50b3220e437484710c56329c30088171a2911c61a482cb08e21fd46f5803b131618fc6f644c58fea37ac3a989e705fe06dc17e8ca70c0216b474b80b9224d01f6165847100761c3403e94bc88e30d246f58471098a1cdc3fa8e931d8113163fa803b098a107c36a94bd2a7a1944949899b134605940b88b47129e3294926898921f911c61a482d308e246cc05c8eb888e31fd401d84c50c1e1444219807b0b6111366f4847108b649e21a4c34908a637ac22681550b2111361a48453107237ac262841f0b02160c2c88643103e13bc4f382ff00ba113422786d509ca06840db82eb0a6a19d499986dd13561c644bc86090bc1190ea38846908da3c5a2c8d23f248e52242348ef68b073c14234846d1e2116063a992471e0e37a21a4c737059600ec1a4859080fb000c36a8deb0c7e262c26284db017201f476f847f103e3c7417f894f05d6503a1a4c349192d15de36b9406869337ac2bb82cb0c7e262c618847f1306000c03ec6d50c86193c31f829d044e20e401d84c5083e02e476f881f1e3a18244a4894f128e22649db893b135e25442c1807d0866160441587170cea1b443da899f291a214466d8c75072e0ce406f94b5069130c66f584c505fe0bac6188c97a0b63b92618c0030daa136c05c8edf1e3a4cd4999498b853a48149cc8327284115de39b85768c0f262c9e9814a8aef0b2c6f584c5192e15dc78f8c308aef20e46f5803b098a1b54a5e86511e3e3c6c4c18ca51d7646d48d98eb7235a181c78a8539124e15dc8594ebb898a107c30480b909f63ae475d8949128e4edc45f814b1d0a249c73b4f1f9bd60c9c17f4c978596)) (q (ReplayFast.packedGroup 6 0x1fd49164c1d8f064cc424445fd8b9a17f473a4c1b983632bc60e85d9196d306e6588c1b0ba2308a658c5d30baa32c2884c51305360b247c84ead8a2652b48518fa48bbb13042ee49dd899a277238bc3991d5911d638b8474855b075c1564e8188d23a024bbc42112ed00962608024a20b12f4a9e48a58982229236cc0bf0db1255605f8954a1eb12eca1250cd83fa547a6fcd45f1bf1273621089cca1931894884506785824b72790c3af1e410d0698383409d4b1e3c752506388d24c7a7e4c4f328c53b8e26092129dbf048c87a4dcf992e373a716cd6f1c591f9603b87e4843f00f410f471d89ca1c725adc0772391225e257931c88cb1194aac451380063b7c907412b8a262d6c44b812a96b712ec3068b5a9dbf3b8c7e48ee31dbe030c056915720ce418c88292490db6433449290c8a20b38044ea84b7001a17fc9f4923aa19b418c27b8ee3015a419c0619104a0c73b8c76f80ad20ce030c8ab9063222e11b425c841f21922494981894b221a492426d86db2199443670084b709b213ea884c58928f944168ab9063222e12e420f90cda82e241425b857f27f248ea864d2311dc65394aa990cd283a48ea831cee320c6030c8ab50639dc6032405690669f8b174c25b4edfa3a2382e00180010166419a704c61300c912de76f800320c612dc88649ad831e024225bc0032212490c25b92450136000c7058e09241600047e287372482235c0619199135a454a7e2c6d7006a000c23682bf01c21cdc92044b78006448c92184b7057e416c7e2920b08da000475d82d7233112de00191052246490c36a800309b612dc267920b246e107c23680c322a603248898d892192458e0c78b88a247000c884c4d12209418e76f800320c6441605c8fc4a0c7442488291cf1dbe000c95582db001a010404390c92416107c25c846d2246491426d916320c61b6c06191530192064c8898d89246d458e76f9127815a000a891c00313aa44360569062a213490c88291cf1dbe000c05c8fc51372466446b82c924821cdc922920b220f11b475d51059dbe440e0628002a1871dcc86150fd8a1a4fca637c72518dd267637f899ca1eb17942b850f38fea0192877c33d074a4f8280dc0a5203542f64cf80fca1671c9c1f78830a14f0e4475350a3a46a52ea850ce1106090b46168920ea0ef41dc7ea85131e9d41de28a85111ead41d61959414a08f0f841f68214a0670fb41854f9f87da4d3a7ced1db23ea145c85e4f9386520eacaad42d39f3e3e72168c2d305a2460a167d20f1f4e0b3c7c950239f3e483c3258f929f3f19243268f9e9f730cacaae47298e5209cc30549dd901a27727dbc8310a4b13342924fb585823ed2792c10d0aea53bca6f4f23869a05f446288fa9e4321cc35f87c69e2703648cf4f0784de00aa782c849161d3ab60f0944c9d4f0d2c9f5828e9d4b0e4c06e834e9d331ea431a9538859b471416691909b8305c46e04e97a38a3a1e7dd80a520b13a0e5c08e3c9d0312e4a574e59814a02dc72c4119822e046404c4e7b9f863d340b78f629ceb39d494d85ff251d19ce00180a70ce539d63008609250939ce2fe929d250e184c94c4e6f870a526a491cfc70f6e3f0204ac589012a4ecc4914e11a5ea0fb404c4df989de51826f0c043283537263ca87c89b7f0f7c3f44dbd89464bd26b7cd6f017235da6b8c05d09de113a66eccdd056226c26b7cd951ade02b46bb4d6f992e1ddc7088d6f1be612e46bb846d1b9236f46b88dbe9b93325c06481851bfa36ca6b8d3071bb2032c1bd837906de0df410d8db51c0a145c45c84870342279c6fc4d6f992e486c6f080c51aed1dde020941d031e0d0e3b38777067a0d0c29481049acf151caa4496f850225ba6aec4d12619356601a803d1acd1b7e36f84cd28510d063ba876706820cf416b80430fee19a412c4c979aee030c6e447f785ae010c14e87f6926f0a7412b41118222524a49ac9351af6118470a493588da4cea45dc4cd0091228e2ca93a48d771aec22847198f122b3223bc47908ee3fda38bc46d0e2d11d638c846908ea3bc238cceed08d63c4a38bc47908ee498231dce991db9186e2b885c88c1718ec3464603817a39122e5d3eb0695015e15680571d3d16b630684fa80af16b402b80412556507415684e10842000c23085cb0c0645f48b391770d5612e436d8933126a4edc49d894b29ca166c27d4603a2aa3c6c8a445cb8b5a015c02092ab055a455c0018461055a172c8a48e972265172e00184bd08c216b402b80412556507415684210e1a02444dc82d70312126424e849f22a23734301863f229243b401a85cb0861180e14e87f700ea4ddc009896d28420954301835301f2088c04c822107024d3c79b87410a16205c7908779106a1fa22d6c2ad0b5a3a7a2e5d531124916b6156800308cf02e47bc42ad8296015c910800300824aac77184e1084250dc25e82ad0c2a13ec4a395311d1222b445d8ede855b507476e418d817a39020a5c003017a48847204121855a53f420d825480af048474f8121213a04848a480570296048423385ad031a066404384d122ad063602b86db000612e40a5812108ce16b4230843722ae45442688093010a249400693cf0e31015e0a5800300ae04842339133043612e42d684cf010e063487680cb192e121a2d6c2db22ad119e09080570006119c74d82c91d42) (q (ReplayFast.packedGroup 6 0x34f2092d50101e603bc1d393672a2e03a453784cb06ae224410c826f066602041bf876118d604941998177041a25f42078065000619cc3098619245919ce62686a5196905de199869529aa21dc39f85c50a26192c3b691971f2205dc5ad4125865a442439981250e7e5352092c125041a08044be840f012e0194418867311e23224352869b1aad23c60328695199a23c43db869718aa48b2478c8f1107a322a666c69b045e31548cb46738ce632fe604869b175519ce34a867298f72f4c5eb884117b531ae196833302860834100840f012e32e434a806522121ccc41886731aaa354c41e8d428ce719cc491406780ce056a137c26f18d5224619a84230d2a12046978891162131e61d3833d084600bc47e4c738b4e16945924c6b84ea23f2634c0b11fdd31562d385a51a65314e2e28c5318aa1a8434f8be5199a34a46848d131a4e16941ed87130f0e52da62acc6918aa348a634c6a9197e30246a384f900f607bc7bf4c5597c6344465185a503de01ec7c14c5398a631545d48c511f4a31e262ac69d18aa31ac5d08c7318ea31a41ed87130b461df4a5b4c5398a62eac63d8fa580f607bc7bc40cd87be3e944cc80cc9f4b3e949ec50259b2e381c0bb8dcc819b40941ef80cd27ea3cda066c4a5095612740664bf787be0f0a5c8cb9117ee2fd42ec8bfe97ef17542e98bf697232e4c5c885d1173543c60509060a173016c17c8096a093417c0568edaa04b0e9c1ef83591f4b1d841e14f3b9f5e02cc79d4fa380b6025a761c4470a91359e05b8edc96b72edc5de85a1176924ee2cf936692573f0490385b10a2523f60798fa2843309a410c488f8fb24efc1779482890f12f4a3a4025a38a121c8e680031d8611b447e9139204a3e940128093111e42e48c0818f244a000449d402596b612dc24391cd000617fc76188fd227224ac97380ad2092032400091011aba009485c488f9d86000c2368487239a23f489c809325ca3c7c85c44878006121ca1f9048890f40947d288fd22724f9c0219181019e0afc00a800d090e471c0c9841f16b612dc76189e705fe13bc06481bd05d644042c280030002136425c846d111e162c10d94690db6359c8e95025a0b63b0a78fd30d09a2144a5add1c51d8623f489c8003090e02b48e38753209124ee0569048806f15ec2ff8036920f11a400148fda4423b0a456c7270609223e266807513ba12d403286d30c12269201bc179097e00dc22a85172941121e7618003097222b405c80ad1f4a412400080c9260e357488091812172032c44791cd0a2e086c243488f9d86000c05c888f1f4922b6aa58002911f507485c8ec32396000c0619063015a44e4492904912624fe423284b68b57000c2d586f19f76182e05c8ed48b57000c2d58d2d0c1616c444786f128fe249449886e71c823cc43558fcb1c023c7a378c5b1006a3902216c907134a24144d189250de21684216488f800616c44478f788c2b3de40588f308c17480c2d88fbc8b5748342d88fc68b03090c65b44978ac223f215bc3b10d9a0cac155421984ca00aa0abc41f098222b20a8c2670615002e03a84f525c5001603a81510a261344955800d002a275476a8ee5083e1b6c0019025097200142bc800b02ae015c76b84ef05fe35c425a82f90e7a182a0abc003204a054428992ab1daa107c00689d51dca1b6c25c80052436481431d400b800640940a8851325563b5420f800d13aa3b9436d84b9000a11fc005921b0ea618ea005c1510a26134423f84ef08a6000c81292ab1daa107c00689d51dca1b6c25c8005008239e416d80871d3e002c31d8b5b0331002e4f381a109de0714744800b1db505460ab8ed702a23b520abc003097a409436b89e705fe0bac76a841f000a055c2348eda82af068425e90250dae532475880911372055c0b284cf128e3b7431d94390b0105460a893031296130c36b84210006409422a800502ae3ac4164803f0ca245320abd025012226e42678edd09f615fc30a8e89030a3a7a0a8c4c30dae1084001902508aa08dc0028eb1012226e42678edd012615fc73c81891d11001648289250006001476b81511d6226e42678ed51dba11544d2860d1db5054676b81510a26000c11b8ed482a3000c955800d0082275473c8ed51dca115402b809324363b72002c497117a241c4758905124a01d4211805d13ce0bfc1758ed5000a054475882c90a264aac0208e7920c63b6a0a8c2ff05d63b5402e89d51dca2414492893b135202444dc9307099e144c76e85ab0cea35c422989a50126185473c818f1d3d00160d0947b056e3ac400282190122010c015816502ae0544744502589b6135c77294ff1dad06a60598e60834f069c87881a92049445e3c1848922274b0c4e0476d8eda45526fdc5e51bf518f63b0863c9e5f045c5e7c5e7039d203e3b691370c9a459a3b6c6490c9644d231ec76d0ce111ee77e926108f63bc2112c26f0c7a08923f2c6a70b2f08c48cd40cd9e6e0f0c06685970fc9201e1bf837105451bf640386fd101e3cba095c0cb0afe00c40954b778b0a023a5b9cb7301b62dda5b9cb7301ba2f3a886c6d72a1d2d7e2618b5e9bb7376c9e14f9f8d4a08c47824e7584be0c640368290996f0e9418447fd84ce3e7a359c7fd0e9e2002200c6b5290d0ff6359848c86bf10041af83fc996315bca1a4caf871e4d34a294c238a26) (ReplayFast.packedGroup 6 0x1d04593896d05360cb45378405125250342624923874e248a4b6cafd02b625b4a8048a981220204079950085370e9c0668741164e2a5430886c10e6e1cf414c83332822296420180f30c862a84229829b00ca3f0c28980031f964424779429b91520a6ca2e845300ca29cc77980029543088412a4a9582ca1d7c1ab835901222bf4548cd971b82381a534c49b0956170a14cc33302ca033453783a7067a0a7465b950106ae1a34079875f0b8a0204534829894e7381476e90b921e1296673d908f02f305e46c2416d81224c2ca80407780ee01cc863911102da3f0a51ac4b1094201dc039807502ca29bc52c85c92822083451a8deb1f8529661d38a6f0c2212c4250807700e61a340b285c32822103c40b897d8e7a1212308c61114b212c425080cd14de0ccc1968a73041a103c2e1897d15222b82539c61100e601d4262497d800601943098a7282ab097c0aa46e784be3c541cf878129b51a1e7c580571ef9184630893d9074e0d5c048832d001e002420182010c2a1cf400185130dce1a1c6cb8f311f46190a343c0b900fa3b5230acfc71c1e3b84050864321724192262c003098a1852308c77b0f2e1e844be80a301e60ccc077808114de0d4c0748335065a003c06686111f8e48e43438b270402019c39f82ff0b56144a343d19b061e2bf488a8171152a348458a46118ebe1e5c3d080a306661d843b28335074e1d0439e87370da2050c0018065164e03cc0778081041a100c321883112561a1c13790b90c32534c3088a2892fb0e9c4be8a6f0f3a0e9c0778aa0962b2ed45dd8baf173a15a49c74aa18d1a171209bc5d9026d2a6e1698fd6952b2e845f0822f176525f695b89238a32083409f4673a7da144a0e5cbdd17ce16845ef4121a6e23c52007c69500a6003a033c3e300cd003e34a8485001d005e2078008801f101400b800f0f424f6404880cd065a0ccc0e5833514de19cc40e8121124620e4207886d18a523c654d869d0d522ea2090ca95002e1a5400786390f620e9c3d08359049e09041998121039519ce00b800f0f424f6404883a706b2093c12080cd065a0ccc0e583350d2a23c43d88639162a19cc090c143081e2a8463c897d02412a867f587b700c919ce1bf83e5154219ca58ac7b104ea190c54ac40329a123c647888611247248c34e86a918b231441588c6092472a544918a9b97421a7c5f14a9598961a7c65149238d2a019403d892291e323c46678ce1056232a2478c69d0d52321a448c5c90c65142e28587e90ef1106e37f8668880b0834004400f819a005c196833303960cd40078a6f067a028c07980ef04aa0244110869111221014106887729a25352202c33311e2210420d8bd519ca324c202856500f63ff220dc8410d2a1f6454a8ba7178e2fb41cf869f0f0215943de8c01137e106c9df870d29052a560328405881e101443685c5204923c66598cf30562334a448ccd919fe0ac465e46918f5e0f94321467381d2088c47e84230d1d17ce225806325961a420e5c32d0395167e1f087b104e6190a0e5c00f002e1a540668a6f074e05dc04883330be61e840e58c9517ae01ec5eb8ce70d1a19cc4488cf683970e9c0668017001e05dc19985f30f420d6407480910d2a29bc4788a9b177632b46478a9d0b3e1a343398cb50b4629a454a805b162a0804033c06703952c565dd8afd183e05240469026952b1e841ac8bbb1c0a29a61f1840315fa50424bec7330cd123c61d380cd002e003c0bb83330be61e84048869514de0ac45e4807b19a22f24346867319aa22462d18fc28edb2f945d586a1181119ce33985c48d1b08340a1467390da4da437f8b228be733f466b82b11975069610381a4801f0cd4007417781de4ada092c5f3172212da007c009002e100c007863f074e0ccc0928177028118462f98003096e1b9ca218c1a844b2e843528be482ef508434a80f304aa088432187b30f6211440bb4125802e0ccca1084030d2a128c05188fd090a088432187b101a7184463640a3874e0502010c3590eca034a007c63f002e003c010833304a9005e53783a7067a54049b383572a2e132c077875f0146005c01084a10962007c2e48225066a049454a832d080609dc9b1422594de132c05184a12a0203bc25885c9074e4d9c00f83570eca545c19a80ef14de049454a820d1fd629a435286a7169a2cb458a854f1d862cfa092ca310d4a2842051c3a706ae1d8c3af950101de03a407984cb2a2e4d9c34a80cd067a0494321840507c60f941f0815b01460afc11286730d1a1ccc04091088ce70afc04086730eda35346a78d51101f20ec032476d8eda1a7c62f82b118ad1db667e82b119ad19ce03286730d361a5c5d58c63182e01ec0a48f628ce719cc3528c851076321a339cc09190601ec1178f908c23184434c86a70d46320a308c6110d3a1a84640461198fe1aa46a64225874e1a5415440a3874e1a54154950101de03a41f1815b08060f841d383570ec603cc265951726ce1a5453786110d1e1a34954842301de03cc19987330102089447e844b014632ec62786a91941028e34a9023101e028c81f461188061a5419980811972224430885130c961db47c8816921ed1846a2d93ff0c663f047e18f790c2219ca448cbbb0d2e2ee2092c3a706ae1d7ca8080e901e6545c9b3833d06fe224410c826f024a00bc34a81778906)))) (q (q (ReplayFast.packedGroup 6 0x11240924445888a1202285c3a70f420d649b3824114de088a258ca31145e2842225c4a32a0d111e3d0833d25fe18e424684230896111c38f893b0962142a4bec00f00121a54068817702160eec14c83e3032e1db497f92a9265123c634a9310858b003c004869501a205dc08583bb10da0b1437f874c858b1a541d382ab13421214112400985320e0c19e82c5252e0022447c88f0db2255489e488f9eee38ec0628f7e858b003c162888f01a205dc08583bb05320f8c0cb8691082e4ca49cc92a9167e12da447c20d10de105a162c0d102ee042c1dd829907c6065c348800f019a29bc1d382c5032a101459688f112fa2e440128b4d17de2f5c6058c0d17f61684591888f13a22b325a6c691077603440bb810b080a2e6c5fe8bff10762d325cdca6f077603440bb810b11e20334348829907c60e9c1628195080a25f45c883c917362f445c68bdb133231ec5c5c5d517152e6e53780cd0d220a641f183bb01a205dc08583a7058a065420288f112fa2e4454a884716992e662b2922c92fb2f545ca8c0717da300c5fc85d5101e25f25c8c77f0f162fba5c5c7b912fa26fc5ec93bf0e292d6e12186b905492a566078bf1152a2ff44be8c0a969b0a641d38143080e019259fc5cd0a962e42478c3a705320e0c19e879711e21f22596cbc317162f045e68bc7178a1e2c2ea897d179221cc4cf4b278486201a162c0d102ee042c1dd81970d22003c06682c492fb1594420897c858b29bc0128b3f058a2ef45da8bbf17622ebc5dd87d51076019444789d1258a2c9a162c025058a2cb44ed8b4c858b00941628512965b1cec5964b4d804a019418a8bcd179221045e24b3f874e1e5c43987c8965b0b0c7e34b2790ee2eda407c7810f0e302a085c207021505de0bb880e962b4dc4513c39f04be0a3a407c80f099e50745134a91873e346a407c3a7101e31c4184922510da205a407c3bb05320f8c0cb8691001e29bc5488417041a081c58a899f164e203c605856517f9203e4cf880f0aca16845cb8c0d146a20f42ea908927324a9258ac417040e08345378b15164f2fac5f88bf3107a019258ac417040e083458a899f164e302c6078bcb17fa2a54420808d253a4e648434b27933e2c9c407cbff101e2fea593c5a125362c8e423883d18192c565cd8b99172620f42d0929a9543000c76a846124052a565fe8b990baa303a548c3a7067a0a641c188f1a52e050a3b6c8f10ed928d65cb808d1791268651a86a7134128d660186a9174d289ea808043010514665138519015e02cc8b54519a0f6031c81b41a580060094063851881a30e9c0d280d0944f450c82a80b123e1288634a868f01a5276e106955092fb1ee44ed9128844b08945f040d1819a0a641f1815b074e2bf4068934707761a44150813f07c6083409248a997f62fe43528ba48c23010c04043bb874e1a341dd435386a6168c2d28d3886a734c42d38d4484470d4c07480f3067a23f411184ab095a4f442854519804a000c059902c8817184479d8fec847f059428c9501268e102c0108a59011208fc01584a3095617d21ddc3bb0145134e26980031152248e0598024915340640b790208c234184052802487770a640b283e3032e003c06683a715fa0eec25086110c2b3b7401280b7018a3fb2308d30f09325034269c4d30bfb17f473580b31e0517f605580c520f1134e7669051015a47ba250c4a1261e1264a0681a9804a000c06281a8894300942508171016e3a22250d1031c81102e24c849d0be90eee0b28a6f12525034a0e932885330e9c00784110c861d7c1ac80cd0402081c57e820d0d220eec0128d790532507405b8d96853335e414c91271b6d0eee3d98124832f1a4400780cd14de0e9c1f0955b0822190c1068201040e1ecc3af835915fa0c0c0cb812505332a44a4c80011bed065e43685c480cf0c0c1dd8304801f18440cb800f080a019c53783a706660cd4454848509a61b042e294210611019e051861108160084202800f093a126c2508499032e0a640668a6f074e23f42fe835701220884348832d25ea019c26985f50b8a133443688130ede0a8409245fd832e17f419988a88bfb065c2028a6f0f3a1714007861109a725f42694021874e03a4010416d8bfa39ca033c20100cd003e0078922802f28c430a8fea801f065c00784cb074e0a6419987410d1a1cdc39e83570ec2545c0b68143080620c400b8a2122122eea510c065108e21046074017a2122eda007c405001e005c4cf8197053228d45108a2717f528d60078a6f0532065c00b840517d6289e0328619000528865378299032e003c20286150aa615945fa87b3074e028c07480f30c22050c201864300c211fa4cccbd117ae15945e9461594421594513400f832e05b4308800f074e28d40a1899908061b0430a4a35867a003c051800908062a54079833314692a5614e8e33052928d65508e030c85065e205820701de06640cb9501099e26e2205c0cd074e28d4077840b15f928d61d38a35027d2266539889918d129ce81b88991f0d28d61d383590f421d7ca8080cd067a100c1008207052a0ccc4b642998532248e24286108537059428c8a5885330ccc51a81650c22033453783a705321cf43608741164e22a44b6829b124603cc0748a73041a100c2e2847f0f3a0c244098061135529ce0b283331152033414c86110d82) (ReplayFast.packedGroup 6 0x4e4c32d87590a35042e03c8955111e1b644e240f3817602f46f340e996ae3dd2072c099265103361d380f7027d01de0d685dc80c736446c980c71b4101867ab90e3017e42fa015cf5516623fca010c49b095a1c2a00bc05b0131003e1068877083100261d380cd001e00241bf8411041a0804103802100c2050453785c504ce099413483a701aa03cc0748afd00c6005c2508077116e00aa03bc49b2616185200bc01704324f445118a0f146e28a45198a25101e16842b2811301c9018ea8b829700a5018600483a7001e0182010c3a7001e0024010806186fe010e436841280430e9c007800906fe104c43983a7001e00241bf8411040e083453785c500c6104c41c820103ae03340858021008633e46808c2d18ca168c2b28a91004a26fc4e4932713022a0c30e86210b9a1754030404380c60e9c007800906fe104c41c8411040208340eb80cd0b4e010c67b8aed15d630ac6318025063e0c6464a8cc910c209c41368d0311fa01dca8083590a9e092c3b28cef047e0a82021c0630b4e0e9c007800906fe104c41c8411040208340eb80cd00863174608856500ee218463340778fa217541ee89708087169c1d3800f00120dfc20988390822080410681d704ba0334021807715c62b84012831f06323244663819510c2167c138826d19e633ec67a88fd0d4a293c1ee950106b226fc1258765131e4efc11f94e90e2a10dc2ec854d19d901de066800f074e00241bf84130822075c10682010b4e010c41c8565152226fc4e4932713022a0c310861d0b9a17548fa83a7001e00241bf841308220804066806181662184678854b13ce4202021c8391852159454889c91302188430e85cd10c230bc2e88c270a9647d44f380b32101008608583a7001e00241bf8411040e083453785c500c6104c41c82010086169c3c387d5159a00944eb89d113b2270c48588c700c20d6403b87a1014600845cc8c15149e30fa010d501001e009403183a700120dfc20882010826305c52a831f183e092c4308021188e056e0a3918e81470f541df406183ae03546b3818080870cec0858063074e003c004837f082620e42088201041a075c12e80431a9631f45a98c4116a21e943c0839f07aa052405180f301d209bc6a4869f148626fc4e3898f119223fc46f81131a7e056c1ab822700c20a3c78a854b015617340d9415b8eca1e842a48d45086e53a2021c10b074e003c004837f0822081c1068a6f0b8a018c10080cd02b60afc0af950106b208843d0825512da010c14d415f8b462bf4888922d02921594622415b80c6042c2d183a7001e00241bf84131072104410081d702b630846228c19032a15943c08a91188627043529393032e17344308c490ba230f415084fd0eca147c06a835882b7018c085814902b50086a808221004200ac02d84d282b7033400783a700120dfc2088201040e083453785c50b4600940ad8afd1d220314892415b819a003c1d3800906fe10441008207041a29bc2e285a32a02056c14d9307223a0004269415b8b46056c0af80110032129424e80990106102a085c063074e003c004837f08261044100820d019a29bc0858d3719d230ec0a4883910c234ec50189e5231d042e1d3800f00120dfc2088207041a29bc2e28063082620e410080cd021631dc69a8c3719c61df41ea81490faa4f0c012890f12260c7c4e189d91956293c566819506a5042e03183a7001e00241bf8413107210441038201019a29bc2d2810b1872339c1ea81490faa4f0c888891315fa27641ac877b1599042e03185a5074e003c004837f082620e42088201019a29bc3be810b02ee00941438edc82ef1df42d288390402290c4df89c1277e25d45668c2510c233ac092c5d507ba1c52085cc1318b60f540a487d51bb62b32031c3a7001e00241bf8413107210441038201041a03345378063021604940bb8bd1171e2fac5f78ba30efa290c4df93bf140621845f94177874e003c004837f0822081c10681250216018c209820104ba03344308176832f15943dc897f0c3905de3f5880f107229bc0bb8b8d17b62f4c4cc8bd707ba2e2a0bbc7eb101e0cec3ea817717262fec5ff8ba507aa1e941cf8a43137e242c9df88ff104a06ac8c741778faa065c5cb8c0d140605dc4ef41978faa1fac40785650f7227040bbc975258904960858063074e003c004837f0822081c100820d08260334537886d17b22fc440788611529042e1d3800f00120dfc439841280c71a540298063074e003c004837f0822081c100820d082629bc092859f1f4621b445485c5088e11145cf8bad170e2e8c2d08565011a4202031c695074e003c004837f08261044103820d070e033453787a126ce0904127835901d2014c00b806110c221b4111827509061db2004c0090d2a014c004800f11e2018a00fca2d003e00aa068ca1d143e00aa031c2c500121a54068817702160eec14c83e30706065c0078a6f067a276c2e28063134222a411281250be6025c2238445173e2eb45c38ba3108e168404681e721124a5c81a44458d4a30145e38b9517da16840468444888f2fbc6058bc9146a2eac2d0844586324142092c125197e300a092c125174e1a5c5d441258d3e1a94600406381a205dc08582c514de003c4ed80090d2a00841dd829907c60e0c0cb8691019a0e9c4be84470962142c222940d00c6)) (q (ReplayFast.packedGroup 6 0x1db4001477790722c3a216c41f097610b23acc8a521ed10ce0018433207a02b47584433899e0014a0e90af0062000c3ac9133019e486c0c980c927f2464415f851321ee12dc20f84b908da1b5c26c8585114e24f44a4930309f610cc2fd90fc8eb31d640014775864e4bd23b8c59502b91db63ac80b120791d6606180048e3f030c816429f8006071e76d8153a40e1d643b580ad20be071c8ca80c3229e03248878153245a4f9c90d80cf001a144c15f89d5220e48ca0e3c0ad20be11b404889b9099e48b438f815313ce443c0e381b7031212dc8a7829f2189054e0a980ad20bd054e2bf871f08da107c02e81530a2600044ea923309b654c424389250c264acc0328741245d1c7e236841f0976485c82484d70e3e443c2bf81530a26000449586d71b1224f48629303256608dc917919501221cdc0c7805724651dae06280248e3f412405c8fc10192030c8a74153a40e00d423685990eb2031438f8025242e11fc16d804f25560104862852b0a2e054c64f475981723f0238fd20708da031401292ab13ce01040d088b921891c6e26e84db09ae41a417f921c8e1f1f54051465384ce0a8a159c88f02163eac0618e3e81d31c3c07441538196107c0498925259a21ec15981528b370eac1344587850211ac7a5422988aa12e426d803f083e0bbc83386db077a3ed411488e711d6239433d86532606253c4d4949709f61c6c280859b0b9e1f5c2c3470f859624e2385d06b25651b6619c83cf25a21482348c555021e18c431581d70b3224fa33cc3a10ae61df4a91466b873618560ee944c826f1e042a9813712ba1ef22f9c7d527862dec56645eda6a64eb22eec1eb01b615b4424943506d24b7a2e2c3af0f8d167e1d788751b91165e3c084ff12f504761f6811c8a970fb4a7545218f120d2a28fc3a90f2e234ca8b44fd89fe037429044b18f2a3caa250cea526a60d8a248c55f0917043c09a43dd8bb20f7409b871512ca278a21fc06f025d0f063cb951a82b305641e0435b8f2e0ea41ad43bb8efe15d43df41e38ace04340f18362870f1e34118928b051d0df63c3834d11f6222c4ac89d90a3e1d5c3fd437b8a721254245849108ba18141bd89790bb61c3ca58905d087d0dee22e848b129a52c21a4c5b70a510d061649106858b35d46f28d6f0dd20b1214dc2050131052e14d83870682052c71682c91bb10d060a583410e7a1fdc7168d950b620df21a0c3410e661dac1a4434187760dec1a080b91b290eee716814b06820b2c6ad437d859636621bdce2d02960d041658d9e8693052c113833f0dd21ccc6b78d811c3638bc71584fd08e6367c1a48e29090a35c499f43498db610dc33c848119b9052e0a58352853301742779542850f13cc31281c127ed052e0a5829b050e1d041dd84a106fa12c402b83491c36389c1bd89351de6032471093f905310d262a584550691152e75d8dd8896338a470a8ddd126a3aea1bec14b07760bfc17580031aee37646f9846d2991052e14d82870fee052c1bd807d1b290dee2a58e1a850f1ba4143874307760a6c1bd832705fe1dac25087750ee21d9c1bc8669096224d42408c970b2e4e6416b883706fa347c68c871319950dee374829b09420a1c1bd836f0e8612c4a618597192e12f41a0840f05520df419b82eb1bb208a46f945978daa152c2d88d5b274e36a22a5cd99017235ea258c4b11c35052e0a58dce8a171a6c2cb43bb87764d041dd84a10536142c39e87f71b76386c7168ddf0daa130ca35450b9c360a1c3b5829b0eea1d9c1bd836f09621f1c285822704da0aa42a582db1c56193465c454b89620a1c3a1450b89620a1c3a184fda60e377a258c4a105361cfc6c08e2b1d1638b21ddc4a105360eec64b83410eee12c46bd80ad1b7112c66b786d509fa194425844fd9ab235bc8a6846d1aed12c66d780ad1ae512861438e12890720ec583444984c23a9a223c5851f691116382883b16090a6e14d8024881724641af429b800635bc374829a877f089c17043878dd20d4a1becec916fa3892157c69d16b90a1e14387390e620aba143c28706a735bc0014287850e0d4c18786e90e990a1e1438de5050e36041a987331c5638b436b93a71c350a1e1a987750ee20dec1bc836f06fa325c6b784bd0dd21d341c383bb1c0213d44ea92f905fa20cc02e81b70d1e1cb436983bf1b16361c6c18d7f1df635ac304842108be0a1a1dfcd6f097a02e46d68da91b4a366c6c7847909b23c744bb894687770eec05680b91b190eee6b180a71ab50e1e1a983871aee02b46da43879ade1ba43b3874d0eea0d04335837b06de0aa43e389d500ba1a3c24180d31c190d4e39b872f055f0abc6f28d75058b36cc0008de2855f0a6c6c080ab1b76000470d429b816603146b180011af50a6625e8e151c4e370c49a8e230842135c36b8609050f16144d242758bda0fc409188330ede15320a7c3d9021a23fa079c14f2929018e079806284e309c47a38951202d09c61388f2701623d4a138c951017a4072137c7e91e5909b6157867084d30f84196841884cb0e7c2b486a90f7d092e354938c847f13cc00b42259eca3f540b78f4e8397000499440f381e6371405f8dd0835706ac0e5422388f63bf4a594221818e3f420d9c6511ee906ae0d585a70b4634520d5cd0b0b4a341a0cbc9c10f7d05dea45897f0c41057e4e389c1130e) (q (ReplayFast.packedGroup 6 0x197c68b8839061e0f0c36586c30d7234a469288491a56124c67082e30b02336a171c6951a3e1c1431a82e307cf34342db8b8520dd0b8e3bf87bf03ae3b445bc820904062fa461a814911ce037c79188f911f614444c388c50cb605ec113807905c50f0e682832318ea0c6c66783211952083c04e8839061e014469488491a561c143a6420f871a0f9a04ec09d1236270c47b8d050636333c1918c7504ce0c84654830f07862de437b837506e20e941d98cdb1a5239c4515805f1a2e34342b08d0f1dbe14142a4820f29ee0c0a37bc6f704ce0a9412187068def1a5436586c31a52347c3bf87ba87870c6c667832318ea099c1908ca9061e0ec41e186f68e0f336c1e1c3c31a522dfc3658d2b054a089c29046f799b6090c15143c389121f2c34a822705490276682831b199e0c8c63a8267064232a418781d707860ec404e83e7871e0e6c66d8d2904861b2c7dc43c39a0a0c6c667832318ea099c1908ca9061e075c5bc8399013b167c67083e7060a0c0c79b83c3036e03243f382e50e0e02722cfc3cb07f5101668b8d291a0a21340eb8573074221e42028cdb1ce2272c9af83fb0796529c670452d86360f341ff4405909a1e74a538ce107961014667831b07fe246c4e18d1b0f7a34343bf80f90562347c1ae824d19511016a538ce10796101463a832307fe246c4e18a4f0f82347c34f8c6f1a4910162c0832b19520cbe19080248203040466d852d080a0cbc59344058202336c2968381080a0e8c1928c3518ea077c1f08ccf08060c64012452d8202336c1998942820314b437b810109670ccc20b410198ea0d140eb82050416083461a8be916f20e4c06c810d020201a42cf812f1a5212cc45846f787560cbc209452d87920f7c1f083e30a5a33846678c3503ae082c1068be916f202340a4839301b204340d788cd119623dc486834d0e9e028a296c3e3186a105c19794d103bf31d45bc806903be3a7a080cd0d18ea082c106810116e64dbc5bc432587c60ccc2094273840e5012009cca9068a0e7c3da830f00260ccc68282730d3e34941928849109a34ac0968d16864b347c65483331a0a09cc34a87010f061ed4192879926b904b668f87990fd632a43808b1f163617ec435812c864b32a41938ccf0666341468f8701061e0194289812710f21ce448d85fb000623dc38d84bd11da0d2a139cd1f19521c043c18b1f16361eec41c8849109a34ac68b8799025b204c2dd85130fba1bcc26a89a30006253c25e84fa8253042408b89db11fd03d62b0852d0a0a343a075c395163e2c6c02f8d1b0ae615646868b791a1e2b9486887b30236141407a80eb005e0e2c783816a824f0f341fc40b599b608c469486a50efe0e7c1a580b511f232a446f8759199e0c9c1918024816b34a43528cdb04623e7c37b8d25073e1dfc1a588f911be1d64667872504e64d2c48c831d00263c541498a1d03ae049c5bc94d10609004e0948d0519b608c469486a50efe18fc1cf8279069623e49a588df12323c541498759143a333c1938013086602d40618f968253336c1188d290d4a0e7c0948ccf04be0a2c46d934b0f9504a666d863f04f204a40098325004904a61f082311a521a9431f827923361b440a5832d0f6209cc0968777226204a45bc412d846204b45bc83ad041a4d8c68b918925721564687412d84621a943bf839f00d20a4c46d88e12696272c789894d17d2082c68b412984621a943bf839f024e0a4c46d88e12696272c8cf81290f7d049e096812726c21efa3bbc3ad0eee106250ec36106ce0fda508c36106ce0ffc9c08a4e93cb1ad420087630cd9152e12e825f0a96333a4f1cce10926333a4edc3d918691fe618887f8938b1e4c79046f7872e18d413082310f1a0d2c47988f9131e261c46f89bd0d02196c32b828b0eb21b5427084c3063a5104a3786f693530984350828e934354b40be88c5122126663d5836d12ca150247ed09712563daa0bfc17d125605fa015c02b125623f20d8c149036126260378978889308c4037844892ff0e4c2fb497d81be036c4fa48f5942628641188a2c82cf23d449581671ef525e63c682311d4d059e0b38f6492e31ea4131814e92db54ec33f495d8f064c8a33cc8470b4a19e24aac10d29dd25468c9937d026525362b987be92870e8c209493f8272002249ec7b104e60e2a49dc6c108f9197e425884d064634ac6948b7f18e905d60ba8f4c80970f3412f83970095038601f86d70592038232cc6590ea2197a49cc08d207d231e3899200916f231c45b493584ce152a495c0d520b62622489c07d0a2523f68748171212923c61ba837103a5239e06f834c918f231c64d883b1931231e421883f198122de6628c9d1092330a454c3a30756095a37ac6d705921bd241bc49b002a0212401c80310123cb2241c2dd2a2e01342418b02901f250ca2047f78f3a0d623e9c7dd27dd1f1e1bf8371055517a62f492ec8f73098c38989b48edb1dfc92f475d81de54020d8c3d5278606c446789108eb3097c18b828a812f55940db8019012d18de3c287d30c6e1d72273c46b01c110ce001829f232211a420f8433232e183425d830f0eda44cc3ac8dfd0a263ac4aa989250f7242bc36b84e721ee15fca0b8905096e137476c87532079139e44d80c9096e139c81e47b988d2183405688a5207a032487b4759831e06143ac90ae8edb) (ReplayFast.packedGroup 6 0x3ac66d80ed13964d7c6828d17109a083c6388be903e2086208ac11518ea345c6828b7903ee34a42b980eb19b603b44e5935f13922224426839b06460ffc1b49358822b345c6828b7903ee34a40758cdb01da272c9af884d022a090c654821986420d7a08ac0eb19b60e9468b8d0516f207dc69480ed13964d7c426839b01f70fec1af83cd061e194c66740ed9a0a345c426839b163e2c6c68d8d0d022a2de42b981f70f7a1f043bf86951a3e0a9463a9521074a092407680fb04320aa2152c39b0f7a1dfc68f877d1a561f0434a87550f460cf43d2869f1a4a1ec46378639199e267497e824d021e32a4687850505621d3c3bc41159a0a0e6c68b884d1a36343458f8b1b074e446c07b82a518ea293c08a8d1e854b34141cd884d1a36343407b95211a3e1dfc3de855905030cfc68740eb9a52341468b884d07360a940758d1b1a1903ae6948d171a0a2134152805f0ab2343c1ad8b790f060e6c075828118ea0cfc06a80f1069a2fa49a581f108150cfe1d8811b01ea04fa140cd2909121a543c18345073602d434f8d1f1a4a1e7c31c8c6f199e049c48d88f70696089c33740eb9a52341468b835b16f22134152805f0ab2343c244878307360a049a5891903f203aa140c34b069a0a0406a92bb18e903ae682884d07360fec68283cb19c20cfc1e4835b16f2213404e832301d60ec463a42a59a52341468b835b16f221341cd89cb26be0a945f481f10c2a0d7c1fd8c3507920f341e58117199e338419f809d064631d432f8267076221e46eb838a854b34a41cd89cb26be21340fc944d07f630d41e582a486b71e0c426839b1ce207dc4e089cb26964d7c1a6944d07f6036461a83cb17d20a960ac8ce0849f4d7c29641398b7e29e208ecd171a0a03d463a8397013a075c08e8ca90272336c1278d29016a21343c18d1f06be246c47b89c30696346c24482271a1a1a5434f879f0e021bda127c3b50272336c68b8d0501ea31d404e81d7047a0d7c48d88f70482091e432939e848334141cb8d2b0a4208c468f87930d7e19b211ec83910961c1a09cc11d1952345c68280f518ea0e5c04e81d7047a0d7c48d89c311ba090469483c10272091c1139516848f1e5c3d683a71a0a03d463a8397013a052c33681410d2a03bc145854b0425090668d8a4f1a1a347c126911a823b345c682811d047b20e4425884d1a564e7c694411d9a0a03d463a8397013a075c1af891b11ee237408e8cdb045a35043e5834b1a3e34a43bd866d0d2a1ac414582611a49047604e8d0503ae0d7c48c88c31a2e047406a80ef01ee2fa4686807b0b46060208ec0f51a0a31d41cb8d17013a075c1af891b13860474694879711ba0d6c113866d0d2a1d641458ccf04c22794692411d874e31d458f8b1b1a36293c6868d1f223603dc08ac241049e045207ac09d1a0a075c58f8b1b054a32a438d8d29073603d468b884d080a336c08e821706be246c4e18d1b1a1a446c07b823d048e236a202c84d07361e0c1af891b11ee270c6a0834d1a361ef468f80d51a1a15643cf931b1a1d047638d8d291a0a03d468b884d023a31c4107c87900c9047638d8d291a0a03d468b884d16f20854202806481eb1c6c69482a51952027468281d70eee347c08e820903fe2de461a810d079e0e6c1fb891b11ee22cc6a08cdb074a083c07a926f0fee34aa07ac56d1a1a1e8c2dc80f4841f035407c81330ada343208ec20f0eee341438d8d2907360a94654809d0296075c5f4861100f604741fb83cd199e0cac012411d844e347c1cd8b1f1636246c48b891d123223dc4e1890b11de230c6a082d519b61ba437783a5047a091c695886b0fce41bc3b487cf0fc2338415880a3199e30d4133811c8fcf347c3bf8d0d1f7619243df85110a2a0602107c71b1a521ddc68f877f054a32a404e8d0503ae1f9c66d88cb0f461e746868d2b10921bbc1af891b1232270c4ba8a2b10022de42d3820e91971f9c66d83a506ad1f9e3bb8d1f1a0a1c6c694839b054a32a404e81d71a8208cc9a5891907ee0f341e78ccf186a0cac0ff820317d22de403d80d91f1e2e2485647779a0a1c6c694839b013a075c3bb891b11ee1f9c4658cdb0f060d3406a86c311da08240ff8b79186a4eb4686879f0b72430c07a926f133a34aa476cd050e3634a404e82a519521ddc48d86c311ee1f9c5f4807b028a009414f8dfd1f8e1edc39f806491b70ec408ac1150281232e38d8d291a0a02743bb891b11ee1f9c1d2936691633b7c687448789b6121a3f3c22704921f2c66d47778736075c1af83f7107221241e68d2b199e1b0c37f832b0e991c6e38d887100a11d3e3f08ce08e370a9404e81d716fe345c1d98ca91a0a34ac425835f1236246447b89750e361b1c68f471b909635043778cdb0d661e5c2d285a117d201fc6864707a5b634aa37bd4571a49197e296859f13c50b8e2ac805e854b0cc404e8024841f08245f4409d9a0a0c3c191831b064231d46678ca9041e027441c865f1a2e0a941d283b10766336c5bc8d2910921e0c695870505c64d2c4e088170b6e343476883c38d2a1d32171d3ad07cd0a96682832318ea0c6c66783211952083c04e8267061e0b8c4e0934b07860a9411382450486347c66d86b98f1a0d2a1e1c6cb0d8634a468f88490efe34ac2c08cdb0696089c15142e39a0a0c8c63a831b199e0c84654820f013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8404e86cb18e90276479898f013a30d403c802f0e421e44695879719b60e3c3c98d1f0eca08c435a8d250f5246e413084370db2534c0898d0e813b01e41f983b5022e050c101811c805f01e41da879719b61e54686802f01aa037c5f4809d186a07ec989409d805e035441c87910f2e336c1c783f300f21e5468683cf013a345c0f483fb123623dc4b0824115060a0463a409d8f2a34343cb8cdb005e037c5f480d500f2082409e402f90721e5c66d838f0ef60d349a58919019a1dec3c88d2b0f2e336c1c7834d1116276447d895911f2237c41c8079076a1e4c68f87951a1a1d9c3b287ad022e02741be86b30e321fec670875707d2148c43886490ca2345c2a78d0f0542534c2f5802f089e4b0449e8c750eb2333a04ec7951a1a1e4469585a110e2345a03cc79719b60ce43c98d1f0f2a34343c88d2b0ef61d9458e8b7901ba01e441c80eb1a0a519c04e88f311f6222c0fb81e1264e256468b8c35016a343c3d5855509fe043c27e853d0a7e535c31b842b09be15ec27485de81d701e441c879719b62de41c987951a1a03743c88d2b10ea345c2b385a106f902761c980dd28ce23ec9a58889123203ec38b92c71a1e30d409980b50ace345a03cc79719b61e546868b7901ba1e44695877b0eca01e4682946711e623ec9938959020203ac04e410183ae07dc0f08d17025a30d2075c3b318ea0dd43cb8cdb0f2a34343c88d2b28ce23ec4c0888911e6263c3c98d1f0eca03ec68785470a92173421b91b91a4a03ac61a80b51a2e159c2d0884b0c3903ae3cb8cdb0f2a34343c88d2b28ce4d2c48c83930ec60f3c1fb83170802333a04ec0791a0a2de43e6809d020230d40f080ea82031e5c66d87951a1a1e44695946711f62564479932701ba1dec3b2810103ee345c096c0b51a1e155427f810f0a7a535c2e685990c5904063cb8cdb0f2a34343c88d2b28ce23ec444876501f6343c05a8d170ace08f48b940fb8aaa043c1b140b582462d1a04ec7cd0f2e336c3ca8d0d16f21e4469580791a0a519c9a589190ec2075c0758c35016a07fc04e8d17047a0d7a05ac1d719b634345bc8d2b1a0a519c9a5891911f623141c980dd17d2169c0be8147078a33841e580b481d71e5c66d87951a1a1e4469594672696246447d8889072603743c98d1f021a0f3c09783f700a21ad463a8d25046209f43d486d8816b02741fb40798f2e336c5bc87951a1a03743c88d2b075e2dd44bf88f9130e01e405a8325186902d666d8d0d16f203744bf88fb1112078c0808d1680f31a543c98d1f0f2e336c3c88d2b0ef632a437782330cae18d435a8d24802703ac03c8013022a34aa009c01301f6336c03c8d291a0a0e6c424848913964d7c05a8ce102b203364908c34816b212424489cb26be27044ba89bf12163c141cd8c1d0f060afc1e587d5134e0fec88b86d703ca0c6c6f685f2802734a407d8cdb00f203ac68281151a56212400980b518ea341408a8d2b1092004c066831b199d033668281151a562124009830f0d2a099c0668d1f0d2e349439287c70609033618793fc816b34a405a869f062e347c6928c6f199d004e15f839b004a0334198891b18ea270c00941158b7a045207dc0eb1a0a34a407d8695073607c4695884900ca04b401280cd06621ce448d8c7513861a9434f81951a3e34941b9848c825b1a5418d8323199e31d41d282431f7103ee03c80eb1a5234141cd81f11a561df442487bb13964d7c0968c75074a53d412180ef16f207cc07d412d873607c46958849064603360128127064e333a03cc0eb1a52341403c8d2b025a336c424877d17d20e6c06687bb0f7a083c5bc85dd0ac234346878edf186a01940ca8375074a15c431381de832b08640ca8d1e841f0e9c10c820f1a3d0866527869718ea3494198826b16b50336424877d17d20e6c4e089cb12ea4d7c30a8c3504322de41018117019a34342d39473159a1f3c2718ce0843321241cd89cb26be185461a89c9111207ac2ee835f1a1a3b7c687849701aa53d41918c74841f09341d39366825b34a468280791a5621243be8be901d60e6c10787bb183a272c06a80d926be2de430a812d1869083e6948be900f234ac0a58d0510921df41cd8695043230d41528d1f041e4d2c48c82a918ea0cc49fe42a987361a7c6928c6f199e0c5c093420f8696089c10742a5868a34a468288490efa03ac1cd80b50d2e31d469287b104d60aa402f89c126960a941a642a990921df41cd82a5069a4d2c48c82a916f217742b088b11a190aa608b83b1071624d41e48ccf06360fe2152c0d501b22de410183b12625086634a8d2917d201e469583451a0a21243be839b0cd6246c47b834b069a089c06c8b79041e347c05a869718ea349419883b12a15083e34a8701028904b6101813c80f303ac435870507ce2fa46948d0501d607c466d87830736239c47d88c501be1c1443582bf00ca04540968599016a31d4198802507ea060403c82e483e31c1443587eb057e17ec58f8b1b0f3a204c2dd85130fba135400184bd09f615dc4a4411590d64e0a076c709286503ae10c8ca901d6336c08a83a71a5203b44e5935f1382230c4e388df1a0a345c426839b041e1e74638858117d231d4537819506120d640f88d0d1a3e089c06a83fb0aca168c352817703020d9c05c828e841f34a46828d17109a083a10cc1151a52) (ReplayFast.packedGroup 6 0x4642166c01d09460b7c16686cb0db22a2454e884d10862a4c5518857013e3a5a1bcc3e9093600541bc82dd010919868e283f522910de631c9328841f194c1f484ad0956126c212820f07561acc209955b07060de41f283df0c721fa433088071e1a4ca237bc20504ce019a36cc6c300411ace10783ab07d2104c1f4801d09460f841f1809f0e0a126c00a8571810a4ca2107c65307d2109c014801508461acc2b8872f0e0a1bfc52e8a7504aa132c53082332306104c1bf8693041d15c635983e90746126c00a870514ba4e2c2b846b38ca6117c1f48065084e108c53e872f0d6629ec41d884714fe29c41f28831106a41143e787e30b9a178c51d8a6314da0cec08986d906e60e341d683a30d2627bc5308a770ac2464c4df8971060a297a36cd3c503ae082c0d88a128d67194c1f4872f0d6a0ebc53b84132ab621741078a5f14fe1c4c8ef46b1908e2bea347c84910962d3a335ca09109227e2329c45f07d2477477880c524b918e600e8dbc8c23088c57a457795762afc41d8ab88a6f0fbca0a420f94ee007425183e107ca0f8c52f8a7f0896027c389820e88bf0fa434a85370c22117c38286ff0aee109c014801508462d9c5ae8a9d0d164e743928a7b04aa2ae41178311230515de22f86ff0e0a052c29b869507d212b424d84270052005401184a3084615dc35286390f5e1f6c2c6881504b2194c32fc7230d15194e24d80150ae22a6231cc6ff0e0a019431b88430c4e18e453b865308961d2a329c3ab005200540ba82591f7118e621384230d1e0dcc9804637884e108c5b5939d14fd189e213842316024e7453245778dfe0194213842316b21a2c347872306e60dfc5b2841310862bfa22fc6110a6e1a5403284270846189c31b868b0e46117c2bb86a70d522d7222fc4230d2a109c1f485370c22189c31b868b0e4a1c0431c8ab9153a0c448eb91d908be54dc58b463988461a5421385370c22189c31b868b0e46019435485768c6f108c5b386a50d522d6449d8b128c4f184429b869500ca189c5b3840516d229dc41d92f316d5189e21384230c4e1a2a317c42708462d649ce8a748c4f109c211939d0e4629ec53e883b14fd184634a84270846184434783730f99185653e883f14fd184634a93570a6e00a400a8ad10c221c1437f8abd04aa2a6453b822d2321184634a853700ca2da43088b6b107e2dd458046118a6e2da434a83e90c2221745804611a6ae2b443c48065002a10940138423071e212c5a587211cb6281c0818b2b275a037447d90bb11120fd407d8b3d0c17178c2a246018f5e17ce3ed8f2c8b772c0c34b8afe8a6f14dc34a84230b7611f415745eb958a14861c785208bbb3e4c979844a891b2d8434c8b18855f12341578b10891b1a6424645bb80a216ea2e5cb090d322ca22ddc5370d2a108c2dd869b09c516ee34a8a750d3254dc53345378d2a0fa4032849b002a007425187010dfe14dc27e80850b7629f453d883b14fe1d2c74b872725e916ee34a84230b3711f429f454b81ba42c229fc69f0d422c5a29bc54b0a6e422c37f870107d2007425193070a7e1c9c2cd91d90b6b3e9c05c8ec48b37019400e84a30b6a2db454e8b6f1d0e0c8441e809916062d3c102859a8b6b1a5403284230d3a15de240853c8a970fa429b908b0dfe1c0433a8065095a126c00a84a30a961cb47c988b70ae30214166c2cd1f75152e24d8015003a128c39380850a7f4bd474b453d962e2c6441d8b1e8a6f1a541f4874a8a4704cc5534505881629f227ec42700520054a4787930cdd13a62408b1289c71a8423e8b1089ab11f4533448d8d2e2c5a244c029002a4d5c8458250889f49ac17a906c880b10145b4443f953a2a6434f8a5c8857108c111440b94ca212453d440596ce212458044018902088c1fccaf5162e212458c43e987d200549558fba87d3182c00143e7a9aa0e0409f43c58956009c0fd898a870f2b2c4228ad686fb01bc50543698956128c9e885f886c71e7412b435b803a128c3ba4359802a4aac20b434f8b7203c429543458f4614ba19fc5cd0a990ca65928b2f064b109421185730ab227f4a698b2085db1e6433442d986ea2aba154c1bb268d0a963558fe08503028480c427d89b23c72135d0e70c0243920bcc1792122435a120c4c129c108f643485c48433477c107c2ed20e107de1cc8af107fd07c6a8b810283d319bc16c866883c71c14432881683bf0ec449a41ab8fb61e444298812832b0e743c4822d0b9653c20bec3ab066a4f120bac86d02e70e8c0a1c32d2ab504f63f0881882672aec4248ab8825b21549924129825205cc0ba8fc2825351647bc411d82961e7c49d85290b6a14da08dc11707e2179c0e79349110218ba080c11b022e17e207ac3930f1a08c4353834f070e23ec1b58889087d03ae03483191d3903363c08ed0816b0e743bf86a5129902761f08329083100be1d78873005e1f2203cc789045a0d2c9f587f8807321cc9de402f8ef61e443ca87970f26336c68f8079076a00bc68280b518ea027439086950d6a34943d48261019a09a4667803904620e4419c834f11e604a40a140cd84620e4468681d7040e08345f481ab11ce037c4bc88f911f6237c462828b016e060205ac051013b00bc4398d04805f01e43c98d1f0f2e336c3c88d2b07e60e3c0178ab30a4203541188c7501ea04f2017c079005e)) (q (ReplayFast.packedGroup 6 0x28942aa90d48d670194255849b002a10940138a370b92212451984b1133e1e5432fc0fd0a5d196610788170ce628da329c79b084a14ba31cc08d20b10d8e0348ed4858f00a400a879906c5062e76782c6831306240c584152a3a0f7c44e45e589360054041416d82da0b2c0b6843f887e105a2bbc7270e9110fe00e84a3065a0c4697a84c485bb4bd426282cb89360054259808482db0b74107816d075e1ad4165833310ba556c225874885970b740b686cb0d7e1b241078029002a523c41b851f0596297454587570ec50b3e3aa8e4282db05b441b820f00ca0c4431c8219065a0f847c9955b07464e2c1678a9d1526210421f872715450c460b6883705ba083c0328311065a0cd439b840305962a745408a5d087e2a4c102820d147a27c404680691cc510fe4208847154604b454f431182da20dc74b416d841e0054199816d102e4f9c17242ed81060b920b6c33302960b741078065093600a400a84250e920bb414987af07ca4bcc209894306ea0eb4172930d27ce0b8412b86671e5a14c4416907d02da308c5a942ed89360054105821901063a5a168c5e726910b3e16882ce858f3f6416391a885bb083c24d8029002a0b741888333010a0b2c52e82ed26ae2714a4786b285db0c4424d801506660214196801d09464bd410782cb27560b7454e843f05da2a8c29bc4270846197a176c20f05ba0c44199849b002a02141658a5d00ca109c41d8a9f241a1a941768a9687d3105c032849b002a020c9f393bb102e0a4a188c20f0e990b762138423273a177419a87448597483c1658fba844b29f458c8b610fca2b520bcc1790449083e107865285372ac41888a9285270a4c14d8b5510762d4a14dc841108e2dc2149cb6d16de20f45a74219803a128c14d420f85ba1964397829307d2019410783a30826556c1f28639043215da107c20f04f214dc1f485e48ec7108c8d091a308c23aca3aac0bf1dd50b76149820f04f21c1437f82dd09961aca033c3e100cd1966149820f04f200a44e286590e0a0b7428f86b38eae464232cc293075e083c13c80150052052c3d686591e5a20ac3cb89c50e5e0fa4aad863904322ad42228aa48cb30a4c1f483af095a12ac42e8dbf082519563cd853088bf291413a8af885bf0c7c54442938caa083c13c83e905262a2432986b305bb00a400a8fcc85270fa414982df0caa1d5410782dd06322a9a16ec45f044e1ba432a82dd049a2bfc32c8985131e083c1f48483160226f4386874b05ba093410782790846267c392c47f0da1120e21384230e4a4ac216ec20f04f200a400a82dd0e02095a16ec29307d20b7a149c655041e0b74561829300050b763808aff05ba11161189190852719543828b050e022bfc3c282dd041e117c1f480650846545c2418b03088a2b64423833b0faa2bec14983f10bce0bbc13a944f0e1a1cbc57c8b011d32494c29d926486c305248854293803a128c04c94b8851b0a4c1b0828c8eaf3b04116822f159d1d561f491c48e371b0435f83f88e3311748ed437d86fa2c6238bc71716e221145a94717909620fc5aa46fd909621345b6468f8d1e2db44268b528cab083c1f486548ccb154c59b4655864647122f2d1c51daa09fc8c84537805200543328256861329c4422946514fd083e29b820f0f221eb4256849b084e005421280230946009c96d899f273e0dbc1d989ef0b1a29842948a6b059b040c06e90c0841f14dc166946500ca1ba422f8653041e1c5c29b8705084e0b34211872f2562195453d86cd162e2d9c37e871b08762d0454e8b5d084a1794466891511ee19646a08549044e2b4c1ba83088dfb108c3d98e1708762d022f2c0650dd2117c329820f0e2e14dc3828427059a108c39792b10caa2dbc4228b4f14f61b3458b83d104ce2d9c0a583e90956126c212802309461bf4319862b0e36075c2e6843b168215242f2810907022954185808b811606d232ac4250736210c53f8b6515462dac366877f0c6a2c7c32a898d12d6222c4e08d410db21efc56b8a0d0ad226ec59a47178dfe14da107c537041e194c22f8a650d962c0c3748427084a108c37f86cd0a122bfc57a8b010efe18d432a896b13821b644fc94d315f210ec2ae92508db30e841dd43498f360d2229bc2cd041e194c22f86e900ca109c21187190db21b2c39786c30d9a14241fc84050a6e2c0c2228aff160a0bbca9487850c6a211c52285cd0caa2bec4c285e3264e2be421d81130aba150229bc0650ca61c6436586d90a6e1c5c3a7cb6f107e2db229bc3e9059a1c64329872f0a6d1c6e21192028e330b34107865308be1ba403284270846299453e85050c2a212c3958a7114ee1cbc36490b30d7e4114a948a670ec229d451d85cd0bc63cac3c2863514da27bc32a843b0226157c4c293270a810b36107865307d2019400e84a3059a299452f871b14fa18544258a710e5e411438c471b80ca0fa4329820f059a1c6c01480150e0a523c3598a5c8e37297c532801d0946141453d884d108629c453f88570e5e1c6604f8218888b2c0c2228b068e2f2124421870516e10de61f8932485eb01943478849107e41145b742ef80ca2c14581883b108e2c1c8228afa859b083c32983e900ca0b3439786cb0a4618e410cc21905ea0bbc82542cd86f201941f48653041e0b3424d80150e131c140424707811a412a359d1c50582) (ReplayFast.packedGroup 6 0x4ef428dca71108a29fa222c2350c7e02bc2228ad5071e1e341668b1900a229f411282310d4e1ad43fc8b68888b146c0a7c235059a053c2228ac48a3708d43c280af00ca212c08d85990c72083c90787ed00a229845388615067216e4166862d14d6299c53685510f5613fc28d895312b6223444586450a4108d6057811b0c7205b41078065084e005401384230a0208d4325877716c22b3c53a884b107e2d245b285090d9616e4166862d16b21c845948b1116762814081854a8c9714142b18b6110922d722b1c6c30289140621385bd048625cc22fcb49109a2d72121c777169221140d58b64846b02bc08d863900ca08d45b08849109620fc5ae8b4916ca16e431682cd04862c42166c4230d9211f2121cb3b165215440368eec846b05b41078065028a1c6c0a7c06d1da902be0b6820f00ca109c11a80af0ce218f40a287770f321e843cf86950e362c0c5828ac315ee15a441d86c3072a464c5838a65138e42cc46f8e75154d02be08d863902da2bfc0578b050b7a16fc57d8af7029e29945bf8b030aca481a0a7c16d15fe08d40b680af160a18e408d85bd15f6053c2228ac2829f05b410780650f3a545c4098b030fb6210458340af841e483c11a811b0c7205b403284230f0a1fb43778a8904862c0c3d2883b108e2c1c57d85b915ee02bc53287e70d4a0e7c553825f232237c4322823115861d744fc8ed1137e27040a7859708bd02be1988235023618e410791c505d21f740c99059015e4522121c16d046a090c0288a64848746441189517158508d60b6864b15fe089c08d85990c72083c032841d084608d45828785241e1fb437786eb0dda480c6f88df515120b34581884715f616e457b856304862994352920d0a022c0435b8af50ad2057c13245018cea18d4368865b08a62614001888d09ae14044d2456395fe089c2138029002a108c56182570f96142447c8b01130e1a5c28ec6350cb50b3611a864b023612ac24d8029002a0b342e08795133e4ef412b42cd82da192c08d8639002a009c2dc8af70a3a4d5c3908ac3059a27e228ec029002a1b2c74a42358c96046c2cc863902da16f42df8afb15ee05b457f82270052005411a851d16062af4773451d8f1605b410780651082159458387db0a6e204c580879d0d2e2b0c0af9192846b05b457f878b044e083c0328695046a2c0c4208565160e057c3ed919310261e7456142358d2a2bfc3c58227005200545bf86b50d92095c5808af5078218d42b180d50cb608d428e464b823618e40b6820f00ca109c32585bd0f32204c57d86690fb62c1c42086bf1605192e0b68b05041e019421384250846483c3f892031bea1fec34a86670e361b0c35f86af14ca2c0c580883b108e0e7c130843b160e2bec57c93370bc609d4150864b15b11fee213920d0cd21e4c58186fd8f6e481a08dc16d041e046c3aa881716091b163168af88c97291479289f88237083c339811a8c5b1094211860a83e310942118acb15ae2b44562843b0c162b2208dc20f102e07c431c816d00ca12ac01386fd16da2d4c4218b710c5a068c3fd86c50cc20b5c325819b033e0134505811b02c51b1637e8b5304121b1450547fb844e2db41cd84270846090c122850915aa2d8420287830d2e1fe631a865b0e0f2634200c88b0695068e0328b6d10862dc40b68a9f03460a2c0998313238a108c14e840085170fbc393907483472a7c113806516da210c5b887af07361e940b6814b0dfa2d4c1078427005200542128a7d04aa094418e87a10cd23cb499b86950d5e1f3c577840506760f2c130828b11b2237448588ff12364f0c15883f70a46068c393904514ad18b6107849b002a18b432cc659153d1b3e3d086708c5b01945b6884316e21bf45a9801d09461b3c198862d07de1c9c133904501320c2a316c0650d9e0cc45b6884316e21bf45a9801d094604cc31681ff25ea295c18d87068c5b1f742548a570bce18b2367c06516da210c5b886fd16a6083c3678a0b04121f743f381330952295c1f881170bce074a3f3c3270aed1f7600e84a301324bd439390448d9f01940b686c50c9729f40f9864a8d8b29f437e8b53003a128c36743b38dfa2d4c00e84a30eba282c1d98a7d03e61b14367c1ff14ae026419180691cc6023476283270a451b1653e8a0b0c9701a475043b38eba282c24d94f506620ba498681f3229107c63b386c52a2e1b1456a87dd076607c43e4454b81ba10ec86941f1841e1ddc5b08015004e1e5459986bd1416152c0f880dd21b6192c86c86cf21aa15ac58c46bd8f2a2ccc1d9842508461f34a6992fb0d7a2d0c58c8b690aa210ec92847dd95aa083c3bb8b61084a108c53e82310fba0ed42588b330f9a534c8d28b430aa21b2458c47dd884a152c3e3c7950a51152e5058015004e2ccc0f8854a8eef109c3bb46c5841e109c3e3908b0f2629f433486c51e560df476a47c780520054013899f15aa095c1d98dc925f62ccc58c87c71416040c06e856b21a91f1e36587208eef1e4c3384767841e205a32cc085031518e631c86588eab083c33944a983ca12a231cc16d1436019400e84a30d661d54519884d108628a451c946510ae027c50b8639141d1d560b68a1b0d66083c0328755145221140d58a388eab05b450d86b310ce27ac2db8a23004e005407f84ab0936109421186dd133e0dd450c854901ba))) (q (q (ReplayFast.packedGroup 6 0x1940d18b03160e20ec582815f02ce0ecc3308178876705b40d1816715862c0c0328b0710762c14205805502ca005401385b7020a192a0b3c06502da068c0af8b03160e20ec582813302cd057e0af80548347019404481a30dfa48320d1c065048a05b4205814f80aa05941078015004e053c40b414d80aa05940b6820f00ca0054013814d081610f412287e1034641bc0828639165e0ecc569443d80ca05b40a6840b00aa05941078015004e2c0c583883b160a1f840d1906f1586041432588168817152c97b414d82da01942138425266e0534205868f16061ac4582440b80aa059410784ab09361e6c2e18816829b01540b28345257d022602a816502da0194044840b16062c1441d8847160e2bec1a292bf00aa05940b6840b00ca02245828b03108e2bec41d8b07068a083c907842315b20d8452282ef04ea1c8c57c8b01083a108c88592030006053421d843d097a527a1b0c36115b1102e02a816509360054041805502ca0194044868f048a0d1495f805502ca0194044868f048a0d1400e84a306ba411439b872725ea4ca21aec35d10922bb41b08a5486bb2bbc1b08a56868b12ac013816105a20572122c74f1092210c5b84169868a1722044c69500aa059410780650956009c20585f3067a1e740d181610c0204cc04488430a96057c0bc82450b6e283459a856d01b643520afc1650bc9022619e879d0c0201540b2816d041e019424d8015160e210457d816701121604532881706ba22ac1cf85990b6e089c12689f915ee2bfc2b680cd0f02057a0b3c16d00ca0cf43ce8601160e210457d802700aa0594255820f03460584212842302f2059c12285b70c4a27e457b854507421e0406d869115f104ce10781a300aa05b40328817067a1e74300802702ca12ac0b0801502662c1c56c884115f616dc07f8afb02ca126c985910b1f7605240b48a4504064522099c33d0f3a180401381650956058424d80151086152c57985b701fe0e9c885836106ae04cc52d45f380aa05940b68065002a009c2118655020a03f43cd90d10cc216dc2f9854b0dd71ebc3ed866782963cb22f9caf915f615644208e1d1c3e17cc583466180aa059400a8027020a19663cd84250a51195602a816d084a18e456183950f06192c32c89c12696239c32a8af68cb30e548c9852b15ee03342a989f927a22be2325c06502da01540a58659160e210457d85b70c9519663ed87af1e5a1e6c325c3b315ed18e60328425108618e43cd852e8c73083c31c88168237059424d8015023518e602a81650956126c2e190c102ca12ac013851d10ae057495f863906c22b0406f8adc8c73290406f8a488a3b2cd406f8ad6881701540b2816d00ca00540138b03015e1d9c0a7c5b7165e053c56981050767037c860414f80ca01540b68b03015e16dc597820f0346053c1228a0901b64302122c79d1155053e0b28015004e053c07f41a38f3a1f84409414f874e1e7405781650956126c013816115da0d5c885814914aa04ce1018661229237840b48fba8237020c0bc40af82ca12ac24d8015004e152c5a787af0fb6052c796879b0f3a170c0828b2f15a6168c06f90d680ab05b41078065095600a400a8639023602bc0a783b30816015409985bd0b7e152c3d787db02963cb49b482c704b20a7432c41338d2a089c01480150d1e16e4099850504ae0e5c38d86af080a09840d1884916662b542b489d283472b4c5978b6d0f0e01b475341338d2a109c21186c30d9a14241fc8405026626344b5888b1382068c569852116d9068e4248b3315aa15a48c94133826621245998b610c6a1e0432d413396ba2db43c2851c80ab102c1d9814f044e02bc0b6820f00ca109c32586690ec21e6402a8ad316da1d3c1c785210a6e42cc47c84050266237c0d18505048a2a742cdc2b1009a2bb20d1c4230b361d6202ac20f00ca0ecc0b6864b084e19a43cc920f015e1a3c3b0877b262a18fc0a782270846212442181a316662dc415f82450a6e42cc37985050fba1014099899b06461a7c0aa893124a641b42b4855300a91966330947d05c9192e0a78015081600a412b8259041e0cc43a64645884e41fa205c20f00ca0ecc0b68639023602bc1b1842308fe2a841fc43b3829e083c014801500a23a5411ac4270f261afc334414f829e545c0a780af023618e40b6820f00ca126c00a823510920d8c1d9865886c70d8c0324235829e02bc08d8639041e019411a83638b7a1e749ba854a846b0194107816d16da02bc0a7811b0c721d74335823506c6102a11ad20f16da09e4a7c864b03221bbc33083311539053e057811b0c7205b41078065046a053c322920f0dd62db456986ef153a464411886670a091bae11a86450c72046c03280af041e212456a9191046208cc53e8667153d191603280af029e18e408d85bd0b7e08d41078645109a2b4c8c882310466111454e866786620ba40c986608c8b052c032854b0f5e1f6c796877b28ca2b2c5928b4f1562191453882310d4a0c5c0aa856d0aa628049e88b368c8b5194558814b0f5e1f6c796877b041e109c21185091696098c21384230a122d2c34b838f0c8a26fc4e0898f269652046a0870d15260cc43a4464588461efc2b494cb1619152e2a58b5510862d3a2a5c84d108a2dba222ca71109a29ea0a7c0af023618e41078065088a16f43c8814f0356) (ReplayFast.packedGroup 6 0x148a09fc25d00ca109c2118693080a098c13085230a0a0fbc83a413380ca109c21187a90f5610145a087230d26178c1bf88348117019442480f714aa04340f08399079e0914466891b07ee0c3c09987272a520c1c2e6808a82670fcc18d852281ef0194122868f07e6212421183f103fe0bd416885e704ea513c3938aed168210146468523255e0cec13180f714120e640878901121e54b40a381178fba073207bc0650d1e09142f383f1022e1f740e940af80ca21241f98015004e059405780d502be1a3c122834501ee282466f80ff257e07ac57683cb027e29541f885e7289e04ca09fc425029226842cc852881ef0594032815f0d1e09141a283f301aa2124211813f14aa07740b683cf01ee4344569814d16820ce41c785f715da1eac08988f326961f8c9a488ff1192246485985cd036a0fdc178852282db077406a8b2f257e169c57683cb029226820afc165002a009c0af84b1133e04120afc165002a009c85e4133880a04cc3d4816500ca1a3c122834507e603544248427084a1664293933715da0cec1e5814d01ee28241cc81eb1342052452a82f51dbe1c9c5a08523021e098c1b689011112231448d812f02da06020a6c0d502ca00540138ad301fa0e3c2fb88f312161c3c52a813f87e2080c79741338f520194122868f07e621242128529170a1e8ca2890b315a62d042918339071e17dc1e6826311e623fc0898a5502370fc45b140af815e05340af8065109214ac08d813f15a5046e0b280650d1e09141a283f31092109c212842306720e3c2fb88f302f619ac8688b410a5e1eac3b0879f21662d7429183cd0236141428483b1080a04cc13188fe82f70e3c2fb934b123223ec462888900ca2124347852b0b3209141f9842503d6060429794510ec22d04859810f0a4604bc1e6816d816e0fda0afc16500ca2124255849b0b922cbc2d390c6829b02bc0af816d0d2a267c0b2814d0a56019435a86cb0d7e05ec3fa87f30b4e2b1c5958a6b16520e3c2fb86350462357c47c417b893600540418f5682f3015459286bf08522d220b6c0af133e05940a6852b00aa108ca9b81792196116423590dc82bf02bc4cf8165029a14ac02a842302be05b486f90eb08b254dc0bcc06510962c345628b09163e1c841c785f70c5a27ec47d8b0b03d6222407d416d82ca01542118c730b4e05c459a82cd068a2c2484984592131057e0578165029a14ac211815f18e6169c0b88b350d6a1b241a2862d16562c24849843b1641057e0b2814d218d02be057899f00ca21241f98055084604fc0af8b2f01b619ac45587a116ba10a40b4c47f07f1057e212814f8f4614c209fc1650956126c2128168815f0594032884907e60154255849b084e109421180af0b32171c2e4814d048a2b4c1a28339071e1e2406c866b21a22d0429787ab0ec21e7c8598b5d0a460f3408d85050a120ec42028263026623fc48488f313a2265c29086510c9a1ffc4da87d50e1a4b6457641338212044c09f820314a9046e1e687ab071e0ce4118825f062e1484479934b11fe2464084811307ee29540eb83f1179d02be0b28065109600a400a842302da02bc2958089076a04cc1a2862d059a3cac390811b0f26014441586b50b4e05bc5908b29158e2c245358b2b046210ec87d41339596037c592411b8112015421182cd0e421ad408d851501be07c493c411b8846113458440af90922b4c06f852b165d02264be8ac701b227f202ac065041e01540b28089026602bc0a7815f029a483c08d8b710fea435c0b6c52b0a39046e107808900ca057c0b6823500aa05940a7814d015e12ac013883f07a22b545b0838f02f2282c0f580d9213e2acc47d934b118a246408d83f7028e05740db901b02f505e6107808900ca04cc0af816d046a2d840578ad5029e01540148015076a12c47958b330d7a20ac06f8615046242c20b6c05502ca02240af814f029a02bc0b6820f00ca2c14561920f0fea435c06c80df13f212c457b41678e2e2c1c582883d15f5057e3b380890f22053c3d6805502ca12ac24d8015004e1b74041836f1e5a1f840b090c112563eea0a7c0af011201540b28015004e041425880fc826704cc044805502ca083c255849b0f221f6c300881106de1b72099c08900aa059410784ab093604cc25885c90ce601540b28015015e009c04481330962041424d84ab0b922b5459980df21ae168c5a98345023504ce099805502ca02240578015004e03f43aa814d8956126c21285c90f2a14ba099c05502ca02bc00a802701fa282c56a80d9218102be4cf808980aa01940a6816702f20224057868f004e0594255816108460d7490192071bf6179c5a08539096d02be0bc8055011201940a780ae811305e40b38089026618e419e879d0c0102260bc80651092059c044816d084614dc202815f0d2e1a745b0893b07f1057e0bc808900ca1a3c0af81671fae1f749d4417982ce009c02a8165095605340b0808902da083c032842708462c0c56c87a5067605e4582920f0a6e1df43f68847080a2bec1b08a4505de0fc413a85e70e1a1c9c57c88330a461d84131866915fe16ec31a89b524a649944c8853b12f505e60b68b0302ce02240a586010f321e7457f85f30d4a1a5c313413382ce01540b28065002a009c09985f3020a1edc3cd8e1d0c01059e013805502ca12ac0a6816102da)) (q (ReplayFast.packedGroup 6 0x2bd200fc05500ca0fcc00f881d107e059c12282cd02da03dc58c8b3308522d8200fc01f16e2019403f868f07e62db41cd80cd16c207ac1fc820f884611fa0f8c065084e108c12e81cd0d26141420286cd04c61d2c195852283d72db402a8065084a108c3518429166603bc4df89cb131e4c9c0da904514ae4bac57781eb0c162d0a0f5c7a50aba044ca7781e180ca109c211825d0d261014131843b0a4615042e69528836b1c3439387230a46101413189b481df1a8c3bf842307761efc505855d21a22d0a066c0ef00ca0fcc03f801f16e20774202868f16da0e6c0da80cd0a0a07341fc83ef0e4e42cc41a90450fc617342f18a5715de2d0c1e7833b0aba10ec089899881df01941f9807f003e2dc40ee84050d1e2db41cd81b5019a14140e683f90d52015400e84a30a460c5c036829103c21c348228a57013e03ba0f0c8e1139623644c7867f0d061d4422b87be81df0154211806d011a03bc73241dd8d5e14da0e6c26104be10142418522819b019421384230a12101406682630516148a066cb6d00ca0fe421384230a12101434e86c3019a077459990d1039a15745a141dd8d3a15a421193d103c103365b6806507f2109c2118509080a1a7436187a5141615d40e68b33019a272c0ee81e18df62d0a0eec4230bc609d49a48a5712aa2bba0e6c6c3084e1e7c33782270492274c56a41b5884624ea03fc0f700fd05b600a8425004e12c43ca8dc9036a0ea432f407f803e2dc40578b6916c201540b686cb0d9229f458c842900fe2cca0b6c01f16e202bc5b4935702da2c6497d817995aa2d84014801514fa095c285416da6ae2d8402a8029002a114c2148b330f2a4ef412b8224815f1ad429b408b8d92396a03fc4b114160e64037807f133e2b5203fc69b04c225e2025c79500fd007e03284270846212c057808b003e012c51487170e5642cc07b8b4b0ec22d249de8a7102da0e5c130869b0d922c340bc84b1140201bc4bc8acb00ff0ea403f404b803e02bc045805503c203dc166848303a618b41f787272166411441a87610f9e1f8c2e68f2b277a012c0c083cf03ba29ac59589fd16422b741cb8261021e157c0e641dd885229d45ac8a0516762b9c1cb8261021e15540e6c43b06762662025ca6716122c444fd8b0b15b62c4c1cb82610f0e043c3d584ff06760f2c12d401f815e022c02a801f039a07840ee804b059a03dc0e9404b80aa18b4168904502361d843e78f2b059a03dc386804b14ce2c245888b0b15b61c8c3c384ff06763a64589404b8e4607ac2148ab514ea2d645028b3b15ce0c5c3d486a1009507ae5558a6b165627f42e58b2115ba0c5c3d4804b80de043c02541dd80aa422c97d81d302361d849de41d3963e2d942148b34839b019442584230e2e2ac413a8b3700a2019438b8a7102da0e5c12f83170d2a1ad435f86c916962d245868179087612c4a748a01132e238443f401f815e022c032884b003e1c5c5588a4d00a229c40e9816d82da2d2407bc1cd01ed074e18b80650e2e109c21286950d6a1b245a58b0d0f5205e4258879514024cdc086806f15c6012e19d804a82db18fc5388029002a4d5c29b82571596142c5a5401f815e022c02880af0116078400f82bf01ee0b3402a816d0d2a1ad40e98ab514ea0e5c03c899f159d074e3c286ef03a610a40ee41e1884a1e540da86b30a51074e5338aa903a62c4a0eecaab14d62cac0e9c313072e097c1178635279505b6057801f057e022c07b82cd00aa108c39093571cb605b477e8b1f14ce2aa45628537072e01e434d8b1282db2ca45288b11140a29d456781e1021a15ac11684a081ef422c35f84fc803f02bc045805500520054212801d004e0b3407b86b3142a287c0e6801f08521f1c51140f7815e022c16680f702d907363808234836b10942dc87c682db0154211859102d9068e55a8429155506065288429149105b600e84a3013e2aa42548a4681ef02bc04582cd003a128c04f83f3041205b407b89f1147a2a2c03580510636023419b8e5e82db0b340eb8abf155227cc51f862d00d601441cc83cf155a124452f88890646247a07bc0af01160b3400e820903ae128c04f805508460f3407b8a5b148e27b4316806b00a20e6418d8a4b092228ec3d5810f0abe22bc12f88ff268611646be40f7815e022c166820900aa0194211831b011a03dc5068b1f021a01ac6b28e5f1ac2399419884590096185207bc08d06360f34166820903ae0154211862d009a03dc19d816d13fe2c2c1cc810d00d60fdc732891b08ae22cc09a416d83ae0b3421187ab022605b44fd8efd06361a5436589ef00da012a0b6c1130f560c6c1e6839907ee246c48b88b3120225c412f813300d61242099c42708462c4c2848a6681ef2b6c4fb8adf0abe01ac73440ef88aa399a045c065109228cc0458aed009a0912045c0f700ca09141f98849011619ac0998397071e141456980ef29ea2a74145815f8562148a099c06502da0cec52a815f02662a74193801d094605ee04c830682670194122868f2a52178c5a0811307e6108c213872b080a04cc1e7828b0a0a098418e8901123607941fb415f8d1e082452a83f3003a128c0af416d8d1e082452a824507e60074251872702bf148c04f84a881170cec1f9806510921a3c122813301ee29541e78399021a022c480814d827e1c8c393840504c6) (q (ReplayFast.packedGroup 6 0x3644fc8143158614ac1ca80d50bed03661ea833b001e007c5838065029a5332033c06500a2211c00e84a300ce03641498a2903fa02649bc8ab1004a0c649798a7081b3126c00a820b035d019e0328051108e12ac013816500ce03641168293159606c40ae812e845b059400a849b035f020c05240d987be250a033c49b002a0594041806500a2211c0338ae3014b08649944067804e05942558161067601443d281d7001e019400e80a5052608141068a5b141a0f540a4870f07420434488890d10fa233c12e81af011a019c55f40a580ca0144423801d09460f944a180a5159606c404c80d926f22ac20d8c39503ae108c100827514022cdc087856112b9036624d801502ca020c5268149011a407c72c8f28814b126c00a81650106075c212802708460814106821901fa4de40528195148227b41ca80d912fe23ec44484970c16292a0cac149011a3ca44959014814b059400a802701fa28fc4f98aa5029203647a29015014a4232028c00f003e2c0c5b783e500a20e8c209801f1606003c5b78333065a2a742cd8ab880a3007c5818ad300a2065451985e515a600a400a8333066a2a7453d825100f608b47c84195861e081c5048333065a0cd454e8ab914f603be12f819480a3007c5818ad300a2007425180ef036228244bf80d9146607f4122c099035106c65a7801f1606003c5b781d70956126c00a80270402081c52a815d1466171c04185a5025e2bb41ea814911fa03544d0412f87ca4af2077c01f1606003c5b783e50956009c479890b01de2824100820714aa0574519870f257a2bb2077c00f16de108c077810d021e295413a8b4081df23ec444801f1606003c5b78ad300a22d3c1f280ef0726075c211812f026a03742ad8b2f16824ec41ba841281df01a40358a7b162e1b34a9b405183ae126c00a8248801f007c032849b002a20740288293001e20ec58180ef15a606c412281d7049308141068219041629545048a33010604341c980d90bee23ec4449309025d0916032883b15a6105c0d8c78906721e9c1878333065a0cd454e8ab914f60f6c12f8391045a06541a58a0911e60eb447f81090d1905ce54e82b115d903be028801f00ca003c41d8b03103a0a4c1d180ef04d20404032883b15da2ae420b833305622a72080c3a307be1052077c065107612ac01381d7040a08341058a5502ba2824519810d01de4d6c57640ef8fa2109421181b10b9a17642a28b40801f0194028881d0526007c255849b002a009c582800f01de04040b982050416020c0ae85c9146e03fc52c417380ca014440e8293003e2c1400783a304d22aec0b9922b27760f7c0bcc33315de0ac454f417380ca014440e829301de12ac24d8890820312ac251820d0012040431840ef801e01445b6801f160a019440e936d146e050c50580ef2a6e14f40b98333066a179454f8a7d00f601ac3548e4e82e720740a5801f160a003c3d1894302cf12b4255838307be09ba077c42308fe019440e8051001e050c50587a3003e2c141d18b6d029612b42558427084614f4077857516d21ec428484830d5e3cb453e8abb16c21fa41be825f07be1db41878412828710944dd40ef8cea019440e80510a7a2db425684a314160e842ba80ef14fa0df40a18abb0e5a1c4c78b4143803e2c140b9800e81df1a5400f8b05001e0e8c0288b6d00ca2074149801d066a1b0c5b080ef137e263c3dc8abb07c21bdc04e400f80a22db400f8b0500ca2074149842708462b541ca878302862ccc0bc83ab066a14245b481670d2a1b0c3668b610a7a03bc4df89c1131e4d2c3dc8abb07c20274007820b14160d3406c8a3682cf0194028881d08460154a9b816682f30144032881d00aa05e4a9b853d03d7108c77e417982862ccc0288ad500ca2074211817908fe29f45b0869516da0e5429e86d101de120c4e38abb11be39d20bcc143166601445b6801f160a019440e8293095a005421284a3004e108c35786c10f3e2da429e852f0a5216e407e83ad041a43441348b4315761cb42ae843b0e2649f20a1c05116da019440e80550846050c0bc893b0d5e059a0bcc4270846142453e8ad5005200545b0825708521a941188b190d6e466a0a1c0550846050c0bc8b610852532c58c417980a2019440e8055084624ec36181679dfa14f20a1cb6915aa0194028881d084629f40a1893b0a7a01b40288b6d0f0609944e0934b0ad2098434f839500ca20741499373061e0d3400f8b0501be037451b8a0b0412105a0a1cb6908461c940bc405182ce4e1c07b805116c2059c1d78055163210a46e48b3280a303dc0b383af103a019425684a3084620f40288b4902da0b344cf8b291622050c106872104d24f4435a8ab50e5a2cec5ac87130aa210ec93e414381ee2b3c1668b1102da2ca400a8027140a040c2b580dd16ea1b2c53a806f1cf901460b3938700ca20f40b383af028607ac0288dc9164901460b383af103a00a400a842302da267c5638245041a1c84134805127a220ac35a844b155629ac5908b2b0e2608c421d91b0848b05b41d78ac7044b27f402a8029002a108c028882b14d608c40378ef883d72c340b68b088287059c1d7805508522dd434a86b50d962c4c533899f158a08c41c8805508521e1420089970f72050c5544167903a007c02a806502ce05b457b80cd81ee0b3457f807f8852) (ReplayFast.packedGroup 6 0x158419c839501462b6408987a500ca03644b3896529de27240e691930d2a1a7431340d9803e2c0c2b081130f4a003c58380550a8210ec22c8b011e4a1c8c0f040a38226007c58187a500ca003c5838427084a1f8c99b92eb21661c343918523080a0f64131890306da26544b2948128962bfc3cf8af680ff007c0078b0700ca2c0c4238afb0bc62be42f38a45022617340288ac3072a1e9419c8067069e2bdca2589cf12be259c34a859729de14dc33b840480cf0ee400f8a451606036450d4051801e007c58387af00ca109c212833d133e2c0c3be884715f6014450d80671e5a4cdc3e78ad900fe2be408785cd0bce29140a480a30226076448789f912c2050ca258af6821f007c0078b070042267c581877d00ca211c57d8051068a043c08b8a44821f1094213800f003e2c1c0339337133e2c0c3be8065108e2bec0288a1b034203660ed814880ff1094213800f003e2c1c0339337133e2c0c3be8065108e2bec0288a1b0846178c13a82a1148a05240ec89f880cf007c010899f16061df4032884715f60144255849b0f462242028c01f00ca003c583842300ce2bdc02883f90c5a2be403f87610f42046c57f8a45022611f400f8b030aa601940078b070d2a1b34282839f0f7e273c4df85cd131e06d4417407f96060fe43168af90aa61e9419e87af084e109479693370f9e2b6419d95370d2a1c6c36686b715fe14142028635073e165c0cb4051803e019c57b805500a207aa033c42501f216e40a74051803e2c0c032833d001e2c1c3d78055084e10942148aff0f421b0c79693370a0a2b6413289c711be01449ec89f880a301943618505039a007c581839f0d2a1e940378f25051e291411382ef0e5e18f2025d35700aa03dc364804b00fe2bfa010c01f0956126c0eb80510042019c57d80fb01b2171c4cf80f481b3007c010805101ee2bfc02a80d926ae012c364807f80fe2bda06cc01f00a200840338afb01f6075c56180d901e903ee07b8aff00aa0ed42588af708522bd436487cc81eb2b0c00a802713f203d457b81030b42159c06e90e881eb03dc57f84250f2a022c29893bd15ea0354532806f01e9036600f802100a2019c07b8aff0f0a003c58380af160212ac24d85c109621e5404589f9277a2bd41c98a650d421122033c00f003e008458380510c5a2be4033816d15ee08244fc878703ae267c56183930bda03ea033c021003e01440b68af7001e2c1c3168af90956126c00a801d0946009c50d85c90b4e019c4cf82031586041404c808301be37ac7ab406794362bdc00a802713f203fc06d855521d1008602884ab093600840b6820b0b92082c0138015041a03fc24d8083095608140ae821914b20f0450c8a2313d6037473c82811e99008600784ab084a128c211802107020f941f18b5514b617d42a68fc5168900860108051075e104a010c051075e003c255849b0052005401380f706660cd40108255106e147c06c806703fa043c02681631b92040c2e0819c80cf12ac24d8015004e171c44f8067009a043e8848aa280cf12ac013816100cd036602880f700520ccc19a851f106e005412a80210402081c02884ab09360054013815d0422171c258810500cf442452c8a1480a3003c03284ab004e0144423806701b2100c087812f14020ccc1968201040e2a4c558815d1e6e0ac4571412f8956009c102820b041a05745068333065a04bc4f889f3056227da087c01d09460194028884700ce03640878099080612ac0138333065a0cd441b81350416057479b815f14c629741588a5e82bf01a40a6ce6125aa390209ac01d094602645268ab114e202340348e60821f08140fe8a290bca0ccc19a8a9314e201ec0348e4081b3019c0328051108e1e94007801f084e00745838afb01b227e41d0810f15b20cec09a82ef03fe0fc42f3811b0e1a1c9c39187370e6627541a281d50ec2148c202866902120f4c1318aff120604fe4ca9480826b007c0288065108e2bec06c89f9021e2b6419d83a1001e2c1c033830f0f4a075c522810d07aa053409f83d5021a0cec1d0830f0f4a240c1b688df111204d453283310656057c5444135874201a414887b70269053638687270e46148c202808d05ed043e007801f160e01940eb87e326924bac16890b30b9a178c3918a450a462be40878405021a0f64131814c81b301940288847003e2bec0078b0703ae080c1048345257e0522033c06500a2211c0eb800f003e019c5838afb01b20fac3f1934925d60b4485985cd0bc61c8c522852315f210141ec811304c6043c0a689f904120d14619414d8f4a0e842b08135115e4c9c3ad88fe821f108c923816881b301940288847003e019c57d800f160e1e940eb842315b20cec3ea80d905de09d410187270e462be44fc8523080a043c2b083a107a6098c480836d1212243c4eb888913964f0c0bf8135035e01ac1fc40d9803e019c56c806500a2211c57d81d7148a052410489f9021a0e841ea87d500ca211c00f8afb001e2c1c3d280d9121e275c9e1814d115e26fc0bf81af07f215d44f441af874201944238afb0efa0154229862d114a2be43ff85610dd20f0c3df417f8742125c362414d821a0f5419d800f003e2c1c03288ff027e1c9c391852312e210120a4c0270956058c00f8a4515b21f5450d80a30292243c48888f7118a05fc2cc85a715ee))))) (q (q (q (ReplayFast.packedGroup 6 0x19c090c42304461352033c02f00421cfc0908067044e0514017802108461ce41ad8327044612045888aa900a6113c764851280a3108c240814504462c440288a9b1d924ea2090c067044e0514084c42304461204588822f1515019e24d8109137200bc01084230e7e019c322938b06b616ac028d20f10a23d040288ff080cf05e42118427005e008439c868b021220e41878029002a0954193806702fe2d645ae877d024105fe211802f00420424014801504aa0d6c39f849b137205fa0bcc423084e00bc01087390d161cfc24d8109137200a400a887110e6216c11a825506b60c9c0bc817f80a648342d58851201505e6010883916922bfc5b28b59156a07e41cb83db0a5a1c4c9e04109805e008421384232336014c39c873f0d1605142718b5880a71a6c353842708461ce434584e8805f109c2118a7d02f22d840bf81a700a6466c34d8b690d161ce40174053834e05e45b0810916da29f4118805315a9069e0bf817916c204245b68a7d034e08c40d741a782122db436481a6835f545c56a41a782fe29f42118b1900da4ce475a417f82f204245b68029002a095c1d4879702fe1d043e4417f82122db40148179002a014c12b417982122db4213879302f205fc0f486690e7e12220bfc1090d7e2db20bcc10916da1e4c213826c821329f40bc810902fe2aec12f8839061e109c21187390e7e1d04a7e8669028a2da43bd822702431a7c0908a4282ff04240bc8029002a1cfc19387410c8a09440a24109803e2c14196801f160a003c5b883e50f5e05e453e839f0f4a0c3c2138029003a2aec017825f25d620c4577876106760f4c136833303ba089c9c5827716d2190c34f8109259e3c520bcc17f1576069c00f802f001e2c145b892eb02f1069e53e817f15762d84352839f084620e452789c711be39d458c8741090105fe53e817f04c2065e2418b6882ff2d8453e86a502fe20e452789c711be0c3c78a822f064e2a7a0bfc01f065a2c120bec4af094d05b61f788ac82d3217c3ee41678aca0c92070c46b01c1057e3c788e6825705bc095406f88d201ba092c83d024905763c08264829f099c15b414990de54d20a1c791047904d628385e8825f0f94ab340218fd60082071c16f01c504762608d88823712f475141178276094a087c2c9043d040626094a081eb016c32740eb8986487a04ec49f112d0256311809480df12e4303402f804200ba028c0ad1ca100be21187370446120458c402180ca0084028802f00de0a4c3d7814b01d60eb49e282cb013a1312077cae3007300e454940eb80a2008400e84a3013e01440108065005e01bc14993c507460dcc07a817d07ca22b40778847141229ec55c81f501d503be5388acb14022a4c558829b01dd03d60288021096501be107806e815f0074251809f865a0b7204ec01d09460eb43ef406f805e0144010800f00ca12ac212801d0946009c211806f07560cd40be809d05b210645b7853d07c60f7c52d809f02c64dfc2a68b450aba069a037c051004202bc03740d988461642037c0510042003c0378abf00f30cb420b406f801e01bc032802f0a7a29fc06c8ad716de1aa41cf877d02960144010825f01ea0eb40808419066601e45514101873e1e9421283e307be059c52d836915e61e7c1508b35168a099408994ef139503d653f825f141a0c64a4240d9801e00bc5b7877d0296014401084ad09560e8c08087a104d21fa40b38abf1e5a106412f8389061e0024a428a0c80df052c01780510042003c02a806501b22dbc0e98b650a7a29fc3be80f504d22afc12f806f15ae1e8c0a18167141a1064187948480df1a8c211823100de28348688b450aba274a037c6a30db201bc58a40f596ca2dbc3518a7f005200541d683a31152283456b86d900de1f9411889c70da2237c2418a27157d03660288021015d0336034806d13f502be16587dd0989028e3ab8a7514c208cc52e403985622ac2017c0510042003c01c80a3270e00ba051c3af04d2126c00a801d0946033201cc051075e0084134849b002a007425184530072033407b814b0f5a0144010800f00aa12b425581d315ae1e54080826e8073114c02883af004209a407b800f00aa00e4286842903a62ad49e2817d015e0ccc53a8b59152e0e4435080788073114c02883af004209a407b800f00aa00e425881d316522aac9e2817d015e0ccc5358b2b151a0e4434d8078807301441d7802104d2003c06c85c50072028c34a8a0d13e627bc9e2839100f20ccc4f840d981ee0ebc3ca82251651028e1c98051075e008413480f7001e171401c86950d6a03640518b65156a4f1403c8333152d036624d8015003a128c53f80cda78a0ccc042831081470e4c037897900cf097c1308ab680a3003c00f8055160e0144561806701ee02bc07d8aff160227e41c980a308521a6457b8795277a299413089888147007c03380a315f603ec4fc80510956126c57a808b0b8207d407a40a380ce007c03fc16d15ee033402a406780ca007c0108b03108e2bec318801f00ca2c0c4238afb00a22b0c1ca87890672003c58380210b9a178c2f38af9148a044c0518ad90faa019c03f89f90ac203641fc810f28962bdc2dc8632821f007c58183950f4a003c58387af00aa12ac212802312be259c4b2934b29de27243e593ad03e2464c3268af7023a2bfa06cc01f1606) (ReplayFast.packedGroup 6 0x3c13c802f093600542118223265204cc57a8aa9162e021418d83cd27fa0abc0f8416d801e00bc00e84a325ea099c0a8816d02f3108c1118b1e82a3003ca9b406b80d607cc0fa8afa80d727e40fc8a0080271a7427c843b24e5003e01781a9001e008439d802f00d5003e00981510d9a1b0c3658695084e108c284802f16d22c645b68b61001e20e439a887710c22d4c5b8856f291626fc4c787b91576099ca5541518026109c211850902a21cd42ee41518d9a004c1d586c30d961a5421384230a12052c007883910ee21840bc815116d22c645b68b6115de2d4c2b7948b137e263c9df87b92252280c55d85d114ae1ff45a141518d2a1b3436586c30026003c43b886102f21cec01781a5080e0eac43b87d104f2007425181b102662c5c5888b0d036a02645238151024a2aa44f089930f7106d60148015003a009c866820101a219e44fd41b1829600742518025000602cc0d892f5013200040de82671bee4a5a0d8c4231bde41620d2c013075600bc00e84a3082238440d24179963e2d5427c8002801f004c010800f25e62dc2035c01d09464bd470894150e6a000402a40138d861b2c34a802f0936005400e84a3003e20e439d87350362004c0428ead152e2a74544877f07361eec4e5935f00d6099c093d0a1060d01ae00a849b010a007425192f515023a5c82b86510369004e00f8735005e0074251801325ea3844a0a40138026073403581b1003e1cd441c86cb005e1094211831b024e05e41c7839b07322b4c5b68ab91412446c133830d061607841b48b2f16de0e0452a854d168215441ee417980260734035831b003e1cd4365802f03b6004c0e6806b063606c400f8735005e05e40f48aba82f300bc0d881cd00d6004c18d8127003e1cd439d88390d861b2c34a84270846142424d801502f21eec4df898f277e07640ea81e1156e2ad455681dd0c6a10ec40e91d50d0221e42e6825d26520a8c04181ff11e10786133903283bb1cec2118ab7156a2afc556885f08762ac407584f90ca249d20ecc695003e20e40d886cb0e7605e43dd89bf277e00bc0e6806b00260c6c093873503b20774186885f147e2ac41e781e5196107761838abe83b3004c0e6806b063606c400f8735005e109421191d50b9a0c1c51f85d9155a15341ba9502824f007c39a86cd060e2aa2009c1cd00d606c400f87350e7620e436186cb0d9a1a5413c802f024e04cc58c8b1716221ea40bc839b0c6a1eec4df89cb26be07640fc81e503da07cc5868a47143e27ec42f834f03ba07540098b0901622c2c3e884ff1b6222320eed1d90ca247ca0ecc39b03e214b41e481511551049e0178423024e475c8f0846923c5049e0e6806b0362007c39a873b10721b2c34a84270846142401781d916d22d9c0bc839b0f76272c9af8127060e2ada093cb670736007c41c812683b300bc0ec843b003e20e436186cb0d2a07741e681e1011a075452a81eb03e30e6c1ff891b13861eec3be877f16c107ae0f281f327a227b20f0c3cd10722d045a18b3b0efa0e6c3dd89bf1396263c9af87b907fe2d140fc885f166d077600f873510721b2c34a802f03ba2d045a18aad0efa0e6c133830b0f760f2493841dd8362007c39a88390d961a5401781d5100e054455c8abb147e1df41cd83cf03ca1eec0bbd38107fd01ae0d8801f0e6a1cec36186cd084e108c284802f15fe2c0457a806b02ee07840ee8aa703d3099c403830a83c3108c8eb865123d1077621d8af903aa291404681d9a096115482641d5884a108ca094177884600048eb871923b101ae3668af5084e108c2848b01003e1cec0178425003a128c0358001013203ac21d941315f103ae211924f018a3ba2035c6c315fe109c2118509160218d43668af50d962c0c00f873510721a54017806b15f2157421d948b137e263c993867d0d020bcc12e836b154e1504186830b07da2c1c2ec8a4480d71b3457a84270846142458086cb16061b0c57f8b050362007c39a873b10721a54017880727a227e436c89bf131e054455382630f7253a4583843910be2bec035857509f207d40bb859d1dd63c240758f0a839b06c400f873b0d9a00bc0ea81cd15ea07643b181dd1d6e02ac82041dd816611b472e41d58002468c8c180c51d6507360e681b1003e1cd439d88390d961b3401781d5162e076418d81db860e2ae20ecc423230e461422a918283ab1b2c0bc869507361eec4e5935f138e261c78286c30d9a109c2118509036a0c1c5528ab7156a2aa41d286350cb610a42d78aaa839b06c400f87350e7620e436186cb0d2a109c2118509005e2da45b68b610c6a0e6c3bf87bb138e272c4c3935f0cb600040da8307157506d618d852d230e02c481d41b1803e1cd40178297035200bc00e84a321424bd2017c02f066a007c3a0802f066a007c39f8839002a126c19880850946007419592f504f20c3c21181b1044e120411184c502662a2c57a8b1903ae0d7c48d891d122a23dc4778521158a191458887850dde18d432e885105a906c60178335003e1cfc00a849b0662021419584a3003a4bd42b1818b884612041118a8b1622062c42882d2803f007c0108b04835f00840078b70834f1944219417f913229cc83d80bd1e7d05e6213877b0f0a1df43388b5c80cf01a40339373021a2952033d373169e282452a81e7268500be01780210e82)) (q (ReplayFast.packedGroup 6 0x264017800f0026007c0558a7d024a17ec09080010e6a03ac0ac8a6510c229fc0b58179240a065c0608eea832f031410841799dde031492d416b8b9a17440e68a6c82b329f441c81f902b205aa075c00f10b61b240ed8a6701d610ec536416b83f229f453d81d50efa0e6c53687bb0ab227244c0861f018a3b520acc5cd039a29b42e88a7f10b6198c53d8a630ab20f2ca1a412590721074212842314e221c443b885f14f6299453f877d06360e6c3e883d10f76297c4df93bf23aa51b42e6870d060e54242a68a6d0bae00040928209018a4cb424341258f52108c9278e190cf614ec44640ab80260c8c18c8179015604942418b0110ee2d2a092cab110ee2a9a055c013063205e40cb831f064620e400f841d003a128c0ac92f5154e2184439816b03fe2afc55c839f0efa290c4df89c7277e237c09281f5147e02ac2e685d1039a2ab2055c3191072108c38a882106ce1b5414780ab00da26c48394159907200bc24d801509062c0454c886110e62dac5b3877d148626fc9df812514a6087c8948ae902b20bb210fc5cd0ba2073459e41f58fa20c6406284bd09ee0a3c1b3946d104a1b542e79222832f065c55d417980260c7c1918839003e10741308179160a218443b887303fe2dc45a98b6d073e087c11287c1000626fc4e389c9018a031c27c88df13020a3c30e8b19044e07d49368b60844b2d4c2ac81db1685087e2e685d50ba2295c0e68b4283eb131c9df898f0f5218d43bf91b9137a13849ee87d70b9e15f44128365111905e600983231072007c017817910be218442d8afb16060e7c3be8a43138e237c18c8323154e1c9c40e8423041207d423f8af483eb098418c842300da13e41478eeb1dea3c2c5c18439101e266a0bcc013064612ac2518179160e06c40fa887915f61b240ed8af50bde2be403685570ba23c420fac42308fe05e4009832310e22c0c3be88391486271c46f839f0362007c1308675001e109c3688af500da0a3c11386710f3e2bdc2b484230b223bb20d8c423090218420bcc26110e605ac0bc81b103e908460638ea083ff007c009802f041107d6439883903ea429c569839f2a2507d6881801282f319d40ff887703ea21cc0368013018a02dc18c800f005e083c36880cd155205e47f742099c16483a0ffc3a3005e126c00a801d094607fc04190cd048907fe00f8013005e072c16741f580260c7c00f802f0936005432281f10d820214549932915160004036932082d721cc43b8013063e20e400f802f044e07d40ff816b05c22a5a0ffc877002609fc113831f003e00bc24d801503fe0214549875724da2a2c99484f900023baa0ffc227003e00bc17041f5802609fc1138319063e007c007802f0936005431f823103fe028c5528ad715962b4c52789bf277e049452082e9010605e40fe89f503ea3a843288ea883ff0b845498a9d1546293c4df93bf024a07fc51e401f8026003c21186e9003e20e439d81210902088c191831f16322bd4545886110e61c0458f8b1716221f443be9113149d007e374800f005e008400f81af14fa0f9418f8319153e2aec4a1870109062b545b08b69072208c43c6869b0c6a1c1c32b420188460802101c02f03510806036932a83ff0f8c00a802707460d5c1aa8411219a1e8c49f80fe83e309340b54155969e055455841eb95722c0c2548a5483d3109c33793070cd10786012800303bf02fc0628e40824f0074251812682f30f840bc416b884e1b3a060c0c122b905461078af4802700bc012400f82a2004c0078427084614240178b1903be05ac5a1855f0aba15445058b6d2a1a2cca0b5c425003a05aa0efc0131632109c211850916d2003c0178425003a078421d8b4302d7077c0b541e19632108c93d848d0d3a1b1c5b641df86ea0e1415541dd95f62ac42548a4c82cf0ca40b3856d0ace2d3a0b3ca0102ce28220b6c1dd13fe05b44fe41dd83ba05b42ad8b2483bb2cdc2b38b2082f707740bd8b370ae62d020eeca01141215644ff41db8956109425184230a8a152409185f483b30e54a67805e839b109421181230a9906d65b785d1169d06c63c4877d15a505ee2b0855b169d05b62aa854f1401004e007842308fa004c40e800f005e05ec1bb816c82f7003c00981b1005e05ec0da842308f506d621384230a12207413c813315ea06d413382a702da4f6c11383a5162e3c1456241b5903a12b4251872d15520c6c463417b8296003c00981b104f200bc00e84a3036a04cc57a81cd0e1a1c4c3a38aa90dd2099c0ec81df02f507664fd93db03e60e6458b877d0511073600981b1005e003c0da8af507a22074010883928da277c9a582a702da089c1d285ea836b118c2118efd084634b492741b1805e003c009881d075605b20d2c2af0c5e2c4c3518b6682f3126c00a8273010505b621384230a1212b400e84a3054e0aac13392f50e5a4ca498387468027008400782790846004c439887710c22dbc5aa863708fa06c458f401382da008400784270846142413c802f02f2075c0d2885b10be0c3403595370026189c5818af50d3a1462009c1f916962d3c0098b0c834b075c13c8423160e18dc0fc851916aa21c45b7869d09022c7a0bcc16d001e108c0d2847d02f10696007842308fa0c34010885b107206920d8c69d09f215bc944401388461a748f3831b15624f440098aac834b) (q (ReplayFast.packedGroup 6 0x37e007879b0f221e7407740db80ca0024009821700d6003c00a802701b601e407f80f10f221e7406f840a81e321146e7800f015618041e08a39166a147407840db8012004c10b806b001e19644fc8a1b002a009c07f8af70b46036c85240f18b46429206fc015004e04144269465165e28cc5698ab90b46037c18d90be81df0024205800f15f628a45928b4f159607b41cd815f2696519448c8ab106364e5a060c77f0d2e1eea055c009001e1bac205407b8f5a1ebc20540138026009c00784ab27c5004e00480132822286c51481f9111d004e00784ab002a128c013801314b20d0c9e88659020a1e7430085ef096e0024007807b15f60094191832114e21604549407b8012003c052807b0049029657c85d1160d01ee19183210086160454785d11545010e0558a7e8027003c00482131d1a286c514804300260c8c18d83211426285c50a83b104ce1c140a589ab07161d7c40c404387da070c1f88a17039a28e418d8a250ba2473a009c2c5001e005400e802727a219645128a230a9e3e747658fad020a02843ce904f0c0248149e48a3880130024009801d0946384403d80f0801301ec24d80150026020c007800910de029420b400980f6126c00a80130106003c0048411082e03041b788030566042c44781cb0441002603d8009001e03bc5928113166a010c20683af00ca21045974113802603bc5348009144601ec007801d10b250b4209942b240a06ec08984d281df03bc007807b0026044c02140f1893600540784113802a009ca1840f181064ca2077c653001d03061bb83830821022625580270fc220140b0941080f7003c436800f029601ec3cd860106660cb4092808915462afc1588af281130224007806510820b9c0078333065a04940894089801e0ccc1968125011203ba057c00f013f10941a44089801e10941a4807b801e0ccc196812500122b7454682b1155501e632c800e8027004c007807b00f2004c057407990da003a033c0f10f360182009c00f10da01940fe820704160024009877b0f361e643c88b2513fa2ca40b38b2f10822cd4a3292f3155629ac18c825f0d4a019a009c00f10da01940a5820b001218040098061164a2cd442082e7165d018621285bf0a61004e0a5800f0c0221b4251801d03fa0264103820b00120054212802703224e0c40b86ff2a4a12ac25185f50052005407c84cb02ea2c945248b35151a095455585d5066a0c540094009801e00a4060827900c21e749c484cb0746002403c819110da4e0c40b86ff11a501e6030800f0996126c03c89b900f721b420b4079803a018400784a302ea0c42004c00f00c24e24286849b002a128c013808301fe002449f81190989018603d80c10a1a003c04f8a6900c221b402a851704f200a400a808880c3018400a850d004e027c082849b0106003c436807904e10186007886d00aa143403d809f14d2005406082790052018428b8089a70609440bc919680c300542868027013e041403d8a690936020c060800f003a128c0308a29011202640db8a5880c3003c00a850d004e027c082807b14d2126c04180c10112003c4368065003a128c97a9205065a0184309826a813f003c436801d0946050c04f84168287003c24d801503fa050c04293e72705050e251801d0132030413c8015001e00a4994833304a205e4388408984f200a400a9329066609440bc8b811ced01ee286800f09560054013886f00f6082c2de814902b20d640cd9427031101ee286800f002a009c03d9389028603fc1c0800880f7126c00a8083018214340078027020a02240cb817900f5065e43784b304320ccc9944089801e21bc1d6820d07cd01ee13c8029002a09442868027020a126c041807b14324dec4f5407b84f200a400a8251011239dc7a4806900f627c20bcc27900520054128842702e7028c3cc816b8dfe19c20acc00f10de082c2de814906b2067a0a1d38910de0054013922b25d2083407f413f8ada28342a993d1168904963f08bf6822705cc55c410d862a0092060c0c1021a044c0a5800f0c022dfc19a83ab1072126c00a801d0946556c97a81250ae104be558831515250496092800e8227003c5bf8335107200a400a87990f3a4bcc0898259024b1c141f482e482270cd441c83ab100e104a086c00f084e10940868a7f0f5e1f6c097811314e2052c39181250ef229dc4c787990f221e744df8a7514f6298434b85652325049638687db0f5e109c212814b28ca1c8c3bc8a5f14ee1e643c8826314ea520453d4113801e043453f83e5018220e4a1685cd025e1c343ed87af084e109442b8863147629b4089814b01d65194391877914f6297c53b87992896098c53a813f12c5043609080c11072003c0928a7101d629ec2868015004e1a540a181d7041a081410589ef01fe28ec509856d0742036c086938912a229820a1c2cb087d01e600e84a300f24bd2075c05501ee0b340758a74824b20e402a884114f603dc0a18a750d9203ae2148a668183003c4368064815705ac2ea8a3a805f2d245a78acb0efe0762010c32303f2450200fcb5d0d3e2d62009c08d20a5003e007802f0026007c0558021035e29f418c8577157502ae009800f084602ac34a81210902088c191831915ea2aa443984830a7e2c4a055c00f0156030453b84830946007497a8202818300bc0d484a3003a) (ReplayFast.packedGroup 6 0x1e445a48b4f046203fc060406380122bec009800f01422b2c03c877b0f361e643c88b49169e03fc0318a7104620302031c33106562a4c55883cd00c503065a7830f0d4a4d940aa8327152501e60048afb071e052c187800f0c022d541e883f7123623dc060807900ca102c5bf80f714e22d2411886b881831c1437f8a931a822d22050c14b00260024007879d0c02028439f873d00ca4d5c20540a1801e1e740048afb0026205c03cc14b0c022d541e8830f084e108c41c87390e822194334868b169e2d240608b4a805f0024009800f003a128c04c802f00f2124c0ee4079801e1f840048afb149a0f3c0f284a3003a02640148015042608540338c71164a2b2c3c7806315260cc419393830e0a03b412b8ab10e8224e45a44063871e0c3c2138062805f002457d8a4d03ca00ba031c3f7123623dc6a0834b1692089c3cc826c805f009c2558163005e504444e8a28805f002457d8a4d079e004c187800f042608541e2806718e203545928acb0f1e0e3c780834c8043076c32c8adf0a9e2b72009c06300ca0084009800f10ca2154017812900f20284012411980ce037402f87bd0f022b1a050c1d70012003c255842509460464a5382150bea019c150832101410466072832106362a745518a8715021f64133839b07f6049c48b870d104503061cd8177018103961e883cb15e501e6094802f00c6019400788650042075c0098029002a01e43ce8c7101f2059c07282550dfe072c8ed8fd3017e4962072c00f0f3a019442a88650296109c2128357024a0ddc1c688030ef23ab43e78a9d14ba2a8c5498a97021a293a03cc129001e109c014801504a205cc03c40a1953a2a8c5468a3d151e0e6c09b40798026018c0948079023200a400a825100ca003c432801d094602843f0870301c90286009819d004212ac01383c502c6059c0db8eb9208602847cc41198042004c00a80270232040a092c42702d5046600e84a303f6039207cc0f900c104361e889bf13964efc9af882500870ffc191804281b7128c21284ab0bea0a841cd80dd0f7a26fc4e593bf26be03bc06d852d157d036e1cd83d10ba2036c4138b2b0e262aaa077c52d1559036e2e88137104e294c3898a3e805f003c9b5800900c60194007842701b603bc37f86690d861b04532802f04022bd2077c00900c60194077873b036103be031806501b6002454480210026003c0148015027a206456c87691d5a095412c82b118e22a9c10a904704ce43bc18140db80122a240078029002a1e643ce880904b23ab2031c009001e20e4031840b2706519406d8a89021a2a9a06dc00f0012102ca3280db109a0cbc54e40db825e0092031c00f16fe003c41c802501e24e0c017c00905be2992010c0130012003c01780631072052c300840b00424e7c0354021801e20e4004814b0c02102c0928b7f01de146c07b811901e2036c0104119801e2d240788118824b2dfc01480152706523a08cd1310462545c56540f186360c8c1848a5e81df03dc0078b7f001200a400a804b158603ec5328aff04ae01ac4fc806904623a6a031c06500c6003c43280ef01e24dac54e4089839a2d02031c02f001e02ec032808901e2018c9b58a9280c7004c01780bb00ca02246e7800f0c020464213842501e204a40928a870fc2018c3bc41259546066c0a384ab07721f6444e8125121a463a094d36b001d04961cd89df024a2bcc1e888250b9a17440e68ade824b24642cf4119801e0024078936b1511044e2e681cd014903c601282c31ef102ee3da80aa8113003c009800900d6019c3da80dd18e220e404481f915ee2b0c3c0839500be27049a5819f01aa0d32044c00f001201ac03387b501ba31c457d8acb03ca017c52689c11396529c9a5935f15c6269c19087cb1526089c38282e8805f004c004800f0ef61e6c3cc87910f3a022403580ef01ba02ec41c8809033e035407881f916922b2c017822704660ba454940f195fe2b0c0ec822704660ba454440ef80122c0c0fc8b4e81770194044800f0f361e44004806b01ba03bc30b91f501763fca077c00915f60fd40124089801e1e443cd808901de03c407fc16701bb0ca49e880dc81e3003c3c8808901de0024032840b01e22beca328ab1063644fa078c065001e1e743cc8009003a128c4268aff1586519497a8aa7205a023452283790e1a1c8c580869704c6464ca9d948081df0024032840b001e2c0c5a7946515720c6c8a080db8c1e44fa044c00f0f3a1e443cd8013002a009c0cf810301b6022419493d101ba037e5a7854f168103762b2866481b7003c404879d0f32002401480151586037412c8a850642428c7bb4089a2be003c0cf88090f3a1e443cc80090052005406d8b0316ba022406e8259153a0c8489840dd90120b9206dc0d510721dec02f8395266102263289170802700240078015004e004c035821701b620e4044877b0f361e643c8879d19be20240b3812913d6288c5168a331432037484f90a90ca20762044c0df0012004c03582171b9e003c300808903b628e425584a30bde28942e884b68113036c004801300d6085c6e7800f00c6109c212808881bf036c004801300d6085c6e7800f084e10945149025011302243bc40db8012004c03582171b9e003c2558427084a009c032807b01b62bec51480df01561de43f08b7f02c229c4876832327ad)))) (q (q (ReplayFast.packedGroup 6 0x117c32486511f8e24dc7c84043803e002400780f106362dfc20594651562213455c40218296003c00984ab0936170c3cd80210012007c41c860108162dfc258808b0a36085c0668e9e803f004c007849b084e0054212806510162014406814b0ef2007c2df8083004237342898d971bee01f401280b71af100be2ac8e30804307b40fc8a28803f004c5348065005e007c00784ab09461ecc1c483830f5a1ebc9f2805100422b2c5928b55166e2d3c1c7805f026e26fc526890b294e07ec571815b039d008603287af0f5a1ecc017801f0026166400781f900420e6c08c89c9139626049af861d0c4213e40298b4501de2c2c1e8814f0085014e0fc852d0ba2174c55f8b1f14b6053ca538a7f01ca0c8c1ff40218956128c9f287af0f5a0e0c3d9802716de2d0401085d1294e4ee4a528dd480a31eb43d980dd01be0ca2017c02f00a21ecc3d689b71c0501460078013100a202c333402f803e004c007880b002a109401385bf0cbd007e0078013100a202c0048427084a0cf43bc87b306ee1eb43fb801f00d605ec01785bf042e374a017c7ad0f6605ec53481911ba5007e255849b18e24e6a009c009001e126c00a80130106021400f833d0f3a31c407c85810c0201ac0298063005e014409e80e500c22d545068b3514fe0e64191806907fe07dc48d80d513860f0468d8b6e80c300bc00f833d001e1e7430080150936004c042808300c6014409e80e503e231c4029800900d616040338a0114e22b8c5a4832300d20184508876c80cf003c00a849b00260214041801f0f3a018c017805110321f3c19e8601027a03940f88c7100a60024035858101f202241cc8067021a2b745948a6b016a0182044c9f713de0c8c1cb83ff122e4efc501912913da17342e881cd13fd019e00780150936004c0428083003e1e74031802f00a220643e7833d0c0204f40728c7100a6002403585810732043468d8089064601a403081f700ce2bb2044c00f003e126c00a8013010a16040f18a7a80c30e642128423064601a41ff81f71236245c06a88b3277e1fdc1e0848b22520dd419f8b40805f018c007801f067a1e74300849b002a004c0418c7100a6002403580850b0203e457d802f13f22bdc5328b0715b20e7403089e1138622cc68d81311606019e06a83c0803f002400f800f00ce2c1c0288855102d019e00a849b002602140078705103a002400f802f15b22b0c57d800f102e20e403089e11386076c57c806705c62c0a033c00f002a126c00981e3010901863ec83d7103a280c4128113148900be0048afb001e005424d80130106007425187e1294e124c04c8a45154e079c046902d030a0f1a00fc00f002a126c00980850106007c565838f00c601440f18b4f0f0600bc09c80ff0f7a27044e5934b26be018457194a70926293455881e50a5901861c789a706960c3c1df402f803e018c032800f159621545aa83d1002a126c00980850106078c5a78783071e1d843e787e115c6018407f802f137e27044e5890b26964d7c9e1834d07f6051c06a81d703310186004800f00c2019c06a806b195d018e00780150936004c0318084803f003c00a849b0026021400f806390724e0a00fc00f00ca2154007801f053e014e0ed865902d900be3de805f0f821dfc34a81e9159d0086569802f15d9007e0288021003d0146007801509361c24009402183f2003c00a849b0026021404181e3004201440178ad280a31f8407281f9073650bc08c4021801e005424d8013010a078c3f080e50f9e10945768ac100422bcc02f89bf277e20942e685d105422b7a00fc1f9001e005424d80130106002400e84a310321e4400f8ad3005e2bb4a538493013207ac0c29316805f0e3c5b79453122e4efc8948a030b9a06d40448a54803f003c3c8877b09360054009808300ce07e41cd80ff0f7a272c9af801f01ca0fea00fc39b03f2003c24d80150026020c03380ff0f7a272c9af852d084e108ca53849301b628fc28492b50646297a009c013001e109c211802f00a21e643c8805300ca1ce43a08855003d014e13c8009001e20e4205946527060cda028c02f0296004c007860100a2014c39e881680a7002403287c5081501460a5800f0c02109c21187390e7e1d044328669003f1a2c0288053003d014621184270e721d04345806300a2098424082231625018e13c8029002a0d6c12a8109233501463a0873f10720c3c004842302fe075c0d884810446014458f822708e100be0a580130012003c01786010072299428d80628073052c00786010012109c00e84a308460cac5bf850925ea102c032873f0e8219a422584230902088c0d28b1f02662aa46f58713201900be01780130012003c21384230f361e643c8879d00722c0c57b8aff14ca2b0c2b283310a122a2458082330b76274a01cc00f0f3a1e443cd877b005e004c0fc8039158e2b4c530884d073615943de832b1396093c5524039801e1e440098039088a018e0328741024100e61c7802f03f2003c3c8879900260c3c198832b00720194426845f153a2ae46a083cd1e0100e6014801306620cac251801d25ea003c3cc879d002a096439f8741031500be0098009001e2bec017806300d607b451494a718e2019c5718acb00f229c4198832b007101e6187800f00f2091c0048afb169e02ac07f8887134d01e6592878f0f32) (ReplayFast.packedGroup 6 0x2a600180a90be1029606580a481571334036c18700d9029610d8884814737ac71a40a18216391a04fc1df0049026625d845501c5007e0db801e812f0a5407a408d85fa025a045ce8902e23b72044c2bf1f7d02168ad8f4280c31b8c03040839fea01bc7ac407f8972039a03ecf391c023fea03dc4bd0976400203cc737202501c69f38011099e01b62c781b880d706140484069a7ce00344ea902080871b5c164804280cf486c2894063800a3982030c59300a1017e26780730b1213cc028405788d608aa004c0090fa5002e004800a80ab002436f4053801250a2028c0090969012e28889570045010e25e92c88073041ca009104805f0b2400a402988aa2292011c4bb0b590086288860d0201007674f8467003a02b4816401d805e00a48a5801d004202b40628039057e452410d8033009e135c2308421046e2d7c49689251b96371c13d828311d624c443d8111004500e6017822722960074014802122b21ba423087370902051446b82c922ca1944650402f805200bc26789b9086500be8a5801d005200848ac8737005e118426b84bd22aa452438587391c1100be39b846109ae12f48b091750e161ce48bc861922d900a600e86e9018a000489d401d8172007444784c51f121ccc343401d803a02b4062914b009e11842108029205640e481b9307255640a40168041205e0a1480b84b925ae19344968925125e235444a8071043621ec06b823880530314014802513aa0034015d2ab0a2500a6015801d018a452c8a380292286116c89d401d803a03140178737004900be3b5802b80424562014d145260e44c2013c589244d008e10d82c90dae0aeca62402180ae452a00fc18315f90076056871e802b130c36b821b25ca24b449288eb120a03cc43d4013920e0a7a007c57b1f69002621384250846003c009801f00aa052c0048021002a1eb4166879110ce2dfc07b92db0ef218040288375071a1f3c3f081d301d600bc2a487a7064603340f9801d16162c442aa8038803b007c06c8054802b0084004801f00aa0194107802b002a074c421804b165d0056010820f003e126c00a800f0026008c2de8083029600a400e802710ae51940b48601068a1e7495f81050086291c55480d1032a2b6a021c01302d2003ca3288570042007c02a80530057083c0a5801f00aa003c3cc860101b2010a011c20f003e015401180d9162d008e010820f0012007c02a8065108600ac0e98b35027e008a015c00907360084107814b003e004c00787db10ae51940b4860128a24e8401586950c56173402f8021003e0154029c4230302014c0468e5480a7008400f81a300a900ae015827900a6083c00f800f0fb64e840a586010026514442b81a50c560084004839b0b9a10ac02fcb091616531c523402b80a6007c00787db2742052c300820f058e1b44069802b2335014e007842708461c8c75e812c8057007c010800f0fb64e84028814b0c0200543ce801302d2126c01380a3022a020c1a2810511ea00ac6f5907680a3008400f805501b22c22021c009003e010c03240238296003c3cc8601003e03dc011404b962e10a45ae402380462c7a021cb1710862c7a011c00f0f32008c35786c3029618040048b6f14fe2dac3c0832304c2092a01cc4290f162b6c585833b09fe122c45788b5111a237c3208647051900be4fd842914090026004800f005e1e6c57b801f00aa1e6457f842902a100be211847f0086002400f801300aa003c57a802f14ca1b0c01c402f8012010c57a804b1602007c009807f1606003c13c839f00da1b440928227135223844e5815d005d012e004801f0026015400786af007300e457f4043aa6e00240118aff003e0154009800f15ea00e6214802f813e2bda011c00f084e106a010c0af0025007e007886b00270024007801f004201944328b030012007c0108065001e004c402880b15f612ac21384250946052c42a87790f664f9457c80a5005d00860108009003e003c41c80550296008c2058b030fb61804a3293690f361e745538aff15ee03fc561842915ea00e40218a650d4a08c43734043803e002441c8055001e052c011840b0c021e6c57b84270fb64da457f842915ea1e745618b0301fe51945538021084614243668b010b76098c8c989bf131e5204386874280732bfc581842708460c3c18c8a650a121b3458087450b7618d4131870d12da464a011c839001e1e440118009003e02ec581883900422bec009800f0956126c01480150b86286c25881ef042e267c5bf82351586095c5328aff046244ca011c009003e003c5bf8a6501f627e40348015004208d457f80130052009c2df804b15ee2b0c12b810326a100860098009001e12b424d84270046128c374880d00ca01ec1a9858c803f007c004807b0026003c256849b084e00a400a8023094600842df804300d60fd40fc81e518e2052c5658a4d0b1a529c0128ae300a201e4538833100722a4c3cc825922110146289883900aa003c24d89b9034e1402021c021003e20e402a800900f6004c00784ad0936109c01184a3029616342898043004a01442d88f79137244cc328850080a3144c009800f0b7e20e402a84ab00520054a3e819100fa01441e08b7f046a06ac28d8257070e090c1188f9080a3144c41c805500fa004c255800f0b7e51f40048029002a0d8c20587db26d2)) (q (ReplayFast.packedGroup 6 0x25c169408589ea0bf4a0681c1036e53fc236808525661924981894b21ea3f847b684d70dae15fc21640858e6e13d417e940d038206dc0d094ff011d01f6262804d000e02b406a807d01fa3cf40058f410af612e420f9229124a554c79c407d801602b47a080d50e1a033403e800b1e8200d4236860d0a22554c1209303091e15fc4a58f29015e0212026c007015202e47e580b901863f0c02681011f0a055c49295531f01040600e805d006a11b49e78f8121da1834288857f28220402026c0b9009a048405c846d003e12dc0ab892501263d32026c75327320bec02681219ec6136c25c841f0afe1b6c48289252aa63f02089c9b30225042e2428fdd0ea604ba04ec04b02a5014e7b489b31f01009e267807300a61b942768193219218949ea809d0012150c01340eb8a860272003c025000e3b52019c2c9086500c60758f18800f001c09980310066482406180ad003a4f9c00689d520b103068d788d724fd00ce01894ff018100c60998007018200cc018920900ce035a018d20901ae133c4dc93f901924644934941d006212f490190c1221612dc210804f27e100ce0998007241200cc033810a8067030409980072412030c8a482ff019e0afc9fc9269099e26e417589e7242206f40c993f9099e13bc02e9191298a0ef497786751336114488281350fd6186a018c033006242c203dc00b00f653fc7008fdf02423ffa099c0b91f7504c6242812f9bf235c4a6c837506e6213a096cff7023e2ddc7b741299ff62ce480340ed8b0a03b2093cda71672368a092cff5282e3da2090cb391fe5047e7fb860520050476a628f9a82334a7c30292a6822b3fe43029004800f001c012401f836e143c3f7801e82274e6417d804c816302c474f40ef8bfe4a42051d3af01dd01360e092f1003207242798595114630c4026876f014504461bd80ec821b4a8446b91be81e74484870812b24f903be26c85ff2105023e7f18f6f200615fc2ff808f1fed03363fa80cc800f3b5407786f10216030400380f30a26357408640f38192442a003c6db0182032426d8111000e0594885816f01e6430402083270101001e25d910b0afe464410d82c901e60baca62946911d2108400388bd057a480a079c2ff2732480c55080f3096d044606080c9135a442c086d0c10256481a085c0c3229103be76a814b0de2030476a810b01de380490840ef819203bc08681110226484400592f9223e499c0d0857f0bfe023c9314113a4ae002c92a4111a4221cdc46b920c821b53fc90840ef81de042e061916929fe0072077c4bb019203bc21084d708c2042c8d590f9001638042bf91a9293a469a085c2d71372126424f921102133efc17e94c081df03bc8d594ff234103be07782d71f7e4842083c6ab20ba50ea082c6db282d040e01f823a81ff40247ae8e811ff903f626e84d91e7903ee25e84d708aa41ac11b403d807a012a07cc4b7242248f490e90cf01ef17fc2bd8455017503d622e837b01e710841a340f18af648a2077d45f1c2d03b626f88e308c903ae30285ff1e1d037e08f8105206203f2053c0bf01bd01fe053807e802f005c3e140e58342023a05ec0bd1f16030c72940e389de017440f84d90c12251c06e871d12820bac33a92a92952114205ec0bd01723aaa06fc0c51c990376277805d0c12139440f894f128e1c744d789410cea4ccc228849501c9036e4a3827c81b327344a440c1815a416202bc46b0182015a06ad3911c95034698380a880e306140384039859200e2025c469009502de25c80b680af12e402b407b897e01ea065c2c1045102de239870a816b107c08e40af897a206a053c0b901b9028e0e0937e813f3f843048fda80ff036c7ed4055806a00f401d8e368017002c983873303c1002e00580028093486c06b400b801602dc02a8ed68017002c02a873312463982005c00b00e6134402484ed00ba279c09a868529b10156399876a8017000c05b800b00aa3e5405c8eb480ab002c02a8e3d0146002c02a94ff1d05015600580b901c602d2005c00b016e3b5c0058e410e5e015400580a71cc1015604f805d00ea13b417f80d113cd002e397800b016e02e404f8fe31f9e11e425c807f260602b44a58f3500ea01547f0827d0e623fa2005c72f017211dc00580af0172037a005c0d90b9a027c27684cd00ba002ca7f858b018a0acc17f89e7037a0352057c0b9015e12e406c80b929fe032c03f9303129609f4398806481b30364073c0b9015d036605c809f00ea53fc02a80c51f61027e05b809f01b23ad471e80b51c7a038ea7f846e81b3027c5c0809f016e02e47ca94ff014703147c7409f81ce027c07180a70145027e06c94ff013d039e05c80e381c6392c9c880e31c960364a7f80c51f5d039629a85da81c7038c06c85f100ba2754072872f0195039606280c3111e1d4c7d885ff09b2279c0db8f610afe1a542da807f124a2504242950481c7038c3978e4e81c703642f8805d13aa38fc2c38e4281bf02b479940d981b21ccc05c80b701bb02fc76340db9c8a03147d440d9816e3ef206bc0c30039034645d813501a103562a380d18d12521c228402188d20082066c7391e8502de00180b7260e1ccc04f40cb9f66031472740c1a7a609f205dc517007a040205bc7330e5e10dc1118003004a031476a8ee11d6212e44b740b5817e3aba057c0ad1e61) (q (ReplayFast.packedGroup 6 0x66015801d0972107c00c80b9124e40147f28f71005e3fe408a858501ca4be2017c927200a3f947b8900f0b0a04447fc4019805600740c884b90b62013c017803300f2275404d83010032016402988a080f312e403c8fe716723fea03cc0691fba3c6c7fb406989b212e43028b3900f1014e0938d9c8067400c7f08da71e36401c4ea809b0602006402c88a0805f16c4493803508da12e41698431124a24c402984d9006601a44ea8047005e18142648079816e3f8a034cfe708ca0432029c4b908da00d42188925126224b44418f9b20063f847fa828509ae524c356855901f5013e2d8892708da12e420f8737096e01160228fe70dae3dcc0768ffa808b01142c284870c0a054a019c46d097200cc022cf6916723d9a019c6d50972107c2c29417134a249430292e51f3100ae019802b008602e47c44033805611b425c80b9200a53fc3a082ff1ff2403c80882eb01ba52c2015c4b9083e16c4015803300863e147c384d9256602dca7f82ff125a249405e82eb135e48a42e79440808753fc09840338b62010c019814713663e147a38e8100a500ce17f82eb29fe010c2d8846d0972107c019846d009d010e2d88f79008a0a74277805d1bf2064409d840906a2037c1db86bb29b100ce36b8f73200e1d04a0b80db00f100ae2d884ef08da010c01594ff278e00cc09882ff05d6013e3a084b901fe020c026c0dd04f9010e2d884ef08da12e420f802b29fe0bfc9e38df9032204ec6f4803305d6102436a82170bf613ec4a4894711ca4edc08e92e5117e3d7a019c4b9083e37a47d08f732ad2401a00dc0c3003500be7fb80e11f31006e00b8015029600bc05c8f79039213cc2c48e01288a07043a982870c4a3f249cc92050a9242e417d800d00361d943b787730f860a5441893b5074e095c3a08668805f005c27980150b12001c0a580b9039200ac700944503821d4c14386251f924e642a490b908fe0bec3b2876f0ee60e2c33888310a664ed43a0866d14423f1a015c03508da00747c494ff00563e2c07494bc805716c40d94017815a005c0738015000e030c01582bf05ae40b425b8433083e133c986807108da019c26c84b925ca441c492906900d21614914402b819e40b200bc14b000e005407380ad002e1c7a013c42f25ca42dc28a91be802f133c90d81932192021c9ea850d057e1faca72892d134602b40049069220a019a004c4cf03264f5486486250b1201cc27893e50012009c04a4015800e052c02680430186005c015801d01920054017804f1e3e12dc03d85ff00fa44bc8908033213501f623688a5219d013e25b8157124a554c0a940339bfa059407b402f88da107c04b4015818600ac00e8017002a00bc03d923c805f030c00b802b003a005406480350972107c0478f1f22221b6c25b84db0b0a251490c90c7232e013c052401580fa12dc26c8015005e26e404882d70932127c0b2810901f100be36b84d9019200d423684b9005e1cdc0608ec9086200cc49284e712ee44aa017c035083e4a0489691c3009e00ba00ac6d7019200d4236841f22c626b415f923d09ce275439b8047225600548cd407d819211b425c841f00fa12dc042809102ca431c88886d509b6161415c8487114e48642e98933292502161a0808480fb11b425c9163135a0afc75d91c1235e2ce48de402b8186005c23694ff00fa02648a8802b22fe45ec26882db255617fc2bd80870082059405d90aa805711b400b809922a200d425c802b096e055c4928ca4813353fc00b846d083e454404c917b0dae0d1a04cc03508da107c26d86d500960d1c8b7407d8186005c03e94ff0a261cf4098407d8186005c236841f00fa025e36b8347096d01f6a7f807d2479021685a8e81237901f6a2f84ef00ba384417f82f9019237e4204807d0daa53fc95189e703420bac25c841f015e02440b284b722220ae4863407d88da107c9b19163135a063c15f82171d7617ec8e090ff0b0a121a00bc01729fe380400e4017812e0074902800d2556144c9cc82fb019201f417581c109e600d4066809d01e602144dc849d1f92433c00b840901324462042c46d010a44640958152813b00d426d809c819b4fec9cc82fb240a003400d82eb00fa07040e484f3006a11b425c80af13720b5c24e8fc9002e0a54204942104a218fc7698431042a4c0c6ff40af88da5324219402b808200aa04bc753012e45643a9803509b6012c8a740978ea64542047d3070a250216a6490b680fb4814006939905f60704279930d031e127408b8fc9002d010e026800700fa010c03dc00b0a25010e05680c3205a1cdc03d80ad001611b4021808f010a12e42368035001640fc2188925083e12dc26c80f0811f00d423684b9083e26b481f84b7086213642bd910c80871cdc03d80ad0016010c04b806b011d025e0058145207e11b4047915b21e6205c2428d1c808702b401a846d0972458c4d682bf207e10c449693031346252c04b90850086410a04bc60d0235023e82f901902564082042c091096e05942ff857b0176406203ec00700f602b483480ad09b600d4025905e80f702b4830404d8172001c026800b006a11b425c814b00fa0bf427a80c313aa53fca06801d034206fc0db81c100f61cdc0428dab1fca40147b884d70bfe15ec45c8f5b011e10c44928931128225dc22185df0da654ca047c0590c7e) (ReplayFast.packedGroup 6 0x3001a3b5400280b3000e00141878001001a3982003c00b001a3b940078007099a0024009941d1126001400880c700da0072009c0070012003c006800b0032001418780bf2652249c00a8e3700363932004c00d000a02cc730800d00264c1c0038005001e031c00e8ed7002e4fe400484b6802f35b46b480cb1d090026006800f1dae11540058eff0b0a002476d4013800e002c006800f1dfe0064002830f017e4ca403f80151d7e38e472685851c92002625c841f0c0a0dec4d24007801e00240038147002e4c1c007800d000a03240598e651ac235940658e5c800f003c0038009803a031c0024007801a00140598e61002e4c1c268930d003e1154005800d001e3bfc25c8021001213ec4a493b7000e002c006800f1dfe12e427d8949276e004c049804b007e39da010c01709a2007c22a8005061e002c006800f1dfe12e427981c1240a4e640e4823f008e0c141b883e107de4c3c10a85fb09f625244a38931088214d42fc85791399007e007800d1dad005e005800d001e3bfc00c8005002e0c3c05f807f1c963924002804b00aa03d444d80a68033007405084c5055a180a00bc00d000a02fc7258e390afe3924007800d000a02fc75f830f00fe002c77f84b901b2008a007c00f001a002c772400f80420034002800b0dd235bc0078019002e064c912941d27ce004405584b709b612e420f8eb1088e3a22007c00d1dba007c00284db0032003425c841f01664c1c0128e6d001e3972012c30f001613bc02e89e7034216a415a845308a214d425b80a321e9007e00f8021aa7e001200fc0190ea6001426d84d1001a02cc2fe930d1cd200f472b4007800e39fa00cc1df00090036062800c802f133403984eb0b1201443708061032618944ee817d27ca03aa009cef71cfa00a4747400981de00c2003d0631e1d0016004800d000e009400280b11cc100260068007031a3a7a003c025001a001c0098009002e0064a0e807080330084266821d01a2006200dce811c9100662c7818713ba0064997801b097200fc02b81d080331cf400c40178012004c012800d000e007c0c98091283a3a2425b806700c63ac473c858509b2005a00fc009004a00340038021003e1cf423a401f80163b9425b8e89083e12e436d88bf128e1cfc13e80648013004c012800d0296007c90d8067099e064c004806313724f547728eb10fd600e200fc013004a00340038021001602a426680750ea65114143939909e607241f7806127623eda00dc46f1c79004e012800d000e12e420f801b003e018c2898edd09ba004c31d84b70bfe009c744806b1d621944914899b0de9009e031841f035a01dc73c804122c626b40c782bf1d62194436b9229128a266c468892511821be421a81030b4e140a009c00d1dba006c2898025003e001c0098e8900d6061444d81bb1d620aa473c87710ca20ee40088ee3010224b415f88eb0bc1004e012800d003e018c26e8edd0036144c00386d7004e39e400980b4804f0094006801f00c6137476e857f000e12e420f801b0a2648a449289ad1d62004c97240219226390200dc025003e4aac01680071bfa06140b2800d00363b7200fc00d000e00940a680270042390476e801f136612dc73c80371dad009e010811301510086720808b1dba00ec00dc1c71d1215fc01040199bd6393a00bc1ad021d005690282872732016ca01400d804a001c0a58015002e006400d80490296001c00a80170032006c01780d70a264f9c006802b13aa033c15f941d099e26e4019802700c900ce8838432805f052c0038015002e006400d80d70296001c00a8017003200ac00d941d099e26e423693e70326033c314840f001a329c74682bf13aa1dd425289290b8e14343cd87eb29ca4c0c4a58983097211fc73781410a5e0ec41da87730d2619c43a080d309f6466c74981188057006c9fc80d68037133c03a94ff00ba13bc17f89e71c22071417c801b05b6486c043802b039e048c95694d907fa1cf439485b300a100ae17f805f0e7a00aa00dc0c3283a53fc017801b05fe0baca7f941d099e26e401980650a26009e01a846d0972009c981894b04fa12da019c46d0972019402684b680374fe400d402f89de071402e8e1113ce53fc0178741026212140e7812329b100be17f805f0e8200ae39482988033005c00a80070296006406180b90056002c01784b9006604a47f34033801600ac017801d0e7a1cfc019846d097203fc0418609009e041c0858e811ea100ce005841f0972260c39e846d0e7e00d44938053006610bc28680430bf613ec4a38931008a013c35581051ecd013e7f18b391fed0116152900280870644a518929105100ce49293031262252c27d811f0d56027c7f4402f817200ac236873d001612e439f80431f0a3e2c7c680e304f900ae0618589099a002c015801d288a0a1c312939903924ec42e082fb0a4a4c92015c75308cd006e84e815322b201bc0324019802e0054003814b0036030c0158019006602e47f28f5b200a00d423684b91ff2045401740338056007401980450b6212e420f8079011a4be40d0804f025a4acc03489250dae0492027c4d91fc63f7430280b6808b16c401a90031fc2369c78d90070dae038427380891f3500ce25b87370b6211b425c841f0b060112017c51512d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37381 : (runProg 6 (evenMask 217) (s37381,get4 s37381 0) p37381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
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
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h21 h30 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37381 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3184 u30 30),Z7024,(R u1 Z6 1)⟩,⟨Z809,Z4096,Z7683,Z809⟩,⟨(R Z1632 u30 30),Z5178,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2438,(R (R (R Z6504 u30 30) u94 94) u104 104),Z2438,Z2438⟩⟩,⟨⟨(R Z294 u72 72),Z3325,(R Z7152 u108 108),(R Z294 u72 72)⟩,⟨Z1002,Z4316,Z7785,Z1002⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5405,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2618,(R Z6759 u68 68),Z2618,Z2618⟩⟩,⟨⟨Z508,Z3574,(R (R Z7332 u30 30) u94 94),Z508⟩,⟨Z1194,Z4536,Z1194,Z1194⟩,⟨(R u57 Z2070 57),Z5705,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2792 120),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z697 u30 30),Z3762,(R (R Z7501 u30 30) u94 94),(R Z697 u30 30)⟩,⟨(R u91 Z1388 91),Z5029,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),(R (R Z5998 u68 68) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2949 57),(R Z6939 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3232,(R (R Z7057 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R u65 Z859 65),Z4154,(R (R (R Z7706 u30 30) u94 94) u104 104),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5220,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2461,(R Z6546 u98 98),Z2461,Z2461⟩⟩,⟨⟨(R u8 Z354 8),Z3380,(R Z7194 u104 104),(R u8 Z354 8)⟩,⟨Z1033,Z4366,(R Z7828 u108 108),Z1033⟩,⟨(R u101 Z1893 101),Z5467,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2657,(R (R Z6783 u68 68) u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u91 Z555 91),Z3619,Z7368,(R u91 Z555 91)⟩,⟨(R u8 Z1215 8),Z4592,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2141,Z5780,Z2141,Z2141⟩,⟨(R u120 Z2836 120),(R Z6875 u68 68),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z724,Z3814,(R Z7522 u98 98),Z724⟩,⟨(R u27 Z1404 27),Z5078,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R Z6072 u104 104),Z2341,Z2341⟩,⟨(R u121 Z2981 121),Z6957,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3270,(R Z7087 u104 104),(R u65 Z66 65)⟩,⟨Z918,Z4204,(R (R Z7723 u30 30) u94 94),Z918⟩,⟨Z1787,Z5296,Z1787,Z1787⟩,⟨Z2544,(R (R (R Z6720 u30 30) u68 68) u94 94),Z2544,Z2544⟩⟩,⟨⟨(R u8 Z370 8),Z3449,(R (R (R Z7238 u30 30) u94 94) u98 98),(R u8 Z370 8)⟩,⟨(R u21 Z1096 21),Z4424,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1910 37),Z5506,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2685 120),(R Z6804 u68 68),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3666,Z7428,(R (R Z615 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4640,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2195,Z5829,Z2195,Z2195⟩,⟨(R u120 Z2903 120),Z6898,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z759,Z3859,Z7552,Z759⟩,⟨(R (R Z1494 u85 85) u94 94),Z5103,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2376,(R (R Z6252 u30 30) u94 94),Z2376,Z2376⟩,⟨Z3077,(R (R (R Z6985 u30 30) u94 94) u108 108),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3299 120),(R (R Z7122 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z4264,(R (R Z7750 u98 98) u108 108),(R u27 Z945 27)⟩,⟨Z1825,Z5358,Z1825,Z1825⟩,⟨Z2568,(R (R (R Z6737 u30 30) u68 68) u94 94),Z2568,Z2568⟩⟩,⟨⟨Z480,Z3515,Z7263,Z480⟩,⟨(R (R Z1143 u85 85) u94 94),Z4486,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1970 37),Z5671,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),(R (R (R Z6835 u30 30) u68 68) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z669,Z3719,(R Z7447 u98 98),Z669⟩,⟨(R u27 Z1364 27),Z4688,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2233,(R Z5957 u68 68),Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z6920,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z783,Z3883,(R Z7652 u104 104),Z783⟩,⟨(R u91 Z1584 91),Z5151,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2407,(R (R Z6450 u30 30) u94 94),Z2407,Z2407⟩,⟨(R u121 Z3138 121),Z7004,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3195,Z7030,(R u1 Z17 1)⟩,⟨Z816,Z4112,(R (R (R Z7691 u30 30) u94 94) u98 98),Z816⟩,⟨Z1649,Z5184,Z1649,Z1649⟩,⟨Z2443,(R (R Z6514 u30 30) u94 94),Z2443,Z2443⟩⟩,⟨⟨Z298,Z3337,Z7162,Z298⟩,⟨Z1010,Z4328,(R (R Z7799 u104 104) u108 108),Z1010⟩,⟨(R u37 Z1875 37),Z5415,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2632,(R (R (R Z6768 u30 30) u68 68) u94 94),Z2632,Z2632⟩⟩,⟨⟨Z512,Z3579,Z7341,Z512⟩,⟨(R Z1198 u85 85),Z4556,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),Z5758,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2797,(R (R Z6860 u68 68) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z702,Z3778,(R Z7505 u108 108),Z702⟩,⟨(R u91 Z1392 91),Z5058,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),(R Z6016 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),Z6943,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3245,Z7068,(R u65 Z33 65)⟩,⟨Z885,Z4164,(R (R (R Z7710 u30 30) u94 94) u104 104),Z885⟩,⟨Z1726,Z5251,Z1726,Z1726⟩,⟨Z2477,(R Z6570 u104 104),Z2477,Z2477⟩⟩,⟨⟨(R u8 Z358 8),Z3417,Z7199,(R u8 Z358 8)⟩,⟨(R Z1039 u68 68),Z4384,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1897 101),Z5472,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2667,(R Z6790 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z578,Z3635,(R Z7378 u108 108),Z578⟩,⟨Z1232,Z4600,Z1232,Z1232⟩,⟨(R (R Z2164 u98 98) u108 108),Z5787,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2845,Z6885,Z2845,Z2845⟩⟩,⟨⟨Z733,Z3820,(R Z7528 u98 98),Z733⟩,⟨(R u91 Z1424 91),Z5083,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2350,Z6086,Z2350,Z2350⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6973,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3277,(R (R Z7107 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z924,Z4220,(R (R Z7730 u30 30) u94 94),Z924⟩,⟨Z1800,Z5312,Z1800,Z1800⟩,⟨Z2553,(R (R Z6724 u68 68) u108 108),Z2553,Z2553⟩⟩,⟨⟨Z406,Z3460,(R (R Z7243 u30 30) u94 94),Z406⟩,⟨(R u21 Z1102 21),Z4440,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1914 37),Z5529,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2690 120),(R (R Z6821 u68 68) u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z621,Z3690,(R (R (R Z7434 u30 30) u94 94) u98 98),Z621⟩,⟨(R Z1328 u30 30),Z4652,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2220 u108 108),Z5845,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6903,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z768,Z3863,(R (R (R Z7635 u30 30) u94 94) u104 104),Z768⟩,⟨Z1553,Z5112,Z1553,Z1553⟩,⟨Z2380,(R (R Z6306 u30 30) u94 94),Z2380,Z2380⟩,⟨(R Z3101 u108 108),(R (R Z6989 u30 30) u94 94),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3303,(R (R Z7126 u30 30) u94 94),(R u8 Z158 8)⟩,⟨(R u91 Z970 91),Z4278,(R Z7761 u98 98),(R u91 Z970 91)⟩,⟨Z1829,Z5373,Z1829,Z1829⟩,⟨(R Z2588 u98 98),(R (R Z6741 u68 68) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z488,Z3522,(R Z7272 u108 108),Z488⟩,⟨(R Z1147 u94 94),Z4496,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z1974 37),Z5678,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2753,(R (R Z6839 u68 68) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z673,Z3726,(R Z7451 u98 98),Z673⟩,⟨(R u27 Z1372 27),Z4704,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2237,(R Z5965 u68 68),Z2237,Z2237⟩,⟨(R u121 Z2935 121),(R Z6925 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z787,Z3951,Z7657,Z787⟩,⟨(R u91 Z1591 91),Z5156,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2421,(R Z6466 u108 108),Z2421,Z2421⟩,⟨Z3155,Z7008,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3205,Z7035,(R u65 Z21 65)⟩,⟨(R Z825 u72 72),Z4126,(R (R (R Z7695 u30 30) u94 94) u98 98),(R Z825 u72 72)⟩,⟨(R Z1653 u94 94),Z5196,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2448,(R (R Z6522 u30 30) u94 94),Z2448,Z2448⟩⟩,⟨⟨(R u8 Z310 8),Z3352,(R Z7178 u98 98),(R u8 Z310 8)⟩,⟨Z1014,Z4342,(R Z7803 u104 104),Z1014⟩,⟨(R u37 Z1880 37),Z5447,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2645,(R Z6773 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u27 Z528 27),Z3595,(R (R Z7347 u30 30) u94 94),(R u27 Z528 27)⟩,⟨Z1202,Z4568,Z1202,Z1202⟩,⟨Z2128,Z5769,Z2128,Z2128⟩,⟨Z2821,(R (R Z6864 u68 68) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z710,Z3786,(R (R (R Z7512 u30 30) u94 94) u98 98),Z710⟩,⟨(R u27 Z1396 27),Z5065,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),Z6044,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R (R Z6948 u30 30) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3259,(R Z7074 u104 104),(R u1 Z37 1)⟩,⟨Z898,Z4178,(R (R (R Z7715 u30 30) u94 94) u108 108),Z898⟩,⟨Z1735,Z5268,Z1735,Z1735⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6636 u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z362 8),Z3433,(R Z7205 u98 98),(R u8 Z362 8)⟩,⟨(R u21 Z1044 21),Z4396,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1902 101),Z5487,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2675,(R (R (R Z6795 u30 30) u68 68) u94 94),Z2675,Z2675⟩⟩,⟨⟨Z587,Z3642,Z7399,Z587⟩,⟨(R u120 Z1240 120),Z4614,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2168 u98 98),Z5796,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2887 120),(R (R Z6890 u30 30) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z747,Z3825,Z7537,Z747⟩,⟨(R u91 Z1428 91),Z5090,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2355,Z6121,Z2355,Z2355⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6977,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3289 u56 56),Z7112,(R u1 Z99 1)⟩,⟨Z930,Z4232,(R (R Z7734 u98 98) u108 108),Z930⟩,⟨Z1817,Z5322,Z1817,Z1817⟩,⟨Z2560,(R Z6728 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z450 65),Z3488,(R (R Z7247 u30 30) u94 94),(R u65 Z450 65)⟩,⟨Z1111,Z4452,Z1111,Z1111⟩,⟨(R u101 Z1941 101),Z5556,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2697,(R Z6826 u68 68),Z2697,Z2697⟩⟩,⟨⟨(R Z640 u5 5),Z3704,(R (R Z7438 u30 30) u94 94),(R Z640 u5 5)⟩,⟨Z1347,Z4666,Z1347,Z1347⟩,⟨Z2225,Z5856,Z2225,Z2225⟩,⟨(R u57 Z2916 57),Z6908,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z774,Z3873,(R (R Z7640 u30 30) u94 94),Z774⟩,⟨(R u27 Z1560 27),Z5129,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,(R Z6320 u104 104),Z2388,Z2388⟩,⟨(R u57 Z3106 57),(R (R Z6993 u98 98) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z165,(R u120 Z3307 120),(R Z7135 u98 98),Z165⟩,⟨(R u91 Z979 91),Z4288,(R Z7771 u104 104),(R u91 Z979 91)⟩,⟨Z1833,Z5379,Z1833,Z1833⟩,⟨(R Z2592 u98 98),(R Z6747 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z498,Z3539,(R Z7300 u108 108),Z498⟩,⟨Z1154,Z4510,Z1154,Z1154⟩,⟨(R u101 Z1998 101),Z5686,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2774 u56 56),(R (R Z6844 u68 68) u98 98),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z680,Z3746,(R Z7471 u108 108),Z680⟩,⟨(R u91 Z1379 91),Z4732,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,(R Z5971 u68 68),Z2241,Z2241⟩,⟨(R u121 Z2941 121),Z6929,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z793,Z4064,(R Z7663 u104 104),Z793⟩,⟨(R u91 Z1598 91),Z5163,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,(R (R (R Z6493 u30 30) u94 94) u98 98),Z2430,Z2430⟩,⟨Z3169,(R Z7013 u104 104),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3209 u94 94),(R (R Z7042 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z830,Z4140,(R (R Z7699 u30 30) u94 94),Z830⟩,⟨Z1657,Z5206,Z1657,Z1657⟩,⟨Z2452,(R (R Z6537 u98 98) u104 104),Z2452,Z2452⟩⟩,⟨⟨(R Z348 u72 72),Z3373,Z7184,(R Z348 u72 72)⟩,⟨Z1022,Z4352,(R Z7818 u108 108),Z1022⟩,⟨(R u101 Z1889 101),Z5461,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2650,(R Z6778 u68 68),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z546 91),Z3615,(R (R Z7351 u30 30) u94 94),(R u91 Z546 91)⟩,⟨(R u8 Z1207 8),Z4584,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2137,Z5774,Z2137,Z2137⟩,⟨(R Z2829 u56 56),(R Z6869 u68 68),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z720 u94 94),Z3799,(R (R Z7517 u30 30) u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1400 27),Z5071,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R Z6062 u98 98),Z2329,Z2329⟩,⟨(R u121 Z2977 121),(R Z6952 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3264,Z7079,(R u1 Z41 1)⟩,⟨Z907,Z4188,(R (R Z7719 u30 30) u94 94),Z907⟩,⟨Z1771,Z5282,Z1771,Z1771⟩,⟨(R u121 Z2516 121),(R Z6715 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z366 8),Z3441,(R (R Z7227 u30 30) u94 94),(R u8 Z366 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4412,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1906 37),Z5494,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 Z2680 120),(R (R Z6799 u68 68) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z592,Z3649,(R (R Z7423 u30 30) u94 94),Z592⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4626,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2175,Z5805,Z2175,Z2175⟩,⟨(R u120 Z2894 120),(R Z6894 u108 108),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z753,Z3840,(R Z7543 u104 104),Z753⟩,⟨Z1447,Z5097,Z1447,Z1447⟩,⟨Z2368,(R Z6130 u98 98),Z2368,Z2368⟩,⟨Z3073,Z6981,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3294,(R (R (R Z7118 u30 30) u94 94) u98 98),(R u65 Z125 65)⟩,⟨Z934,Z4250,(R (R (R Z7741 u98 98) u104 104) u108 108),Z934⟩,⟨Z1821,Z5335,Z1821,Z1821⟩,⟨Z2564,(R Z6732 u68 68),Z2564,Z2564⟩⟩,⟨⟨Z471,Z3508,(R Z7253 u98 98),Z471⟩,⟨Z1134,Z4472,Z1134,Z1134⟩,⟨(R u37 Z1960 37),Z5576,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2714 37),(R (R (R (R Z6831 u30 30) u68 68) u94 94) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z647,Z3713,(R (R Z7442 u30 30) u94 94),Z647⟩,⟨(R Z1356 u94 94),Z4676,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2229,(R Z5953 u68 68),Z2229,Z2229⟩,⟨(R u57 Z2926 57),Z6912,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z778,Z3879,(R (R Z7644 u98 98) u104 104),Z778⟩,⟨(R u27 Z1570 27),Z5136,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,(R (R Z6358 u30 30) u94 94),Z2401,Z2401⟩,⟨(R u57 Z3118 57),(R Z6998 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z247,Z3313,(R Z7146 u104 104),Z247⟩,⟨Z989,Z4302,(R Z7776 u108 108),Z989⟩,⟨Z1837,Z5398,Z1837,Z1837⟩,⟨Z2600,(R (R (R Z6753 u30 30) u68 68) u94 94),Z2600,Z2600⟩⟩,⟨⟨Z504,Z3568,(R Z7310 u98 98),Z504⟩,⟨Z1180,Z4524,Z1180,Z1180⟩,⟨(R u8 Z2029 8),Z5691,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2778,(R Z6850 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z689,Z3754,Z7478,Z689⟩,⟨(R u91 Z1383 91),Z5020,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R (R (R Z5988 u30 30) u68 68) u94 94),Z2276,Z2276⟩,⟨(R u121 Z2945 121),(R (R Z6935 u30 30) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4080,(R Z7671 u108 108),(R u8 Z797 8)⟩,⟨(R Z1628 u30 30),Z5172,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2434,(R (R Z6498 u30 30) u94 94),Z2434,Z2434⟩,⟨(R Z3180 u30 30),(R Z7019 u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3186,Z7027,(R u1 Z9 1)⟩,⟨Z810,Z4098,(R (R (R Z7688 u30 30) u94 94) u98 98),Z810⟩,⟨Z1640,Z5180,Z1640,Z1640⟩,⟨Z2439,(R (R (R Z6508 u30 30) u94 94) u108 108),Z2439,Z2439⟩⟩,⟨⟨(R Z295 u72 72),Z3326,(R Z7153 u108 108),(R Z295 u72 72)⟩,⟨Z1003,Z4318,Z7789,Z1003⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5409,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2619,(R Z6761 u68 68),Z2619,Z2619⟩⟩,⟨⟨Z509,Z3575,(R Z7336 u108 108),Z509⟩,⟨(R Z1195 u85 85),Z4544,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2086,Z5706,Z2086,Z2086⟩,⟨(R u120 Z2793 120),(R (R Z6857 u68 68) u104 104),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z698,Z3763,(R Z7502 u98 98),Z698⟩,⟨(R u91 Z1389 91),Z5033,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),(R Z6010 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2950 57),Z6940,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3233,(R Z7060 u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z866 65),Z4156,(R (R (R Z7707 u30 30) u94 94) u104 104),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5221,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2464,(R Z6550 u98 98),Z2464,Z2464⟩⟩,⟨⟨(R u8 Z355 8),Z3384,(R Z7195 u108 108),(R u8 Z355 8)⟩,⟨(R Z1036 u68 68),Z4368,Z7835,(R Z1036 u68 68)⟩,⟨(R u101 Z1894 101),Z5468,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2661,(R (R Z6785 u68 68) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z557 91),Z3620,(R (R Z7370 u104 104) u108 108),(R u91 Z557 91)⟩,⟨(R u8 Z1218 8),Z4594,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2142,Z5781,Z2142,Z2142⟩,⟨(R u120 Z2837 120),(R Z6876 u68 68),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z725,Z3816,(R (R Z7523 u98 98) u104 104),Z725⟩,⟨(R u91 Z1421 91),Z5079,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R Z6076 u108 108),Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z6958,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3271,(R Z7088 u108 108),(R u65 Z67 65)⟩,⟨Z920,Z4206,(R (R Z7724 u30 30) u94 94),Z920⟩,⟨Z1788,Z5301,Z1788,Z1788⟩,⟨Z2547,(R (R Z6721 u68 68) u98 98),Z2547,Z2547⟩⟩,⟨⟨(R u8 Z371 8),Z3452,(R (R (R Z7240 u30 30) u94 94) u104 104),(R u8 Z371 8)⟩,⟨(R u21 Z1098 21),Z4428,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1911 37),Z5507,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2686 120),(R (R (R Z6818 u30 30) u68 68) u94 94),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3668,Z7430,(R (R Z616 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4644,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,Z5840,Z2207,Z2207⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6900,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z760,Z3860,Z7555,Z760⟩,⟨(R (R Z1495 u85 85) u94 94),Z5106,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2377,(R Z6254 u98 98),Z2377,Z2377⟩,⟨Z3096,(R (R Z6986 u30 30) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3300,(R (R Z7123 u30 30) u94 94),(R Z139 u68 68)⟩,⟨(R u27 Z954 27),Z4268,(R (R Z7751 u98 98) u108 108),(R u27 Z954 27)⟩,⟨Z1826,Z5360,Z1826,Z1826⟩,⟨Z2578,(R (R Z6738 u68 68) u98 98),Z2578,Z2578⟩⟩,⟨⟨Z481,Z3517,(R Z7266 u104 104),Z481⟩,⟨(R Z1144 u85 85),Z4488,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1971 37),Z5673,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2734 101),(R (R (R Z6836 u30 30) u68 68) u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z670,Z3721,(R Z7448 u98 98),Z670⟩,⟨(R u27 Z1365 27),Z4690,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2234,(R Z5958 u68 68),Z2234,Z2234⟩,⟨(R u121 Z2932 121),(R (R Z6921 u30 30) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z784,Z3885,(R Z7653 u108 108),Z784⟩,⟨(R u91 Z1585 91),Z5152,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2414,(R Z6454 u98 98),Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7005,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3196,Z7031,(R (R u1 Z18 1) u5 5)⟩,⟨Z819,Z4116,(R (R (R Z7692 u30 30) u94 94) u98 98),Z819⟩,⟨Z1650,Z5190,Z1650,Z1650⟩,⟨Z2444,(R (R Z6516 u30 30) u94 94),Z2444,Z2444⟩⟩,⟨⟨Z300,Z3339,Z7167,Z300⟩,⟨Z1011,Z4332,(R (R Z7800 u104 104) u108 108),Z1011⟩,⟨(R u37 Z1876 37),Z5416,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2641,(R Z6770 u68 68),Z2641,Z2641⟩⟩,⟨⟨(R u27 Z515 27),Z3589,(R (R (R Z7343 u30 30) u94 94) u98 98),(R u27 Z515 27)⟩,⟨Z1199,Z4560,Z1199,Z1199⟩,⟨Z2112,Z5759,Z2112,Z2112⟩,⟨Z2804,(R (R Z6861 u68 68) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z704,Z3780,Z7506,Z704⟩,⟨(R u91 Z1393 91),Z5059,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R Z6026 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2954 57),Z6944,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3247,Z7070,(R u65 Z34 65)⟩,⟨Z888,Z4166,(R (R (R Z7711 u30 30) u94 94) u104 104),Z888⟩,⟨Z1729,Z5255,Z1729,Z1729⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6614 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z359 8),Z3418,Z7200,(R u8 Z359 8)⟩,⟨(R Z1040 u68 68),Z4388,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1898 101),Z5474,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2670 u56 56),(R Z6791 u68 68),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z580,Z3637,Z7384,Z580⟩,⟨(R u120 Z1234 120),Z4604,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5788,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2850,Z6886,Z2850,Z2850⟩⟩,⟨⟨Z737,Z3822,(R Z7529 u98 98),Z737⟩,⟨(R u91 Z1425 91),Z5085,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2351,Z6092,Z2351,Z2351⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6974 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3280,(R Z7108 u98 98),(R u1 Z90 1)⟩,⟨Z926,Z4224,(R (R Z7731 u30 30) u94 94),Z926⟩,⟨Z1801,Z5317,Z1801,Z1801⟩,⟨Z2554,(R Z6725 u68 68),Z2554,Z2554⟩⟩,⟨⟨(R u1 Z411 1),Z3462,(R (R Z7244 u30 30) u94 94),(R u1 Z411 1)⟩,⟨(R u21 Z1105 21),Z4444,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1915 37),Z5545,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2691 120),(R (R Z6822 u68 68) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z622,Z3691,(R (R Z7435 u30 30) u94 94),Z622⟩,⟨(R Z1329 u30 30),Z4656,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2221 u108 108),Z5850,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6905,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z771,Z3864,(R (R (R Z7636 u30 30) u94 94) u108 108),Z771⟩,⟨(R u27 Z1554 27),Z5113,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2381,(R (R Z6307 u30 30) u94 94),Z2381,Z2381⟩,⟨(R Z3102 u108 108),(R (R Z6990 u30 30) u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u120 Z3304 120),(R (R Z7127 u30 30) u94 94),(R u8 Z159 8)⟩,⟨(R u91 Z971 91),Z4280,(R Z7764 u98 98),(R u91 Z971 91)⟩,⟨Z1830,Z5375,Z1830,Z1830⟩,⟨Z2589,(R Z6742 u68 68),Z2589,Z2589⟩⟩,⟨⟨Z489,Z3524,Z7279,Z489⟩,⟨Z1148,Z4502,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z5679,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2758,(R (R (R Z6840 u68 68) u98 98) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z675,Z3739,(R Z7464 u104 104),Z675⟩,⟨(R u27 Z1374 27),Z4708,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2238,(R Z5966 u68 68),Z2238,Z2238⟩,⟨(R u121 Z2938 121),Z6926,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z789,Z4052,Z7658,Z789⟩,⟨(R u91 Z1592 91),Z5158,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2426,(R Z6468 u108 108),Z2426,Z2426⟩,⟨Z3158,(R (R Z7009 u104 104) u108 108),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3206 u94 94),Z7036,(R u65 Z22 65)⟩,⟨(R Z827 u72 72),Z4128,(R (R (R Z7696 u30 30) u94 94) u98 98),(R Z827 u72 72)⟩,⟨(R Z1654 u94 94),Z5199,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2449,(R (R Z6526 u30 30) u94 94),Z2449,Z2449⟩⟩,⟨⟨Z319,Z3353,Z7179,Z319⟩,⟨Z1015,Z4344,(R Z7807 u104 104),Z1015⟩,⟨(R u37 Z1883 37),Z5448,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2646,(R Z6774 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u27 Z531 27),Z3596,(R (R Z7348 u30 30) u94 94),(R u27 Z531 27)⟩,⟨Z1203,Z4572,Z1203,Z1203⟩,⟨Z2130,Z5771,Z2130,Z2130⟩,⟨Z2824,(R (R Z6865 u68 68) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z712,Z3787,(R (R (R Z7514 u30 30) u94 94) u104 104),Z712⟩,⟨(R u27 Z1397 27),Z5066,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z6056,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R Z6949 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3260,(R Z7075 u108 108),(R u1 Z38 1)⟩,⟨Z901,Z4180,(R (R (R Z7716 u30 30) u94 94) u108 108),Z901⟩,⟨Z1736,Z5275,Z1736,Z1736⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6640 u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z363 8),Z3434,(R Z7207 u104 104),(R u8 Z363 8)⟩,⟨(R u21 Z1047 21),Z4398,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1903 101),Z5488,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2676,(R (R Z6796 u68 68) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z588,Z3644,(R (R Z7400 u30 30) u94 94),Z588⟩,⟨(R u120 Z1242 120),Z4616,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5797,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 Z2889 120),(R Z6891 u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z748,Z3830,(R (R Z7539 u104 104) u108 108),Z748⟩,⟨(R u91 Z1429 91),Z5092,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2365,Z6122,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6978,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3291,Z7113,(R u1 Z100 1)⟩,⟨Z931,Z4236,(R Z7737 u98 98),Z931⟩,⟨Z1818,Z5324,Z1818,Z1818⟩,⟨Z2561,(R Z6729 u68 68),Z2561,Z2561⟩⟩,⟨⟨Z455,Z3491,(R Z7248 u98 98),Z455⟩,⟨Z1114,Z4460,Z1114,Z1114⟩,⟨(R (R Z1957 u98 98) u104 104),Z5566,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2700,(R Z6827 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z643 u5 5),Z3707,(R (R Z7439 u30 30) u94 94),(R Z643 u5 5)⟩,⟨Z1353,Z4668,Z1353,Z1353⟩,⟨Z2226,Z5860,Z2226,Z2226⟩,⟨(R u57 Z2917 57),(R Z6909 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z775,Z3874,(R (R Z7641 u30 30) u94 94),Z775⟩,⟨(R u27 Z1564 27),Z5131,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,(R Z6324 u108 108),Z2389,Z2389⟩,⟨(R u57 Z3110 57),(R (R Z6994 u98 98) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R u120 Z3308 120),(R Z7137 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z980 91),Z4290,(R Z7772 u104 104),(R u91 Z980 91)⟩,⟨Z1834,Z5380,Z1834,Z1834⟩,⟨(R Z2593 u98 98),(R Z6748 u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z499,Z3563,Z7303,Z499⟩,⟨Z1155,Z4512,Z1155,Z1155⟩,⟨(R u101 Z1999 101),Z5687,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2775 u56 56),(R (R Z6845 u68 68) u98 98),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z682,Z3749,(R Z7473 u108 108),Z682⟩,⟨(R u91 Z1380 91),Z4911,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2242,(R Z5974 u68 68),Z2242,Z2242⟩,⟨(R u121 Z2942 121),Z6930,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4068,(R Z7664 u104 104),(R u8 Z794 8)⟩,⟨Z1606,Z5164,Z1606,Z1606⟩,⟨Z2431,(R (R (R Z6494 u30 30) u94 94) u98 98),Z2431,Z2431⟩,⟨Z3170,(R Z7016 u108 108),Z3170,Z3170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3210 u94 94),(R Z7043 u98 98),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4148,(R (R Z7700 u30 30) u94 94),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1658 u94 94),Z5214,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2453,(R (R Z6538 u98 98) u104 104),Z2453,Z2453⟩⟩,⟨⟨(R Z349 u72 72),Z3375,Z7186,(R Z349 u72 72)⟩,⟨Z1026,Z4358,(R Z7822 u108 108),Z1026⟩,⟨(R u101 Z1890 101),Z5462,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2651,(R Z6779 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z548 91),Z3616,(R (R Z7352 u30 30) u94 94),(R u91 Z548 91)⟩,⟨(R u8 Z1209 8),Z4586,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2138,Z5776,Z2138,Z2138⟩,⟨(R Z2830 u56 56),(R Z6871 u68 68),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z721 u94 94),Z3810,(R (R Z7518 u30 30) u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1401 27),Z5072,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨(R u121 Z2978 121),Z6954,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3265,Z7083,(R u1 Z42 1)⟩,⟨Z908,Z4192,(R (R Z7720 u30 30) u94 94),Z908⟩,⟨Z1773,Z5283,Z1773,Z1773⟩,⟨(R u121 Z2525 121),(R Z6716 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 Z367 8),Z3445,(R Z7228 u98 98),(R u8 Z367 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4416,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1907 37),Z5496,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2681,(R Z6800 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z603,Z3661,(R Z7424 u98 98),Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4628,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,Z5816,Z2181,Z2181⟩,⟨(R u120 Z2896 120),Z6895,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z754,Z3841,(R Z7544 u104 104),Z754⟩,⟨(R u21 Z1461 21),Z5099,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2369,(R Z6138 u104 104),Z2369,Z2369⟩,⟨Z3074,(R (R (R Z6982 u30 30) u94 94) u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3295 120),(R (R Z7119 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z935,Z4252,(R (R Z7743 u98 98) u104 104),Z935⟩,⟨Z1822,Z5354,Z1822,Z1822⟩,⟨Z2565,(R Z6733 u68 68),Z2565,Z2565⟩⟩,⟨⟨Z472,Z3509,(R Z7254 u98 98),Z472⟩,⟨Z1137,Z4476,Z1137,Z1137⟩,⟨(R u37 Z1961 37),Z5616,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R (R Z6832 u30 30) u68 68) u94 94) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z665,Z3715,(R (R Z7443 u30 30) u94 94),Z665⟩,⟨Z1357,Z4682,Z1357,Z1357⟩,⟨Z2230,(R Z5954 u68 68),Z2230,Z2230⟩,⟨(R u57 Z2928 57),Z6914,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u8 Z779 8),Z3880,(R (R Z7645 u98 98) u108 108),(R u8 Z779 8)⟩,⟨(R u27 Z1571 27),Z5137,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,(R Z6362 u98 98),Z2403,Z2403⟩,⟨(R u121 Z3132 121),(R Z7001 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3317,(R Z7148 u104 104),(R u8 Z261 8)⟩,⟨Z992,Z4304,(R Z7778 u108 108),Z992⟩,⟨Z1838,Z5400,Z1838,Z1838⟩,⟨Z2606,(R (R Z6754 u68 68) u98 98),Z2606,Z2606⟩⟩,⟨⟨Z505,Z3569,Z7311,Z505⟩,⟨Z1182,Z4528,Z1182,Z1182⟩,⟨(R Z2032 u56 56),Z5692,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R Z2779 u56 56),(R Z6851 u68 68),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z692 u30 30),Z3756,Z7481,(R Z692 u30 30)⟩,⟨(R u91 Z1384 91),Z5021,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R (R Z5990 u68 68) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,(R Z6936 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z804,Z4084,Z7673,Z804⟩,⟨(R Z1629 u30 30),Z5175,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2435,(R (R (R Z6501 u30 30) u94 94) u104 104),Z2435,Z2435⟩,⟨(R Z3181 u30 30),(R Z7020 u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3187,Z7028,(R u1 Z15 1)⟩,⟨Z813,Z4100,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),Z813⟩,⟨Z1641,Z5181,Z1641,Z1641⟩,⟨Z2440,(R (R Z6510 u30 30) u94 94),Z2440,Z2440⟩⟩,⟨⟨(R Z296 u72 72),Z3327,(R Z7154 u108 108),(R Z296 u72 72)⟩,⟨Z1005,Z4320,(R (R Z7797 u104 104) u108 108),Z1005⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5410,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2626,(R Z6765 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z510,Z3577,Z7337,Z510⟩,⟨(R Z1196 u85 85),Z4548,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),Z5716,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2794 120),(R (R Z6858 u68 68) u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z699,Z3775,Z7503,Z699⟩,⟨(R u91 Z1390 91),Z5039,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R Z6012 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),Z6941,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3234,(R Z7061 u108 108),(R u65 Z31 65)⟩,⟨(R Z878 u85 85),Z4160,(R (R (R Z7708 u30 30) u94 94) u104 104),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5249,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2465,(R Z6554 u98 98),Z2465,Z2465⟩⟩,⟨⟨(R u8 Z356 8),Z3412,Z7196,(R u8 Z356 8)⟩,⟨Z1037,Z4372,Z7836,Z1037⟩,⟨(R u101 Z1895 101),Z5470,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2662,(R Z6787 u68 68),Z2662,Z2662⟩⟩,⟨⟨Z565,Z3632,(R Z7371 u104 104),Z565⟩,⟨Z1229,Z4596,Z1229,Z1229⟩,⟨Z2143,Z5782,Z2143,Z2143⟩,⟨(R u120 Z2839 120),(R Z6881 u68 68),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z726,Z3817,(R (R Z7524 u98 98) u108 108),Z726⟩,⟨(R u91 Z1422 91),Z5081,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z6082,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6971 u30 30) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3274,Z7091,(R u65 Z69 65)⟩,⟨Z922,Z4212,(R (R Z7725 u30 30) u94 94),Z922⟩,⟨Z1798,Z5310,Z1798,Z1798⟩,⟨Z2548,(R Z6722 u68 68),Z2548,Z2548⟩⟩,⟨⟨(R u8 Z372 8),Z3456,(R (R (R Z7241 u30 30) u94 94) u108 108),(R u8 Z372 8)⟩,⟨(R u21 Z1099 21),Z4432,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1912 37),Z5508,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2687,(R (R Z6819 u68 68) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3670,Z7431,(R (R Z617 u68 68) u108 108)⟩,⟨Z1307,Z4648,Z1307,Z1307⟩,⟨(R Z2217 u108 108),Z5841,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u120 Z2907 120),Z6901,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z764,Z3861,(R (R (R Z7633 u30 30) u94 94) u98 98),Z764⟩,⟨(R Z1496 u94 94),Z5108,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2378,Z6304,Z2378,Z2378⟩,⟨(R Z3099 u108 108),(R (R Z6987 u30 30) u94 94),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R u120 Z3301 120),(R (R Z7124 u30 30) u94 94),(R u8 Z147 8)⟩,⟨(R u91 Z964 91),Z4272,(R Z7759 u98 98),(R u91 Z964 91)⟩,⟨Z1827,Z5361,Z1827,Z1827⟩,⟨Z2580,(R Z6739 u68 68),Z2580,Z2580⟩⟩,⟨⟨Z483,Z3519,(R Z7267 u104 104),Z483⟩,⟨(R (R Z1145 u85 85) u94 94),Z4490,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u37 Z1972 37),Z5674,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),(R (R (R Z6837 u30 30) u68 68) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z671,Z3722,(R Z7449 u98 98),Z671⟩,⟨(R u27 Z1367 27),Z4692,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2235,(R Z5959 u68 68),Z2235,Z2235⟩,⟨(R u121 Z2933 121),(R Z6922 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z785 8),Z3886,Z7654,(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),Z5154,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2415,(R Z6462 u104 104),Z2415,Z2415⟩,⟨(R u121 Z3149 121),Z7006,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3198,Z7032,(R u65 Z19 65)⟩,⟨Z822,Z4120,(R (R (R Z7693 u30 30) u94 94) u98 98),Z822⟩,⟨Z1651,Z5191,Z1651,Z1651⟩,⟨Z2446,(R (R Z6518 u30 30) u94 94),Z2446,Z2446⟩⟩,⟨⟨(R u8 Z308 8),Z3341,Z7176,(R u8 Z308 8)⟩,⟨Z1012,Z4336,(R (R Z7801 u104 104) u108 108),Z1012⟩,⟨(R u37 Z1878 37),Z5417,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2642,(R (R Z6771 u68 68) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u27 Z518 27),Z3591,(R (R (R Z7345 u30 30) u94 94) u104 104),(R u27 Z518 27)⟩,⟨(R Z1200 u85 85),Z4564,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2117,Z5760,Z2117,Z2117⟩,⟨Z2806,(R (R Z6862 u68 68) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z706,Z3783,Z7507,Z706⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨(R u101 Z2310 101),Z6030,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),Z6945,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z35,Z3251,(R (R Z7071 u30 30) u94 94),Z35⟩,⟨Z894,Z4168,(R (R (R Z7712 u30 30) u94 94) u108 108),Z894⟩,⟨Z1733,Z5256,Z1733,Z1733⟩,⟨(R Z2484 u108 108),(R Z6618 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u8 Z360 8),Z3420,Z7203,(R u8 Z360 8)⟩,⟨(R Z1041 u68 68),Z4392,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1899 101),Z5478,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2673 u56 56),(R Z6792 u68 68),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z583,Z3639,Z7386,Z583⟩,⟨(R u120 Z1236 120),Z4610,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2166 u108 108),Z5789,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2858,Z6887,Z2858,Z2858⟩⟩,⟨⟨Z739,Z3823,(R Z7531 u104 104),Z739⟩,⟨(R u91 Z1426 91),Z5086,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2353,Z6098,Z2353,Z2353⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6975 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3283,(R Z7110 u104 104),(R u1 Z91 1)⟩,⟨Z927,Z4228,(R (R Z7732 u30 30) u94 94),Z927⟩,⟨Z1813,Z5320,Z1813,Z1813⟩,⟨Z2557,(R Z6726 u68 68),Z2557,Z2557⟩⟩,⟨⟨(R u65 Z437 65),Z3463,(R (R Z7245 u30 30) u94 94),(R u65 Z437 65)⟩,⟨Z1107,Z4446,Z1107,Z1107⟩,⟨(R u101 Z1939 101),Z5548,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2692 120),(R Z6823 u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z628,Z3692,(R (R (R Z7436 u30 30) u94 94) u104 104),Z628⟩,⟨(R Z1330 u30 30),Z4662,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2222,Z5854,Z2222,Z2222⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z6906 u30 30) u94 94),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z772,Z3866,(R (R Z7637 u30 30) u94 94),Z772⟩,⟨(R u27 Z1558 27),Z5114,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2382,(R (R Z6308 u30 30) u94 94),Z2382,Z2382⟩,⟨(R Z3103 u108 108),(R (R Z6991 u30 30) u94 94),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R u120 Z3305 120),(R Z7133 u98 98),(R u8 Z160 8)⟩,⟨(R u91 Z973 91),Z4284,(R Z7766 u98 98),(R u91 Z973 91)⟩,⟨Z1831,Z5376,Z1831,Z1831⟩,⟨(R Z2590 u98 98),(R Z6743 u68 68),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z495,Z3525,(R (R Z7296 u30 30) u94 94),Z495⟩,⟨(R u21 Z1151 21),Z4504,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1996 101),Z5680,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2770,(R (R (R Z6841 u68 68) u98 98) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z676,Z3742,(R Z7468 u108 108),Z676⟩,⟨(R u27 Z1377 27),Z4724,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2239,(R Z5967 u68 68),Z2239,Z2239⟩,⟨(R u121 Z2939 121),Z6927,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4056,Z7659,(R u8 Z791 8)⟩,⟨(R u91 Z1596 91),Z5159,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z6470,Z2427,Z2427⟩,⟨Z3160,(R Z7010 u104 104),Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3207 u94 94),Z7037,(R u65 Z23 65)⟩,⟨(R Z828 u72 72),Z4132,(R (R (R Z7697 u30 30) u94 94) u104 104),(R Z828 u72 72)⟩,⟨(R Z1655 u94 94),Z5201,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2450,(R Z6534 u98 98),Z2450,Z2450⟩⟩,⟨⟨(R Z326 u5 5),Z3359,(R Z7181 u108 108),(R Z326 u5 5)⟩,⟨Z1016,Z4346,(R Z7810 u104 104),Z1016⟩,⟨(R u37 Z1885 37),Z5451,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2647,(R Z6776 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z541 91),Z3613,(R (R Z7349 u30 30) u94 94),(R u91 Z541 91)⟩,⟨(R u8 Z1204 8),Z4578,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2132,Z5772,Z2132,Z2132⟩,⟨Z2826,(R (R Z6866 u68 68) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z715,Z3789,(R (R (R Z7515 u30 30) u94 94) u108 108),Z715⟩,⟨(R u27 Z1398 27),Z5067,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z6058 u30 30) u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),Z6950,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3262,Z7076,(R u1 Z39 1)⟩,⟨Z904,Z4182,(R (R (R Z7717 u30 30) u94 94) u108 108),Z904⟩,⟨Z1737,Z5276,Z1737,Z1737⟩,⟨(R u57 Z2490 57),(R Z6713 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z364 8),Z3436,Z7209,(R u8 Z364 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4400,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5491,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2678 120),(R Z6797 u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z590,Z3645,(R Z7401 u98 98),Z590⟩,⟨(R u120 Z1245 120),Z4620,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2170,Z5799,Z2170,Z2170⟩,⟨(R u120 Z2890 120),Z6892,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z749,Z3833,(R Z7540 u104 104),Z749⟩,⟨(R u91 Z1430 91),Z5093,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2366,(R (R Z6126 u30 30) u94 94),Z2366,Z2366⟩,⟨Z3052,Z6979,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u120 Z3292 120),Z7114,(R u1 Z101 1)⟩,⟨Z932,Z4244,(R Z7738 u98 98),Z932⟩,⟨Z1819,Z5330,Z1819,Z1819⟩,⟨Z2562,(R Z6730 u68 68),Z2562,Z2562⟩⟩,⟨⟨Z459,Z3495,(R (R Z7250 u98 98) u108 108),Z459⟩,⟨(R Z1121 u30 30),Z4464,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1958,Z5569,Z1958,Z1958⟩,⟨(R u37 Z2703 37),(R (R (R (R Z6829 u30 30) u68 68) u94 94) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z644 u5 5),Z3708,(R (R Z7440 u30 30) u94 94),(R Z644 u5 5)⟩,⟨(R Z1354 u94 94),Z4672,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2227,Z5861,Z2227,Z2227⟩,⟨(R u57 Z2918 57),(R Z6910 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z776,Z3875,(R (R Z7642 u30 30) u94 94),Z776⟩,⟨(R u27 Z1565 27),Z5132,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,Z6332,Z2392,Z2392⟩,⟨(R u57 Z3112 57),(R Z6995 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3309,(R Z7138 u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z982 91),Z4292,(R Z7773 u104 104),(R u91 Z982 91)⟩,⟨Z1835,Z5381,Z1835,Z1835⟩,⟨Z2594,(R Z6749 u68 68),Z2594,Z2594⟩⟩,⟨⟨Z500,Z3564,Z7308,Z500⟩,⟨(R u21 Z1164 21),Z4516,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2000 101),Z5688,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2776 u56 56),(R (R Z6848 u68 68) u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z684,Z3750,Z7475,Z684⟩,⟨(R u91 Z1381 91),Z4945,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,(R Z5982 u68 68),Z2243,Z2243⟩,⟨(R u121 Z2943 121),Z6932,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4072,(R Z7667 u108 108),(R u8 Z795 8)⟩,⟨Z1626,Z5165,Z1626,Z1626⟩,⟨Z2432,(R (R (R Z6495 u30 30) u94 94) u98 98),Z2432,Z2432⟩,⟨Z3172,(R Z7017 u108 108),Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R Z7045 u104 104),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4150,(R (R Z7703 u30 30) u94 94),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,Z5215,Z1659,Z1659⟩,⟨Z2458,(R (R Z6542 u98 98) u108 108),Z2458,Z2458⟩⟩,⟨⟨(R Z350 u72 72),Z3376,(R (R Z7191 u30 30) u94 94),(R Z350 u72 72)⟩,⟨Z1028,Z4360,(R Z7826 u108 108),Z1028⟩,⟨(R u101 Z1891 101),Z5463,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2655,(R Z6781 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z550 91),Z3617,(R Z7356 u98 98),(R u91 Z550 91)⟩,⟨Z1212,Z4587,Z1212,Z1212⟩,⟨Z2139,Z5777,Z2139,Z2139⟩,⟨(R Z2831 u56 56),(R Z6872 u68 68),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z722 u94 94),Z3811,(R (R Z7519 u30 30) u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1402 27),Z5073,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,Z6068,Z2332,Z2332⟩,⟨(R u121 Z2979 121),Z6955,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3267,(R (R Z7084 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z911,Z4196,(R (R Z7721 u30 30) u94 94),Z911⟩,⟨Z1782,Z5290,Z1782,Z1782⟩,⟨(R u121 Z2529 121),(R Z6717 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z368 8),Z3446,(R Z7231 u108 108),(R u8 Z368 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4418,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1908 37),Z5498,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2682,(R Z6801 u68 68),Z2682,Z2682⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3663,(R Z7426 u104 104),(R (R Z613 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4632,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2193,Z5820,Z2193,Z2193⟩,⟨(R u120 Z2898 120),Z6896,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z755,Z3854,(R Z7546 u108 108),Z755⟩,⟨(R u21 Z1467 21),Z5100,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2371,(R (R Z6190 u30 30) u94 94),Z2371,Z2371⟩,⟨Z3075,(R (R Z6983 u30 30) u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3297,(R (R (R Z7120 u30 30) u94 94) u104 104),(R u65 Z127 65)⟩,⟨Z936,Z4256,(R (R Z7744 u98 98) u104 104),Z936⟩,⟨Z1823,Z5356,Z1823,Z1823⟩,⟨Z2566,(R Z6734 u68 68),Z2566,Z2566⟩⟩,⟨⟨Z475,Z3510,(R Z7257 u104 104),Z475⟩,⟨Z1140,Z4480,Z1140,Z1140⟩,⟨(R u37 Z1962 37),Z5667,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z6833 u30 30) u68 68) u94 94),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z666,Z3716,(R (R Z7445 u98 98) u104 104),Z666⟩,⟨(R Z1358 u94 94),Z4684,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2231,(R Z5955 u68 68),Z2231,Z2231⟩,⟨(R u57 Z2929 57),Z6916,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z780,Z3881,(R Z7648 u98 98),Z780⟩,⟨(R u27 Z1572 27),Z5148,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨(R u121 Z3136 121),(R Z7002 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3319,(R Z7149 u104 104),(R Z272 u5 5)⟩,⟨Z995,Z4308,(R Z7780 u108 108),Z995⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5401,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2615,(R (R Z6757 u68 68) u108 108),Z2615,Z2615⟩⟩,⟨⟨Z506,Z3570,(R Z7312 u104 104),Z506⟩,⟨Z1184,Z4530,Z1184,Z1184⟩,⟨Z2064,Z5695,Z2064,Z2064⟩,⟨(R u120 Z2781 120),(R Z6852 u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z694 u30 30),Z3758,Z7483,(R Z694 u30 30)⟩,⟨(R u91 Z1385 91),Z5022,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2281 37),(R Z5993 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z806,Z4088,Z7676,Z806⟩,⟨(R Z1630 u30 30),Z5176,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2436,(R (R (R Z6502 u30 30) u94 94) u104 104),Z2436,Z2436⟩,⟨(R Z3182 u30 30),(R Z7021 u108 108),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3192,Z7029,(R u1 Z16 1)⟩,⟨Z815,Z4104,(R (R (R (R Z7690 u30 30) u94 94) u98 98) u108 108),Z815⟩,⟨Z1642,Z5182,Z1642,Z1642⟩,⟨Z2441,(R (R Z6512 u30 30) u94 94),Z2441,Z2441⟩⟩,⟨⟨(R Z297 u72 72),Z3331,(R Z7157 u108 108),(R Z297 u72 72)⟩,⟨Z1008,Z4324,(R (R Z7798 u104 104) u108 108),Z1008⟩,⟨(R u37 Z1873 37),Z5411,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2630,(R Z6767 u68 68),Z2630,Z2630⟩⟩,⟨⟨Z511,Z3578,Z7338,Z511⟩,⟨(R Z1197 u85 85),Z4552,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),Z5754,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2795 120),(R (R Z6859 u68 68) u104 104),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z701,Z3776,(R Z7504 u104 104),Z701⟩,⟨(R u91 Z1391 91),Z5057,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2299,(R Z6014 u68 68),Z2299,Z2299⟩,⟨(R u57 Z2952 57),Z6942,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3236,Z7062,(R u65 Z32 65)⟩,⟨Z883,Z4162,(R (R (R Z7709 u30 30) u94 94) u104 104),Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5250,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2471,(R Z6566 u98 98),Z2471,Z2471⟩⟩,⟨⟨(R u8 Z357 8),Z3415,Z7198,(R u8 Z357 8)⟩,⟨(R Z1038 u68 68),Z4380,Z7843,(R Z1038 u68 68)⟩,⟨(R u101 Z1896 101),Z5471,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2663,(R Z6789 u68 68),Z2663,Z2663⟩⟩,⟨⟨Z576,Z3633,(R Z7375 u104 104),Z576⟩,⟨(R u120 Z1231 120),Z4598,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2162,Z5786,Z2162,Z2162⟩,⟨(R u120 Z2841 120),Z6884,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z728,Z3818,(R Z7526 u98 98),Z728⟩,⟨(R u91 Z1423 91),Z5082,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6084,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6972 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3276,Z7092,Z88⟩,⟨Z923,Z4216,(R (R Z7726 u30 30) u94 94),Z923⟩,⟨Z1799,Z5311,Z1799,Z1799⟩,⟨Z2551,(R (R Z6723 u68 68) u104 104),Z2551,Z2551⟩⟩,⟨⟨(R u8 Z373 8),Z3458,(R (R Z7242 u30 30) u94 94),(R u8 Z373 8)⟩,⟨(R u21 Z1101 21),Z4436,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1913 37),Z5525,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2688,(R Z6820 u68 68),Z2688,Z2688⟩⟩,⟨⟨Z618,Z3689,Z7432,Z618⟩,⟨Z1321,Z4650,Z1321,Z1321⟩,⟨(R Z2219 u108 108),Z5844,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6902,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z765,Z3862,(R (R Z7634 u30 30) u94 94),Z765⟩,⟨(R (R Z1498 u85 85) u94 94),Z5109,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2379,(R (R Z6305 u30 30) u94 94),Z2379,Z2379⟩,⟨Z3100,(R (R Z6988 u30 30) u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3302,(R (R Z7125 u30 30) u94 94),(R u8 Z148 8)⟩,⟨(R u91 Z967 91),Z4276,(R Z7760 u98 98),(R u91 Z967 91)⟩,⟨Z1828,Z5362,Z1828,Z1828⟩,⟨Z2582,(R (R Z6740 u68 68) u104 104),Z2582,Z2582⟩⟩,⟨⟨Z484,Z3521,(R Z7271 u104 104),Z484⟩,⟨(R (R Z1146 u85 85) u94 94),Z4492,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u37 Z1973 37),Z5677,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z6838 u30 30) u68 68) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z672,Z3724,(R Z7450 u98 98),Z672⟩,⟨(R u27 Z1371 27),Z4700,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2236,(R Z5962 u68 68),Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z6923,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z786 8),Z3891,Z7656,(R u8 Z786 8)⟩,⟨(R u91 Z1590 91),Z5155,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,(R Z6464 u104 104),Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7007,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3201,Z7034,(R u65 Z20 65)⟩,⟨(R Z824 u72 72),Z4124,(R (R (R Z7694 u30 30) u94 94) u98 98),(R Z824 u72 72)⟩,⟨Z1652,Z5192,Z1652,Z1652⟩,⟨Z2447,(R (R Z6520 u30 30) u94 94),Z2447,Z2447⟩⟩,⟨⟨(R u8 Z309 8),Z3351,(R (R Z7177 u30 30) u94 94),(R u8 Z309 8)⟩,⟨Z1013,Z4340,(R (R Z7802 u104 104) u108 108),Z1013⟩,⟨(R u37 Z1879 37),Z5428,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2644,(R (R Z6772 u68 68) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u27 Z522 27),Z3593,(R (R (R Z7346 u30 30) u94 94) u108 108),(R u27 Z522 27)⟩,⟨Z1201,Z4566,Z1201,Z1201⟩,⟨Z2124,Z5767,Z2124,Z2124⟩,⟨Z2817,(R (R Z6863 u68 68) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z708,Z3784,Z7509,Z708⟩,⟨(R u27 Z1395 27),Z5064,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),Z6038,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),Z6947,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3258,(R Z7072 u98 98),(R u1 Z36 1)⟩,⟨Z896,Z4170,(R (R (R Z7714 u30 30) u94 94) u108 108),Z896⟩,⟨Z1734,Z5257,Z1734,Z1734⟩,⟨(R Z2485 u104 104),(R Z6622 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u8 Z361 8),Z3432,(R (R Z7204 u30 30) u94 94),(R u8 Z361 8)⟩,⟨(R u21 Z1043 21),Z4394,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1901 101),Z5481,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2674 120),(R Z6794 u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z586,Z3641,Z7395,Z586⟩,⟨Z1238,Z4612,Z1238,Z1238⟩,⟨(R (R Z2167 u98 98) u108 108),Z5793,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 Z2886 120),Z6889,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z745,Z3824,Z7533,Z745⟩,⟨(R u91 Z1427 91),Z5088,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2354,Z6114,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6976,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3285 u56 56),(R Z7111 u108 108),(R u1 Z92 1)⟩,⟨Z929,Z4230,(R (R Z7733 u98 98) u104 104),Z929⟩,⟨Z1814,Z5321,Z1814,Z1814⟩,⟨Z2558,(R Z6727 u68 68),Z2558,Z2558⟩⟩,⟨⟨(R u65 Z443 65),Z3465,(R (R Z7246 u30 30) u94 94),(R u65 Z443 65)⟩,⟨Z1108,Z4448,Z1108,Z1108⟩,⟨(R u101 Z1940 101),Z5550,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2693,(R Z6824 u68 68),Z2693,Z2693⟩⟩,⟨⟨Z637,Z3694,(R (R (R Z7437 u30 30) u94 94) u108 108),Z637⟩,⟨Z1331,Z4664,Z1331,Z1331⟩,⟨Z2224,Z5855,Z2224,Z2224⟩,⟨(R u57 Z2915 57),(R Z6907 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z773,Z3868,(R (R Z7638 u30 30) u94 94),Z773⟩,⟨(R u27 Z1559 27),Z5117,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2385,(R Z6318 u104 104),Z2385,Z2385⟩,⟨Z3105,(R Z6992 u98 98),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z161,Z3306,(R Z7134 u98 98),Z161⟩,⟨(R u91 Z977 91),Z4286,(R (R Z7769 u104 104) u108 108),(R u91 Z977 91)⟩,⟨Z1832,Z5377,Z1832,Z1832⟩,⟨(R Z2591 u98 98),(R Z6745 u68 68),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z497,Z3531,(R Z7297 u98 98),Z497⟩,⟨(R u21 Z1152 21),Z4508,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1997 101),Z5684,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2771,(R (R Z6843 u68 68) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z678,Z3743,(R Z7469 u108 108),Z678⟩,⟨(R u91 Z1378 91),Z4728,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,(R Z5969 u68 68),Z2240,Z2240⟩,⟨(R u121 Z2940 121),Z6928,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4060,(R Z7661 u104 104),(R u8 Z792 8)⟩,⟨(R u91 Z1597 91),Z5162,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z6472,Z2429,Z2429⟩,⟨Z3166,(R Z7012 u104 104),Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3208 u94 94),Z7038,(R u65 Z24 65)⟩,⟨(R Z829 u72 72),Z4136,(R (R (R Z7698 u30 30) u94 94) u108 108),(R Z829 u72 72)⟩,⟨(R Z1656 u94 94),Z5205,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2451,(R Z6536 u98 98),Z2451,Z2451⟩⟩,⟨⟨(R Z347 u72 72),Z3372,Z7182,(R Z347 u72 72)⟩,⟨Z1019,Z4348,(R Z7811 u104 104),Z1019⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5454,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2649,(R Z6777 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z544 91),Z3614,(R (R Z7350 u30 30) u94 94),(R u91 Z544 91)⟩,⟨Z1206,Z4580,Z1206,Z1206⟩,⟨Z2135,Z5773,Z2135,Z2135⟩,⟨(R Z2827 u56 56),(R (R Z6867 u68 68) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z718 u94 94),Z3792,(R (R Z7516 u30 30) u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1399 27),Z5070,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R (R Z6060 u30 30) u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),(R Z6951 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,Z7078,(R u1 Z40 1)⟩,⟨Z906,Z4184,(R (R Z7718 u30 30) u94 94),Z906⟩,⟨Z1765,Z5278,Z1765,Z1765⟩,⟨(R u57 Z2493 57),(R Z6714 u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u8 Z365 8),Z3437,Z7213,(R u8 Z365 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4404,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1905,Z5493,Z1905,Z1905⟩,⟨(R u120 Z2679 120),(R (R Z6798 u68 68) u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z591,Z3647,Z7408,Z591⟩,⟨(R Z1248 u72 72),Z4624,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2171,Z5800,Z2171,Z2171⟩,⟨(R u120 Z2892 120),(R Z6893 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z752,Z3835,(R Z7541 u104 104),Z752⟩,⟨Z1446,Z5095,Z1446,Z1446⟩,⟨Z2367,(R (R Z6128 u30 30) u94 94),Z2367,Z2367⟩,⟨Z3069,Z6980,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3293,Z7115,(R u1 Z103 1)⟩,⟨Z933,Z4248,(R Z7739 u98 98),Z933⟩,⟨Z1820,Z5334,Z1820,Z1820⟩,⟨Z2563,(R Z6731 u68 68),Z2563,Z2563⟩⟩,⟨⟨Z462,Z3496,(R Z7251 u98 98),Z462⟩,⟨Z1133,Z4468,Z1133,Z1133⟩,⟨(R u37 Z1959 37),Z5574,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6830 u30 30) u68 68) u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z645,Z3712,(R (R Z7441 u30 30) u94 94),Z645⟩,⟨(R Z1355 u94 94),Z4674,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2228,Z5866,Z2228,Z2228⟩,⟨(R u57 Z2924 57),Z6911,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z777,Z3876,(R Z7643 u98 98),Z777⟩,⟨(R u27 Z1566 27),Z5135,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2394,Z6348,Z2394,Z2394⟩,⟨(R u57 Z3117 57),(R Z6997 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R u120 Z3310 120),(R (R Z7145 u104 104) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z985,Z4296,(R Z7774 u104 104),Z985⟩,⟨Z1836,Z5383,Z1836,Z1836⟩,⟨Z2598,(R Z6750 u68 68),Z2598,Z2598⟩⟩,⟨⟨Z501,Z3566,(R (R Z7309 u30 30) u94 94),Z501⟩,⟨Z1173,Z4520,Z1173,Z1173⟩,⟨(R u8 Z2020 8),Z5690,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2777 u56 56),(R (R Z6849 u68 68) u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z686,Z3752,Z7476,Z686⟩,⟨(R u91 Z1382 91),Z4981,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2245,(R (R (R Z5986 u30 30) u68 68) u94 94),Z2245,Z2245⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z796,Z4076,(R Z7668 u108 108),Z796⟩,⟨(R Z1627 u30 30),Z5171,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2433,(R (R (R Z6496 u30 30) u94 94) u98 98),Z2433,Z2433⟩,⟨Z3175,(R Z7018 u108 108),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3219,Z7056,(R u65 Z28 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4152,(R (R (R (R Z7705 u30 30) u94 94) u104 104) u108 108),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5219,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2460,(R (R Z6544 u98 98) u108 108),Z2460,Z2460⟩⟩,⟨⟨Z352,Z3378,(R Z7192 u98 98),Z352⟩,⟨Z1030,Z4364,(R Z7827 u108 108),Z1030⟩,⟨(R u101 Z1892 101),Z5464,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2656,(R (R (R Z6782 u30 30) u68 68) u94 94),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z554 91),Z3618,(R Z7359 u98 98),(R u91 Z554 91)⟩,⟨(R u8 Z1213 8),Z4588,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2140,Z5778,Z2140,Z2140⟩,⟨(R u120 Z2833 120),(R Z6874 u68 68),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z723 u94 94),Z3813,(R (R Z7521 u30 30) u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1403 27),Z5074,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,(R Z6070 u104 104),Z2339,Z2339⟩,⟨(R u121 Z2980 121),Z6956,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3268,(R Z7085 u98 98),(R u1 Z45 1)⟩,⟨Z914,Z4200,(R (R Z7722 u30 30) u94 94),Z914⟩,⟨Z1786,Z5292,Z1786,Z1786⟩,⟨Z2541,(R Z6719 u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u8 Z369 8),Z3447,Z7232,(R u8 Z369 8)⟩,⟨Z1095,Z4420,Z1095,Z1095⟩,⟨(R u37 Z1909 37),Z5500,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u120 Z2684 120),(R Z6803 u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3665,(R Z7427 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4638,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2194,Z5821,Z2194,Z2194⟩,⟨(R u120 Z2900 120),Z6897,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z758,Z3858,(R Z7550 u108 108),Z758⟩,⟨(R Z1470 u30 30),Z5101,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2374,(R (R Z6250 u30 30) u94 94),Z2374,Z2374⟩,⟨Z3076,(R (R (R Z6984 u30 30) u94 94) u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u120 Z3298 120),(R (R (R Z7121 u30 30) u94 94) u108 108),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z4260,(R (R Z7745 u98 98) u104 104),(R u27 Z941 27)⟩,⟨Z1824,Z5357,Z1824,Z1824⟩,⟨Z2567,(R Z6736 u68 68),Z2567,Z2567⟩⟩,⟨⟨Z478,Z3512,Z7259,Z478⟩,⟨(R (R Z1142 u85 85) u94 94),Z4484,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u37 Z1969 37),Z5670,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),(R (R (R Z6834 u30 30) u68 68) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z668,Z3718,(R (R Z7446 u98 98) u108 108),Z668⟩,⟨(R u27 Z1363 27),Z4686,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2232,(R Z5956 u68 68),Z2232,Z2232⟩,⟨(R u121 Z2930 121),Z6918,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z782 8),Z3882,(R Z7650 u98 98),(R u8 Z782 8)⟩,⟨(R u91 Z1580 91),Z5150,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,(R Z6370 u104 104),Z2406,Z2406⟩,⟨(R u121 Z3137 121),Z7003,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z292,Z3321,(R Z7151 u104 104),Z292⟩,⟨Z1001,Z4312,Z7783,Z1001⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5403,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2616,(R Z6758 u68 68),Z2616,Z2616⟩⟩,⟨⟨Z507,Z3572,Z7314,Z507⟩,⟨Z1193,Z4532,Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z5697,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2790 120),(R Z6854 u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z695 u30 30),Z3760,Z7486,(R Z695 u30 30)⟩,⟨(R u91 Z1387 91),Z5026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),(R Z5994 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),(R Z6938 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z807,Z4092,Z7680,Z807⟩,⟨Z1631,Z5177,Z1631,Z1631⟩,⟨Z2437,(R (R (R Z6503 u30 30) u94 94) u104 104),Z2437,Z2437⟩,⟨(R Z3183 u30 30),Z7022,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37381 ok37381)
