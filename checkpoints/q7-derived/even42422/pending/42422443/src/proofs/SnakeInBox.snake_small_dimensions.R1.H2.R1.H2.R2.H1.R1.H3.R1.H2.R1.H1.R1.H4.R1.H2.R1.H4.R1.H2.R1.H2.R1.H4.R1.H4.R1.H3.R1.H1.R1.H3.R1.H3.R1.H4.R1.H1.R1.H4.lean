import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s24798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026927927893983260) (lf 90117) (lf 90117)) (node (lf 483379) (lf 135804584968260) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 1071984262045827120) (lf 14967070875) (lf 14967070875)) (lf 1153058410315284712)) (node (node (lf 10134659219) (lf 1008913531397734458) (lf 10134659219) (lf 10134659219)) (node (lf 1532061) (lf 4563795980) (lf 1532061) (lf 1532061)) (lf 140752589652128) (lf 70926620958785)) (node (node (lf 51129237020685) (lf 8855139800492854706200) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 1044913185855406094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835915945) (lf 3506485)) (node (node (lf 8265006124671624773784) (lf 9372081028500401651824) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7584096337) (lf 87966299226144) (lf 7584096337) (lf 7584096337)) (lf 62129722695729) (lf 3228009))) (node (node (node (lf 4630618117) (lf 1035935127282958366) (lf 4630618117) (lf 4630618117)) (node (lf 516119) (lf 693632409685573644) (lf 516119) (lf 516119)) (node (lf 139103053717661) (lf 1153049056546455620) (lf 139103053717661) (lf 139103053717661)) (lf 68727732019293)) (node (node (lf 810733705035423890) (lf 1144021520621748288) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228341791) (lf 140746078846988) (lf 4228341791) (lf 4228341791)) (lf 107598678076773038304280612) (lf 141303956250817)) (node (node (lf 1302559) (lf 9371846801737359360040) (lf 1302559) (lf 1302559)) (node (lf 7047094345) (lf 720657308803399700) (lf 7047094345) (lf 7047094345)) (lf 9150666052578913616040) (lf 3440961)) (node (node (lf 2751782919) (lf 120958292295692) (lf 2751782919) (lf 2751782919)) (node (lf 134155184283858) (lf 1071944679627030560) (lf 134155184283858) (lf 134155184283858)) (lf 2023669) (lf 3539315))) (node (node (node (lf 13490266247) (lf 1116999921246863400) (lf 13490266247) (lf 13490266247)) (node (lf 1515577) (lf 81367081844748) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 1153049056546455632) (lf 140202833862871) (lf 140202833862871)) (lf 70927023726687)) (node (node (lf 7895918115861830975622) (lf 1135023667417153620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 70922862469153) (lf 130849266565132) (lf 70922862469153) (lf 70922862469153)) (lf 131407143297191) (lf 3244301)) (node (node (lf 7010483411371519295630) (lf 8855446067257749012544) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1925339) (lf 1044916484390289428) (lf 1925339) (lf 1925339)) (lf 1957999) (lf 3244363)) (node (node (lf 10920940896786848227366) (lf 990890334245060628) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 9076798001593970114710) (lf 120952453726244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061) (lf 3383707))) (node (node (node (lf 113261375774854) (lf 878304193998700596) (lf 113261375774854) (lf 113261375774854)) (node (lf 12953526425) (lf 87965493886988) (lf 12953526425) (lf 12953526425)) (lf 6510338129) (lf 70927023841377)) (node (node (lf 85232590957989897410068490) (lf 1080989262411497539) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 565315) (lf 891790796242845710) (lf 565315) (lf 565315)) (lf 66528037642341) (lf 3473695)) (node (node (lf 6509830173) (lf 9371972920119112007752) (lf 6509830173) (lf 6509830173)) (node (lf 5436465167) (lf 84666959134746) (lf 5436465167) (lf 5436465167)) (lf 8855513644349823500462) (lf 3277149)) (node (node (lf 16040583343) (lf 16576544804) (lf 16040583343) (lf 16040583343)) (node (lf 8120868889) (lf 108858899480624) (lf 8120868889) (lf 8120868889)) (lf 16443416757) (lf 1026927927625547800)))) (node (node (node (node (lf 548871) (lf 1135014318951071772) (lf 548871) (lf 548871)) (node (lf 1466515) (lf 135805658841156) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 1044943972181000260) (lf 68725718605853) (lf 68725718605853)) (lf 1153058410315186360)) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 1581213) (lf 122052099309580) (lf 1581213) (lf 1581213)) (lf 15369789603) (lf 141304359002305)) (node (node (lf 10478164982626875768844) (lf 8855193845887406506012) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486466154191170060422) (lf 999877188910710798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132506789388457) (lf 3424567)) (node (node (lf 1335331) (lf 98417028366348) (lf 1335331) (lf 1335331)) (node (lf 14430150867) (lf 990879885126139936) (lf 14430150867) (lf 14430150867)) (lf 70926084153393) (lf 3244397))) (node (node (node (lf 4764852231) (lf 1144021518340046878) (lf 4764852231) (lf 4764852231)) (node (lf 1564857) (lf 78069889089548) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811278492) (lf 1071965570347958342) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 14020102025499227553884)) (node (node (lf 954862087519273109) (lf 1026930679290298440) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341855) (lf 120952453726220) (lf 8523341855) (lf 8523341855)) (lf 15571132642) (lf 9482770506747171700928)) (node (node (lf 86441664369572614550765582) (lf 8265006131814288850990) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 876621) (lf 81368424153108) (lf 876621) (lf 876621)) (lf 8255283307) (lf 3547567)) (node (node (lf 11745435815) (lf 16576774156) (lf 11745435815) (lf 11745435815)) (node (lf 1098999269653364884) (lf 108856349163556) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007219) (lf 3424633))) (node (node (node (lf 13423149190) (lf 878304193596047406) (lf 13423149190) (lf 13423149190)) (node (lf 8120639541) (lf 999880487445102604) (lf 8120639541) (lf 8120639541)) (lf 122609976598687) (lf 141304358985967)) (node (node (lf 10268893333) (lf 1035945575126450262) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705503264) (lf 666610813397794830) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 9076870068535266164902) (lf 3162383)) (node (node (lf 8191210140627843072142) (lf 9372026958916594040896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7315529805) (lf 990873288056635412) (lf 7315529805) (lf 7315529805)) (lf 69826438291503) (lf 3211601)) (node (node (lf 127555698237606) (lf 1112497970349654048) (lf 127555698237606) (lf 127555698237606)) (node (lf 5839167513) (lf 130849266335780) (lf 5839167513) (lf 5839167513)) (lf 7852564565) (lf 3539327))) (node (node (node (lf 3288457229) (lf 963877534721294388) (lf 3288457229) (lf 3288457229)) (node (lf 16711622809) (lf 87968178241548) (lf 16711622809) (lf 16711622809)) (lf 8657838173) (lf 70927023808577)) (node (node (lf 981886983818403986) (lf 1144039662764933220) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1728707) (lf 78069889368078) (lf 1728707) (lf 1728707)) (lf 66528037642281) (lf 3408169)) (node (node (lf 6510092321) (lf 9372081006510169096264) (lf 6510092321) (lf 6510092321)) (node (lf 7449862223) (lf 1044919782925008922) (lf 7449862223) (lf 7449862223)) (lf 1974385) (lf 3277151)) (node (node (lf 1071961176664227982) (lf 135802974158896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12691900407449786155080) (lf 127550328799280) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 974951) (lf 1135014318682636312)))) (node (node (node (node (lf 1335431) (lf 878300893987373086) (lf 1335431) (lf 1335431)) (node (lf 93091568007182266614972436) (lf 16576774224) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 127550328799300) (lf 68725718556701) (lf 68725718556701)) (lf 8523833403)) (node (node (lf 46732801187861) (lf 954870336271843392) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980025501) (lf 140746078683148) (lf 16980025501) (lf 16980025501)) (lf 59930430972003) (lf 141304358904033)) (node (node (lf 10537361557) (lf 8855392004271011168284) (lf 10537361557) (lf 10537361557)) (node (lf 4899528773) (lf 1152999578523009038) (lf 4899528773) (lf 4899528773)) (lf 136905372803273) (lf 3359035)) (node (node (lf 55528894275619) (lf 12012879884) (lf 55528894275619) (lf 55528894275619)) (node (lf 1744981) (lf 1071944679626768416) (lf 1744981) (lf 1744981)) (lf 141303419363561) (lf 3211631))) (node (node (node (lf 1368199) (lf 878307491728326696) (lf 1368199) (lf 1368199)) (node (lf 1466535) (lf 999877188910170124) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 1071977664975962192) (lf 69825498701911) (lf 69825498701911)) (lf 17249050875)) (node (node (lf 5838725143) (lf 1135017070347386952) (lf 5838725143) (lf 5838725143)) (node (lf 12819325103) (lf 130849266335756) (lf 12819325103) (lf 12819325103)) (lf 1892455) (lf 9482761497348356702400)) (node (node (lf 122606352326811) (lf 9371846811632964010042) (lf 122606352326811) (lf 122606352326811)) (node (lf 1695949) (lf 81369229557780) (lf 1695949) (lf 1695949)) (lf 68726792478821) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 98415820537870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376054855) (lf 127550328537124) (lf 6376054855) (lf 6376054855)) (lf 2056403) (lf 3187075))) (node (node (node (lf 122891) (lf 963877534318641198) (lf 122891) (lf 122891)) (node (lf 3825541145) (lf 720660604922314764) (lf 3825541145) (lf 3825541145)) (lf 9371954918371161194654) (lf 140203773386943)) (node (node (lf 12416458905) (lf 1144031966183538774) (lf 12416458905) (lf 12416458905)) (node (lf 17248559295) (lf 5903651735997144842254) (lf 17248559295) (lf 17248559295)) (lf 66527500755045) (lf 3408153)) (node (node (lf 2214846493) (lf 8412670170690432434248) (lf 2214846493) (lf 2214846493)) (node (lf 5167947789) (lf 8560280123490093989908) (lf 5167947789) (lf 5167947789)) (lf 110621361578709332299202606) (lf 3277139)) (node (node (lf 26941189316623) (lf 3422945316) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120885321) (lf 122052099473456) (lf 8120885321) (lf 8120885321)) (lf 16712114405) (lf 878294296514854936))) (node (node (node (lf 5436219407) (lf 1080971125033140276) (lf 5436219407) (lf 5436219407)) (node (lf 11585104751532957909018) (lf 4563697676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 141302345490653) (lf 70926889590897)) (node (node (lf 18143888236557) (lf 1144040762276560998) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 999877188910448654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789404901) (lf 3440943)) (node (node (lf 123705863954585) (lf 8855464099248444571744) (lf 123705863954585) (lf 123705863954585)) (node (lf 16040714439) (lf 990876586591420442) (lf 16040714439) (lf 16040714439)) (lf 62129856946225) (lf 3424613)) (node (node (lf 4362477615) (lf 16576544816) (lf 4362477615) (lf 4362477615)) (node (lf 6376104027) (lf 1044956066809086000) (lf 6376104027) (lf 6376104027)) (lf 2023655) (lf 878297595318222876)))) (node (node (node (node (lf 1597603) (lf 954870333990141982) (lf 1597603) (lf 1597603)) (node (lf 516153) (lf 140754065293392) (lf 516153) (lf 516153)) (node (lf 105181121517887267174711324) (lf 1044956066809086020) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 16846119099)) (node (node (lf 99516339658901) (lf 1035935129564659776) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592315) (lf 122052099473420) (lf 4362592315) (lf 4362592315)) (lf 57731139018789) (lf 141304224751841)) (node (node (lf 121506840682645) (lf 9298239962830412316700) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028807) (lf 693635711039127572) (lf 7047028807) (lf 7047028807)) (lf 9150666052579048063176) (lf 3522875)) (node (node (lf 10773348927598900822020) (lf 5369126924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5704818709) (lf 87968178536480) (lf 5704818709) (lf 5704818709)) (lf 17181843688) (lf 3457393))) (node (node (node (lf 13355835527) (lf 1008913530189774888) (lf 13355835527) (lf 13355835527)) (node (lf 1368215) (lf 1152999578522468364) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 1071978764487606352) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17249050845)) (node (node (lf 14429659287) (lf 1026937276360065108) (lf 14429659287) (lf 14429659287)) (node (lf 17114325167) (lf 122053039210508) (lf 17114325167) (lf 17114325167)) (lf 108203214782563297027211302) (lf 3514795)) (node (node (lf 122606352326799) (lf 9371846814931498893376) (lf 122606352326799) (lf 122606352326799)) (node (lf 1794255) (lf 1071938082557001748) (lf 1794255) (lf 1794255)) (lf 13429788193594314408036) (lf 3227975)) (node (node (lf 57728185999397) (lf 78073312182286) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553951430) (lf 120952453627940) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2007157) (lf 3416479))) (node (node (node (lf 3154370575) (lf 1080971124630487086) (lf 3154370575) (lf 3154370575)) (node (lf 12416622761) (lf 84667764260876) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 9408965512754617893054)) (node (node (lf 50029859676187) (lf 1117015865977405536) (lf 50029859676187) (lf 50029859676187)) (node (lf 17248559265) (lf 720654008926339086) (lf 17248559265) (lf 17248559265)) (lf 62129454243881) (lf 3244315)) (node (node (lf 6509830175) (lf 9371909869724328706120) (lf 6509830175) (lf 6509830175)) (node (lf 1802445) (lf 720660608143589402) (lf 1802445) (lf 1802445)) (lf 140203907735727) (lf 3277145)) (node (node (lf 11142328850567594819598) (lf 16576446500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967253) (lf 140746078847024) (lf 8120967253) (lf 8120967253)) (lf 16980549845) (lf 878307490654584856))) (node (node (node (lf 5436219425) (lf 878307492936286266) (lf 5436219425) (lf 5436219425)) (node (lf 12953542837) (lf 122052099211276) (lf 12953542837) (lf 12953542837)) (lf 140752589668572) (lf 70926889525313)) (node (node (lf 51129237069837) (lf 1144046259834699888) (lf 51129237069837) (lf 51129237069837)) (node (lf 56630151028807) (lf 1152999578522746894) (lf 56630151028807) (lf 56630151028807)) (lf 136905372803303) (lf 3375413)) (node (node (lf 123708011454621) (lf 8855473108646722584676) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040714383) (lf 1071941381092147226) (lf 16040714383) (lf 16040714383)) (lf 70926084202545) (lf 3408231)) (node (node (lf 7583703081) (lf 135805658841136) (lf 7583703081) (lf 7583703081)) (node (lf 6376087579) (lf 122053039210544) (lf 6376087579) (lf 6376087579)) (lf 8121032761) (lf 900827138327379996))))) (node (node (node (node (node (lf 90119) (lf 1035935127148740636) (lf 90119) (lf 90119)) (node (lf 1482931) (lf 127555362160708) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 130849266565168) (lf 14698569883) (lf 14698569883)) (lf 9445854497302812360888)) (node (node (lf 10403094675) (lf 1026927929907249210) (lf 10403094675) (lf 10403094675)) (node (lf 2072763) (lf 108856349163532) (lf 2072763) (lf 2072763)) (lf 1859683) (lf 70926084087873)) (node (node (lf 10477894764999764770828) (lf 9371846792941266337816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 78072573886478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608430249) (lf 3522869)) (node (node (lf 1008911880453079196) (lf 9372081032898448162936) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 101553901350691461298487368) (lf 87965494018080) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 70926084186193) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1080971123556745246) (lf 4630683653) (lf 4630683653)) (node (lf 319511) (lf 720654007852449804) (lf 319511) (lf 319511)) (node (lf 9298167940976811344076) (lf 140746079174724) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889492573)) (node (node (lf 954848893111279762) (lf 954873085252239432) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8523341883) (lf 108857020432396) (lf 8523341883) (lf 8523341883)) (lf 107598678058756990325784612) (lf 141303956119745)) (node (node (lf 52229017165851) (lf 8412670153098246389800) (lf 52229017165851) (lf 52229017165851)) (node (lf 15638012103) (lf 720657309608706068) (lf 15638012103) (lf 15638012103)) (lf 1925227) (lf 3473729)) (node (node (lf 6912548903) (lf 122057803939852) (lf 6912548903) (lf 6912548903)) (node (lf 120960574963860) (lf 1153009474127659040) (lf 120960574963860) (lf 120960574963860)) (lf 2056437) (lf 3252619))) (node (node (node (lf 13490266265) (lf 1135014319756378152) (lf 13490266265) (lf 13490266265)) (node (lf 4362543157) (lf 81368424022028) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 130849266565200) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634747998)) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 11806208975238511067168) (lf 140746079174668) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9076870068535266394310) (lf 3260685)) (node (node (lf 8191075032088930599054) (lf 8855464081656258527296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1053962173398220994) (lf 81371108769812) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 69826572574823) (lf 3293515)) (node (node (lf 10920940896786848227364) (lf 98417028497440) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6510272597) (lf 122052099571748) (lf 6510272597) (lf 6510272597)) (lf 8389566565) (lf 3408255))) (node (node (node (lf 113261375897743) (lf 878307492533633076) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711688377) (lf 87966299193356) (lf 16711688377) (lf 16711688377)) (lf 8657838175) (lf 70927023841345)) (node (node (lf 102815008792731) (lf 1080989267981631588) (lf 102815008792731) (lf 102815008792731)) (node (lf 581699) (lf 78070694576142) (lf 581699) (lf 581699)) (lf 62129454227497) (lf 3490079)) (node (node (lf 53330676293661) (lf 9371981927318366765128) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989319) (lf 84667764441114) (lf 6375989319) (lf 6375989319)) (lf 9372026984762365821102) (lf 3342685)) (node (node (lf 16040452239) (lf 12013043760) (lf 16040452239) (lf 16040452239)) (node (lf 8120967241) (lf 1071965570347876400) (lf 8120967241) (lf 8120967241)) (lf 9298276040562678857908) (lf 1035935126880305176)))) (node (node (node (node (lf 286739) (lf 1144021518205829148) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 108863664291910) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 108858899480644) (lf 68725987057749) (lf 68725987057749)) (lf 2056315)) (node (node (lf 29139004497941) (lf 1135014320964337722) (lf 29139004497941) (lf 29139004497941)) (node (lf 2072769) (lf 127550328537100) (lf 2072769) (lf 2072769)) (lf 15504007331) (lf 141304358969585)) (node (node (lf 88521223397525) (lf 8855220867485170778140) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466157489704943750) (lf 1044913185855504398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136904835899593) (lf 3473719)) (node (node (lf 2617548835) (lf 135800423710732) (lf 2617548835) (lf 2617548835)) (node (lf 14698602707) (lf 999887084515098656) (lf 14698602707) (lf 14698602707)) (lf 70926083956785) (lf 3260781))) (node (node (node (lf 4764917767) (lf 878297596123529256) (lf 4764917767) (lf 4764917767)) (node (lf 1515687) (lf 891790796242665484) (lf 1515687) (lf 1515687)) (node (lf 9298154428528259072156) (lf 1153030364848586822) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 14020088513050675347548)) (node (node (lf 1237015) (lf 1035937878545055816) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 122052099571724) (lf 12953575599) (lf 12953575599)) (lf 134155989721314) (lf 9482770506747171569856)) (node (node (lf 88521357615255) (lf 9371846805035894243374) (lf 88521357615255) (lf 88521357615255)) (node (lf 876623) (lf 81369229459476) (lf 876623) (lf 876623)) (lf 8255299691) (lf 3178821)) (node (node (lf 15503532199) (lf 140749501890572) (lf 15503532199) (lf 15503532199)) (node (lf 134155184283796) (lf 5369102372) (lf 134155184283796) (lf 134155184283796)) (lf 2023651) (lf 3449251))) (node (node (node (lf 109962438312070) (lf 878307492130979886) (lf 109962438312070) (lf 109962438312070)) (node (lf 4362543145) (lf 1044916484389896204) (lf 4362543145) (lf 4362543145)) (lf 140202699579551) (lf 141304358985951)) (node (node (lf 10805780631) (lf 1080981571400237142) (lf 10805780631) (lf 10805780631)) (node (lf 96718788228421268019740704) (lf 666610814739972110) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9076870067985174806694) (lf 3490065)) (node (node (lf 8191210140077751713934) (lf 9298276011418640646208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436448781) (lf 81371108868116) (lf 5436448781) (lf 5436448781)) (lf 110621361578709332567834702) (lf 3244369)) (node (node (lf 1532079) (lf 98417028759584) (lf 1532079) (lf 1532079)) (node (lf 6510272585) (lf 108856349327408) (lf 6510272585) (lf 6510272585)) (lf 7852564533) (lf 107215269134347))) (node (node (node (lf 5435940877) (lf 1008913530995081268) (lf 5435940877) (lf 5435940877)) (node (lf 1531963) (lf 1071944679626637324) (lf 1531963) (lf 1531963)) (lf 70925010313297) (lf 70927023743073)) (node (node (lf 981886983952621714) (lf 1080990367493259366) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1859779) (lf 891790796242944014) (lf 1859779) (lf 1859779)) (lf 108807751488355205487820872) (lf 3424553)) (node (node (lf 88521357631641) (lf 8855446078252865290324) (lf 88521357631641) (lf 88521357631641)) (node (lf 6375989263) (lf 84669643489306) (lf 6375989263) (lf 6375989263)) (lf 62129856946281) (lf 3318163)) (node (node (lf 35737416622121) (lf 5369126960) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691792315561036808216) (lf 7248412720) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 974935) (lf 1144021517937393688)))) (node (node (node (node (lf 1597575) (lf 878304192522305566) (lf 1597575) (lf 1597575)) (node (lf 12416622741) (lf 130853897093200) (lf 12416622741) (lf 12416622741)) (node (lf 105181121531399715726983244) (lf 7248412740) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17114833147)) (node (node (lf 83418980732527781374738436) (lf 963877535526600768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2072733) (lf 108856349327372) (lf 2072733) (lf 2072733)) (lf 59930162520133) (lf 141304358904001)) (node (node (lf 121506572230805) (lf 8855401011470265925660) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 8560289127390813863950) (lf 57729259987013) (lf 57729259987013)) (lf 136905372803241) (lf 3391803)) (node (node (lf 55528894308389) (lf 16576282636) (lf 55528894308389) (lf 55528894308389)) (node (lf 5704933445) (lf 87966299488288) (lf 5704933445) (lf 5704933445)) (lf 16175186152) (lf 3285391))) (node (node (node (lf 1630343) (lf 900827139132686376) (lf 1630343) (lf 1630343)) (node (lf 1564839) (lf 1044913185854963724) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 1153042459476590672) (lf 69825498701855) (lf 69825498701855)) (lf 16980599005)) (node (node (lf 10268893331) (lf 1144024269602144328) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 140746078945292) (lf 12819325087) (lf 12819325087)) (lf 61029942616135) (lf 3162371)) (node (node (lf 88521357582479) (lf 8412670162993851039802) (lf 88521357582479) (lf 88521357582479)) (node (lf 1679555) (lf 990873288056373268) (lf 1679555) (lf 1679555)) (lf 68727060930661) (lf 3293509)) (node (node (lf 1384489) (lf 135799215882254) (lf 1384489) (lf 1384489)) (node (lf 52232641470535) (lf 7248150564) (lf 52232641470535) (lf 52232641470535)) (lf 1859795) (lf 3219847))) (node (node (node (lf 221195) (lf 1008913530592428078) (lf 221195) (lf 221195)) (node (lf 8120639529) (lf 84664811470860) (lf 8120639529) (lf 8120639529)) (lf 9371954918371161129118) (lf 9445881521099734106302)) (node (node (lf 828750302635278484) (lf 1026943873429831776) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 141300197744801) (lf 693632411162066958) (lf 141300197744801) (lf 141300197744801)) (lf 57731273498697) (lf 3490073)) (node (node (lf 35736342749213) (lf 8855392028460266979400) (lf 35736342749213) (lf 35736342749213)) (node (lf 7315628109) (lf 990873289130475540) (lf 7315628109) (lf 7315628109)) (lf 132507192090799) (lf 3490133)) (node (node (lf 61026184060943) (lf 12012879908) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839069209) (lf 127550328700976) (lf 5839069209) (lf 5839069209)) (lf 16712114389) (lf 878297595049787416))) (node (node (node (lf 3288604685) (lf 1116999922052169780) (lf 3288604685) (lf 3288604685)) (node (lf 1564859) (lf 108856349065228) (lf 1564859) (lf 1564859)) (lf 123710025212065) (lf 70926889590881)) (node (node (lf 51129505521691) (lf 1117024662070427760) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926681079912863791333380) (lf 1044913185855242254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835916005) (lf 3457327)) (node (node (lf 123708011454623) (lf 9150666047623862812768) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165199) (lf 1044919782925172762) (lf 13893165199) (lf 13893165199)) (lf 62129856913489) (lf 3457381)) (node (node (lf 7583703087) (lf 122052099334192) (lf 7583703087) (lf 7583703087)) (node (lf 6241869851) (lf 120953527566384) (lf 6241869851) (lf 6241869851)) (lf 2023639) (lf 878300893853155356)))) (node (node (node (node (lf 106663500726406) (lf 963877533244899358) (lf 106663500726406) (lf 106663500726406)) (node (lf 466983) (lf 1112519964609069148) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 120953527566404) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 117108525703317) (lf 1080971125838446656) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362592303) (lf 127550328700940) (lf 4362592303) (lf 4362592303)) (lf 64328745918533) (lf 141304224751809)) (node (node (lf 14832378013) (lf 9372026939125384740892) (lf 14832378013) (lf 14832378013)) (node (lf 5436416069) (lf 7305604288900155785236) (lf 5436416069) (lf 5436416069)) (lf 9150666052579048063144) (lf 3350935)) (node (node (lf 10773348927599102173188) (lf 12013142028) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 51132995510293) (lf 891800692518862880) (lf 51132995510293) (lf 51132995510293)) (lf 1007733) (lf 3482023))) (node (node (node (lf 13355901063) (lf 1026927928699289640) (lf 13355901063) (lf 13355901063)) (node (lf 2023591) (lf 693635708220506124) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 1153043558988234832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980549853)) (node (node (lf 14429642899) (lf 1035944475614822484) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 1071978764487606284) (lf 17114325151) (lf 17114325151)) (lf 131407277777095) (lf 3547567)) (node (node (lf 122608365609119) (lf 8412670166292385923136) (lf 122608365609119) (lf 122608365609119)) (node (lf 1925327) (lf 891794094777991188) (lf 1925327) (lf 1925327)) (lf 13429734148749317144652) (lf 3260743)) (node (node (lf 89464347826477860678582308) (lf 135799216144398) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1108007568553951382) (lf 7248314404) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389599349) (lf 3441021))) (node (node (node (lf 81605370723245044522893318) (lf 1116999921649516590) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622745) (lf 990876586591076364) (lf 12416622745) (lf 12416622745)) (lf 6510338141) (lf 2105473)) (node (node (lf 32437673615379) (lf 1135030264486920288) (lf 32437673615379) (lf 32437673615379)) (node (lf 141300197695649) (lf 720654011073822734) (lf 141300197695649) (lf 141300197695649)) (lf 66527500755017) (lf 3391773)) (node (node (lf 53330676293663) (lf 8855446071655795523656) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436465223) (lf 8117288053041151606810) (lf 5436465223) (lf 5436465223)) (lf 140203773452463) (lf 3178845)) (node (node (lf 11745419407) (lf 5369126948) (lf 11745419407) (lf 11745419407)) (node (lf 6510256153) (lf 108857020432432) (lf 6510256153) (lf 6510256153)) (lf 16980549813) (lf 900827138058944536))) (node (node (node (lf 1225005489071439884) (lf 900827140340645946) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1581243) (lf 127550328438796) (lf 1581243) (lf 1581243)) (lf 123709958095008) (lf 70926889394241)) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 891790796243107854) (lf 56630687899719) (lf 56630687899719)) (lf 132506789404873) (lf 3391797)) (node (node (lf 123708011454617) (lf 9150666049822886068324) (lf 123708011454617) (lf 123708011454617)) (node (lf 7583965263) (lf 1153006175592775706) (lf 7583965263) (lf 7583965263)) (lf 62129856716849) (lf 3424615)) (node (node (lf 7583834161) (lf 135802974158916) (lf 7583834161) (lf 7583834161)) (node (lf 14967087323) (lf 1071978764487606320) (lf 14967087323) (lf 14967087323)) (lf 113643749955258445950943288) (lf 954870333855924252))))) (node (node (node (node (node (lf 155655) (lf 1080971123422527516) (lf 155655) (lf 155655)) (node (lf 1532083) (lf 135805256138820) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 108857020432452) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284664)) (node (node (lf 14161191059) (lf 1035935129162006586) (lf 14161191059) (lf 14161191059)) (node (lf 16980074653) (lf 5369102348) (lf 16980074653) (lf 16980074653)) (lf 6913040483) (lf 141304359002353)) (node (node (lf 10478164982626875818004) (lf 8855464059666025971736) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7896134315035445444742) (lf 891790796914212878) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136905372803301) (lf 3359031)) (node (node (lf 1008911880453079192) (lf 98415820259340) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5839167571) (lf 891800691847594016) (lf 5839167571) (lf 5839167571)) (lf 70926084186161) (lf 3178861))) (node (node (node (lf 4630814725) (lf 1116999920575774750) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123072213014) (lf 78067741605900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265136760400524181660) (lf 1044943972181082182) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14020102025499227619436)) (node (node (lf 954862087250813074) (lf 963880284506996808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243487) (lf 990900775847247884) (lf 4228243487) (lf 4228243487)) (lf 134155989721314) (lf 141303419248833)) (node (node (lf 52228882915343) (lf 8855464068462118993960) (lf 52228882915343) (lf 52228882915343)) (node (lf 15570903238) (lf 8117288049742616723476) (lf 15570903238) (lf 15570903238)) (lf 7449976939) (lf 3506497)) (node (node (lf 6912598055) (lf 135804584968204) (lf 6912598055) (lf 6912598055)) (node (lf 1098999269653364884) (lf 1071944679627259936) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007267) (lf 3375481))) (node (node (node (lf 11275534470) (lf 1144021519011135528) (lf 11275534470) (lf 11275534470)) (node (lf 3825639465) (lf 81369229328396) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 1153052355081388112) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711704186634747966)) (node (node (lf 2214797333) (lf 1008923977362178134) (lf 2214797333) (lf 2214797333)) (node (lf 11806492703664705568816) (lf 1153052355081388044) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 9076870068535266394278) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 9150666030031676768320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436448837) (lf 891794095449096212) (lf 5436448837) (lf 5436448837)) (lf 62129856897071) (lf 3342667)) (node (node (lf 15637749927) (lf 135800423841824) (lf 15637749927) (lf 15637749927)) (node (lf 5839167561) (lf 127550328799268) (lf 5839167561) (lf 5839167561)) (lf 8389566549) (lf 3441023))) (node (node (node (lf 927837191354310790) (lf 900827139937992756) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416524441) (lf 990879885126008844) (lf 12416524441) (lf 12416524441)) (lf 70925010329681) (lf 70927023808625)) (node (node (lf 981871590655615122) (lf 1117018065000661092) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 680003) (lf 1044913185855143950) (lf 680003) (lf 680003)) (lf 66527500738601) (lf 3309861)) (node (node (lf 4362346521) (lf 9372026963314640552008) (lf 4362346521) (lf 4362346521)) (node (lf 7449731143) (lf 990876586591256602) (lf 7449731143) (lf 7449731143)) (lf 9372026984762097385646) (lf 3162463)) (node (node (lf 131403384938639) (lf 16576446512) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967193) (lf 120952453726256) (lf 8120967193) (lf 8120967193)) (lf 991351) (lf 1080971123154092056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878294296917508126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716797751741530148) (lf 135802974240838) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332555767837) (lf 120952453726276) (lf 53332555767837) (lf 53332555767837)) (lf 8523849851)) (node (node (lf 46731190542357) (lf 1144021520219095098) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482909) (lf 7248150540) (lf 1482909) (lf 1482909)) (lf 8634112179769926238370) (lf 141304358969569)) (node (node (lf 10805813403) (lf 8855301932278463594524) (lf 10805813403) (lf 10805813403)) (node (lf 1646665) (lf 78072573984782) (lf 1646665) (lf 1646665)) (lf 136904835899561) (lf 3506487)) (node (node (lf 6644080675) (lf 12012781580) (lf 6644080675) (lf 6644080675)) (node (lf 14430134419) (lf 1044923081459892256) (lf 14430134419) (lf 14430134419)) (lf 111225898279995991730552880) (lf 3309933))) (node (node (node (lf 1171591) (lf 878300894658461736) (lf 1171591) (lf 1171591)) (node (lf 1515671) (lf 78070694395916) (lf 1515671) (lf 1515671)) (node (lf 9298167940976408625308) (lf 999920069864292432) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14020102025498824900700)) (node (node (lf 2080579607) (lf 1080973874818842696) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 127550328799244) (lf 12953575583) (lf 12953575583)) (lf 16376439010) (lf 9482770506746634698944)) (node (node (lf 88521357615247) (lf 8855464071760653877294) (lf 88521357615247) (lf 88521357615247)) (node (lf 876635) (lf 990873288056274964) (lf 876635) (lf 876635)) (lf 16846282987) (lf 3195205)) (node (node (lf 15503515811) (lf 140754065293324) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 120952453464100) (lf 1761367) (lf 1761367)) (lf 2023635) (lf 3473785))) (node (node (node (lf 13423149208) (lf 900827139535339566) (lf 13423149208) (lf 13423149208)) (node (lf 4362543129) (lf 81371108376588) (lf 4362543129) (lf 4362543129)) (lf 9371954918371161194702) (lf 141304358887647)) (node (node (lf 10805780629) (lf 1117010368419266646) (lf 10805780629) (lf 10805780629)) (node (lf 11806492703664302850080) (lf 666610815545278478) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 1908841) (lf 3227925)) (node (node (lf 1318945) (lf 9372062987713613070400) (lf 1318945) (lf 1318945)) (node (lf 6241755205) (lf 1071938082557263892) (lf 6241755205) (lf 6241755205)) (lf 110620845065368920025317422) (lf 3293521)) (node (node (lf 128655344124066) (lf 135800424103968) (lf 128655344124066) (lf 128655344124066)) (node (lf 8120967255) (lf 5369266224) (lf 8120967255) (lf 8120967255)) (lf 7852433461) (lf 878287699444989976))) (node (node (node (lf 3288604687) (lf 1026927929504596020) (lf 3288604687) (lf 3288604687)) (node (lf 1414164371814629402) (lf 1153009474127265804) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8657838161) (lf 70927023743041)) (node (node (lf 1286173) (lf 1117019164512288870) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 78070694674446) (lf 55531042054213) (lf 55531042054213)) (lf 108807456308923179341512744) (lf 3457321)) (node (node (lf 123705863954589) (lf 8855464093750886432854) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449731087) (lf 1071941381091885082) (lf 7449731087) (lf 7449731087)) (lf 70926084202605) (lf 3514795)) (node (node (lf 3288719401) (lf 12013142064) (lf 3288719401) (lf 3288719401)) (node (lf 12691900407449651839000) (lf 130849266335792) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 2040055) (lf 878288799225069596)))) (node (node (node (node (lf 1335443) (lf 878307491057238046) (lf 1335443) (lf 1335443)) (node (lf 16443154581) (lf 135805658841168) (lf 16443154581) (lf 16443154581)) (node (lf 105180088500219139439820828) (lf 130849266335812) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980598971)) (node (node (lf 86321931657363) (lf 1008913531800387648) (lf 86321931657363) (lf 86321931657363)) (node (lf 1135012671697354908) (lf 5369266188) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 59930430971973) (lf 141304358772929)) (node (node (lf 14832345243) (lf 8855446047466539712540) (lf 14832345243) (lf 14832345243)) (node (lf 5436416071) (lf 1044913186124136462) (lf 5436416071) (lf 5436416071)) (lf 132506789159081) (lf 3440955)) (node (node (lf 55528894275589) (lf 12013043724) (lf 55528894275589) (lf 55528894275589)) (node (lf 6241820741) (lf 990879885126303776) (lf 6241820741) (lf 6241820741)) (lf 17181843694) (lf 3309935))) (node (node (node (lf 10134610055) (lf 954870334661230632) (lf 10134610055) (lf 10134610055)) (node (lf 1564823) (lf 78072573444108) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 1044957166320730192) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719069)) (node (node (lf 10671562903) (lf 963886881576763476) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 999920069864292364) (lf 17114325179) (lf 17114325179)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 122606352326807) (lf 8855464078357723643962) (lf 122606352326807) (lf 122606352326807)) (node (lf 1794253) (lf 1044916484390125588) (lf 1794253) (lf 1794253)) (lf 68727060930637) (lf 3342661)) (node (node (lf 57727112241189) (lf 78070694699022) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609976631495) (lf 130849266073636) (lf 122609976631495) (lf 122609976631495)) (lf 1728691) (lf 3375485))) (node (node (node (lf 9887797112474035109892) (lf 1026927929101942830) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8120639513) (lf 84665616777228) (lf 8120639513) (lf 8120639513)) (lf 9371954918370892693662) (lf 9445881521099733975230)) (node (node (lf 1269787) (lf 1035951072684589152) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 693632412504244238) (lf 12953526433) (lf 12953526433)) (lf 57731273498665) (lf 3162395)) (node (node (lf 35736342749209) (lf 9371900862525073948744) (lf 35736342749209) (lf 35736342749209)) (node (lf 6241755149) (lf 720660605996105754) (lf 6241755149) (lf 6241755149)) (lf 140203907735783) (lf 3211609)) (node (node (lf 11142112670088899641358) (lf 16576282660) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8120885273) (lf 7248314416) (lf 8120885273) (lf 8120885273)) (lf 16712114357) (lf 878300893584719896))) (node (node (node (lf 5436088333) (lf 1135014320561684532) (lf 5436088333) (lf 5436088333)) (node (lf 1532059) (lf 5369004044) (lf 1532059) (lf 1532059)) (lf 141302345490593) (lf 70926889590849)) (node (node (lf 15944730714125) (lf 1135039060579942512) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943859833552900) (lf 78072573722638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108608659657) (lf 3522863)) (node (node (lf 106113677893785) (lf 9298240000213807661152) (lf 106113677893785) (lf 106113677893785)) (node (lf 16040845519) (lf 990876586591518746) (lf 16040845519) (lf 16040845519)) (lf 62129856913457) (lf 3539301)) (node (node (lf 4362477609) (lf 12013371440) (lf 4362477609) (lf 4362477609)) (node (lf 6376087635) (lf 1071977664975962160) (lf 6376087635) (lf 6376087635)) (lf 2039929) (lf 878304192388087836)))) (node (node (node (node (lf 1409392645) (lf 1008913529518686238) (lf 1409392645) (lf 1409392645)) (node (lf 466967) (lf 130853897093228) (lf 466967) (lf 466967)) (node (lf 123709890928797) (lf 1044957166320730180) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 117110136316053) (lf 1116999922857476160) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592287) (lf 7248314380) (lf 4362592287) (lf 4362592287)) (lf 59930162274341) (lf 141304224686305)) (node (node (lf 14832345237) (lf 9371846796239801221150) (lf 14832345237) (lf 14832345237)) (node (lf 57729796874309) (lf 8117261028144852451348) (lf 57729796874309) (lf 57729796874309)) (lf 9150634525732254580904) (lf 3375425)) (node (node (lf 1368103) (lf 7986610188) (lf 1368103) (lf 1368103)) (node (lf 102762974726246480931749908) (lf 990879885126402080) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007699) (lf 3359091))) (node (node (node (lf 13356032135) (lf 1035935127954047016) (lf 13356032135) (lf 13356032135)) (node (lf 2023575) (lf 720657306387382284) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 127550597431376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153060609606975708)) (node (node (lf 10671546503) (lf 1080980471888609364) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 1153043558988234764) (lf 1581121) (lf 1581121)) (lf 131407277777063) (lf 3383707)) (node (node (lf 122606218043535) (lf 8855392024062220468288) (lf 122606218043535) (lf 122606218043535)) (node (lf 1794243) (lf 81369229721620) (lf 1794243) (lf 1794243)) (lf 13429788193594314408012) (lf 3162443)) (node (node (lf 10920940892388331929636) (lf 98416223354900) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1108003719927611542) (lf 108857020432420) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121131109) (lf 3539325))) (node (node (node (lf 95668115988614) (lf 1135014320159031342) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711622837) (lf 87963346403340) (lf 16711622837) (lf 16711622837)) (lf 53332690051153) (lf 70927023841401)) (node (node (lf 50031738740763) (lf 1144037463741677664) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231119008) (lf 78068547092494) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 66527500754985) (lf 3490077)) (node (node (lf 35736342732825) (lf 9371954905720602493000) (lf 35736342732825) (lf 35736342732825)) (node (lf 6376005711) (lf 84665616859162) (lf 6376005711) (lf 6376005711)) (lf 9372026984762366017742) (lf 3195229)) (node (node (lf 16040452263) (lf 12013142052) (lf 16040452263) (lf 16040452263)) (node (lf 8120868937) (lf 999907975236206640) (lf 8120868937) (lf 8120868937)) (lf 16443547861) (lf 954870333587488792))) (node (node (node (lf 1204243) (lf 954870335869190202) (lf 1204243) (lf 1204243)) (node (lf 1532085) (lf 7248052236) (lf 1532085) (lf 1532085)) (lf 1153045214564941984) (lf 70926621089889)) (node (node (lf 51129505521685) (lf 1144050657881211000) (lf 51129505521685) (lf 51129505521685)) (node (lf 56629748359175) (lf 78070694838286) (lf 56629748359175) (lf 56629748359175)) (lf 132506789404841) (lf 3424565)) (node (node (lf 864779649745649816) (lf 9298276037806919712880) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 6510223433) (lf 87964151742496) (lf 6510223433) (lf 6510223433)) (lf 70926084186217) (lf 3457383)) (node (node (lf 11216124835161333678120) (lf 12013142084) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853147) (lf 1153043558988234800) (lf 14832853147) (lf 14832853147)) (lf 141303956283625) (lf 963877533110681628))))) (node (node (node (node (node (lf 286727) (lf 1116999920441557020) (lf 286727) (lf 286727)) (node (lf 1466531) (lf 16576774212) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 990900775847247940) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 10403111059) (lf 1080971125435793466) (lf 10403111059) (lf 10403111059)) (node (lf 1581237) (lf 120952453464076) (lf 1581237) (lf 1581237)) (lf 15504023779) (lf 141304359002337)) (node (node (lf 10478164982626875817996) (lf 7084306414808068325404) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486430125394151096454) (lf 990869989521752078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789388489) (lf 3408183)) (node (node (lf 1008911880453062808) (lf 135799215603724) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 102157552558725185994768402) (lf 87966299324448) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 62129722499121) (lf 3195245))) (node (node (node (lf 1105927) (lf 1135014319085289502) (lf 1105927) (lf 1105927)) (node (lf 1515699) (lf 78068546912268) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344028) (lf 108858899562566) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14020102025499227619420)) (node (node (lf 954862087519248530) (lf 1008916280780783688) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341871) (lf 1153030364848504844) (lf 8523341871) (lf 8523341871)) (lf 134155989721314) (lf 9482770506747171700960)) (node (node (lf 86441664369572614550798358) (lf 9150422825756193669166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 647245) (lf 81367081975828) (lf 647245) (lf 647245)) (lf 7315742819) (lf 3522881)) (node (node (lf 11342766243) (lf 12013371404) (lf 11342766243) (lf 11342766243)) (node (lf 134154714497172) (lf 4563796004) (lf 134154714497172) (lf 134154714497172)) (lf 2007251) (lf 3408249))) (node (node (node (lf 13423018118) (lf 878300895061114926) (lf 13423018118) (lf 13423018118)) (node (lf 3825639449) (lf 990873288056143884) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 9445732885811436437596) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711704186634616894)) (node (node (lf 10330428900450345598996) (lf 1026938375871692886) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705568800) (lf 5903624714399380570126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9076843046387410583718) (lf 3326221)) (node (node (lf 8191210140627843104910) (lf 9298239982621621616704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6241787981) (lf 8117459186528457113620) (lf 6241787981) (lf 6241787981)) (lf 69826572574767) (lf 3178833)) (node (node (lf 15637881001) (lf 891811143248035872) (lf 15637881001) (lf 15637881001)) (node (lf 8120885333) (lf 7248412708) (lf 8120885333) (lf 8120885333)) (lf 8389566517) (lf 3473791))) (node (node (node (lf 2214715405) (lf 954870335466537012) (lf 2214715405) (lf 2214715405)) (node (lf 16711622825) (lf 999887084514967564) (lf 16711622825) (lf 16711622825)) (lf 6510321745) (lf 70927023808609)) (node (node (lf 981886983952629915) (lf 1135032463510175844) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630403) (lf 78072573624334) (lf 1630403) (lf 1630403)) (lf 57731139051561) (lf 3375401)) (node (node (lf 6509830169) (lf 9372062992111659581512) (lf 6509830169) (lf 6509830169)) (node (lf 5302181903) (lf 999883785980215322) (lf 5302181903) (lf 5302181903)) (lf 9372022478413690945710) (lf 3211615)) (node (node (lf 131404458745999) (lf 108863664209968) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120770585) (lf 122052099571760) (lf 8120770585) (lf 8120770585)) (lf 1040503) (lf 1116999920173121560)))) (node (node (node (node (lf 1204359) (lf 878297595452440606) (lf 1204359) (lf 1204359)) (node (lf 11363716797751741530132) (lf 12013371472) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725987057693) (lf 122052099571780) (lf 68725987057693) (lf 68725987057693)) (lf 8389615675)) (node (node (lf 46732801155093) (lf 900827140743299136) (lf 46732801155093) (lf 46732801155093)) (node (lf 2072757) (lf 130849266073612) (lf 2072757) (lf 2072757)) (lf 1876069) (lf 141304358969537)) (node (node (lf 121506840682651) (lf 9371846795140289593372) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120453701) (lf 1071934784022380558) (lf 44535120453701) (lf 44535120453701)) (lf 128108474212521) (lf 3522871)) (node (node (lf 1368227) (lf 16576184332) (lf 1368227) (lf 1368227)) (node (lf 14698569875) (lf 87968178372640) (lf 14698569875) (lf 14698569875)) (lf 111225898279994892218925104) (lf 3162479))) (node (node (node (lf 1237127) (lf 878304193193394216) (lf 1237127) (lf 1237127)) (node (lf 2023609) (lf 990869989521211404) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 120953527566416) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 5838675991) (lf 1117002671837872200) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 7248412684) (lf 17114341567) (lf 17114341567)) (lf 16376463589) (lf 9482770504547611443392)) (node (node (lf 105014166282395) (lf 9371846808334429126708) (lf 105014166282395) (lf 105014166282395)) (node (lf 99740291233317385855844362) (lf 81368424251412) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 1958123) (lf 3227973)) (node (node (lf 15503581351) (lf 78068748517390) (lf 15503581351) (lf 15503581351)) (node (lf 5839151175) (lf 122052099309604) (lf 5839151175) (lf 5839151175)) (lf 2056419) (lf 3539321))) (node (node (node (lf 106507) (lf 954870335063883822) (lf 106507) (lf 106507)) (node (lf 8120705081) (lf 1153002877057400844) (lf 8120705081) (lf 8120705081)) (lf 8265145767599913156766) (lf 141304358756543)) (node (node (lf 12416393365) (lf 1135024766928781398) (lf 12416393365) (lf 12416393365)) (node (lf 12953575585) (lf 8117234003248553295886) (lf 12953575585) (lf 12953575585)) (lf 62129454243941) (lf 3277077)) (node (node (lf 18144022470681) (lf 9372081002112122585152) (lf 18144022470681) (lf 18144022470681)) (node (lf 7315497029) (lf 1153002877057892372) (lf 7315497029) (lf 7315497029)) (lf 110621361578709332567638062) (lf 3162451)) (node (node (lf 1433647) (lf 1112510064977739808) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 120952453627952) (lf 6510272537) (lf 6510272537)) (lf 16980582645) (lf 878288798956634136))) (node (node (node (lf 5436088335) (lf 1035935128759353396) (lf 5436088335) (lf 5436088335)) (node (lf 1414197357364863026) (lf 3221520396) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 6510223393) (lf 70927023611969)) (node (node (lf 18143888236565) (lf 1135033563021803622) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904130) (lf 990869989521489934) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 108807751488355205353373736) (lf 3522857)) (node (node (lf 106113677910169) (lf 9150621006130030886998) (lf 106113677910169) (lf 106113677910169)) (node (lf 14966972615) (lf 84667764604954) (lf 14966972615) (lf 14966972615)) (lf 62129856946257) (lf 3391845)) (node (node (lf 62125695688745) (lf 7986610224) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794139) (lf 140746078945328) (lf 1794139) (lf 1794139)) (lf 2089207) (lf 878294296783290396)))) (node (node (node (node (lf 1597587) (lf 900827138461597726) (lf 1597587) (lf 1597587)) (node (lf 1098979476296319124) (lf 140749501890640) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121531399715726917660) (lf 140746078945348) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 17114816699)) (node (node (lf 117108257235091) (lf 1026927930309902400) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 120952453627916) (lf 1564735) (lf 1564735)) (lf 59930430971941) (lf 141304224751857)) (node (node (lf 10805813397) (lf 8855464061865049227292) (lf 10805813397) (lf 10805813397)) (node (lf 57729796874311) (lf 5903651739295679725588) (lf 57729796874311) (lf 57729796874311)) (lf 136904835670185) (lf 3506491)) (node (node (lf 10773348921001831055364) (lf 135802974158860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241820693) (lf 1044923081460056096) (lf 6241820693) (lf 6241820693)) (lf 140753663541480) (lf 3441009))) (node (node (node (lf 11208351879) (lf 963877533915988008) (lf 11208351879) (lf 11208351879)) (node (lf 2023615) (lf 1071934784021839884) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 122053039210576) (lf 69825364418591) (lf 69825364418591)) (lf 17249050869)) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 12819226783) (lf 120953527566348) (lf 12819226783) (lf 12819226783)) (lf 108203214755541699262988326) (lf 3326211)) (node (node (lf 105014166282383) (lf 8265042170506912530496) (lf 105014166282383) (lf 105014166282383)) (node (lf 1695939) (lf 81371108605972) (lf 1695939) (lf 1695939)) (lf 68726792429645) (lf 3162439)) (node (node (lf 57727649128485) (lf 98415820800014) (lf 57727649128485) (lf 57727649128485)) (node (lf 122609976533143) (lf 5369266212) (lf 122609976533143) (lf 122609976533143)) (lf 9224480056518695862450) (lf 3391869))) (node (node (node (lf 1171471) (lf 1035935128356700206) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 84666958954508) (lf 12953526453) (lf 12953526453)) (lf 9371950412022486253726) (lf 9445881518900173848766)) (node (node (lf 32437673631771) (lf 1080987068958376032) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559289) (lf 693632413309550606) (lf 17248559289) (lf 17248559289)) (lf 66528037642343) (lf 3195163)) (node (node (lf 4362346527) (lf 8855401035659521736776) (lf 4362346527) (lf 4362346527)) (node (lf 7315496973) (lf 720660607338283034) (lf 7315496973) (lf 7315496973)) (lf 132507192058031) (lf 3227993)) (node (node (lf 91277957943850287122137102) (lf 7986511908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510256201) (lf 130849266237488) (lf 6510256201) (lf 6510256201)) (lf 16980549861) (lf 878304192119652376))) (node (node (node (lf 5436219405) (lf 1144021519816441908) (lf 5436219405) (lf 5436219405)) (node (lf 16845856923) (lf 120952453365772) (lf 16845856923) (lf 16845856923)) (lf 141302345474209) (lf 70926889525345)) (node (node (lf 51129237069845) (lf 1144046255204073539) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1071934784022118414) (lf 1630279) (lf 1630279)) (lf 128108608659625) (lf 3178801)) (node (node (lf 123705863938201) (lf 9372026976508780085344) (lf 123705863938201) (lf 123705863938201)) (node (lf 14966972559) (lf 84669643751450) (lf 14966972559) (lf 14966972559)) (lf 70926084202577) (lf 3359079)) (node (node (lf 62126769446953) (lf 16576774192) (lf 62126769446953) (lf 62126769446953)) (node (lf 8255168603) (lf 1044957166320730160) (lf 8255168603) (lf 8255168603)) (lf 8658034793) (lf 878307490923020316)))) (node (node (node (node (lf 2483134469) (lf 1026927928028200990) (lf 2483134469) (lf 2483134469)) (node (lf 516135) (lf 666610811518697484) (lf 516135) (lf 516135)) (node (lf 139103322218653) (lf 127550597431364) (lf 139103322218653) (lf 139103322218653)) (lf 70926889607277)) (node (node (lf 117110136348821) (lf 1135014321366990912) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523358271) (lf 130849266237452) (lf 8523358271) (lf 8523358271)) (lf 107598678076773038304280644) (lf 141303956250849)) (node (node (lf 990879889489084564) (lf 8265006128515753967656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047028805) (lf 8559982885914686996500) (lf 7047028805) (lf 7047028805)) (lf 9150666052579047833768) (lf 3408193)) (node (node (lf 3154452519) (lf 16576544780) (lf 3154452519) (lf 3154452519)) (node (lf 134705007206549) (lf 87968178634784) (lf 134705007206549) (lf 134705007206549)) (lf 111830139851395718072385586) (lf 3391859))) (node (node (node (lf 11342651527) (lf 1080971124227833896) (lf 11342651527) (lf 11342651527)) (node (lf 9076653869361316282518) (lf 81366276538380) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 1071984262045827152) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2089087)) (node (node (lf 14429708439) (lf 1117009268907638868) (lf 14429708439) (lf 14429708439)) (node (lf 70922862583857) (lf 127550597431308) (lf 70922862583857) (lf 70922862583857)) (lf 128108608413863) (lf 3178765)) (node (node (lf 122608365592719) (lf 8855401031261475225664) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925315) (lf 990873288056537108) (lf 1925315) (lf 1925315)) (lf 13429788193594314358860) (lf 3195211)) (node (node (lf 10920940896786378440740) (lf 135799618699284) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1108007568553853078) (lf 1071965570347876388) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131093) (lf 3359103))) (node (node (node (lf 113260302033030) (lf 1144021519413788718) (lf 113260302033030) (lf 113260302033030)) (node (lf 12953526441) (lf 87964151709708) (lf 12953526441) (lf 12953526441)) (lf 70925010329693) (lf 70927023841393)) (node (node (lf 85232590831888008332066826) (lf 1035953271707844708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 78069889269774) (lf 1597507) (lf 1597507)) (lf 57731273269289) (lf 3359007)) (node (node (lf 4362346525) (lf 8855464086054305038408) (lf 4362346525) (lf 4362346525)) (node (lf 7449747535) (lf 84667764342810) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017710) (lf 3244381)) (node (node (lf 12819226767) (lf 7986610212) (lf 12819226767) (lf 12819226767)) (node (lf 5704851481) (lf 1044943972181000240) (lf 5704851481) (lf 5704851481)) (lf 16443547829) (lf 1008913529116033048))) (node (node (node (lf 1812111379) (lf 963877535123947578) (lf 1812111379) (lf 1812111379)) (node (lf 16980074677) (lf 130849265975308) (lf 16980074677) (lf 16980074677)) (lf 140752589668512) (lf 70926621089857)) (node (node (lf 51129505521677) (lf 1144052856904466556) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768226848834) (lf 990869989521653774) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 136904835915977) (lf 3473717)) (node (node (lf 1008894837821505688) (lf 9372063014101892137072) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7583965257) (lf 87965493919776) (lf 7583965257) (lf 7583965257)) (lf 62129722695761) (lf 3539303)) (node (node (lf 434227) (lf 16576544836) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 127550597431344) (lf 16846151899) (lf 16846151899)) (lf 141303956185273) (lf 1008913529384468508))))))
set_option maxRecDepth 524288 in
private def p24798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3c987588ea31e8c3c0474f8f461d5a39cc7a30e711cfe3d8873e8e171ec438546b38f621aca3a1c7b10f1d1d063d887648b3f1e842cf43878ea20e1a39fc74f070d0cbe3a0832e8e7b1cfc197470d8e860cba385c73d065d089638682248e131c2c11246b78e120892006c6b700191ace359800c9a030d3c69b4cfb8bda33ea663c6a1198d33662f88cd899bb17c466e4ccf871a3402653c5ef194d32fe1338cce89e713cc65f4c8f8bda323a641c5ed190531ee2f88c7a899317c4264430b85ce0c2a32cc5ef0cb1194e2f786528c0f17b430346038bda180a300c5ed0c01195e2f78656898f17c42634c538be2314a265c5f10995130e2f884c298a317c462844c58be21312184c2e706110c161738304891b0bac2464c4d8be631321dcc5f307710f062f983c0877717cc1dd43bf8be60efa0f2c37903c9332e34b8cca9933143464c496f8bca25ba3b4c7930ed1339e02780f500fe339c02a479586e20d0a3b5c76b0f2934fe320854e9a7b00bc018823e9a7714942a744eb896613aa69cc37507f611cc2274ca9995206ea69bc2f318cb324429d4707844a167c632870683cb00dc0f280609a6b071c11f470f844a1ca438746d78f661b5a696c1e31a591486290851f090e132a699c8951142199c44e47618ec21e4c3984d13825a344a688c26b1a2134c60ef823e9a5f00b40224c5783c6315a63fc5ed18fd0ef62f983bc8ef71eac3bd479f8f3e167a696c52f0ac51b8e3b686e29a5728b40398ada9a0b02d46824ce58be63392694c5f3017e0ef2366c7a30d991b5636a87b10e55338e2f98ce285a70b4c11f85ff0d61349e55180691609349600b83429a471004073463188ea18c2328c65108a5348632685629a3f0bac2db4d1d805a018268dc0cd008d1b1e38d86c69a3300b468bc1e300c11d763d9875c9a2b0fec326847108a5344e0418c9c9a2314bc0e64d0f805a017a686c5f30bde1132276c4ed05e518c6326845285b718c431b85b685a70b4c16d823e9a170824103801a8443088429e4c478d6215643554c2d985a342c2308467188d342e6168c3308b630ea616c46308da11a46164d0985ce316411f83070612069c1b7801b071a0eea683c1c7019e012a682c049008e09940694d03826604dc11f478d8346312222ac76b0f19114622a833908a1340605d83ba997717bc15a8cba8cab17bc32a4b8994be03e45c44cff845a08a40a547458e8a0cba67ec72d0e9118162f68604990f17b46434cc78bda144464746098bda18223dfccc70f7d1e1e3d9878698d717b46354cbd997a083a67dc26918d533e62898cea99ef0abc34982dc84e3080406b827099eb08041384cf38f821efa678ccbd058933be513807515d933b62898511009133ae2f682670c0533a611a82dc8e5b1ecc3964ce781be317435f4c878a2e321a672c0bf19c70e241de4ce18d8e1c6c39a46fd8f561bf266fc08f041d1c463e0871095932b24598806b14812c6607c8b1899bb13f466c4cdb97d22f7c1878bd299b306ac2634cd78e3e0b0a66acb21148603c458c4cd3828e083a668c5ef0882195411a83c0999f17b42868602999b175c31e4ccb8bda099c2e785130c053326289879c8e070a6c16146bb8d761c0a107c1ff041d331e3e087a4998333040e046ed8f361bb2662c091081a035c58e4cc38e421ea63d587a899831bb43cd87ac828f1bec3d34143828608d40a34a5181ee2942393c6bb0e4d1df63cd877c997f17b42e88cbf0456180a3cec5ed0baa097430146bd8d7a1e742cf4cbf890e131a62fc22518be0b0a65ec71f0df71ee437d4cbb8c2e1952382c6bd0e0a089265cc2c303821c84375c7ab0dd51dde3e087768f331e6c3cc4b1781fe2c5a65bc6130b6d32d625e823e99671c741614cb1818208fa369c0f901e22c9235cc6b90da532be10285ef0c2e16da10bc203042d32b65ea8623179d32ae307826e99531ddc3e086e6994f184c3294ca58232061a651c09319431cc4367c7930d9d327e1c483a6993b0ff40724c9b8be602e41c483ba993317b42e88c8292fb17b44be4c9785360b2c1128c5f98be1c7263ec5ed18f932562f881ad09161312257c5a30b620e92254c4a90b4a12ba4bfc39507322b3a4bec2670ba6181a4a2c94512fa198c4bf4c93810603923c1c5dd094913b639984ed0d6b1ad43c14c918f121cbe3d1872e991f098c30447558e5a1ecc3aa4c8d83ae322e11286f10f561c22183c2e7060d32262f68c8784ce18221d5c4950afa25ea1d1c3a30b4e0eaa642c5a30b620e82379c79b0de513260d584c89907099c3034c81813a0e9a63fc2690c1131f6134860698f706bc24384c498f3017c0308049008e02fc15b826518b131de20b8c758d8631ce3c9876098e30b841a7849d004a0bca637c0cd014131b639986e58ed61b92635c5cf0c0931a601281b70932065a633c26105b931963dc879e8e6f1ec439b4c638ae214ea630c2250df2317e3e0870498b70aec3098c5a8d931ec436440cb819608fa62ec7b10da908863c6876b0d89087610e8221058d09be100826e98b717bc22286870ca9025604a801a98b317c40d5823e98af0de40324c5581720ef4626836f0066010c183455b8bde156c629c1af099531460d584c4989f133c24284a0989b02e41dd496f8bd217ac4b7492785320a6c4934c4b84860b12624c4850969) (q (ReplayFast.packedGroup 6 0x1e45cc455180721d342a8876b065a152a39ec3470e79389e01487c09c4b0d1c23383829a8311bc1c143eb872e0faa64ec5070951100e0418d4108063274711cd790742028a710c033060d387e06184590309021e043812b01c915461b9874d0e8e1dac3a0843d087204841d680650616073c25885509c3b0804150870e9c37068c70cc485096d349620282771a49385e1a8802105e1378e1d68de2864f0cac193853a9c2b02fc1dd4c7b89e231ea6c0c72f05dd00ee01d8d809c2736a4108479585ce1e52383c4850e0d384601c83730609375e05c83bc9a4b34940744b1586ce375a581c63b09492c0620d85d90c792b9e22282bb0cad2b965808adf15ca12545734b019602126424e8b1496032c0c24b8b009a030ef468083ba9c1f179412a80ad0d6d38361a78345155d37ae6f58a829c0302d40a5453f813a380229cc0b70166006a194c539065214fa4c3ce0d130e01c44cf4e0d80d201dc4dd4c978162325a0eec1dd03c208fa705c11b0c72109a704c1b7124926c64c289b094f7125453d4e0783c2032a702c49d092e2a6a6e7c11b1b9d26c64f689b100d626424c2c98500d201dc4db4985933601c44c24e03952a01c45144c6d85e631b40cd4e018bc2085a6ffca1f00e229126fecaf5151a28d40388aae95eb37f45f5806b15e937f603b8b0d80d22c3253dca7b093a2afa02dc02906ce016a6fdc06915f937e61ae8461070537de67e82ee9beb008c6e34d8d8b8236326f9c5c7041e18b435d87bc9be31ea43cb4def8e221ed21a0c341067237b62f885ef0ab937ae1d88a889bd314941af870a9bcf04841d6843e9bcb15c429e4de38242113a06fc0f907e6037a6f0c03306091cf61f8835d0e7910b60148302884f109c19a842c9bbf02f405a80469bbb1d043954dd39ba62f12110c357044201526edc10f193937661d88dd780520c026eac4010262113a6e9ca7b00ee2ec26a7c3f31a9d37461cb87448ec31d8420c4dcf85b2061a6e6c6bf00a9372e1788761082937260968d0e9b8f0d141784dc5819e084c0504dc38106370613a80e89b7f068c26a81be9907145c6414dbd854e19120f3c4d10f1d018e0f3813700c512ee1918033097536ee35786ad0b9e320a6dcc6130d0e18f26dbc5c50822189a6b1c0391ac536d63068644994f17141268cde8d0b1a1415c8559194d36ce2d185a708820eec11a86549b63155432b4daf853a0b1a1a1c3fb06ea0d0a6d6c45d070536ae38587850a7936a637686fe8eb306ec25087590dd1369e2fd8da599860b126d1c4711aa30dd46a84da198e6104a649c10b0262324a1ebc30107ae0f3c049413986ee04e402f4d9f8c9a0dd41fd844c9b3b0fcc39e4d9b88e210a26ccc4bf047d31a6012849918d231b41794d0186de0c1a625c2e1092a1604680470d98961c326cbc1cf0ac136562928d911b0d364e63681969b2311543864d8f804a127417a47a186e600cc3d04d8d849217ea6c2c07f1b09362e30b8d89856a194a6adc0231ab53416682804687af0f5c1e183009b0f12746314d7f817e0efa631c52518c51d56178875507d534d60e28d349adf0da43854ca1873235fc65082f09a6335bc02a413f83b634c209ec13d027e08fa1c6c38d0779044e089808301d1361609183f901bd1f061b287c09953068c654878c9b071c1437381c09aff0e646bf4d81807a08fa6bfc0c5012512ee1b884ba9afb00cc0244d698baa35a26bdc3b11ae135e605085e1014535de09c83771a1d35d61bc81e51a06343a6b9c7a3064935c61b284b305fd35be67082f29adb1ce43af4d6b87620c026b4c25d0c09359e3bc8759094135960968d409a9b03d46a64d5b869a356a3d0c3070f420c126b1c37300c135861cc82f09abf0c4c6ae4d1786f2345a6aec49905e5356e1cd82f09ab30ad430b8658806b017c01a823e9aaf0e241dd40cb81a2032a3a2c3f10e8935561788d538e6e1caa3b4c43b0ed21cea6a8c64d089934661bc8d189a9f01fc07b80de9a9b01fc06f4d4b86a6188c2c2853e9a93003c023474588b61052006c00d0e89351e0c280c30125351669e80449a870d042ae4d418216324a69bc30d009134b616387130e3d345638c87c89a27040400e80548f57042c3d54631880218c2673c39b05e9320624384a698f3002c0cb4c558c9a1ab2625c76b0a9931261cb84148f8312cc18147b9819a01123dbc3f90f351ece1b883048f630dcc01c80648f57020c05144bd847e12f40d8454f8a4a074c2a744bb89760c1a3d1c3730072017a276c2e109d91e860168c788f3f0e2462a479b803a339a318c3750c6119461ba86508f1b17a43c646d381ea1b4a3c9c5e119011e3e2f48c48896f17a425b44b98bd212e225ac5e909690bc617082f085eb0b8417a42ef85c20bba179c2e105e509b6100826c8bf717942fd46478bce191a321c5e70c8519162f3864481c3014c07042ff85c60bfa181c2e30605037e02980de841b07fc106421183fe084202dc05100b50c0617183008f030a646254055809e01523b8c10b1a251db61bc8d2c8e530dd468a47198e521c6237ac7290de91bbe39486ee8d6f1eac35b471b8f561dc2006c71b00191cf63d9873c8ea71db43a946dd8eda1b72365c76d0d951dce3cd87728edf1ee43cf47658f721eda3acc7b90edd1c4e3dc87128db71ee436d46df8f821b7a1c3c793070d) (ReplayFast.packedGroup 6 0x2a40c3841b1353072c14a49a3923e03846bb802d1a2e161c1a289291b3237e2492c4a901a235d42c9895f124a0c940b787a29343161c195835d1d9629e24c6c345131a268c4d489a0924b250c76881f5124a29360d481c8935331c422e835d1d2d24de6a6872a925329e476d8aba923f03846bb802d068a2ae453e8025123e2adc1ca8dc70e5e1d2c6fc857b1a2e2b0248fca7d01c200946bb8ab9134e26a41a2811b123e1d243968a0b1bea371c55f8a4d07223af40668081038e071469a8d03059e05f248fc4611bf2162c2bd81f303f607e45618ac105b2382c23b8639125224dc48f8c83188d3b8e29283650e153b861578656898313041854edd80a63b726cdc3fb1b353b7e196872d0eba0bbc29884129acf12146b384b483c71dbc3bc878c81c3078c0708a84938f14942b88eca92f30b9c19240e192f2078c01689c714ea31c439984550e7e345c558407d802a01f40704ca180fe03bc650497983c62aba264cc43178e309c2548c3d0b2606dc24c8575096625e426489249dbb0fcc6f44ec79d8e0e0a76dc5251d953b663f288f307aa232a76bc7471bf13b56399845506513b4e24e8d929da324b40f889429d9f127476149d39a16274c24e88e29d97009424e8c6497bb0d6c1ae8bdc9763127424a8bb09a8312544714a5d8e6e35aa505c0251ab9078e0f18a0a8103032404080a283c7078c1a289c714ba2a0c52f835b14de31c4397874b1a322a3c2b78d4094d719345444a5d805a271c2c3807914ba009424e8c650a4a345c5354111822203a24f3c0b5047d11be06480810181078e5058373005a271c7658a5f14de31c40f18a8b09760c8c18384b113cd078e638872f0e960d142378eb703c62a3a765c9c700f23b2a766ccfd18e13b2e2c38a5d004a1274632852503c629aa761c52518c936663a4872d147f37d46388a3e9a3b00940db84ec9a2315fc2b78c0093d327a46fc4d0799fa37e2506c3231a0e366418349e98e921cb46fa49c986e63b0a4e3c9c70be217cc186802d061227241888a0c939317cc2f8830d005a0c2418789c900f227a2682cbc50e7e30fa070cd1101c1282e53480791519279e399876b13ce2a3c2b7835f0a4a34724f3c73308aa01e4535873f14b9271e68289c7005a342c17383111415271e1878ecb13ce01e44e34ecb805a0b9c6854dab8a4a15c46d54d0586363414764c311154536561708d949d8f37a43a3443b87f210ea073c3fd01cd341618683731a093ad60298eb49d8b127429d4d1d8a9a073c6b141e383c6358a682c02d1a1e341468e4b5b8e861e12089c3fd02252c5e1cc8b2a8da71b4c58b80fb02022d6a58bc6d3162e2c7220bc351004203e420b8c7500a9105e1f980f9082d3b0e2f885f300720c2a760c38907413afe1af857708da0e0a178c05519c20bc236acd5b0daa353a75ec0cd1a5d3aee6ad8ce11a253ae619280489d6f0d7c2b983829d6b0fe43854eb3824218fc21e4eb18e8210e2757c02d1a353ab61de8456806b340c01a4eab8be602fc11f4ea98196011269fc3691a7d3a9e18982f29beb0e646fa4e95816a034a6c9c0251b25100e08584029943008c6504da783ee369a6f2c3571bc937a61a48de88a9f15c42a7479f8be61e7a744c34f1d2939b61a68e88828f09240a34e4588ea39126ecc6711cd9361e1b38dd89abf00946af473f869e361a172c2e50e7d0e1e172838699cf008c6734e77899e39da732c2491cc9396614f8e58885b0d9c2164e518546394270dc4d51c3538361a88e0c9c1711dc7054d8f869e363a031c37900c5344e1aa8d128c6304c4318478d89aa1e32632c34f18ca0bca752c69919f514fe12d853e99c702e46714ccf8be6333a65fc5d1197d3a8e05a81489d430ff408784289d3f0aac0f44e9d87e210ea74dc3950622385a3d5c0cd0f55314624384f718a13a661fe811508553a5e67e8382880304c4200810d01c9353639b800706011b666a683990db21cbc70b4e958732363a749c2690c093a4609b8d349d1f34146874e8d861e31c2745c33900bd1c361b4870c9d130e543a24e878d7a1ed43134d1f85d2347a6c2c0ef1b093a1635e87b48c03174c300452d8ac20cec15d852d1d07111432a4c938802324a6c9cd9305e53a061c483b89adf0fc46b74d15862e1f022b2c5250ad614ea2afc2a30c2209bc68a86448677159419d855e828f39940a38d8c9ad70d8c6b54e7f8172034a73ec60f0c4d39ee2e1860f0a66189273cc5cb041d39de0d285450f1d39d62de84e51ce7094c2fd4e7182ae36ba737c7110df1369e12584e90b8219fc6d34c838ba6320a736c5bb09d217ea735c5c7041d39a671985969ccf144c6444e658b820832731c41f090139862a3866d0c2236f272fc57f151539763078cf49cb70ae432b4e598cc6395e3068646895f12bc5804e558e3a33cc3224e538c7210a2728c6110c8d393e2ea825d0c0d39361ab80549bbf0b9c1748dd69a0b0adc02380491bbe341406781a9047d392e0248ddf1a6939262e98c7c9c8f06bc0f44e458c9e04ec2294e4383560722720c265047d38fe6438e3d98fe011271dc325008d38e60d880ca9c6f304c5ea8e3580ee2a72719c0470a2a0112718c3fd1b8118ee31d85b69c5b0ff408a8e2c9b8704446e14e2f98fa061a716c27501cd38ae19f85669c530dcc01c87a3060a04841d6843a9733))) (q (ReplayFast.packedGroup 6 0x339a4e3c6fb19ad24de6398418861300cc18449259daa0bca482c49d092a374a3d0cad701ea2b323b8c53b06560e0a386c49d1daa31c237bc46d0b060e0a2dac56d1d8514ae18d831f06223092264c5ed0bde1aba262c131021a09d4691449b830e02d40c144938722382a21dc61d0c7e1ab21fbc31b06222c120cdc331089d044e0668ca481c3179c2f4854a80bb044c0cd80e106a22fac02e8b37063637d439a86c700ea2e3c0108ebb00aa2fcc07a873d16d5017668c83f70226066c5d98beb063603841a88c03005a346c6bb8bf908c201741918bff141633f475b405d8226066c1fb8d771d7a00b468d89f513ee017419243f78336044c5f58abf01c1044e0cd80e1022610ec0168d1707ee35dc18d83510042126c6fa8ebb0e6a1cbc363874b00aa03b407a849317ea1cf45b6449386be124a24dcb2714a62ce2249c56f1d7e37e41c18bfd16ce116416c812d030510ee070819b02260fdc18d8351004200b46bb8d1b019a3af40d9849305ce0dcc4e487a31ac60c8c68581a91762340c179843b04b21cd4363805501da0284667830b0962345c6008d1109d9124e070819b02260fdc75e81b3019a00b468d835100420c942878e33038e071468b8d7717ba0c6c2498bb517f62f8c6388ed3076224da249c0cd1aee00b418d856f0a4a10ec4e9849d13aa2ebc681840314922d721fbc31b005a008403a8b7d093a0fdc21dc56f1d850fde68b8b908227066c070835100422eac0898b311d121cd436380551a2603ec07a8be5170e1cf45b14113833627b41fb819b175600b40708351009e0b84638872b1a2e2fb42928113170e35dc3b88be682272eac010835118e21cd4363805501e203fc5b1811317c90fde18683110f422f6a0cdcb81157603841a88d770336283c5088c37178e0fdc2548c3d063e12640db8a0b1a321ccc3958c430992164c35a874106d215d43d184ef124a2414090812d07ca0f5421d8b7687ef03840cd8abb170235dc1a883f71696124c1888c270f4604840968c82892703840cd8abb17020d440108a7b1d761cd461786c700aa03d439e8b7687ef35dc5088a0f07eb00b468d8ebd064601760e381c51a06017409f846f03fb0ee41c481170101076e07a8a7f1b99066e5c0802d01c22aec0fe8d171aee00b41a8819b061a0c4468d83f506e627246b187a3060e0c1415b81db02660eec2d985b50b5613121facbbd18522d146318c911d11066e1a8802105e61ccc39a84550d8e318c02a80ed03362d3475d80f5138e1cf45bc419b85e61ccc22a8c63179235dc295872b0e6e1b940168d1b1d7a03340d98ed30336001c1058d6b014230a4667837306460c2c6828c3f096234720fecb811aee00b455d80e106a20b8424a849d03fa0c341888bbd173e2f0c1b98d630f460c1c5e481cf025a12c429285710e1a2d7a0fec49d01c22e046bb8abb06a230e44ee89e1178607f41bc8d751a1e071c090812d1d7a2d7c3db8b2a83fb35dc24e8bc313be276c61c8493093600b41a8804f05c22f24292857106d207f458b8b2b1c2e3aec399872b08aa1dac55a870b07ee379409683f500ba073c69f8e8683fb2f242b88d77178627844ee802d06a200841708ebd019a06cc0e381c51a06100c02e8ab5039e1afc37b81fd00aa0af4076817c97032aec0708b8100e62e6a5cfcbc509762ef25cdcb9f1a322e6a5c0cabb01c201cc5cf849d17012e6e01089cb174214942b88c65061a0c443d08b9a822709d408947719ade29fc5f2877116c535361a88021092a3a9a073c10f01cd046608c84268443040431182209a0f0d8c75a4c83986e2d2c3db8b76956b2f2455a8b5e987f15c42c08c3e9873127424a8bc48a5730e439f8bc287ef14ac1fb870a9863175c25647bf8f7e191253bc35f14ed2f0624c8d92957f01d45c74abb80ee038255cc31117b51c3602983f90e192ade1c88d8e94fb084c05440e194fa03844cd830d06221e845514ab58a4a29fe1b48eb494fb03845428aaf1a322ac429285711d9629d253dc0231ac1021604283a08ca311cc1fd8650938f2f0461889c717c929e6016805c94ef14942a64a538ade3b3a524c35d068a0b845248eb50ade3b5a524c2e116da2ed475a872b18e128fe1f9839b01ee10524d1ccfd1b8d26860658d350089263e25988ea81c30c6c070498d86e60c1c3d184bf026e04cc2d5cd3501960132070c5ab151a03840168d771512263454380010ade345c547498d8b5603846bb8a8906ba2a341a28d19151e14945378a8d05c231c43958eb514aa1cf60968e2c80030e54233834505c237e43a4872d1dbe371c000873c9253073413d8281030d247e1ae8dac8b570d1407082e1005a35dc48f8587131e26344d089a31d7a346c06685ab147e071c0e28d751a0624a42018df90e921d1c3968c7114ee294c76e8a7e947f161c2d5898d068a03842548a7b064a358c3d181a91a06099c68b8593125225ec4828df907c237da4d1c345147e341c4d149a58e9637e24d1c345156a292423389979d2e356a4c7c91f0b0e03846bb802d1346046475e8d1b019a16ac53c8209040602822d5c5f3045e08ec2d085ab1392265c4d2898f039212b41d8849d0a2a25b253cc0e1134603340168d1b1d7a04646bb8a79038e07141918d0300ba05f41558d3508de3a040404a7981c204641928d630f4606a4681821304be) (q (ReplayFast.packedGroup 6 0xd7c51b4a7788360e824c1c4b114ed253e4a38983129d3a9e0b9805e97b313545ec4d15805234524eec02113b93a760d18b389d171bbc3d78e7298df12cc4554209840608246374e6d8e3e0b224c2c98513c7278c4d84985930a39b403b805d13f9278e02e89e29cdb01744ca4e5788960aec05f86550b620f026f7c2a5015a1c124e2c9c51bdd2b1e0378a2694cf28c4533806d15112ad6174833308520ea251ece57147a2ad45634e579cae287c0378a449caf2ad403a8acc9c070aac16e498b81e603e44c54b2383460702532c12114f12946157865494770abc34782dc81f703ec5308b2314851b4e3698a3b14b6291c0778a64939b295c54b80f71485271670189c500ee273251dca3b14a228f251dc0fd01e628ea5cac0f714a903ee72b8b3f01f62e5272bc0ff02022c82720c1011a1138c603b8c129c5701746fe4b8d971a2fa403a8a8a9c3f2ecc4828ba69c2f125c5e94e0380e601d44f84dfb80d21e826fbc52b18220c546044df5972e03ec5a04df184b602740694def9316264c03c899e8c5b035c3164de9948e2d2403b8b329bcb01d403b806b15b1378e0bd86a505b909c615082709bbb10cc1548e569bb7200400d4dd98ff2006a6e8c3371c5537362a38dbc89fb13f40e44dc789d239ca64aca2f155113060b782ad028900f601e837109810c263bd84b4860b0c241828371192936b62f685ef0d4d120621584809b2705bc74a4d91891e364c6c84d99867e00640e64d9389ca138441f4d91908223cc27188e49b0b104420788b69af7233c1e388fa973f14ac4ff8321140928be5438071145d2b3e5cf8ace9adf35946b6ce0300ee37ea6b2ca81179a01ac5744d619aa62f5c2b78bcc9aa7161c2b88c149aa30d4c1ab8a969a871c443284d23862239b46b68d6a9a430d247634d1d87e21174080834b003a0c3c1cd8dca9a230d441794d0f869a024a1bcc379005a07940238049165602dc7204d0b8b7a13842fd43e98762118c1f44d09893a0bd2683c1a903d1341625d8af69917322c0ea409381ee024a67ec49d092e3062673cd871aa631c2672c4431afd16be2d185af0959338605a8cd7888a0512631cc630bf5334e2808cd88f8f1f1c652c54118a5328e2a387c78c8a16343cc87c697df139c5ecc1931ba52be606680330646011a548cbef15222f6402e8af8990701fc01180f51946385a63dc3111b0d2be60358af8889f0d3c76943ff889e11441ff8bc498ef1dec3cb4c639be21632316c60f0c4a37bc67a462989ca064c5a642cd8c52166c31642c9859a086416449818b82334c6c64949858a330c6c64945928e25144c08948928f18fc4a342f586a20bd25a5c24d16952c5e1aa8b1693d30c6c4f44b3785c6341a48fc5871a21153e1a3891e86db0db42a749f58b9a2cda328c2a313e909de1a58276827704ec328446f805e11ba611c31b1be9283e1298dd893970d34673438d817e308a05dc0bb071926264c489ca934f269c5074c55807634222a8c3690aa110161b1840498930d1c2338c48987f04941fc8461077d30e6016812d1d16359261bc64d1aa20dd46a143eb88b60faa53bc56f14ed28360198a0c985f0b8c77149a1805a04cc4d046d78dae353a614c5251b22318a1d2c5b30b4a0e92613c55718f5308e2218d568127008c0494c21840609646814c1f819a045c0be4bfd820231dc6894bfb97f6307c611858917a92fee5fd8bd30afa2f625fdc5850b0230825fac06915952f266b480a0866b0cd4198805b1bc62c522a6c56b096614941b2854c978f1cac39b8b14978b156415c8652978738145384bb1848a2ce25d0c00f00912e7e0348b3297372bfc0348a9697030aac15b8184930726044a2894b9302260a4a3c94b128a26044a3494b8cca19b432f894a96f30adc0f449838cf2260a4c0c67f0cd226024a3c6650cba251a4c0c67513010bd601082f500a92dde0bb8046880b0ec422d8e9b1bba3a72088c40502212db61ba85670ac219342cc47698262376a245c47518a906b60d6848b098d0efe1b583b10ed22c520fec1fd077d2d9e2748d8c96bf06b400d4b5d84c617443518604969b19d40a34b4b82aa36ba59cc20d1b5206fa59bc247011e08420f1c5e9090a078a2d6c5a10b5927a61a289e8816f02d405b805e8e530fec6a88ce50e512cae03082b700bd27d6308826e9387174c30249a7934e01dc4fa499186ea3482103c207041200fe01f801a9313264403c8077131126464e1807513212c9e2e38e7c84ef0d541a88c0c8013000c0048de88223020c13b81108c9f1ac435685ff0c9e08fa591c0fd152d29ce6d4820c8e730d3c39c49df86a2277a17ac2f50d81048e0918d8507f229ca58bc1011a2631d46e84abf86ca190423183b1087d26961e683828e730d5c1a48a948ae70c5c2b98739063235ea39cc7391349294e0128a5294e71b5c3b3843c85eb1cbc17a4a3f94ea0c3c53949df868a0d34554463b825a277a1ddc443077518ce319863a8dab0a3405240939ab61cc463986cf07361b5403f8a3f0242387c0494abb9ad6354c53d4ab580d6019c5914a4984ea03aa085c08302160282508c323060916b62d683a093ef16a4302451f8be217b428f4115822a38c24f6cc6b0c0a174c21549e18d3235a24efc10d02f9277629284950ad631924edcebf19fa29ea4eac4650705274e1a88d1319c2) (ReplayFast.packedGroup 6 0x5043568a908283069c4b28939057e0e244b3877b12ba0e0434182670bda278c0a6828f125e090c5ad87230f320a4c0c381831d2224ac0a084cd0a0216342a289628ef7099c3bd865b0cf2315663589688ef7053462a896905921c8437e877b1c9e24bc68085c70486329c775477b8a1a258428089630ef639dc49582c90e3e1d940e58e7b1261315634c8a908713069c4b282bf12720534127867f07120a3c5ad892f0e4217043d48d0b0bf625f64b084cd09ae175c257cc8112c50e2649c89650cfe17d43548a90834f0afc4f18939029a0e244ae84af12ce093c3408b5b0e421ea477983e51206099445981c9047208ec11981a7007e315405d83cd12b112be1c4895d057e278c49c85ed04ce332c28989690cf62a440e48239046612bc63e897d18aa169c4aa8dd7078625621c4c9390712090c127892f192e259a1c4c939071224bc1478969192e259c33a8c9b12aa0f84481817702e2243c5c0c91d1da21c7413e871116ae24c25adcb5f17022d6a64dc53f12060a340be838d07aa256264bc69f19910e261c485c70b8225a4665896687130afc49c814d071225a476e865b0d3e11d416489670e421bf47768955192e240c02383d5005e355c4ac4c97829a0e244b48edd0cb61a7c4b382c90e421bf43d48eed12aa179423a81ff04ca05c464d8e7f1dea24744ac819d192e24aa776c3e11dd7398c4818177121d3b7654886751cce259a1c4c69d05260a0c487893105320e226ddc3d512b20e341f08954857f24e40fd896503ea24840f8892b1dd636ec76e895d057e196c77685130a12259c33a8969039624c477b8efb851e24ba77bc9611dee3be64aa841b160332145804ef78b7a0f84481817702e2243c48e80d71cc61be4388826c9ddb24e40fd896503ea24840f8892b1dd636ec32d85989dd709047754dbb9b761c7438887210f5224e40f8892b03ea24840fd89651dda240c7798ef5045a099c4b383e507c225744aa83d512b2355c23a85989deb2934779c4cd0a2614244b389611de316f42fd4eed83e224ac0fa892103f625940e5893104ca26140d48eed13ce2474777892f1cfe259c28981c89ddf0a34147890f16ae25a2776c2650b4217b44b38e7f125e033410b4e7f9b1a13340e44dbb927207c449581f5124207ec4b2814d1cfe09946dd8eeb849e259c2898a4c9cff24e40f8892b029a240c1268dbb9702072c4984b8185320b1a5afc1f105360b2a257c95d120612bc026826716be2e040d4895d12060f3c1ed895912aa25f428989651b760b6449c4dbb857a07ec0c289e31d552d7e4ae865b029a240c026892b05b224e40c3824d03e20a6c16587210ef61bf45af892f07ca259c73f8ccb12ca36ec64c850112c239dc4b14e7f927225a43568ca70a2634064be895496bf0a4435586ad0a26393a257c3e512cd0e2616187210dfa083c731808912aa106c25742d785ae196c351869b12ba25a42e3828904f6243c498840f1cfa1eec3da86fd0e2239ac5ab8089011624746c98902812f22cc1ec83e5079a255448189591cfe338c2f980b90712025c01d823f16be340269dc29b058918a64b3892f0c5225a40c984e50b7a094c10686ff0df61bb438f8b591256072c1498931121e0a640fa815f0585330e37f86ed038533060ce819f13ce24aa63bc24f0596330c6854b5b9262072c4954b1d8a8a39dc63b858c8a7b330450744b7849612140d181930b96083437c86ff0eee1dcc376878d096e128c2508b590a4a0d941a78d3b16b614f2082ce5d020a1b7438b4a5b963a03d452d4107820a03d4083412781ae049a74ec1931d393ba61238e6a9dcf104458e4ee5812202343ea481b903620941ea87ce99ab1fbc3f98193100103be66a80f501de298259cc5cb03262ce2077c0ef14ad3b8e2f481a51bdd38760568e1c835f17c40d7823e9dbf141c1924edd8cf61a040fa896912ce332c4904a6994be161c5344edb8aba06bc2b141ad835a131c175801a99fb0a6c0cf824b1b05130605a84c09837306c67e8bb89daf15246004e918352279a492c495063e2492729c4771ca538be2e98e2e81eb3a4407a8b6f01ea3a445b1805d00d22b5a76ac63905b2122a748c0f500d601dc569805d16c12dd60998e9096cb040407a8b7500ee2d9253dc31114f5398e048820e9c2b05dc73140e3845208b40b680e302891b5636a80a2931f0aac0e645758aea263a56ccadb15b201dc5114da1802601226a5c249130133d62ec83a0888f111c70a4cef834a15243c74127854233d409386e38dc61c5a5acc19f03d606ea5abc60f04e12d566778ad88f170c7c53d445f87e20d4c6a5862308be36843c54ad196ae2d545ac805d00e22b4229cc53901a5243602e8de49213008407c83f31b95241e48381f903ea2432483c90903f6241a769c1ff053a31847634e658492170438a87130dfa1ea438f8e651ce606dc1624ed1849e36be0a98dae9d9f0acc05a844502e235640f281489be7098c3014db78b92083c35d87bd0e021d4c6db89811be6167424a839c93cf0adc4f34ec78b8e0832368c5d31d25087612686d104393b0e12687010df61ae410ec71f043a031a75fc5d504ba085a0a0cc7f18fa173c35640bd8ee61bfa01bc0bd01c60acc11f803702813ade2e98c9e9c27172c0c98e13037d16ae75b8031005e16aa75bc047009207140654eb586c2)))) (q (q (ReplayFast.packedGroup 6 0x16e42e789690baa24bc121820f0d761ef438087530dfe1bb432d80f304d217444b085d312aa16a42d385ed016a00dc1668b270c4e14cc498859d12ca0acc1ce869f092a12744ae83c312b231346eb844900760c1c62c81af12422d64495403781e602d432d82690ba225842e989550b9e25a42d485ed1166102c208895d121e05c434f8e9512ca39ec49882b3006e08fc0c7809481e7175449785d312aa173c4b485a7120603cc32d8141023a24e20a0c0f31206174c4aa86a304d9047665386fb0e3e0f245a5895902822472079c0f31272240c13e891d02aa047213ec5d312aa169c1e4895902830504136c3db12b9050605f83ba823b175449785d312aa173c4b48ca70e021ae4123808f015a031a079c5d5125e240c12385d312aa023c2e889610b9e25a42dc8c8f1dd21bfc35d86ed0f7a0a2413d890f12621044307862b0a66259473384f91242258c0c98dbe812f03cc04b829312d1025e04b8141125e03cc4b38939023a0a04498425b9ce2247208ec6751b1a1e94388835e812f259c0a0892f01e6025c49c8281052624c44b482990cea04747328caa823b24e41498969050224c414c811d0df21c44655411d850224c414989691242047449c86750c1e0a6426685c1049e083c044826d12aa0e943c1825b12c109b62e08939049e083c044826d1241047649c86750b82093c203811d083a2c9c4aa87bb0dfa09b666f8903078e058a12dccab0e2a1c6437e87bd041a125c3124141851a03ce04b89671272093c487826d12d216ec33a8141125e096c4b2827d12620a6415f85fb0f4a1e9c3d787110eca1c9c72e8e7d01e60b1a15fc4cd09d2135c490896304b2390a12dc6750b76243c12784830bf6096c48183e107aa25544ac838d1701096e26685bb04b6121c4b085df057e129c29f87b504fa16cc4aa871112620e24777891c890f39d4268892112c606ac27e44838cea16ec487824f0f4e1ebc3b287271b5e2474241890302e202d46f88955082239f449881cb12f9120e33a824f0f5e1c9c6d78dbb12390afe29f895504fa104473e89308283259c49c826d12d219d42dd890f012e093c105814112ca0afc2fd89810f4a1eb43d780910eee1bb439389551b5e247429c89210c52258424184f112c6068c0fa81c0890717742538483090e258c0d184b5091315042c942bf92ce025c487826d12d205044b28985127219d42dd824f099a122448e879912c20afc37d871f0f3e248429c8b5b120605747614b5b84ca29344bec92b03e234ea3cfc24f09ba258c613892b03d634ea15fce63041e2554044808b057e240a3ccc20b12ce24e404b862909a224844b185f1035619d42dd824f0a72083c37d871f0b1a36ec481458d816a099411f8e91052e24ac0f882c48a730224045890302e2099474a4489899a259c04b890f04da25a40a08965041624e433a85bb049e3b4439086fd1cc6083c4aa80890116240c15f89610c521344490896304ca390a15fc4cd116617742538489090e0e944b184dd124209942cc84770a71050649c86750b76093c15f891d053a3b446d3872112421bf43d4820f1a163634044808b12c2133426b890312c605042c642bf8cea093c15f8955082202446db89810712258426685a70b66129215fc6750b76093c1c682bf141e342c6c6892112c2133426b89630b1b06ac2438c51098e12be1b88de0857f093c3d687a70dda1bec10780890116240c0b88e9504ca24840fb84e9095d09b6487809712ce24e4127826d12ca19fc2c6879912aa0afc147892f1302363404587af12061c9c0b88daf12391e662c6867f049e16fc2fd87a70df6398c77d477b82be0b222c6c4e112f90afe49c896712ca19fc12785d9051e24bc15f89811b1a022404587ad0f5e240c37687271b5e247474a8265124207dc257cda7043e070215fc4cd09c2135c257896084db025c34e8ef912ce24e404b890f0d3a0a3c49785c1049e398c14189310df21c4414c826d050624c406b82bf12390e261f083c7120625642218c4c857f0f1c4ac83e10886240c0b8847e812f259c04b82bf125d0d7e14c8caa857f25741af895d07b225541c483d912aa02741e681638282256204bc96712ba025c1ec8954812f259c4ae89390d0216341e6895907ca240c2e0824f012e0afc49081410112026c107890f0df6058c736414184ca02e40a080d2857f259c6c684cd041618a426e877b12c1025e4b3893912ba0f9448186810b1a0f344ac8d8d0b82093c15f86fb0e3e05a404b42bf899a22cc10681b712420994721879e812f24e4340824f058e24e414c8931040a0a5c1f28903057e07d404b82651241163649c895d12ce093c3d787270d0205a45ad409992ba24e40a08921057e053404c892f0b1a259c314868112c20b2439087a907b236344aa84cd09ba1dee2ee84ae8b1b09a42f68099125e257449c81411242092c15f89e3029a163416487210dfa1bac39185cf18fa1334149818319820702391c2691272092c4b48ec7032625842e88c7d0c0a1414356458d8cb619ec62a409992ba24e415f814d0b1a0b2438f87650ef6259c29f89551d7e0264487840d051e09f439189688ef70f6429f89548e4724c42e28e7c8b1b196c33d868112d233ec4b34389879a2564024803319c50d7e1f28902834f0d7c6904141857e24e40d389650712259c3bd895d0d06) (q (ReplayFast.packedGroup 6 0x271e333867311fd26b647d88fd0cc2236210dc013066e3a9a0e1c2eb05ce155c62941bd8386086c0de49a1911e2684285849e93570c545e549a18a0e141429c4981930223fc33788da930319ec33188dc92fb19ec34088fa92d324ac47d868111b5259e1e388c492cb176453b496387a2224a4b0c8fd0cc623ea4aec8f3115a0f7445e4959827224ac33a866315ce23f24aac139113e227432e867311422b9c44a4939909607ec42c493180b22ba2487c931121e210a498c83f04be226a497c3c7112124ae33a867b11b124863f386750fb124761e38892921f19c442049038aaa130a3dec2eb05ce23c466c88448f770bac173889919b220c23cfc2eb05ce237c66c883a8f33210c33188448f0711041dc45a791da138446f43bb8776169c4794753899e135441f47238bde184c68f471b913a134444b471984863b1a36cc8a309a622e234dc08f165118b645788b10cba22ca314c11d1095180e1738bd709662f2a2d9c58d108512ae2e884aa8b4f137441f45a590b2216c338885c8b3b089c2d486028b2f0c9445645758aea23ba2c6c8310cea21022bac8ed0cea226229cc88f115e19d4458449f893e23d447986751135138e27188d911b619c446b44fd90122014338880689c7138c47a867d11f5138e33b867311e5129e253866d0cfe23f225ac4b50cda19e447f44b591f2198c47a44a79142199444e449f893e227c338889c893f19fc33c88fa890f19fc46c4483890619c433c880702f22272241c80911f605e433f889e88af097c70143cb88ae0f8c1e588cc88af22bc1e688a488930ccc17582e90c663a62213c013008d02a619e80a888170cf419b8ddf08ad0eee26b84d910810e960d584ca827304e41d28a9100f201dc53643a582722acc5d180731521026e20e809b07450e76471883b09d2239209cc13915210e262f083a6865f00a41888aba827304e4559813915420e7409c8389065e0ba400982e7149e033471983a5157a0ee41d888cb0b0e2b0a1d2c13907490e7609c839d157a0e966bb807114710e7609c89ab135a0cbc009833700e228e402f8b2b13420794562857b13d10e261738aa682730b9c03b8c1718560c4403b8a171432305c1978013066e01a45888dc900be04e4595813316f6048461d8d3507f23af436c8b4e867701a4588432f865e2a84559807100ba28e2197c32f002601dc0348d1716210cbe03b859705ce0bac2618c2b188215d4622430798ea1062182c8b705a222fa16bc0131c7d0b4617482e707ca0f343ee8dd711690b361748017019a388a15fc43110150ace70687391c6d09f66558e6f1dd108b61168ce884e700cc50840f794b2291407b8aa884db160c2bb8c0284b70fcc07b8c4884a311cc08940a9802e2922042c0a9010a028211cc35d13a9088e5b28b19167d08661a687611395005607480150399081e0f0852f04e607320d7c2651d21063e5b28b95150d05ae15381f31945058e0478ee882b7097c67b41419cc6054c4e3411d90ba19d442d40f39b020cba05ec2470b96064c27382111c261c0411180b98d72031a059ccbd05910266056829d0e0900fe12881bf1b5227d201bc263007e00dc302403f813200fc481824705ad00fe01f8099850e24ba01fc03f1242091416b8098807f026401f82d6813300dc1318604807f00dc45982d1007e247405a85ed18fa081c69a403f8d3625a432d8219006e00fc4b28c9912c2171c299828904f6243c3168930807f1a8467c403b841a02f462740378baa1744497896101e600ec490803f18fe133401b84f912c6068c1228b38806f259401d89210b72175449785d112c203cc01b8939007e31fc26681f9032609142e980991986084204cc95501220a24487403f8ba2258401d8921006e24e42e789690bfa1a8435189650a66138c4ae8965070230f201dc037127200fc16c803b0b9e174c01b893901e600fc0bd842712ba25a44aa890f0822399c4b28677070230ca01fc03b121e03cc01b893904d200fc63f8e6705ba14044b282ab055a258c19d892b123a15140a881f3172100fe01b89390b9e25a42e989550076243c20886a10d4625944ae842702c20e045ce403b806e0a2449c40378ba225842ea892f0b9e25a412180371d8e064c01f8920806f00ec48e80f3006e31fc2e789690baa24bc12185d112c21bec35d871f0f7a0264490851312ca19e473d8daf12620a0448740998df61c7c37c87770076247414e80f3006e31fc2e789690baa24bc12185d112c2169c0c9809512ca13e44b185e91c36068c17b8ed31bae02c44ac40958cf207dc162403f81e600dc63f85cf12d2144c4b2867903f62a4201dc0f3006e31fc26685cf12d217544978243057a09a42e889610b7216a42f6803b1d2a022410786fb0e3e00fc4908513038a259433c858c807f3304709403b82e2026201bc0f304d2175449785d312aa00dc0448091121e00ec48e816b1d2900ee01b80890cb6173c2ea892f04860af407985d312aa0a7401d895d02b60b1c39086fd0e460f0c0b1892080770a742e989550baa24bc01b8091121e02242fe865b0b9e25a412180f304d217444b085a50b721a7c0bb896501a614cc11c802f016602e401d8921032607dc6788ec680770a74459803f060a055c26382c712c61c8424284cf0e360e6424f40378cb6175449782430b72083c37d871f04b6) (ReplayFast.packedGroup 6 0x6cc00984f100910f7e2e1867b0cf212d443888d70f0607fc0c9841d11962eec4eb8719117a0e1430f811b0df21bfc35e8b7f0dda124416081bc8323037409c867b0cf200344048191096a235c41f8783083a321c46588bd078a22b20c8c0dd027219ec00688091cce20e43cc841d09e21e0c41a8833078a20da052c0dd001a20244c7813905d6005c17383df0322147456288e710da20ec33c867b0cc6238c46988e919ba144c20e84f10f06237c63f88b91152231c3f080a50d35147624f85b30a02239c33a88e48a03142425443df85d6107c55d8c3111a61a04472419181ba04e40c888e70cf219d447188e509e20f7c45444f185ce11f6288832487bf06cc16fc0131a6d06460d9898f0272004c562849f193a012206ec98f02720bac06e84ad09522b142eb85dd134222741ee889081bb263c44b80dd157a227a06ec0dd001a20244c7813905be227432e8673114222541ef819110610f7e404833f00320a0417ec1cd15fe0be615c85591a0d0b7e4c780dd001a20240c88e671061064608d851d16fe29c40398ba681bb20244c7813905ce226c149889f093e14cc6058bbb0322263c09c80dd191106561ec889c801b20241ef898f001a0a4c44f400d931e04e400684a9112e306c3118e36801b04e45a7897d131e0034562889701ba064628e883081bb144c28085171136226444786770cbe0bec44a88a101b71e0c449400d82722d3c4be861d131e1f2c17582df05ce227424f865d1c6e2284311847d19ba14542848899111e225c17d82f905fa14c429b88931cae0a3414080a9102a218c43c8b71032a064406d80dd001911f64c78139113a19cc44a865d1142187424f858d0a3a225c4d084f108fa226228ec193051a218a23ec30d131e0ba417384b105f6147444985af19a10f7e40483df051a11f409c8cad027218744c7849f1c6e188c33a896112562bfc5cd447d82722d3c4be867b0cf2187417582e7158a11f425a88d711c621c43c188cb032620fc6438b4b115a33645a14b4f9776188c5dc4b4b990e14044568b4385f623aa4bec2e71816188c603478385d20b9c3c1447d958a04e4331867b0c3a0ba41738e370c46301c5dc8e6708fa306c27c851112fa064c3cc8839107a20cc17d8783106d25f617482e710d621dc437886505f61e0c434447d85ce301c17488d311d211f427c851111be22a417d8783118d11f60098e3c87bf2af41ef847d1011177e2ef84ac88fb04e447d866911fe25f446d898f093e004c19b86d508fa0ae42ac81a915ce24c602f81e888fb04e44c7849f11f619a447f897d11b6004c19b811d08fa05b4030882703e224c223ecaff1596209c222847c8dab04e447d866911fe25f446d898f093e1b543f4817715fe293c08e8acb104e0aec59dc0b5088a052257fc013066e017c030855915cd1b560618a1687bf202455e828d10ea090c57f826707be181234dc08f05f62cea1efcac511ce005c2e988c1164e1fa434d86d5011e2d0c24b8b410a2e0f7c4584b278ba6230417482e71bae321c46783c511612bfe43a8ac511ce172c09c82e905ce210c0c98bbb17722bfc13486d1118218246eb88cf078a0e5c45882110a2213fc37c88f511de2c663bb856d0f192bfe174869b15ab174c1d0469b8fd2005c46086d50d352b1617585d109592af61498809931e04e43fb8abd158a201c56a867b0cde202440585cf0c2618f256acac5100e2b546b487f295ab1ffc5628807157a263c3fb82e9002e082c1218ad50f9a028457f88090b9e0ea431e8db90ff6185440585cd19be1fd46a186f895ff082c5628807157a263c3fb813905d60ba430e866310160a5471b8caf0c46174c59f808f0ff52b565628807157a263c3fb813918fe3a9474988090ba219e44028e370a26188c66a8bb8958b2af44c787f702720cf40098337002e19d434086690cfe20243ff880b100a36e43428c5b1c6e17642ed80650fe203943f680a715892b2e0ab805915b12b166a8805914522b5457f8acb07e62ff255ec98f0fee04e417582e9154e2af4403866910162b0e2f78ab4957b263c3fb8aa715770bac17485ed156b26143194aa782720cf419982e9002e20242158675100e1b446b485d314ef02841d349d58792232a4e6c8f311f2197447a498f931e275409c833d002e29dc143828904f60a2c0748a6d13992a7619e85d3156927364e6833d066610a411188090cee1ffa4dec9bd0c6529de4c789d5067a005c143828904f60a2c0748a6d100a0cf41998223139a10a2536c139002e0284053817b0da2138a50bc0130089263e4ea8139067a005c144828704f60a2c074898f05ba098c13084fd014203ba4c7c33f0032263a4eac9d5142e04e419e80171432380c1308257051209ec14580e9014203bc40488070cba202c527c5590b29286613d8d9893ab27540098cec942f275450b85ed0a22261416785aa942f04e42ca89cd04f60a2c19f8019135a28462ac81cc93ab16644ea4a03888a32ea4eacc8f02720cf400b8287051209ec14580e909c613f44ea80a104c205ec5fd813911ea23cc32e88f9055e0b724eac0ef139b086c6b7490385d60b9c48149cb9c622a72224c8431162239c5f78874873b36441ce42238446273207fcb97140628146fa80f101fe2dcc60c811108920e7c68f49c780260b9c75c49ad935a271c46e865d11b5))) (q (ReplayFast.packedGroup 6 0x24445b411d81fe00347498c7f0b72174473384cd09f20e6445c8867106a22ec1218e9c820719d44398091074622fa07fcee510ce022c3ee40fb917a0244438400d8272003407680ff01f604741ef840105fa38dc08188ff0c462cfc1d1858c820703fc09c80fb0802195425a80dd001a03b41ef82fd023a0cf400b8663053e21d447382430cce1fa40ae808b164239e438086fb0dba1c7c11182c301aa03940968bf50205199e07f813901f6100432a84b501ba239c08e887507be00343688e9311822c9c048879903262ca232ac00d01da03fc20083df05fa04744c78139113e218c71b8623167e022c04887d90da22242329c9811142227c3308894883f0294450866b1135100620f80ff0bda0034076833d06660bac17489ed044e18ca1efc11d01fe003407680170767029c36880a081f703ec07f800d01da0cf419985cf0c261c8c31e822713d903ee07f800d01da0cf41998017023a0ecc368842b014e03ea1d9c00d01da03fc08e8017014203ec17ec33d06660ba421582838ba60e9a07dc00d080203ea0c8c19111ea1a0c46d41918cf219ec46b411d9ad203fe00680ed131e04e419e8017023a0a0c07482fd076603fc44482010532064424f896911f638dc48186230aea17a41ef8abb01122bfc0af810501ae209415d8ae7088a38040a58559124202ac314824d034a07c462f43df81da0a5207fc667076604e433a82fd023a263c173849f120615d407f84d109b6239c76f853881ff0ecc00682831116047409c898f093e25a44c282fd0bde005c076833d01d22dcc54d80d701fe03d414a882702e22d0415d8aff04261b546a243b385fa005c00680ed067a0a0c074811d131e04e417582e7113a21e42f2820107be127c44f8e37120616ec30f86230ce615d444a8a4f102a255415d8e57088a15042ac88930caa18a42d181a5094a225c38d84850f1e302460e877907661dba1efc98f0cce227217ec017001a03b419e828301d2263c09c82fd113a228432e889f0ca60f7c4de822287bf263c17e865310c6227409c88a10cba227c248800d01da005c20d80a707bd194e09c898f05fa2274450865d051e227a17ec139023a258417e8669130a194c17582e90c662c0c2f88a0511d213444784653851e26f43e542fd827225844c78491001a0a0c4c28653051e0ba467a82fc8ca7003407682eb05d2005c147841b0c6621cc05388bf012226fa248c4911a650a0e141811d131e04e42cc849e823b263c09c80130322047444e889f0cba19cc450889514220ad430b8a030ca6315c6b74a11801a03b44c7811d0272064444f889d0ce6225432e88a1157a127c71b86230c3e0cfc00c8a4f102a28444aa4a4f90f203b419e833305d2035c1388b710e2e0a5421586dd020e053c3c987d8823b00340768139032225a44b08abd0bde263c24f898505d60ba40098a4f056a185c6578a030ca62f146d98c57023a11bc2d981eb1ac911be00980171a6a0714060846f019603ba527ca4f03220034076898f0529293e00680ed027206444b48961157a263c24f8a4f12c22aec6cc8ac385d60ba410a8cae957b0cf400b80e9140603924b0c9610cea19a447f4abb81da0cf419982e904460e261c4842a83230644333c28f001a03b44c78139002e0b9c33380a70142176467189bd0836275c2488ab58bde184c4c28d1e93af224c1e68894937b00340768017014e26862ec82e90741199e4c787cb10c60f7c1d1889107c20f1c3ec84e79bbe224a1efc139131e00344c283df1142199c44a841b11220244273497d8b0a278a1efc5ef07bd1f2e09c82e90cd21f2c2ec83a68f971f2c4be4401801a03b419e8017044603a42008cba92fb0034111800d01da24ae19e80171b811f2e3e5800c9013204404888188f970bac17484e715861636461809110ed139e17582e909cd064600680ed131e04e417582e9002e22740c8841f083622fc1478873014e0244273c9bf1379107e1748cf5001a107c30a828f05fb03b400b80a705f9107e00680ed002e18f42ed80a705060bf6076833d002e03a4111419181da0cf41998017092223642f78613130a347c2ec85db084a029c45f8873081a024459f40dd85d6174428284a4814b139c341866d11b90036006828d1011003606e800d1012263c09c82eb05d202942478191083e127c4b4841d0bc60bf447d887312c232bc57f811b0daa16340c98b7f14e2019c56f46d5867e00643e542fd83220294247841f1012003409c80dd12d210742f1898f093e0cfc175801905d219d433488ff195e0bf436a47cb85f20732243c775090e235a3bac6830d0223ca20fc13901ba0644404800d083e124435dc5ef05d60ba455a469b916e23641f083c70fbe377c4624531856a0732248c49111ba19a446c44918d0219bc47e419189220642273c8f90cde235a248c5ed001a0bac1748633044e31aa1efc2eb05d218ca0c8c0a5091e03740c888750486172c1ef88b10922210c224819309ce14c427c88ef090a128c3ba85378d760832298c843032623d40fb8ba689230f7c45880dd001a202409c8491083a230473384b50f060f14467449182720cf419988db08461a0c2e98cf911e90f7e1ef8c8710850f7e06e82430272064c5dd83df1ba6144427f88f511de07dc2b68ca887bf04e42be84f111e9064605280dd001a202409c819107be) (q (ReplayFast.packedGroup 6 0x1282081c1390cf2174474980dd096a22f43f2878313a9019604e80b5027219e4006806503a204741198103096a13c406e8224820704e433c800d067e0cdc173878314062b9c08185a30c163a4c0f1815509e603742b041e3866e0b5c27884ff0a5905562a08155115a20cc45188a9114a21ec2aa85c5070a08040f188aa82ab18ac2aa82b505da215441d88df0fc2231c44181eb0bd2137c0aa42b5909e20d445d87dd0db222d443e81eb0bd2055605781548467003465f8c87044a040c2d18cf919d619544564225916623a417688c283a304e433d82e7130206444298e57118a399c09c8191130220e404c824b033e07ac26684f90a0a144446a88d3114e0bec70c877f0dde0702032c09d016a04e433d806513020644429881d1cce20e40e880998132037446941d183d604e40c8898105d60ba426684f90a22235445385e90cce1b442e987df195e02b44408155840233f204cc8390f3a240c4358bd911a9019604e80650131047617485d302922a9c1d04099816a04e433c82eb05d2201425a8859104605243c1829b117a232c2f580b1023a238c65f85d1107e3a4c657824b033e07ac3f2888702aa080404c8cb2823b04e433c800d05da22b4643883f1ad2092c0cf887103263b4a032c09d016a003400c82e90026005c2788065154e1fe406e8ddb05da2b543fd4065813a02d4278811d00c90526174841d15a9019600981490092004c19b8065001a32fc13389c302a62b2c0aec85505da213a0a9c81f05da20620a4c013066e01944268acb102d047604e80b509e2004c5bb40d585d60b9c4558cdd106502d609c8675100e02d41408888816b02d409c82bd0cea183c06a8921023a090c1468872823b04e40a9896904020af44b0811d104a0a74009833702920ae472d8441119a02c413787150d6e0674498414992d205dc41282bd00260cdc0a4415392d205dc4128961057a127c00983370ab205263148065159503563078201057a04e433a896912c2047405a8825053a127c1268155015a035435b8143828615542ac8575034a18a20a1c19d02720bac17384cb0aea069431482b91cb610bc0f4805702521b8c137411d8272127c17582e70bd217ac2ba88cd0aaa132c22082330cad035609c8675016a209414e8715195502d609c896112d20af424f867505ce0aec0b689591406111472b8db10ab22224466857512de18a44938201034a02d43f3824d015e1adc38a8e5d01aa034e57f8142816b04e415e849f12d2258422282bb016a2bfc0a4409d827219d415e801701da034c0448225093e25a44b0809d01421f9c6bc80a315860574444829902a6209415d84451b6204720a9c2e901ae041420383a0813b03b409c822512d2258455e82bd093e022433a82e7056a20940a98313053a0274671887305fa23340ff82431cd622242f580b10df21bec30b8cbb0e0a1b7c38f8bc5085e04a416181d10c510c4e0a9808901da005c05388bf15861044444829901ae0412112c0ed002e08943688d69014d08960768017179104762ba811d0bd203b409c896912c22af415e849f011219d417582e9080e0e7c657888904020a6417e809d0fce09340ae810501ae20944ac838d0ab2233431480af034a02e411242fd811203b400b88730142090c73586f90e222d5c41282b5857605c4670411d8bd204e44b08969057a127c33a82e9074232142f08db3178a21cc466862903fe090c735829b034a1be438280b1104a040e15d8e8281a7040c15a82fd027219d41d180d3071221ca069c0ed027225a44b08abd057a127c33a82eb05d20b9c0ff82431cd61be4189892119c623341d385eb0b4617745e288e50c520a6c08e85b319ba09942ba80d3034a1c12189c2431cd61c0435c81390cea25a44b082e902ba0e9c6d988cd015e031a17ec0ed027219d419e8333085622fc2088b2d027219d45a9813912c20af424f800d093a2ccc472851d03d616bc5e28628856b040c07681390cf20bf41d18d69056a0c4c341850b0a22145c47188bd10e220fc0c9841116591a0e07682fd07461a0c4518411148d1a0e09c8679002619540244667801a04e40c888b70a0a0bb44694655801a32fc289862b91c60bb445e4313856a040c07682fd0746003417382d70caa292c189831d16890ad608180ed05fa0e8c09c8679001a0b9c15a862b168e2d4418982d70cab04e433d88a7114622cc63f87830fb60f24452462b81da00341738d85082203e445e88c309e22af44518b1b06262c7a15ac1031ad203b417e83a3027219e417382b51b0a104407c88bd118613e42888abd0f0622ec4518b1b05f622d215ac0ed05fa0af414a82b502be2c9215ac00d165a27042f6801900262d4c562849d11c623a427c85130a220ad40e58e390095040e0818d69027219d400683890c560e6445f462b85d210062f083a8871303b419e833305d20e22081c0ed027219d415e800d067a0ccc17582e905ce040c203842908560bf424f896110e62af40ff82430b8e022c4908ce3119a0e9c2f585a30bba2f144728629053604742d98cdd04ca15d40d280d30e0a1c3c37c87b50efe1c6424e84990c561e3c30785411b122222069c0ab0162034c0b88824823b0a6c2f5824303fe064c0cf81eb0e321be437d87050e3e02ac05882c3104a053415d8cd6820704e433c81030746047407d43df90d6) (ReplayFast.packedGroup 6 0x4e40578671029a00fc174801702e605ec05080c7024e035c5ab81050e2a1c5c3f287d50dfa1b745e282491cd6041c2d180ff080e0ea2093c17b02e6208c2ac8ee10882206a082c60f05d2035c5ab80ad0e2e049c36e842f020e3b845288407082215642d183a91179031e43b88290fd6022c150827c81730b9c0b78e570fbe0f5446240af80ca22741438065113a21cc05c80af018e1f9c774808b0512201a063c8d900ca22740a6833d0666005c0b78175104a03944038429081e09ec44482a101ae296c0448104815f019444e86f90e2202bc3f3816f02ea20944038b5704f62222057c03f11fa0b9c06380ad015e209472b88cc818f1c0435c8873048e05340638089011e022c45f880702360e8a01fc065027218fc01f89ad015627340c8865d113a07444398145017305340b9817b02f220943f38807015a091c0458e6b01721c020a2c27b02721974439860d0bce0cfc19e8019002e22241518289100e03a40a2884104be380c0e64145845a171c0ff82e7048a078c42d819f028a0b74156882504e2035c38a8ad10dfa1adc0a78e6301621f9c45f8ce3119905160ff822904c21f9c0458e6b0df237bc0a2870483c709140ff82ab0386380c476826103461f9c0458e6b0df21c443828271028b02bc41288cd088605120e8c03f00ca04e40c8865d113a18fc4d6833f0032095c0e88e0304f207320e8c1390cba05340b9817b02f220943f38807015a074413c888883a3183417482e7024e10bc21b83b911990646032889f050e06420ddc2e90f25064601f88fb027218fc05589cd032223040f181d10a2a06ea0e8c139007e18fc1738191118223ec00989790c5a074402341e3938e210c0c888c1007e23ec43a8249027218fc05589cd03c6239c0c981f709f623bc6df86e70eee1e342a0859483ef23ec0ddc1bb0c59078e0c888c1007e23ec09c863f015627344d682e9002e0b9c28385dd0c5a0e9c1d0841d03a202820c8c03f11f604e431f80ab139a0034175801305ce064466e81e31dbe01220f1c2eb05ce3374421887511ce0bb42728193116213ec6e94191827200fc31f80ab139a0034173819103c6239c17688b10a2a0c920f1c03f11f604e431f80ab139a0b9c76f83dd0c59064609c803f0c7e02ac4e6800d05ce064476f862d007e0f7447d419191de210c0d188fb09ba21d412488e70732384a055c6650cbe23ea01fc00d0272064405581e3029207dc6b4820d10ea17346478b5d099a239c176803f1161083609c80ab03c605240fb85c50cbe06440068c8f16ba133431588ad007f321c27f803e83ef230432f88bc807f003409c803f11ce23d443a884311de09140c985430f1a1de41cc86fb042100fe2f3865f0c1a21c4471883f11d607fc1228193090a068c01f8ddf11960e1435e86f9041900fe438803f0fc9078e0f1865f0cc2235a0f1c8f50cd6236a055c191198e037405588e70322098c00688b105da270c46040ab81ba064409c86610156234c0a484f1117222a40f18ddf078a231a0f1c4f10026323c289804a8157064466381390cc2064413180ab03c607dc4e188b683ef0644131863f05ce05246b4886703d605ec63f8e031cce377c27c8dd1109e20d445a88bb0a92064c17d8bbe83d7004c733804a83c7229c0a488a2815704e433081910bce003417482e705da229c64784f90a2622ac41981a31ad221940ff82450326078c45283bd1bbe339405587db102e27d41548c6083c7064c122800d05da170c30683850a6e12142f3859f03fe0804432827910f5064631f8065001a04e444f86530cbe052444d8891020703742788897016b0bb44474065801a04e415e80650c7e198c3298961096a13c40a480dd1162230417688e680cb019447f8139020625a415e88fb049e064447381e30a721e0c467849f05d20b9c1ea83c7064a1fa446084fb0a2a1e4c2ba85b3016a21d20f1c8fb001a0bb446081bb85ce0f9c0e887e883230af40818065032223ec09c853905ce06ec1ee88c103a3338c1e888ce837723ec09c853907ce1fa20c8c10302720af424f82e71dbd040e03288ff02720bac17482e7020632fc2e884f301ba210c65788ef032223d412581f70346222c2f484d90f063a4c1008299119e1fa40578d8282070194006813911ce040c0c888f5029223042e482ed11620b5c64384cd09fe210c6b488ef049607dc0d18875090a064c0dd875916321b9a0a4c2e9002e1b442e989c30292097453b410380ca23fc0aa88ef11ce00340e885130a22210c45882ed020623020e8c06511fe0554477879d03a222c4643887511ce2f6442141d18f3a239c006830d05da23042e98cf90891055627c8902823b144430041038da21fa412680b51ad221d205ac4d5013b068c59c40998ba60472032c13905d60b9c33d809d016a019408187ff130206442ad8bc501ba23542d188d319f220e404c824b0346135428888a70cce2ce4435811d84ba027c10b410380ca027405a800d023a040c0aa84f1038608943c18bc50b46182c30b8e9319f207440f187dd07a622d20f1c2ed0fc20f2446341d19066228c45487db114a21ec455824b0346171405785eb070a080414c870682ab040c09c8679001a0bac17384b5117a238c31587830ab6171445688cb11d6321c2f583850ea6121441f8d6910e207fc0c987190df21bfc35e87730c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc17382eb0ab623b4032825f121e068c13087e7077609044798289100e022c77486ff0dda07e40e0404b806e027404c803f0272004c05a80b9055e0b7412f8261009502f601b809d027200fc05c82af01320b7412b887304c21f9c032825f121e090447981ef033e070437482890df6201c0458ee8817323f433888f8816b00dc04e8099007e04e419e82e9066e0b9c6d0825f02b608b416e88fd0c5a0ab475683c107a2234201bc09d013200fc0068013006e052405c80dd09e202d411240b9813a098c04c803f01720b5c64384ff0a1635a430285b9147600ee47c884511e223a443b8533048a064c01d40b9806e052404e803f001a02e45ae82248173026404e80af84c628ea01bc09d04c6026401f8139006e28ec05c4037813a026401f80af017a331c01b40bd8026056c6638048816b056c02440af861a0274131809901ba00fc00680af0da233dc11240af861a07aa04fc19f0346215a04ec03f00ca003409c88a1013e218c05780b5112a19dc44d80dd02aa039444b88990fb2091c05e82ed09a622442e98cf9013a20c205ec065015e04e405a88950cee226c07287d9013e0cf4199888f023a108c0b380bc816b02bc032809f10c6171c09c80b1113602d444782d7190e142c26684ff1062225c44c82450326068c29984850eb215e46b340b580ca00fc4508783112605241e28890816305244488103001902be09c806501322274339889508fe019409c889d0ce6225404f8863049207fc01f88a1088211144498815016221e405780ea816302c4032889d0bca04e424f803f11420bac1748617195e362c5e285410aaa18a42ba82a5034a1c243be81e7078e225c2ee8890815f019401f88a10272227433988950882224c22280af013624ba057c26b00ca205444e80db0fed027e01f8065114204e417582e91ad222743398895013e1fdc0578caf016a224c0698445102a031c0a787d901ff06ec49740d380ca00fc45080991ad2227409c8673112a027c55e849f01fe034c40a40ff85d20bac01f8065114202bc6578d69113a04e43398895013e1fdc09080db82a2031a05ac2e905d600fc03288a1015e32bc6b4889d027219cc44a809f0fee0b9c2208e57189a2054063814f0fb102be03280991ad2227409c8673112a027c19e83330bc2120204fc065007e228404f8891113a02b63c1891c813f0ba404f841d080102660328139067a0ccc0a680af015a036c44a86771136039404c84291ad202f204cc065015a02bc09c80db112a19dc44d80dd112e003407f879d0132144405a889081ff019405780ad0272036c44a8677113603940a6811b0179039606e8897001a09a4368889105da223c2888608817b218c09c867711361f6405e83db112102f606e889705d2174c08e83a919f2223c04480bd1061036e01f8065015a22840578783112603940a4889102ee036a072c0ad00ca02bc0a48891007e22843c18893067a0ccc0098337002e1fdc215841101fe35a40b88863014e017c07240ff9122036e1e487d8815b02bc19e8333002e098c06d814902f205ec10d842b014603fc4fb80ac81ff0ccc0a4833d085600fc6b488c3101621dc20880e58122049a056c2cf02f2005c0a4817b02e6086c13185ed00261e0c060823f033a09ec0728d69015903960a487d710fa0f2443f40ad802e028c19e80e5015a20443ea87f310ce035c0468ee6815b080400b80a3020e03fc09384110fba206445a8247015a3ba41508104824f2b3c523410784021fec3f687cd0ffa0a8412380ad02c604162f58c6081b70b3c057826313ee02bc00b80db05120a1c1d98289015e2a7400b827b067a03a406e80fb001a00640098105020e376c3fd82ed198e3762083c2e7081e296c6638de901ea03fc5548aa502de0c3c40480d710f5041654e80dd001a234c45b82ed198e229a07dc33d0666046c21440db815e04e419e833304f60a24143842914da2a7407d810701b6005c19e80e911ae21c444381051009041e2f6801302de392c28b804481f7003409c8df30ba2041c33b880501f6238c6c28b51092a2d4a083c8d70ffe0f7c4698d850a662d4a082c8bd198a208a06dc6770ffe0f7c6c28b490b162cca05cc8f90cee2372057c139015e19cc0a6803f00ca02e424f88a1112a036c30b8cbb1b16280c5e2842f088215042aa88150c52224c2ba82a50162069402c81290dc21bcc0ec40db827202bc33980650172225401f88a105ce036c72b8171112603ae1ea87d881b7019405c8139015e19cc44a814d018e05dc3ec81390ce6019444a803f11420f5406d40c7802e0cf40758065102a21e430787f704e2035c38a87170dfa1b7408384070822224406387d90376218c1d18249011239aa063c2a1040200fc03288a10272127c05681431c1d02e609c80af0ce602e413d80c705121ffa063c5e5007e04e40b9817902f61fb440584fd0fea1f341508105018e080412a80ad0a8215543f8880300b2069470e8c8d0efe07b40f387ef0a02200205cc27b027202bc3398671007e02e44408887111a05cc0bd88130fae09540638849020a1554442828710c207fc0458ee30df23ba2082c17b002639a2063c2af043605ec009855903d206a402240b9802e03b419e80e9027202bc339833f00320ba419b82e7039a0a1c06389ad09c6156405c8ee102fe375c1ff40c781da) (q (ReplayFast.packedGroup 6 0xfc173832505f200dc348868b007e0bac1738cdd0026011c0f5809711da0f8c46a4097812e22741f18894812f0b9c04b88d910b60df40f8852b1799025e17384db19b607c44298ddf012e21420f5c2e7115e229c1ec88a319c60f2a0f4c03f130a004c19b806100be059c0f485ef035e011a0f4c3370026017c03082e71166011c5cf81ae82cf00fc4bc416182c205940b3889482c31f640b487de812f136c1be82fb184900fe04b827b02c216440068037007e017436a88fe82c3145404b85130b2a1a940b088b111f60f8c46d4161812e165416c84cd0a2a144c04b86a50cb60cf41998017050e0a2421480e903de058400b833d01d2006400981eb03d237620f7c8d910d61ffc6a581e981121b4a0b0c51306fa0f8c4038161081e2e7204bc0650cb6144c28a82eb05ce33744c28013066e08a404b805d00c2017c59581cb045a07bc47788b103d2233a0f7c013066e2cac02f805d099a07bc108824f0bf61e94388835f110a21ec0f4887e8423004c19b8b2b00be017447688af119a07a617d822a812f084411480650b22144c17482e703e2025c10b8243049e0934439885b0fce14fc0d482f903d2095420588bf046a0f041e288cc842f084411481f100ca164432d85090a26133410b821b0e421ea411081ef0bf6216c0d482f903d20ac447e86511111085e032865b0a12144c26687150f52085c110c8fb1de2239a10bc7130f861c543d480650b22196c28984cd03de17ec42d81a905f207a412a88fd052e20943068647042e10dc466421b842208a40f880650b22196c289821b11f6088442d421b842208a40f880650b22196c28484cd0436239c42e85bd03520be40f482b104aa17ec47f82971116209c3d282170c2233cc46784370c8d086e114821103e2025c0328591043608b412a83d110a109560d48b7884371334032865b0a2607bc2fd87a519e608a410881f1012e164410d825505f21a441f1885284ab088442f421b842208a40f880650b22196c72c8221101e10dc10b8850812f01942c8865b0a26145426688b1115e21340f7824f03520be40f482b10bf6025c14b82b70f4a1ebc388872704350846108822900ca164432d85090a26145426681b304aa035445888af115217a40f7824f090a17ec3d287af0e4e095c0b4815702be059445388170ff21f6c348809b04ba08b404b88a300de22943068385135e1af212ecbcd093a2faa12bc24f04c62d7c14b8d0710990956173825517960c6c5ed4255845201942c8865b0a26133417582e719ba095447788ed03de093c2fd87a50f5e1c4439382570442215a12bc8ed049e019432d8d3a84ab08cc17d80650cb6142428984cd04aa0a6c12b8059045a209412e8263849e0b2c39087a90bf616ec2de88e684bb055c0b28ddf0f9d095e14d865b119a233c46385bb049e17ec3d287af0eee1c9c67782cb11a205a434888c484ab01942c8865b0a26133410b88cd119e21442dd824f035207a42fd82971b49091e1738bcb093a2f82119cae9061e2bb2116c2e905ce34a2115c01305ce27ec72542298a2a223c289889d12c6085e0098ddf1c65084628a82eb05ce33744c28013042e084444c888f045238cc11582fb09cd08ae57080711779085e009833700ba017c59589d91c95084610b80650b22196c289851505d2004c10888af045207c442d81a905f207a40e588fd052e0adc444860d104a38cc137840b0e2631343e188cd086e3962114c2e717562ea41878ba68423144c0f784cd049e17ec3d787270f5a1dcc3d28711169a142428a82eb05ce337400982110442211c42b8855109a121425182ed109e14fc023422183520be40f481cb052e0adc655888d04370b1c32881571025085e032865b0a12144c26682eb05ce337447788fb11ce121412785bd0bf61e943d687af0e221dcc39384a300ba084442e82f9039623fc328888a842307c45af8bab00de2b72032c065006e227a059c037007e23fa047c0370cb61f8445c889710da17140b2824d011e02ca106c38111a9080639382c483ef15046da41ef85d616e42e185bb095a23920f5c0370cb622bc6a5886483c723f446883c71185076612581db0e4207640f1853d1111076612581d883c7092c10f809483b71ea43758a0f0382068c47641d9853202520e8c299058906ee0e5882e833f20fc01b833f066e1a3c28584ff108a20ec41e855d0a8606462998c4282eb0bac2554171899a06f20b1c459083d056e3488afe82ab0f6416841518b1609b20a7c11b1ca505162e68e62828709846f140b98cda02e204ec31b013904a60108d10824f19846ee411d84c2364a083c38b088d00de30e8036820b0ae468341038992193a075c3490ee1037600e81da81b70d346e540d3803a0882063c34f1b2902f628f8520817315a44a540b588e21ca204ec34513b502661a78ec480030c6c000404b85d60b9c6694037813a04e401b804b135a026427180b504c233da05ac09d013204e401b804b09c626b40ad8a168097027404c80b50096098423f8cf71bc60ab4205404b816a012c00982e71c660c9205ac139016a19c401f803701721e0c46581390ce2027401f803701720abc04c82dd04c20f543f240b5813a04e401f803701720abc04c80b50b4a0b74115825f017a0bac17384cd0776131c47640b5806e027409c803f01720abc04c82dd04ae) (ReplayFast.packedGroup 6 0x342c3d2877703ce087c63b816502ae1fa40d7882682a30ae409c84e30f0605420b7c2eb05ce095a0a8c1a90026005c032845704be05ec0b98cb081af00fc47a809705d60b9c62988ef01ae150c47f82b91a0e054402e8d6117a9054647a857b0ae20174609413d82de262206bc09705d60b9c62988ef007e23d406b817511f6135c09e8c010a1e22c41bf8bec827b035c01f88f5012e06a419e8013066e005c0fd889f0396097c74f81c900be143c14488b1008e03a41bf84c1142a284c09e40d7807e23d404b81a901ae07ec44f81cb04be3a7c4458151016623fc32d855e82a30cdc009805f0bde054402e8d5282a328745608d0300e62e9206bc8e717ae300c24e8bb4815702ac15186110f7e363204bc03f067e0cdc04b856301ae02cc32d826302ea054447a885d11de239c47f81f30a8e133c58e8c0106fe145c4584151867e00fc1318175066e025c2b180d702a2085c10d88f911e2217c12688e8843700fc04b8337067e158c06b826302ea054410b80b30cb618340c8821b11d6238c0d2854903d212145eb8c030f8a1254184421b807e0cdc19f80970ac6035c131817502a2085c0c88547180614cc5f6837f123e145c454419190b2215c42a85430475054619f80b3066e158c351815104362164429885710aa150c1c0819084370cdc0098061043623ac2a4822882a30cdc19f856311f223740a8885e84c7025c059803f14321aa2126c545047714cc60141758a1a05d204bc09700320cfc298406d80da01a453140979432025a119c067170d08a61148bed04572c3c0348ab0845308a457b807905b22b62114c0710451086e19b801300c207cc0a888d50a8a08aa0d5c22915ed05460f9833d06660e045f68545051210a4401840f17c9035e17582e70749025e04b83370026018401f82e7042e035c10d815103562b645c28059102a08cc5c581eb0762224a119c89b088a2e1c1c088948357278c01b82e7046609340d5888f046b17bc009801705ce0c9411d8d350086111422080c084670b9c11a82e905ce0ee444983b115e201bc5f34151843600fc10b80d7066e004c0308acb066e004c03082e704c6054411a81ab846601bc12a415184c605942f78337002601840d5815115d906ae4f183370026018419f806f0356158457b8269008622b42a288aa84d31f942a287e283570bac00982e70355098e19b801300c22e1c6f28a5e835706ac26385031c96205a12bc503098d09365c2823595d601bc5ed421b807e085c06b833700260184173884b046a2e140ab816904ae086a11ac84b007e085c06b8097006e093411a4257901e1114429424d807e216410b824d109a0dfc12ac3111799093611d868d0882216c42883d500861f4a11dc03f05ce1ac428b8324846b0cdc009806105d20b9c10d8b8b07620ee4428421b82ca055c3e98ea3101d085e49c81f103e6226a06bc03f012e00dc31f83370026018417482e7042e086c22c847508ee2f741dc82351ade0c3c11d806b151237ac51783f101ad08ee5138af115de3a6c1f883b11d621caa11ac2e70469086e01f83370026018404b8037042e17bc19f82e70d62012c2b0821b046b2bac0358a82843700fc01b86b10096083410d81750469083610688ea846b08bc2598603180615fc6a0422f95e601ac545421b93c6145c2d54217806e0cfc175801905d20cdc57682170d62012c2b08bed043632bc0e6421b85ce2f6c5e685fd17d214ac1928c6e842f0b9c5ed8029179a00dc174845908ea11dc1dc8be717ca0c441d88d230812035e4288059077d025e19b801300c200fc47a885d03e6025c032889f0536085c117806510ba23d40f9833f066e2bb402c882704361ac4025856101ae23ba10dc2e717b611d4672821b17cd08be0a6865b05ce0dfc1c088b111b61a3419288fb099a143c1314217913e00fc47a81f305ce2b2c4138217170a2e1c1c088db0f06111446783b11715086e1d888ce842f05940b487e91676236a04bc85d007e23d40f983370026018404b869511b60e04576817985b2059e5c3815180ce2a1204bc25f10ba00fc47a81f3066e004c030833f02720b7404b88fb00961584477815101af15145f640978272217447a81f30bea138c0bc817309062af4413827b00b2222c06b8ad2807f059c04b803f1162085c46783d307a20f143f488fb1c92230210bc0131bbe011a108c30504220f841ed88d884231f7c0aa87e6817f0cf4174833705ce0ee41de80bf08a507ae17482e7017e0f0206ac5c70b7621ca04bc03f05ce0c9401f8097045e08ec0e44097807e025c0f5821101aa0b9c6fb40d5930a0bac1738cdd0366004c06a888f0436011c0d78216843718fc19f83370ace21340f88ed6842f18fc1748013066e017c2058817189a229421b8c3517ee01c45894211807e12240098047012e07ac17582e719ba00fc108888f053e00dc32d8db50c7e0cfc009833704ca085c10d80610ace08ae57b8bed045301ac547421b8f921c9c01b865b130a06bc40b81570591085e0f88a4d1099084618c82e70a560b9c1908c0483d707ac01f825f149907ae01f80970c7e0bac1738cdd066e0cfc2b3859283d315246de4097806e00fc17380970d421a9434988fd11ba0c941f188b2812f07a401f82e70366025c3de832500260b9c45980471bbe14ac46882fb17962bec0388c04812f))) (q (ReplayFast.packedGroup 6 0x150474f41578076032402580ab027a094c26688f510ea22c45b384f5028f1eb447786ed164504f632d849f09c600dc05982af0f06233c09e83d50fd104f60bd8c6682470174540411f80ba03d456480cd16aa379411940f18ade2a3a055c03505bd022e0108d308097012c01a803b0192146c00c833f05d60b9c144828100ca02ac354404b806a00ec064851b099a006419f82eb05ce022c495804b108621d447d8193028e196c24f80b304f602ae2ad81cc809700dc32d80f1015614cc02540f1951a2ecc5b58cd5067a0ccc07c80f117e6053c5c7408b86660064009801705ce238c47388e510da376c33880371a960224048808b11721f8467188c70746366c08a80f51bd5041601a884303f223d2077c7ef03f22012064c2e7006a004c75c40c1877620f447584e911d902be2e88013009201142858c7c815702ac0c988710a6621d2055c8430a6620fa054c33f00260cdc00b82e71db606b42ae4097812e20fc0fa889a812f07e40fd8830807700d400982e700920c94266850b012e13fc054803b006e07e40fd88310d46067c1c08838807700d4009804905ce0c94266850b012e13fc01d80a9907e238c43888eb0326170c0d18bb0807700d4009804905ce0c942858097006e17f42f682eb05d2278c2db860b0cb613fc0228ddf007620b441e8837107607fc2e385e9090a14cc5f08625075e3a1201dc0350026012417383250a16025c01b85fd0bda0bac17489e30b6e0cfc27f84cd008a377c19b80ab070202a4437886d10d6170c299868d007615742a18c02815302a42e38245006e237c46981a30d1a1a8c0e0803b112e1bac14f8721012902ae01b803505ce2fac5e68bdb0a66017443688c711be2bb412285c70762068c0bc81c117ce225c373864b19e6396401d40a9832614cc5d94097806a210c47a887511ce07e412285cb032629cc0b8408f8396221a02fccd90279012e438814711e5010e26684db0b2d00fe14c8d2d06bd00d64c2805f012e02bc01b82d90352097c0e4804b099a0aac01a865b007e0cfc19e833305d6004c19b8017008612b427b850f0bba16840238e4b1d1e34d40648e9f0aba1a542118a49023e1b4c0f78155100d010e057803700be0b6404b803502ae06a401f833f067a0ccc19b801703960a240748235011e05bc02180a101de1b4c02e84291d3e1a542ae408f812e06a402f825f03920aac057803705b200fc0ab89c51a6a0a2411a8017067a072c074804b099a00d41758013066e0b9c28c80471c963a3c265855b1bbe03242378a3d0a8203d404788e311ca21b444180ab11d1023e1738533093a28fc456404b815e00dc04b81a9007e0cfc00983370bda012c34785170aba3a7c4c28e8e80bf02bc01b8097035200fc19f833d05d60ba4009833703ce023c13381c90a2e17f40e58047130a16dc0d7861b0c92017c082408f930a025c0e582e705d202bc01b803f0d62023c23a83b9067a0ccc0a780970d520ae417581e7006a06a40098337002e0a540bb811702da0e8c02f80c11a0e08fc32485b70bc6071c254408f80260b9c0478265038e38ea047c097007e02bc01b86a90572079c0d481c9047e072c0578037007e1ac422c80970d520ae417382eb0ab618fc0f3803502ae06a41748013052a023c68386490c9a16dc0ba8519084e392c2ee80c9015228f44ae8d6f0e72063c6f2858706f629a4533812314a9063e173818f170e2d8c5ed83111941063e0f981fb111d05d60578037007e1ac401a850f02ea10742f1408f815e00dc01f86b103ce00d40ab809700260cdc02f8e8f016e08b42878175083a3b64299808e806b055c0578037012e06a401f833f067a0bac1748013066e0b9c10182590392072c14381e7006a16dc30d864b0c920ae41dc8d07047e017c02e8c211d1e02dc6b085171db100d601f80af02ae0a3410d8235066600dc14381e7002e0cf404b81cb01d206a412c81c904060bac19b82e70bfa178410a86a90856156c15c851902ea00d46b7818f045237ec07b42358032004c00b8ddb0a6620120c7cd6f1592063c1cc87fa8453161c038807711c61274512421b85d6177a0bac0af006e025c01f86a90d620ae411a847a82af086c0ba8259012e26a401f80af006e099c3588013066e37f402f805d02da055a0bac097035205d210dc0970352097c0bac1751bf9079e2f685ef0d5105d602e8a07134e004c19b805f00ba340c0abcbd51732304a047c89703f6023a06bc0d7027a23ca0a8c8e50fc20f54463413d81ae23ac26888e281af169c26784d711c902be01f88f5012e05d406b815703f6227c09e80af130a23ec02187e9066e0cfc6f681510d2a0f9446d40af84be0cdc19f8ded0d1e145c05781390b3a35d410d413d812e00fc47a815703f6227c1558337067e035c6f681a911620dfc09e81e6843716146fe413d80260cdc02381f31362266c02f8073027907ce009804705ce0de4065806d07ed079e19b833f1bda079a0bac09701ae150405988ff0cb605d20f3c9fd06f235ba0bac1cb0abe222a0abc0d7007e23d404b81a9067e0bac19b82e702ae1574263816f09ee22c4473837f02e9055e01f88f505ce055c458837f04aa2f6a0abc2e705d6025c2ad88ef13c600fc19b833f01ae37b42a088f512f2143c28b88e711f6054432d8157113e1a5446d838102eb09745d54157849e) (q (ReplayFast.packedGroup 6 0x2ce01a80af85d22592055c9a1006902a64fa86ff0dda06f204ac2eb05d203041ce85f10096175c65b406587c21fac1e38ddf11a1012e17582e70152130a024c2eb05ce182c30a816b1112216c15187c680770a2c01a4037930e26cc4c9806b13e100d601a8013009200ec173847d007600d4009804905ce3b7c04a88e50096121401a80951082135403285c30346004c0228ddf119a17a401d803705d202ac0578193048e21cc1d88793050e22fc44e83c3049623640e086910dce23f46798e58815f0b9c5d981bd175227445d386ef075e01745d5859f15ba1834310806f11fa2eb45be869101f502ae01a80951082012c26a80650b86068c055887303262ec2055c1f5050e2272025c095007600d40098049006e038c41e88ed0d4202bc288889911be07d40258e1e812b00ec01a8013009200dc07180451bbe019432d85bb012a02ac05980c9016d038e17384fb0649032612981a309ba3a2c0e040b791aa0f3446440b3812a00d400980451bbe02ca055c095006a004c0228ddf015602ce41b83cd107102ae0fa8253012a01942dd80370cb600d40098049007602ac06484cd09f6141c73987ad0dda02cc46a88d31b7e064c143886a816700dc32d80650b7603242668e730f5a1bb401a8013009200ec28384fb008a094c0f680b7034602cc0df40b780ca00dc05b88568167377c17483cd02aa231c3c9819310d102ae04a8035002601146ef89d6813f0f34449409580ca16ec01a8013008a377c01b865b009200ec17386a50d223b7c19284cd09f6025404f82531ce61eb437681f51126225c44c8dbf032603fc431409f80ca16ec01b865b006a03bc418409580ca16ec01b865b006a025441e8831108a20ec12785fb0f4a1ebc3bb872719de07440dd882a812b01942dd80370cb6094c73987ad0f5e1bb439381c10346027c44c81d101c5019601b865b006a004c024803b05ce210c032869f0d4a23ec44f83251dbe094c0fa84cd09f6051c1104065806a004c02282e911b601940668ddf119e0f341e188fb05062302032c8db006a00dc00980450076019434588fb1bbe0f34467406591b6019444f8169006a210c0fa833d066e23fc04a80bf089a2e2a032c03700761a4c35080ab11f500de01a8013008a012401d803700ca02cc15782610286331c67b88db11f6033407d83a302a903be0f8824f0bf620ac3d2871103960d7c41740b78cb600ec0e188990d261a8447888ed0b7639cc3d28cf3024e208405b8e5101c7072c44240b7885e10c40f588c88157236c1e680bf119d025621784330862209c0f588ce8097012c70b8e368097126424e8bfe8077012c01d803505d2004c0228793011200d400980951bbe011204ac03b012a086c05540958076393c266809500ca012c01a8013009202bc27f80b7108623d4467889f11ce2304477824b0786068c46d81c10d1a1b9c47f87770a861e3205bc035015e00ec7278013009213fc101809500ca079c17582e90baa16dc30584cd0cb6012c19f833d066e02dc41f889b119622f4475824b0786068c46b81c10d1a1b9c30d855d11f2072c67981e9032102de32d85331076225c46388b911be092c1e181a311a6070434686e711d233cc14f85430c8902ae05580b701aa14cc6bd40d591e60f1c46540b7918214cc45e40ab85d223944638151078e1e4c45c4095850e00ea044ce2b17a9012e01d8035050e025a01dc0350096041406484cd0076025406a8097011220b40fc8870811309ec01b82d9051202240774095908207e44794089802e0cf407480370cb60ccc6c68d4b0f4e02243b286d3080e10a43138e7d0d2a1834446404b8096032401d8035012a210c416884101aa02ac01a8843006e20fc24784cd05b202dc5c18a5f01c6183c13d882e81c719c46a582490bf61e9c3b289d30c4d02de01a883f108619c42668d4b011200dc12485fb0f4e1d9405b8695108a183431380fd05121fba05bc035002620e40ac8045023a2032055c0c9099a00d401d8095108220fc4218671105a092406a85fb0f5e1c9c01b89e303ce1aa4358883112920b2469d8781053a057c0b2882b105e20343f787d11d9e111407189e6812b012c06484cd007602ac04a88f311f621cc457824509ea02dc44e80370cb6076c0ec8721050202f6164815f100d02de01d80950192012c05588af09ea23b447d80370cb621cc12288f3099a00d419f8013066e0b9c05b88fd0aba18342a18be303b61f1402286431bbe0ec446640b78076025443980c9009602ac45784f5048a23ec01b88f3091e133434a88d907022f3401b865b006a004c0ed8797008a163c29a8a85051224ac08f808a812b00d400980950186011204ac0c9099a00ec025813d02ae035473987af0e4e1eb43768253006a004c0e0821f034602dc02484f51132025447540b781921334129803b009602ac09e815701aa39cc3d686ed038206740b8816d0f4a33cc09c89e3006a0cfc19b869502f6098405e84f50aba027c74f89c5016e04fa05ec21f033a0b9c45981f7017905c606484cd0076012c055813d02ae035473987ad0dda094c3ed84f516461f8a0b7c05d15ed05b6064803b009604f40ab80d5027200d400986b10d4e17bc1578045099a39cc3d686ed04a6278c01a8013066e09840e0819d047e02dc0b684f5009105b60d1819d04a6027c10688eb18c6) (ReplayFast.packedGroup 6 0x22f43c180d4811b02cc00b404b809221c4021800d002e00ec01a81491d4a22f43f2804b11c618ac4568c87012e20fc037c1930151012e01a80430b9e17b401d82eb05d232fc04b89e30b5e16da024c0430272005c01d80350406176c3918049113623e433489e111e5012601a85db04061c8c0218139002e00ec4f084a68087010c14780348087012c024808d002e00d4343869d0cb6010c47c887709ae07ec6c687af0e4e1e0444682850ef6202a021c035002e1a740468043011e184401d8097053e012c127865b03f6085c43881a90b8209bc38a87130dfa1ea438f8e7f041e0b1c13280c50fc9010e046829f00de026c046829f0096093c0248017006a1a7432d82e7014a221c05382cb0e421ea40218d8c814f057c1428804814b012c046829f049e012432d84d71291026e046804b049e012400b80350d0e1a7432d887110c2135c04d80c90b3617ec3d787270596057c14287f28137093c3e287c90f521c9c2fd82cb0b7e057c0b288670fe6026c3ea406f811a0a7c02580490962005c01a86990d3a196c30880a510e201bc05b40a5849e0bac4a484cd013e035a037c24f04021f22025c049011a005c01a86870d321a7432d88f311fa07ec2a1829f009621cc03788890c2239543c0406f811a005c01a8699009621cc121868711fa0a7c024869d11e6150c0fd8337067e12c42ae865b05d60ba410286150396216c0d289f90b6e175c06b88e5163a39dc3bf87270dea0b2c03781d68097005c01a86870d3223f4024869d11e6150c04681fb0cb6012c13f888880970a7c30886450f921c9c14880bc8093023400b80350d0e1a6434e865b05d60b9c05288f311fa23b40fd829f00961334055860b0c2a0124444837f115e140c420824b014e0b12055c017006a1a6405288ed0be20bac17480ab10e6080c2ed85b68157005c01a8699014a23b42f8808d0d3a23cc0fd868711fa196c17582e90156222410282da81570a7c17582e70f021844053c71d19e639843228ca510b5029600b80350d0e1a7432d80a511d6012c26680a710e236343d28711006a005c34e868711f20234328808f0155029e01a80170d3a1a1c02584cd011a23e414f85f1049e196c01d82eb05d20b9c10185db0b6e182c31780a70f4a1ebc67987270c8a0b142a08c53042d029e2fd85bf190a22f2052c0a5014e02ae2f8803505d60ba407440a783f60232052c0a5011a093c00b80350d0e196c47881fb053e029c43780ab05961c843d485fb0b7e02bc45d40ab82be0a4440140a7849e2522052c03505d6133427084e90f3e027e2eb84a4811b00d400b869d0d0e00ec32d889b11421a6444e808d014e080c102886310f209242e0809f0f8a1ea46e385fb099a135c3dd409f8c220a8c17582e71b9a1914055884a811b00ec00b80350d0e228434e889b067e0cdc2f88ded1132150c504808d143600ec01a839513422242046c03b002e00d42f988930d32227420d892e802f00ec01a80e3011a04e400b8697013e227200bc035002e023409c862f0c6a00ec17582e9099226142db409f8076038c0468139006a005c3178635112a0bac17489850b6e17cc04f408d8076038c01a8985014a124444e87230bb20232052c0a50cb602fa052c0e30076226c052897d134d02fe01d80e3006a332c05f40e381f600ec00b803501fa10840718161058205a44f180ef0149038e07e80fb0076038c00b803505d60ba431980170236262207ec985006a005c19e8333084a176401d80fb0cb6004c39180a50922332c368804481f7005c01a863902710326064887081df00d434d869719f5032643b80b785d60b9c6e68645108e15042a18c5310dd029601d8035014a02dc064408f8076085c0fd808e81d3278c16d40e585d612b2064c487112a227433e889a817f004c0728044814b058c0528894802f005c1498034815715042a18c531131023610883051bbe0f644b34017806a032400b85d90b9e084200bc08d007603240b08187131200d439180170f9a02fc1e787fc802f005c01d80c902c2061c4c48035014e273c4c5892b15a1029e17582e905b5023600b803b0192058407e4017807603240b08187131200d419e82eb05d2005c09c80e3011a22543ff80a701de1c8c2db80a50c2a332c074883915a207d45c440a7806a17642e785db01f5023609c803b0192061c0b08035002e023405580a301fe173c2ed80a7092103fe337803b01c6262401a8723020a202c461858d01fd041619f833305d60ba419b82030e4616dc69286d31015023601d80c9030e058401a89a10fb21fdc00b80a3112210340468b2481ff103459240c9807600d406485d90c6e173c2ed8139092203ec05381951121029e00b80a70eea1a0434288bf100e21cc42d840d012207c459940fb8076124401a88950ffe22dc46c886b02be093c33f814511ae1bec342871f10a607c438140c9807600d406488950ffe057c07d80fd8076225401a82eb05d2196c4c282db0e4617cc2f885ed0992237446288d511b20a7c12782c70e421ea407e88d3094a141c1e888a681fb16f426885fa819300d406480fb827233ec077c03b006a2ad424840e38bda17bc24840c9806a0bac174898505b61c8c19e83371a1a00ec4e28183006e04b411b823d0be60b3402e80c914020afc3fe40c98296017411140c180ba2a5205bc5cf0e45)))) (q (q (ReplayFast.packedGroup 6 0xaec15b8562818b0d2c06240f18c9a11d435740b9928e253c4a280b90ce22532077c3ad087103ae55685f7156501b60368d2b16a903a658389d31599039e1cd821881c70c7c071403d96620434066840302161eac0418d79025e04ac10985ad1d8200f411f40438086349c5ed4043808628ac0388a82808701dc02140e599262b5a071c49901170d44045406d80da059a070ca4500d22cc206ec39b1599035e58585f7162103565f380cf99262d8a065c125155503265e9805d15e503161a28347152d02fe5148d77153102f60dc85f909dd020608b8080816f077c059c13714f102c60ee8d3d097902be254895e815b161c07840ab86ea0d046864081810208fc0678a7c8153014c6ce40a7863a3572052c0210129027e62b8eb30ed9003600683428037003400d409b8096012204bc3490ded02561ca89a31c4902466f28a5f00e2288a047c76105dd023618a8c3e80df0e6c20a4067839e2992032c3fb1b45018600680830035017e5e8805d15e1016602c8bcf07322cca02cc395072e2cba026c31b0705012e025804d00ee01a45c9805d15b501360258b87121a2e0a025c06700ea01cc576805d179901265318a6114be01c402e8a22806b007407a8054805700c40d84019803206cc015803500922fac5d58bed092e012c5ed8bed17d62eac00f835713e2278c0d98eb9001e00440178031005a081c11f804d00b20152026c0ed1b8a2cc407a8101009901665f586c10e5e35346b7404d822a2f92025cbeb06ae27c44f1803d00661ecc1868bcd00ba022c5768067170e1ee459889d301ea2f9413a80e7025e3aa2024c049006a00ac00c81b300d637f457b8add0afe125c0258d6f15d60c5c56e84970afe0d2c6af808b0e1a1ccc39784550e9603ac2078aef064a01345d08115023d012e00f806b069600cc3d98d6f061a31c4045870d18ca1ccc397832b08aa1d2c0758df90dee11642078af11522367c577404980ba00ac023c02d0077345c5eb4035805600645478a8514de2a3424b857f006a2a345428349150201746388a270e661cbc1b084550e9603ac6fc86f708b2119c5448a911b3e2a1a01ac30d062e12bc541402b803200ac5468a6f150a00d418e8a80806b294c540402b803200d40158089007627746b7404380d62baa01dc35700ba2f2c5e68ba70076125c3c887870ac900ae0158dfd17d60d2c03a8b8f1aee15cc5fc402b86ca12cc1ab856b0a4a00ac4f58bab13de06e40da84970aca1e1439b87430f82389c021402b8ad60d5c1b2804f00ea01ac0158add092e15943c2878908aa1cdc3a8874d1ae22694275402b8ad60d94016802b0f0a1d1c2b28383092e2df46bb8461175d00ae292856b06ca12cc39b8743185e1f046b880e10a9a152c0d0802b086a073c153806103aa0ddc3788baf13e606e435b40438a9a152c01582a7191500ee01c8d6306e6073c4c1830a806b00640d98319061a35f41908bda803306cc6e98bff15160064600803517be2fa401d830d1c2201ac579403b94a62f4a01ac2e317fe1494545835717d22e340358af31d7a35dc59a8bf701ba2c5c5b4873d17e100665458d1915e601ac5f4401785b21ac2009cd8f19220262006c049002e003401a84f100263a94023400d811a00ec021800d0272006404d8059044a19a402588be80b300d435d808d0032010c006803500b222fc047804a80b3023401d8043027219a402c8065118501660468019009226140218017006a184c62d868502b61c8c6d98ccd00be0234021800d05ce054c037805907ed01be046804302ba003202fc8a3078e229200cc0170092010c01a82e7064a004c7198e151bbe13ec28a84cd007604e400c81e30cd223f442088ed100e0a7c12581f50346057c65c401980be006401a8049130a1c8c2ed801718b618fc173832509f614542668edf007615a430e8821103e203425b881080bf00d402489850e46176c342863f05ce0c9427d8515099a3b7c01d85690c3a211c42b8855096e20aa00cc03b006a01241738017064a14544c284fb0026006434281b102b617bc719833f159614c4065404b915e0bb4472403b802e012401d8035009617644488043001a175c44b82ed111e02c444e85db10c6092402f801305ce0c9428a84fb1c6620c444c8e1503461fdc0488e12809700ec0248043002e02c444e80350026012c7198ddf11260f1c037404b92f200ec02588970086003400b8035111e0bb4037c0af1121017e024803b0086005c058803505d6133404f84cd113a1c6c44b84e50f75012e17584a4809300ec037889b006a0124025806f11e6017c2668043027200ec33488f90e46089c11889e30392025a02fc4cd05d60b9c2d485d700be0252037c04b009213340218139007600d417582e70b12129c4f18723012a175c66c80d6809701242668043002e00d40098ea505ae011a024c0490086003400b803b006a026c0528863112e012c0a48ea511221f64176888f190e025c0378830809700ec052804b008604e400b84a7113a02340568890814b026c0258049008604e400b80350cfe07ec4f180a518b61c8c04685b90b9e22fc439882504860a740a08293100d02960fd8043027219b40068017007600d425388e910ee052475288c3044a1fac643806f1089026e01a808f8bae0392025c03b1136005c0218139009623cc33488f9011a) (q (ReplayFast.packedGroup 6 0xe5c0408acc81fb2aa40a38be480ab008c04a401f803e0152077c025012a28ba06ecaf91545036e016832313922632064c9ff07e9027e17a80f51591024e1a5806b15922bbc5798ad3063a024a025c0dd160d001602580050111023619080fc80f70c6c4d5406f864a01ec037808d019101be254857f00de257a046cbdf17a6057c6e9407b99b60c5c18e8bca80df125c70f404b800a036c037804b02460242025c04b00df03bc06d8005152201ec037804905b22a0402e800113d22a1c52084770236382c00b809f019a06041cf812c809315fc024407b81de001454880db00de0b641a4807b150e11dc08d8e0b0226061c1c88a811482030c18d8deb004604ca03dc0db01de0014548806f15060b640a689e31bd60234513807b0d961c94164813714820e5c0a08d190159050649f8e81127904de6f58993183e3af46bf8b751cbe24fa046c31508ba0fc404683bf1b0e2954090873b021a307c0be87571482030c1f5406f85b20d244f1806f0c7211dc08d8e0b002e047c0f386ad0722174c08981570936061c0c18eb7074e17fc06182bb04e616c411f865903ca010c6b7830f07620084099c4610ea904b67278607021633fa037c2d9069204cc09b806f00ba1e8c0968b2f02421edc5b0406f80d635bc5778ac907e2117403741378066033408b8d1b064604dc02e863b179e2f4c5d384a916c215fc24b80f9122d04de0358d6f15de2bcc2bf8000826701ac099813700ba2f3c58b8b2e826f01ac6b7804315de3474564413385b2278c60f81210282017475e8eaf026604dc4f28d35064905066b78043080a2bba06dc00501b6012c54240f3822e061a06dc005150a2a4407782d906ae2f3402e8aed007a11dc7058017023e055c0898eb7166209cc1978bda807b0dac5e6802117ca0fc422d815d072a2f6c019803d17d20c8c68d8bab1c822cc201ecbcd17ca0e5401082e106ae013c4f18495063e03cc06d81270a4a04045b1803d17d9047e1988339029d021631b8084813f11dc25d8323015a047a024c0491515018e0358d0515e5012625d80ac800b00144e5814102b2001404f807900ee26140248aa108ee046c0ab81550c720b6403181e5093604f20aac11b08ee18e416c801702261ab475f815482c7370c13a8ebf0529056600280ef013e305c0ac8afd02c6012c54a41638e72058654a847702360b640898183167a048409687b716dd056602b8141800a35ba084c3cf12250016715800500ba024400280ef013e017407f811b029a161c1ae840708ee382c16c8017072217d403b8461063601344f4891512821d2c084874f0db608741f6411f88c20502070c1211c5900167158005018f017403640078a4a004a002c05d023e027c02e80ef02b200145168a7502be010c01984bb06462ac468d85710a4a031c0704005880e01a45718005006612ec1918b0f1a3615c429280c715990016034849d136a26e4010804306c605241fb8c710e661cac39884550dca1cdc1808007004e00142278199036607e43dc80990e1a2b3419685290a4e171c1cc83871d0d05660ab809f813e05644e5415d869a0e5463d83111aa9056602e809f1bf9037e766804c818f0e64009409f81be161c06380ef02b201dc54b8a931ade00b4004c3f108ba0d7418a854f0e8e1cdc3a08d6b013e002454f415981be161c077805d00ee056206fc0c701de037c0ae805d145a2a8c53a815f8622339a0aec0df018e03bc025815b80ba01a4583804300c2056c3958e9a82b7009c1b1805d0e6e05241fb830081bf031c39c80ef152a303460b8c05009e35bc0258bb7003e037c35f8d131c9a2cf407c8b6f05b204b460f40df87e230bc68c8c14818f03bc063858700ee037c02e8159800228ba06fc07700f20124019858706ba1ce46b78a9706e6372422e83f114ae014c53880df061a0c8c2a784a91c0a1d1c4708c290e82027c54f40df86e6372452b87a302420fc47148eaf0ece1b5c52140c781de00cc06f805d00da05340308ab314ea28b464a8025093a01441b583f1018e2ac425d84a9155a16040a582d9128607c449681a90396072449a8241007e04ba030c06915c62c1c24e80e91a361ee418681b3089e022c0c480f900c22b5a06fc98500661ce454a8c0d13fe35bc5db804b06e61e8c00f8dc9165604840998b6f01f21edc7268b3d0d8a1afc75e8a0d0dca31740d98c1101be125c63c415788ee046c16c80171c5e382a0aacd590529054e4b883cd12f5005e23b8639002d05461ab83531551052e24b8e0882930ec458240fb8ac203ec65a414780d22c1a0a2caa9072e2912077c0ef028a017c0358a88828b03bc03b807102872a6402e8a3082830c6c4ad40ef981e01745848be700d22aaa01cc373007219041ae84650e8e03bc2a88741039e12c43d88de7061504fe236804c81df0dcc01c857708ca0da4320874d0e8e15443b58741096234fc185832d01dd02ce32b8e5b016501be0808d1318ea01ba04ec09d143d031613b89df018a2a52037c34d00dd029618d80a4809b0d14026409586360252092c205024904161a88104814f0d14053413d9b5a0b4a09cc02518d904be1a78924825715bc0d3412786aa2422092c619071e16da08fc33b156504764b989750cba25da082c02105e103fe548807100ee28e2036c06d012302446f28079158d03f618d8bd281f7) (ReplayFast.packedGroup 6 0x9e08b80cd004e2eaa015c117179a2fac32d8be50c460e54234804b16c603e448c891516022442013c49d0e1a0ca418687891a921cbc55b80a2803f007c7158c12803f001439c8585003e00ac013804915fa2cf46bb8c0f162e303408d8d77181e00b432d8d170e7a305405980f50c82246a024c0050b0a017456683990092013c08d839900ba26ec4db858515c612747448d0900261ccc39580f506560cb4291852508aa1d041fe84c504ea38b400a8b0f0652021c584812103ba12ec231843d05aa12a43318942809f0e6458283f714f60414395873101ea1d043ab84c51c5a2c240908ae30292118c1f483630e1a197421f4049959a2c1c02483a3020204344884027803e00ac02780050e72045c104802715fa30e45b78d77181e0fe42318eaf0cb603346978c87005a16140328d170c3a02cc05c811d02e603246b94027800a161432d805d002e0174571849d004e00cc68d87b90646321c06b84a912f5009e02e8ae3093a26ec58283f70e1a04a430e872b0e6e01440408473161207f40a48d6b12da255c013850f0f71020608b8209019a0464040817f073e0b5416786050b5635140e2850f1d56054c4b64051864a02ba00bcb07002e188c02840659aee303c01685850cb6345c05b8657182a19041b488f71b550146234841715ad007e002806900a2020c5228a75152a0e642c28e8900260194395832b0a4614943648737156212ec5518029003e0c44555830308e600341ba84b11b2e0cd2041ca95148a0e642c2865b15520e8c311846912d611e42628a451552296407b83f301ce127453a405180d2001439c8a9500a229d403280dd093a009408b80cd133e266c2c2831102be3b2c2da8aab0a462ac4239837504a201fe0bf82d5026a077407d406594ea2a542c2865b01d62ab4254805b875632240a54051819a161432d8aa90c460e54234804b14b20fcc209875f0e5e363c53a404d8bee052c644897a8097045c6498083022230b423c8d790c7a25d200fc3b1003d012657e8b07159a2b5c3d0804b0c460fcc1838d12802f324c61c87ab15fa2c1c5848391002e2b8a015c0c11459005e24e845e800b00146bb8dfd00ca021400b80051aee289c1b080a915922a4423a89e315020c6c1cc802300560dbc0248095145e0fec7228157064609cc7108953076e0ed425f83a70c6a04f2015c01718461cbc3a587310d9e1cac39b86c900460c6c17080051aee289c1b08051006e0d24548847513c6010c014842d162a12c41d68c37151e02b468a8c2f012a013454583ef145e02ec52a807f07ae1acc07680d90312016c0e782d9023e18e424d8e45020634d40154085800a35dc0328017015201ac5648a911ade0c6c611873118e60214052816f0187294c56e40a59aee18c425d8ad304b6055c577408598460e6418d806b08ea010c1ad808502de15bc0528aef01762b4c64180c31b9d02163988c730c622b4c12d80b515dd01960028d771bfa005c0028d7701fe03cc0548017000a35dc03b80711ade37fc5178c230e6611540328085021101960028d771ade005c03b8071015237fc611872b0e6e1ccc22a831b01e628bc0328109946e1cfc512406580e201dc515835b06ea193403283ad05fe12c409640f3800a35dc6fe8017000a35dc07f840701520e8c00b8587000a35dc23a80711ade25fc233896a81e30b54167823e8153005c0028d77026203fa00ec397072a2cf200bc005003a2a4454284750152033c5f28e0b002e047c2e981311662327c6ea80f4819f040407c80cf166102a6002801d15222a145f580f11c160e4405440f197d611d416c808117ca2cc41cb80a9979a023e6848baa810b12ec0ab401d800a00745578ab3011e021455885250ae202a47058391026502a623a82d90102043c07b4085811e02a476a84bb0c6203b407b82d9019a03c42458e4f010902a604780a9016b02d470540a98c6211d407980f6811f11d46bb8a2d155e02a4019836f011e2ac42b881d305b204dc1fd86391c16046c00b8e450d5a242c0848e471d6e0c2a09bc2d908ea02040a28ab10a4a15c4099ca9501cb004c53a408f81522abc31884bb14b22ab416c848b0c3a18e4554815107e62a541ca831f092a023a054c4751aee28b45578aa301ca2ac42b881d302620b640878a5901520fec08f811b1c8a242c6838906815314941b382e300a22aa40a8814507e602a461787910eb60db421d8418826311d4079c2d9010103965578d77145a2a8c1b382e308ea01444cf899b06ea19343188a5905b2122c040861d0c7229140a28aa902a20fcc20c875b18ba1c2c6a785230242264476d8e070309007e54a873914f60c445e3401d800a35dc19d80051aee37f400f80051aee03cc6bb806901ca0b641ab84751aee043c56b83f301022b3400e8d13072e01fc3cd86c102421b346a3410f826204340c14109819a045c0c08901122a112c08440f380d22c1c5878e0b0ae214941c88afd00262b8a05dc47502621da408780f30176060c344845081e70fec09887691d4202ec0cd40e5820203e40728acc803f007c079800481570c7c055412d8a5e1572079cd7705b2122c31c80fc81571254045401f800a01a400f4081819a03ca00fc6311aee2b5c07c83f305b2122c30e83550c9a11d405583750a5e264476d81e1010210643b186c7003e2b8a040c9b70722))) (q (q (ReplayFast.packedGroup 6 0xc54280099ade002c00285990006003c23b811b05b2382c1c88593001201ac572800c801f002c01080050b32000c2b482d9045e01ac18e8add15de029c397874b0a9e2bc426281310125002e001800b000a1664705839105b2046c23b8bab17d212642c98009001b044c04f400b80062fa4576800317562f945f580e3000f033c01e8be6800700144c28007005a345c00180db0b25000e0058007005a345c02b80030e7a017454a8a9f017e2a4c52b82e3062a118402983f9025638da005c007005a345c002859500ee000c02e82b31aee058460740079ada00340058003001e00142b485951c160e440388a35144a001c51b400f80ee00366b6800b000600345588a75000a15a42ca8aaf0926001a006c00b000a15a41158af500d214945718ecb00260c341fb83990066346c566400b9ada37f400684bb001600142b480030b3211dc03b811b1c160b6431c8113030e37fc72480710d5619344f481428017003425d8905000a0dc401982f7056615042b4800f133a266453a8aad004a06dc18f812f141631a4625813909da1cac005818b031a0cb429485c7096212e41858779075a1dbc1c982e4801f000c00684bb120a00142cc84770236382c16c83910226002403487a105e900366fe8005000615a4006807700e2010c512801f08da118407f80b51461003600182b30a5e2614007899f145a2a8c53a83670052009424e831102be0bcc55587330e5611cc09d800d0dca1b2439b842d06020cd425883ad039e07b469c8b6d032e04d40c48d3501620344494400f8006001415989850ad2046c00a8591006e01a4588804f159a0334719800f002200bc6e282071a6a02c200ac003000a046c2cc852b120a11dc16c80690116044c3d0800987fa14bc13a80150c72058c6234003802e00640018077152d000e0048005130a000c6b180db0f460dcc01683590b26155c2a9830b020e1e52001c0190012031400b807715260b8c02b80bf07e2117400285691c6e346454f83151bf204ac3a3800314b9006602e80099ada005c0048019018a005c002856900ee01c46ff8023003a00ac2b484bb0b2228ac07f835b061e11ac4cb401d80e201dc002856914660c746ad872f0e96153c00e8a3080573ad404a401d8b32164c3188a2105b2343a00cc0170012033400b80050ad201dc0388019026216647198a25006628ac1ad80ee803315a451880011bf9005e0628019002e303454a802b000a196c2cc801b167a15a400e8c128057005c6b6401d803a00aa00bc05d002d006e01680cd1c65005e00b8aa9003229d4002865b0b3215a455785950c4612ec764870c802f03f46fe80050032196c2cc8595097601a41fb8ebb002e2b3200cc9850032303454a801b1ada35dc6078b1701922cf200dc01b006b0014013cd190b25006e6b6801980ba0064002856900362acc5548591072a2abc558852501c9006e0028019004e00142b4801b1bfa08ac03485251d962b8a00dc03500d20fda00cc05d000a164c00c8aad063e031453a81b7093204e41058bc1031200142b48a0b0e661ad427785f5017a1cac62e8455004a13b42588aa9072a28b44cf8ab3029a14bc1ac8aaf09520264386848d065a187416c80390746254449d89230bc60c9401f80410f2a24cc092801a807314bc066810b022e29644d480a116da032c03e4019803200d60198034803300142cc8b0d120a01a40748131003100d66fe805d00c1009e2c8833a803337f46b6806902b62c22004c077192900160048089003200142c183490012278c0138a8100d62ba40168d7700be00d406d8bcb00f608e43a687470ed61d0401c8525157e019c69f4039808e2ba201ac583069202340378239007200ea013c019000a160c004805d004e289c537831b08da0d8406f402780ba006400285830012009c266806b15ba0c6c2368a53003e018c02140278b06023448281290e661cbc22a874b064e04fa00fc34906b60c3c74b8e8c8013002400c8e351c5600260028019003e009c4ca858b006a002454980db1add002600f802700320d24002858b06b60c540388d6f012e02fc016874700121d0454b8d19153e149455f8b3701c2295a01aca710cb62a6c2548bc30099009e00c800500ba007c0138033006a0c8c25d80711a36027451b40358032017400f80050b1601c451985f70cb612a402d8a24804f001418d807100860d6c04b87490e5a3a34512401f80ee006600f8bcd00ba2bb45f5834f000a2a140138b31003215b42be8bed17d212ec5ed8ab914f61cac39a87370d8e31ec58a8be7075a0dd4689803517ca11cc6ea4019803e00145f58bcd150a009c598804517ca00645d5804996622f341cc8a8500ba2bb45f5834f04ba3a2404f873308aa14ec2928bed098a12ec5f3815f17b500665e68beb069e2fa418f80ab0f1612542fb80f50e661ad427784c5022a333c00c404582020e6c047402b8202188c68980d30d860cb449b4027803e2f34542805d15da2fac4f889e3000a033408b80270ada15f45f68be909762f6c55c802b17ca2eac0af8be708e60dd4128852f00fd00ae010839508d2057409380d4804f007c0668bcd17d6001401580270c3a007c0668bcd00ba2bb45f589f1000a196c5d5825d008a02042398be702be2be45ed4045975609745e6865b17d212a418f85f700a225ec0198c890089) (ReplayFast.packedGroup 3 0xc002800700122a3418d800b008612ec0d58a5314dd002e18d856914de007c2368a910b22294c0d54009800e00042668003011201ac18d80090186018a004c0070006001403580890002010c56e831b0ad2007c2368a531522164457b40078002000c57680071756000c0028beb13e226142b48049019a38cc0198031005e2f6c078815f04a22f9a003c003150a2fac5768be5072a2eac0018be5000e3422000c00300122a040058009000a166400185690b260b6400084770236382c31c8113030e290472489e914d61aaa000c00b001200142cc80030ad2289c5468a8706c2000402a8a40800304c40008a888017)) (q (ReplayFast.packedGroup 2 0x26a002c00100d9000e00080c714c2024403c812280030004001805d1502000402e8003000e2f2c1718bcd17aa0d246bb805700be00142b4807b1bf21d243a3875d0012006c0058d1917ae16542928a7f023e37245b0400b965e2f3c02c81010e89002601a8000800f0004002898501b6009a000cd6f0002) (ReplayFast.packedGroup 1 0x2805d00060004004805d00e6001a004c05d0011000e0018bcc8013000c5c94007952a000e00180750002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24798 : (runProg 6 (evenMask 217) (s24798,get4 s24798 0) p24798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h44 h66 h68 h85 h86 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u85 Z1123 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1126 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1129 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1130 85) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4168,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6552 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),(R Z7683 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z6972 u70 70) u88 88) u98 98),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R (R Z2487 u104 104) u108 108),Z3283⟩,⟨⟨Z689,Z4917,Z689,Z689⟩,⟨Z1787,(R Z7133 u98 98),Z1787,Z1787⟩,Z2682,Z3569⟩,⟨⟨Z826,Z5871,Z826,Z826⟩,⟨(R u8 Z2031 8),(R (R Z7403 u82 82) u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,Z2872,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1372 27),(R Z6885 u70 70),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2374,(R Z7765 u98 98),Z2374,Z2374⟩,Z3166⟩,⟨⟨(R Z506 u66 66),Z4552,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1565 27),(R (R Z7000 u70 70) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2563,Z3308⟩,⟨⟨Z724,Z5381,Z724,Z724⟩,⟨(R u44 Z1835 44),(R Z7192 u98 98),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2699,Z3616⟩,⟨⟨(R u27 Z944 27),(R Z6078 u70 70),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7466 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2930 121),Z3841⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4304,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1394,(R (R Z6905 u70 70) u88 88),Z1394,Z1394⟩,⟨Z2414,(R Z7814 u104 104),Z2414,Z2414⟩,Z3219⟩,⟨⟨Z560,Z4616,Z560,Z560⟩,⟨Z1626,(R (R Z7034 u70 70) u118 118),Z1626,Z1626⟩,Z2639,Z3375⟩,⟨⟨Z771,Z5734,Z771,Z771⟩,⟨(R u101 Z1901 101),(R Z7253 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2806,Z3665⟩,⟨⟨(R Z1014 u4 4),Z6210,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2222,(R (R Z7540 u82 82) u104 104),Z2222,Z2222⟩,(R u57 Z2950 57),Z3881⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4424,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1426 91),(R (R Z6936 u70 70) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u44 Z2440 44),Z3267⟩,⟨⟨Z644,Z4679,Z644,Z644⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7086 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2658,Z3464⟩,⟨⟨(R u8 Z792 8),Z5778,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u37 Z1962 37),(R (R Z7333 u88 88) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2855,Z3746⟩,⟨⟨(R u85 Z1189 85),(R (R Z6372 u82 82) u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2239 44),(R (R Z7657 u88 88) u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2982 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4184,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6564 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,(R Z7737 u98 98),Z2339,Z2339⟩,(R Z3103 u108 108)⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z6977 u70 70) u88 88),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u121 Z2523 121),Z3294⟩,⟨⟨(R Z697 u30 30),Z5084,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1815,(R Z7147 u104 104),Z1815,Z1815⟩,Z2686,Z3575⟩,⟨⟨Z830,(R Z6042 u70 70),Z830,Z830⟩,⟨(R u121 Z2093 121),(R Z7428 u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2877,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4252,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1379 91),(R (R Z6891 u70 70) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2379,(R Z7774 u104 104),Z2379,Z2379⟩,(R Z3182 u30 30)⟩,⟨⟨(R Z511 u66 66),Z4568,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1572 27),(R (R Z7010 u70 70) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R (R Z2590 u82 82) u98 98) u118 118),Z3312⟩,⟨⟨Z749,Z5535,Z749,Z749⟩,⟨(R u37 Z1876 37),(R (R Z7205 u82 82) u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u37 Z2708 37),Z3620⟩,⟨⟨(R u91 Z967 91),(R (R Z6092 u70 70) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2168 u98 98),(R (R Z7503 u82 82) u88 88),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2934 121),Z3860⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4376,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u27 Z1398 27),(R Z6912 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2426,Z3239⟩,⟨⟨(R u68 Z593 68),Z4632,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1630 u30 30),(R Z7041 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2645,Z3382⟩,⟨⟨Z775,Z5749,Z775,Z775⟩,⟨(R u37 Z1908 37),(R Z7266 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2824,Z3690⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z6316,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u44 Z2227 44),(R (R Z7544 u82 82) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2954 57),Z3886⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4440,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1430 91),(R (R Z6943 u70 70) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u44 Z2447 44),Z3271⟩,⟨⟨(R Z669 u69 69),Z4692,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7108 u88 88) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2665,Z3509⟩,⟨⟨(R u8 Z797 8),Z5788,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1972 37),(R Z7339 u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2859,Z3754⟩,⟨⟨(R Z1199 u88 88),(R Z6460 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2244 44),(R (R Z7663 u88 88) u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1331,(R (R Z6620 u104 104) u118 118),Z1331,Z1331⟩,⟨Z2348,(R (R Z7744 u98 98) u104 104),Z2348,Z2348⟩,(R u57 Z3118 57)⟩,⟨⟨Z478,Z4520,Z478,Z478⟩,⟨(R u94 Z1545 94),(R (R Z6981 u70 70) u88 88),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2542,Z3298⟩,⟨⟨(R u94 Z703 94),Z5161,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u44 Z1820 44),(R Z7151 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2690,Z3589⟩,⟨⟨Z892,(R (R Z6054 u70 70) u88 88),Z892,Z892⟩,⟨Z2117,(R Z7432 u88 88),Z2117,Z2117⟩,Z2890,Z3820⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4272,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1384 91),(R Z6896 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,(R Z7806 u104 104),Z2388,Z2388⟩,(R u94 Z3188 94)⟩,⟨⟨(R u27 Z531 27),Z4584,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1590 91),(R (R Z7014 u70 70) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2594,Z3316⟩,⟨⟨Z754,Z5671,Z754,Z754⟩,⟨(R u101 Z1889 101),(R (R Z7230 u88 88) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2758,Z3637⟩,⟨⟨Z985,(R Z6122 u88 88),Z985,Z985⟩,⟨(R u44 Z2175 44),(R (R Z7508 u82 82) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2940 121),Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4392,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1402 27),(R Z6917 u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2431,Z3257⟩,⟨⟨(R u68 Z608 68),Z4648,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u94 Z1636 94),Z7053,(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2649,Z3433⟩,⟨⟨(R u8 Z779 8),Z5755,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u37 Z1912 37),Z7279,(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2831,Z3703⟩,⟨⟨Z1154,(R (R Z6353 u82 82) u88 88),Z1154,Z1154⟩,⟨(R u44 Z2231 44),(R (R Z7647 u88 88) u98 98),(R u44 Z2231 44),(R u44 Z2231 44)⟩,(R u121 Z2974 121),Z4060⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4456,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1470 u30 30),(R (R (R Z6949 u70 70) u82 82) u98 98),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2464,Z3275⟩,⟨⟨Z673,Z4708,Z673,Z673⟩,⟨Z1734,(R Z7113 u88 88),Z1734,Z1734⟩,Z2674,Z3539⟩,⟨⟨Z810,Z5839,Z810,Z810⟩,⟨(R u101 Z1996 101),(R Z7356 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2863,Z3778⟩,⟨⟨(R u8 Z1209 8),(R (R Z6464 u88 88) u104 104),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z2278 37),(R Z7674 u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1363 27),(R Z6628 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2354,(R Z7755 u98 98),Z2354,Z2354⟩,(R u121 Z3150 121)⟩,⟨⟨Z497,Z4536,Z497,Z497⟩,⟨(R u27 Z1554 27),(R (R Z6996 u70 70) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2557,Z3302⟩,⟨⟨Z710,Z5188,Z710,Z710⟩,⟨(R u44 Z1826 44),(R Z7178 u98 98),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2694,Z3596⟩,⟨⟨(R Z908 u22 22),(R (R Z6069 u70 70) u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u44 Z2132 44),(R (R Z7450 u98 98) u118 118),(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4288,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1390 91),(R Z6900 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,(R Z7810 u104 104),Z2403,Z2403⟩,(R u94 Z3200 94)⟩,⟨⟨(R u91 Z548 91),Z4600,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1597 91),(R (R Z7028 u70 70) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2620,Z3337⟩,⟨⟨Z759,Z5716,Z759,Z759⟩,⟨(R u101 Z1895 101),(R Z7236 u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2775 u22 22),Z3645⟩,⟨⟨Z1004,(R Z6139 u104 104),Z1004,Z1004⟩,⟨(R Z2217 u108 108),(R (R Z7525 u82 82) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z2946,Z3875⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4408,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1422 91),(R (R Z6924 u70 70) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2435,Z3263⟩,⟨⟨Z622,Z4664,Z622,Z622⟩,⟨(R u94 Z1648 94),(R Z7070 u88 88),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2654,Z3445⟩,⟨⟨(R u8 Z786 8),Z5767,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R (R (R (R Z1957 u70 70) u98 98) u104 104) u118 118),(R Z7299 u104 104),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u118 118)⟩,Z2841,Z3729⟩,⟨⟨(R Z1174 u21 21),(R (R Z6364 u82 82) u98 98),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2235 44),(R (R Z7651 u88 88) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2978 121),Z4080⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4472,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u94 Z1527 94),(R (R Z6954 u70 70) u82 82),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R (R Z2482 u104 104) u108 108),Z3279⟩,⟨⟨Z680,Z4720,Z680,Z680⟩,⟨Z1771,(R Z7117 u88 88),Z1771,Z1771⟩,Z2678,Z3563⟩,⟨⟨Z819,Z5853,Z819,Z819⟩,⟨(R u101 Z2000 101),(R Z7375 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2868,Z3786⟩,⟨⟨(R u8 Z1220 8),(R Z6488 u88 88),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z2291 37),(R (R Z7679 u88 88) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u44 Z3072 44),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4172,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6554 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z7685 u88 88) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3100⟩,⟨⟨(R u65 Z437 65),Z4492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6973 u70 70) u88 88),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2488,Z3284⟩,⟨⟨(R Z692 u30 30),Z5020,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1788,(R (R Z7134 u98 98) u118 118),Z1788,Z1788⟩,Z2683,Z3570⟩,⟨⟨(R Z827 u72 72),Z5872,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z2032,(R (R Z7424 u88 88) u98 98),Z2032,Z2032⟩,Z2873,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1374 27),(R Z6886 u70 70),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2376,(R (R Z7767 u98 98) u118 118),Z2376,Z2376⟩,Z3172⟩,⟨⟨(R Z507 u66 66),Z4556,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1566 27),(R (R Z7001 u70 70) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2565,Z3309⟩,⟨⟨Z728,Z5384,Z728,Z728⟩,⟨(R u68 Z1854 68),(R Z7194 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2700,Z3617⟩,⟨⟨(R u27 Z945 27),(R Z6082 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7467 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2931 121),Z3854⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4308,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u27 Z1395 27),(R (R Z6907 u70 70) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R (R Z7815 u104 104) u118 118),Z2415,Z2415⟩,Z3232⟩,⟨⟨Z565,Z4620,Z565,Z565⟩,⟨(R Z1627 u30 30),(R (R Z7035 u70 70) u118 118),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2641,Z3376⟩,⟨⟨Z772,Z5739,Z772,Z772⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7254 u98 98) u118 118),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2811,Z3668⟩,⟨⟨(R Z1015 u4 4),(R Z6302 u88 88),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u44 Z2224 44),(R (R Z7541 u82 82) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2951 57),Z3882⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4428,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1427 91),(R (R Z6938 u70 70) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2441 44),Z3268⟩,⟨⟨Z647,Z4680,Z647,Z647⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7087 u82 82) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2660,Z3465⟩,⟨⟨Z793,Z5782,Z793,Z793⟩,⟨(R u37 Z1969 37),(R (R Z7335 u88 88) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2856,Z3749⟩,⟨⟨(R u85 Z1190 85),(R (R Z6454 u88 88) u98 98),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2240 44),(R Z7658 u88 88),(R u44 Z2240 44),(R u44 Z2240 44)⟩,Z2998,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4188,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,(R Z6570 u104 104),Z1307,Z1307⟩,⟨Z2341,(R (R Z7738 u98 98) u118 118),Z2341,Z2341⟩,Z3105⟩,⟨⟨Z471,Z4508,Z471,Z471⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z6978 u70 70) u88 88),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R u121 Z2529 121),Z3295⟩,⟨⟨Z698,Z5111,Z698,Z698⟩,⟨Z1817,(R Z7148 u104 104),Z1817,Z1817⟩,Z2687,Z3577⟩,⟨⟨(R u1 Z833 1),(R Z6044 u70 70),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u121 Z2102 121),(R Z7429 u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2879,Z3814⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4260,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1380 91),(R Z6892 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2380,(R Z7775 u104 104),Z2380,Z2380⟩,(R Z3183 u30 30)⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R u91 Z1584 91),(R (R Z7011 u70 70) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2591 u82 82) u98 98),Z3313⟩,⟨⟨Z751,Z5550,Z751,Z751⟩,⟨(R u37 Z1880 37),(R (R Z7207 u82 82) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u37 Z2714 37),Z3632⟩,⟨⟨(R u91 Z971 91),(R Z6098 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z7504 u82 82) u88 88) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2936 121),Z3861⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4380,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u27 Z1399 27),(R Z6913 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2427,Z3240⟩,⟨⟨(R u68 Z596 68),Z4636,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1631,(R Z7043 u98 98),Z1631,Z1631⟩,Z2646,Z3397⟩,⟨⟨Z776,Z5750,Z776,Z776⟩,⟨(R u37 Z1909 37),(R (R Z7269 u104 104) u118 118),(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2827,Z3691⟩,⟨⟨(R u86 (R u85 Z1070 85) 86),(R Z6318 u104 104),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u44 Z2228 44),(R (R Z7643 u88 88) u98 98),(R u44 Z2228 44),(R u44 Z2228 44)⟩,(R u57 Z2955 57),Z3930⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4444,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1447,(R Z6944 u70 70),Z1447,Z1447⟩,Z2449,Z3272⟩,⟨⟨(R Z670 u69 69),Z4696,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7109 u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2668,Z3510⟩,⟨⟨Z804,Z5798,Z804,Z804⟩,⟨(R u37 Z1973 37),(R (R Z7340 u88 88) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2860,Z3756⟩,⟨⟨Z1206,(R (R Z6461 u88 88) u104 104),Z1206,Z1206⟩,⟨(R u44 Z2245 44),(R (R (R Z7664 u88 88) u104 104) u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4208,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1345 94),(R Z6622 u104 104),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2350,(R (R (R Z7745 u98 98) u104 104) u118 118),Z2350,Z2350⟩,(R u121 Z3132 121)⟩,⟨⟨Z481,Z4524,Z481,Z481⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z6992 u70 70) u98 98),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2547,Z3299⟩,⟨⟨Z704,Z5168,Z704,Z704⟩,⟨Z1821,Z7163,Z1821,Z1821⟩,Z2691,Z3591⟩,⟨⟨Z898,(R (R Z6056 u70 70) u88 88),Z898,Z898⟩,⟨(R u44 Z2119 44),(R (R Z7445 u98 98) u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4276,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1387 91),(R Z6897 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R Z7807 u104 104),Z2392,Z2392⟩,(R u94 Z3194 94)⟩,⟨⟨(R u91 Z541 91),Z4588,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1591 91),(R (R Z7015 u70 70) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2600,Z3317⟩,⟨⟨Z755,Z5674,Z755,Z755⟩,⟨(R u101 Z1890 101),(R Z7232 u88 88),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2764,Z3639⟩,⟨⟨Z989,(R Z6124 u88 88),Z989,Z989⟩,⟨Z2181,(R (R (R Z7509 u82 82) u88 88) u118 118),Z2181,Z2181⟩,(R u121 Z2942 121),Z3868⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4396,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1403 27),(R (R Z6918 u70 70) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2432,Z3259⟩,⟨⟨(R Z614 u108 108),Z4652,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1642,(R Z7056 u88 88),Z1642,Z1642⟩,Z2650,Z3437⟩,⟨⟨Z780,Z5757,Z780,Z780⟩,⟨(R u37 Z1913 37),(R Z7280 u118 118),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2836,Z3713⟩,⟨⟨Z1158,(R (R Z6354 u82 82) u88 88),Z1158,Z1158⟩,⟨(R u44 Z2232 44),(R (R Z7648 u88 88) u98 98),(R u44 Z2232 44),(R u44 Z2232 44)⟩,(R u121 Z2975 121),Z4068⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4460,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6950 u70 70) u82 82),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2465,Z3276⟩,⟨⟨Z675,Z4712,Z675,Z675⟩,⟨Z1735,(R Z7114 u88 88),Z1735,Z1735⟩,Z2675,Z3540⟩,⟨⟨Z813,Z5847,Z813,Z813⟩,⟨(R u101 Z1997 101),(R Z7358 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2865,Z3780⟩,⟨⟨(R u8 Z1211 8),(R Z6473 u88 88),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z2285 37),(R (R Z7675 u88 88) u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4140⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4224,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u27 Z1364 27),Z6668,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,(R (R Z7756 u98 98) u118 118),Z2367,Z2367⟩,Z3155⟩,⟨⟨Z498,Z4540,Z498,Z498⟩,⟨(R u27 Z1558 27),(R (R Z6997 u70 70) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2558,Z3303⟩,⟨⟨(R u94 Z713 94),Z5189,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u44 Z1829 44),Z7179,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2695,Z3613⟩,⟨⟨(R Z909 u22 22),(R (R Z6070 u70 70) u104 104),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z2135,(R Z7453 u104 104),Z2135,Z2135⟩,(R u57 Z2915 57),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4292,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1391 91),(R Z6901 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,(R Z7811 u104 104),Z2404,Z2404⟩,(R u94 Z3203 94)⟩,⟨⟨(R u91 Z554 91),Z4604,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1598 91),(R Z7029 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2626,Z3339⟩,⟨⟨Z760,Z5719,Z760,Z760⟩,⟨(R u101 Z1896 101),(R Z7248 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2776 u22 22),Z3647⟩,⟨⟨Z1011,(R Z6140 u104 104),Z1011,Z1011⟩,⟨(R Z2219 u108 108),(R (R (R Z7528 u82 82) u98 98) u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2947 57),Z3876⟩⟩,⟨⟨⟨Z326,Z4412,Z326,Z326⟩,⟨(R u91 Z1423 91),(R Z6926 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2436 44),Z3264⟩,⟨⟨Z630,Z4668,Z630,Z630⟩,⟨Z1651,(R Z7074 u104 104),Z1651,Z1651⟩,Z2655,Z3452⟩,⟨⟨Z787,Z5770,Z787,Z787⟩,⟨(R u37 Z1959 37),Z7301,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2850,Z3742⟩,⟨⟨(R u85 Z1186 85),(R (R Z6369 u82 82) u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2236 44),(R (R Z7652 u88 88) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2979 121),Z4084⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z4476,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z6955 u70 70) u82 82),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R (R Z2483 u104 104) u108 108),Z3280⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨Z1773,(R Z7128 u98 98),Z1773,Z1773⟩,Z2679,Z3564⟩,⟨⟨Z822,Z5857,Z822,Z822⟩,⟨(R u8 Z2021 8),(R Z7376 u104 104),(R u8 Z2021 8),(R u8 Z2021 8)⟩,Z2869,Z3787⟩,⟨⟨(R u8 Z1221 8),(R Z6536 u98 98),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2304 101),(R Z7680 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3074,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4176,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6556 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7733 u98 98) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1536 94),(R (R (R Z6974 u70 70) u88 88) u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u57 Z2490 57),Z3292⟩,⟨⟨(R Z694 u30 30),Z5043,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1813,(R Z7137 u104 104),Z1813,Z1813⟩,Z2684,Z3572⟩,⟨⟨(R Z828 u72 72),(R Z6030 u70 70),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u57 Z2067 57),(R Z7425 u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2874,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4244,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1377 27),(R (R Z6887 u70 70) u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2377,(R Z7772 u104 104),Z2377,Z2377⟩,(R Z3180 u30 30)⟩,⟨⟨(R Z509 u66 66),Z4560,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1570 27),(R Z7003 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2588 u98 98) u118 118),Z3310⟩,⟨⟨Z739,Z5404,Z739,Z739⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z7196,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u37 Z2703 37),Z3618⟩,⟨⟨(R u27 Z954 27),(R Z6084 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2166 u108 108),(R Z7486 u118 118),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2932 121),Z3858⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4312,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u27 Z1396 27),(R (R Z6909 u70 70) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R Z7817 u104 104),Z2418,Z2418⟩,Z3233⟩,⟨⟨(R u44 Z578 44),Z4624,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1628 u30 30),(R Z7036 u70 70),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2642,Z3378⟩,⟨⟨Z773,Z5747,Z773,Z773⟩,⟨(R u37 Z1906 37),(R Z7257 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2813,Z3670⟩,⟨⟨(R u68 Z1025 68),(R Z6304 u88 88),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u44 Z2225 44),(R (R Z7542 u82 82) u104 104),(R u44 Z2225 44),(R u44 Z2225 44)⟩,(R u57 Z2952 57),Z3883⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4432,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1428 91),(R Z6940 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2443,Z3269⟩,⟨⟨(R Z666 u69 69),Z4684,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7091 u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2662,Z3495⟩,⟨⟨(R u8 Z794 8),Z5785,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 Z1970 37),(R Z7337 u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2857,Z3750⟩,⟨⟨Z1193,(R (R Z6456 u88 88) u98 98),Z1193,Z1193⟩,⟨(R u44 Z2242 44),(R (R Z7661 u88 88) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1329 u30 30),(R Z6572 u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2342,(R (R Z7742 u98 98) u104 104),Z2342,Z2342⟩,(R u57 Z3106 57)⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R (R Z6979 u70 70) u88 88) u118 118),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,Z2537,Z3296⟩,⟨⟨(R u94 Z700 94),Z5144,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1818,(R (R Z7149 u104 104) u118 118),Z1818,Z1818⟩,Z2688,Z3578⟩,⟨⟨(R u1 Z840 1),(R (R Z6046 u70 70) u82 82),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u121 Z2106 121),(R Z7430 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2884,Z3816⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4264,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1381 91),(R (R Z6893 u70 70) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2381,(R Z7803 u104 104),Z2381,Z2381⟩,(R Z3184 u30 30)⟩,⟨⟨(R u27 Z518 27),Z4576,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1585 91),(R (R Z7012 u70 70) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2592 u82 82) u98 98) u118 118),Z3314⟩,⟨⟨Z752,Z5573,Z752,Z752⟩,⟨(R u37 Z1885 37),(R Z7209 u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2740 101),Z3633⟩,⟨⟨(R u91 Z977 91),(R Z6100 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2170,(R (R Z7506 u82 82) u88 88),Z2170,Z2170⟩,(R u121 Z2937 121),Z3862⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4384,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u27 Z1400 27),(R (R Z6914 u70 70) u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2429,Z3245⟩,⟨⟨(R u68 Z602 68),Z4640,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1632 u30 30),(R Z7045 u104 104),(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2647,Z3415⟩,⟨⟨Z777,Z5751,Z777,Z777⟩,⟨(R u37 Z1910 37),(R Z7270 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2829,Z3694⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z6320 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2229 44),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2956 57),Z4052⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4448,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z6945 u70 70),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,(R u44 Z2452 44),Z3273⟩,⟨⟨Z671,Z4700,Z671,Z671⟩,⟨Z1726,(R (R Z7110 u88 88) u104 104),Z1726,Z1726⟩,Z2670,Z3512⟩,⟨⟨Z807,Z5824,Z807,Z807⟩,⟨(R u37 Z1974 37),(R Z7341 u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2861,Z3763⟩,⟨⟨(R u8 Z1207 8),(R (R Z6462 u88 88) u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2249 44),(R (R Z7665 u88 88) u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1352 94),(R Z6624 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2351,(R (R Z7746 u98 98) u104 104),Z2351,Z2351⟩,(R u121 Z3138 121)⟩,⟨⟨Z486,Z4528,Z486,Z486⟩,⟨(R u94 Z1549 94),(R (R (R Z6993 u70 70) u98 98) u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2553,Z3300⟩,⟨⟨(R u94 Z707 94),Z5174,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u44 Z1823 44),(R Z7167 u118 118),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2692,Z3593⟩,⟨⟨Z903,(R (R Z6062 u70 70) u98 98),Z903,Z903⟩,⟨(R u44 Z2128 44),(R Z7447 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4280,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1388 91),(R (R Z6898 u70 70) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R Z7808 u104 104),Z2394,Z2394⟩,Z3196⟩,⟨⟨(R u91 Z544 91),Z4592,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1592 91),(R Z7022 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2616,Z3326⟩,⟨⟨Z757,Z5694,Z757,Z757⟩,⟨(R u101 Z1891 101),(R Z7234 u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2767,Z3641⟩,⟨⟨Z993,(R Z6137 u104 104),Z993,Z993⟩,⟨Z2207,(R (R Z7510 u82 82) u88 88),Z2207,Z2207⟩,(R u121 Z2944 121),Z3873⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4400,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u27 Z1404 27),(R (R Z6920 u70 70) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2433,Z3260⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u94 Z1644 94),(R Z7058 u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2651,Z3441⟩,⟨⟨Z783,Z5760,Z783,Z783⟩,⟨(R u37 Z1914 37),(R Z7295 u88 88),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2837,Z3726⟩,⟨⟨(R Z1169 u21 21),(R (R Z6356 u82 82) u88 88),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2233 44),(R (R (R Z7649 u88 88) u98 98) u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2976 121),Z4072⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4464,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R (R Z6951 u70 70) u82 82) u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2471,Z3277⟩,⟨⟨Z676,Z4716,Z676,Z676⟩,⟨Z1737,(R (R Z7115 u88 88) u118 118),Z1737,Z1737⟩,Z2676,Z3543⟩,⟨⟨Z815,Z5848,Z815,Z815⟩,⟨(R u101 Z1998 101),(R Z7371 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2866,Z3783⟩,⟨⟨(R u8 Z1218 8),(R (R Z6482 u88 88) u118 118),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2287 37),(R Z7676 u88 88),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3052,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1365 27),(R Z6702 u118 118),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2368,(R Z7759 u98 98),Z2368,Z2368⟩,Z3158⟩,⟨⟨Z501,Z4544,Z501,Z501⟩,⟨(R u27 Z1559 27),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2560,Z3304⟩,⟨⟨(R u94 Z716 94),Z5276,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1830,Z7182,Z1830,Z1830⟩,Z2697,Z3614⟩,⟨⟨Z936,(R (R Z6071 u70 70) u104 104),Z936,Z936⟩,⟨Z2142,(R Z7462 u104 104),Z2142,Z2142⟩,(R u57 Z2924 57),Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4296,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1392 91),(R Z6902 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R (R Z7812 u104 104) u118 118),Z2406,Z2406⟩,(R Z3205 u118 118)⟩,⟨⟨(R u91 Z555 91),Z4608,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,(R Z7030 u70 70),Z1606,Z1606⟩,Z2627,Z3341⟩,⟨⟨Z768,Z5721,Z768,Z768⟩,⟨(R u101 Z1898 101),(R (R Z7249 u98 98) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2777 u22 22),Z3661⟩,⟨⟨(R Z1012 u4 4),(R Z6194 u98 98),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R Z2220 u108 108),(R (R Z7531 u82 82) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2948 57),Z3879⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4416,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1424 91),(R (R Z6932 u70 70) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2437,Z3265⟩,⟨⟨Z634,Z4672,Z634,Z634⟩,⟨(R Z1657 u88 88),(R (R Z7083 u82 82) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2656,Z3456⟩,⟨⟨Z789,Z5773,Z789,Z789⟩,⟨(R u37 Z1960 37),(R (R Z7308 u82 82) u88 88),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2853,Z3743⟩,⟨⟨(R u85 Z1187 85),(R (R Z6370 u82 82) u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2237 44),(R Z7655 u88 88),(R u44 Z2237 44),(R u44 Z2237 44)⟩,(R u121 Z2980 121),Z4088⟩⟩,⟨⟨⟨Z406,Z4480,Z406,Z406⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R (R Z6956 u70 70) u82 82) u118 118),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,(R Z2484 u108 108),Z3281⟩,⟨⟨Z684,Z4728,Z684,Z684⟩,⟨Z1775,(R (R Z7129 u98 98) u104 104),Z1775,Z1775⟩,Z2680,Z3566⟩,⟨⟨(R Z824 u72 72),Z5869,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u8 Z2029 8),(R (R Z7399 u82 82) u88 88),(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2870,Z3789⟩,⟨⟨(R Z1223 u22 22),(R (R Z6538 u98 98) u104 104),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z2311 101),(R Z7681 u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3089,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4180,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6560 u98 98) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R Z7735 u98 98),Z2329,Z2329⟩,(R Z3102 u108 108)⟩,⟨⟨(R u65 Z443 65),Z4500,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6976 u70 70) u88 88),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R u121 Z2516 121),Z3293⟩,⟨⟨(R Z695 u30 30),Z5077,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1814,(R Z7146 u104 104),Z1814,Z1814⟩,Z2685,Z3574⟩,⟨⟨(R Z829 u72 72),(R Z6032 u70 70),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z2086,(R (R Z7426 u88 88) u104 104),Z2086,Z2086⟩,Z2875,Z3811⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨(R u91 Z1378 91),(R (R Z6889 u70 70) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2378,(R (R Z7773 u104 104) u118 118),Z2378,Z2378⟩,(R Z3181 u30 30)⟩,⟨⟨(R Z510 u66 66),Z4564,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1571 27),(R Z7008 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2589 u82 82) u118 118),Z3311⟩,⟨⟨Z747,Z5529,Z747,Z747⟩,⟨(R u37 Z1873 37),(R (R Z7203 u82 82) u88 88),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u37 Z2706 37),Z3619⟩,⟨⟨(R u91 Z964 91),(R (R Z6090 u70 70) u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z7502 u82 82) u88 88) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2933 121),Z3859⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4372,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u27 Z1397 27),(R Z6911 u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z7836,Z2421,Z2421⟩,Z3234⟩,⟨⟨(R Z586 u4 4),Z4628,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1629 u30 30),Z7038,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2644,Z3380⟩,⟨⟨Z774,Z5748,Z774,Z774⟩,⟨(R u37 Z1907 37),Z7259,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2815,Z3689⟩,⟨⟨(R u68 Z1035 68),Z6314,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z2226 44),(R (R (R Z7543 u82 82) u104 104) u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2953 57),Z3884⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4436,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1429 91),(R Z6941 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2446 44),Z3270⟩,⟨⟨(R Z668 u69 69),Z4688,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7092 u82 82) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2663,Z3508⟩,⟨⟨(R u8 Z795 8),Z5787,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1971 37),(R Z7338 u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2858,Z3752⟩,⟨⟨Z1194,(R Z6458 u88 88),Z1194,Z1194⟩,⟨(R u44 Z2243 44),(R (R Z7662 u88 88) u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1330 u30 30),(R (R Z6618 u104 104) u118 118),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2345,(R (R Z7743 u98 98) u104 104),Z2345,Z2345⟩,(R u57 Z3112 57)⟩,⟨⟨Z475,Z4516,Z475,Z475⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z6980 u70 70) u88 88),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,Z2541,Z3297⟩,⟨⟨Z701,Z5156,Z701,Z701⟩,⟨Z1819,(R Z7150 u104 104),Z1819,Z1819⟩,Z2689,Z3579⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6048 u70 70) u82 82),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z2109 121),(R (R Z7431 u88 88) u118 118),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2885,Z3818⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4268,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1382 91),(R Z6895 u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7805 u104 104) u118 118),Z2382,Z2382⟩,Z3187⟩,⟨⟨(R u27 Z522 27),Z4580,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1586 91),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2593 u82 82) u98 98) u118 118),Z3315⟩,⟨⟨Z753,Z5616,Z753,Z753⟩,⟨(R u37 Z1888 37),(R (R Z7228 u88 88) u98 98),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u101 (R u85 Z2742 85) 101),Z3635⟩,⟨⟨(R u91 Z980 91),(R Z6121 u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2172 44),(R (R Z7507 u82 82) u88 88),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2939 121),Z3864⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4388,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1401 27),(R Z6916 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2430,Z3247⟩,⟨⟨(R u68 Z605 68),Z4644,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u94 Z1635 94),Z7047,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2648,Z3417⟩,⟨⟨Z778,Z5752,Z778,Z778⟩,⟨(R u37 Z1911 37),(R Z7271 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2830,Z3697⟩,⟨⟨Z1148,Z6328,Z1148,Z1148⟩,⟨(R u44 Z2230 44),(R (R Z7646 u88 88) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2973 121),Z4056⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4452,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R (R Z6947 u70 70) u82 82) u88 88),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u44 Z2453 44),Z3274⟩,⟨⟨Z672,Z4704,Z672,Z672⟩,⟨Z1733,(R Z7112 u88 88),Z1733,Z1733⟩,Z2673,Z3515⟩,⟨⟨Z809,Z5829,Z809,Z809⟩,⟨(R u101 Z1995 101),(R (R Z7354 u98 98) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2862,Z3776⟩,⟨⟨Z1208,(R (R Z6463 u88 88) u104 104),Z1208,Z1208⟩,⟨Z2276,(R (R Z7666 u88 88) u104 104),Z2276,Z2276⟩,(R u121 (R u91 Z3038 91) 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1357 u82 82),(R Z6626 u104 104),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2353,(R (R Z7747 u98 98) u104 104),Z2353,Z2353⟩,(R u121 Z3144 121)⟩,⟨⟨Z489,Z4532,Z489,Z489⟩,⟨Z1553,(R (R Z6995 u70 70) u98 98),Z1553,Z1553⟩,Z2554,Z3301⟩,⟨⟨(R u94 Z709 94),Z5179,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1824,Z7173,Z1824,Z1824⟩,Z2693,Z3595⟩,⟨⟨(R Z906 u22 22),(R Z6068 u70 70),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u44 Z2130 44),(R Z7449 u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R (R Z2910 u88 88) u104 104),Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4284,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1389 91),(R Z6899 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R (R Z7809 u104 104) u118 118),Z2401,Z2401⟩,(R u94 Z3197 94)⟩,⟨⟨(R u91 Z546 91),Z4596,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1596 91),(R (R Z7024 u70 70) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2618,Z3327⟩,⟨⟨Z758,Z5710,Z758,Z758⟩,⟨(R u101 Z1894 101),(R (R Z7235 u88 88) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2770,Z3642⟩,⟨⟨Z1002,(R Z6138 u104 104),Z1002,Z1002⟩,⟨Z2214,(R (R (R Z7523 u82 82) u98 98) u104 104),Z2214,Z2214⟩,(R u121 Z2945 121),Z3874⟩⟩,⟨⟨⟨Z300,Z4404,Z300,Z300⟩,⟨(R u91 Z1421 91),(R (R Z6922 u70 70) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2434,Z3262⟩,⟨⟨Z621,Z4660,Z621,Z621⟩,⟨(R u94 Z1645 94),(R Z7060 u104 104),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2652,Z3443⟩,⟨⟨(R u8 Z785 8),Z5764,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 Z1915 37),(R Z7297 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2839,Z3727⟩,⟨⟨Z1173,(R (R Z6363 u82 82) u98 98),Z1173,Z1173⟩,⟨(R u44 Z2234 44),(R (R Z7650 u88 88) u98 98),(R u44 Z2234 44),(R u44 Z2234 44)⟩,(R u121 Z2977 121),Z4076⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4468,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u94 Z1483 94),(R (R Z6953 u70 70) u82 82),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2477,Z3278⟩,⟨⟨Z678,Z4719,Z678,Z678⟩,⟨Z1765,(R Z7116 u88 88),Z1765,Z1765⟩,Z2677,Z3545⟩,⟨⟨Z816,Z5849,Z816,Z816⟩,⟨(R u101 Z1999 101),(R (R Z7374 u104 104) u118 118),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2867,Z3784⟩,⟨⟨Z1219,(R (R Z6484 u88 88) u118 118),Z1219,Z1219⟩,⟨(R u37 Z2290 37),(R Z7678 u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u44 Z3069 44),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1371 27),(R Z6884 u70 70),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2371,(R (R Z7763 u98 98) u118 118),Z2371,Z2371⟩,Z3160⟩,⟨⟨Z504,Z4548,Z504,Z504⟩,⟨(R u27 Z1560 27),(R (R Z6999 u70 70) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2562,Z3307⟩,⟨⟨(R Z719 u70 70),Z5366,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u44 Z1832 44),Z7184,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2698,Z3615⟩,⟨⟨(R u27 Z941 27),(R (R Z6072 u70 70) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2162,(R (R Z7465 u104 104) u118 118),Z2162,Z2162⟩,(R u57 Z2929 57),Z3835⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4300,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z1393 91),(R (R Z6903 u70 70) u82 82),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,(R Z7813 u104 104),Z2407,Z2407⟩,Z3211⟩,⟨⟨(R u91 Z557 91),Z4612,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1615,(R (R Z7031 u70 70) u118 118),Z1615,Z1615⟩,Z2630,Z3372⟩,⟨⟨Z770,Z5728,Z770,Z770⟩,⟨(R u101 Z1899 101),(R Z7251 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2779 u22 22),Z3663⟩,⟨⟨(R Z1013 u4 4),(R Z6196 u98 98),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R Z2221 u108 108),(R Z7537 u82 82),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2949 57),Z3880⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4420,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1425 91),(R (R Z6934 u70 70) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2438,Z3266⟩,⟨⟨Z640,Z4676,Z640,Z640⟩,⟨Z1659,(R (R Z7085 u82 82) u98 98),Z1659,Z1659⟩,Z2657,Z3460⟩,⟨⟨(R u8 Z791 8),Z5775,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u37 Z1961 37),(R (R Z7312 u82 82) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2854,Z3745⟩,⟨⟨(R u85 Z1188 85),(R (R Z6371 u82 82) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2238 44),(R Z7656 u88 88),(R u44 Z2238 44),(R u44 Z2238 44)⟩,(R u121 Z2981 121),Z4096⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4484,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1533 94),(R (R Z6957 u70 70) u82 82),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R (R Z2486 u104 104) u108 108),Z3282⟩,⟨⟨Z686,Z4732,Z686,Z686⟩,⟨Z1786,(R Z7131 u98 98),Z1786,Z1786⟩,Z2681,Z3568⟩,⟨⟨(R Z825 u72 72),Z5870,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u8 Z2030 8),(R (R Z7401 u82 82) u98 98),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2871,Z3792⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6540 u98 98) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7682 u88 88) u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3096,Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24798 ok24798)
