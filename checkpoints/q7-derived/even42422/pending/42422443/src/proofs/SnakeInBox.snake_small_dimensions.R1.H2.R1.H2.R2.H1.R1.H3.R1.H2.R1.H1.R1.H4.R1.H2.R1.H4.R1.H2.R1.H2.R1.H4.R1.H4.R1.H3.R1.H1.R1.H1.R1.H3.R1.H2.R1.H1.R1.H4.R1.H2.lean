import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s11141 : Store4 := (node (node (node (node (node (lf 548883) (lf 12839366271999406669852) (lf 136355549151352) (lf 548883)) (node (lf 122606352326807) (lf 1117024664621449384) (lf 10737680392) (lf 122606352326807)) (node (lf 11363716797751741530132) (lf 141303956185273) (lf 10334978068) (lf 11363716797751741530132)) (node (lf 14362984647) (lf 3326223) (lf 140746078945348) (lf 14362984647))) (node (node (lf 113261375783055) (lf 53332690051153) (lf 1117024661869101120) (lf 113261375783055)) (node (lf 123705863938193) (lf 1135039063399416036) (lf 130849266335752) (lf 123705863938193)) (node (lf 16711688377) (lf 16980599021) (lf 130849266335764) (lf 16711688377)) (node (lf 1695949) (lf 3350935) (lf 127556637229126) (lf 1695949))) (node (node (lf 10738671766) (lf 1153045214564941984) (lf 2023432) (lf 10738671766)) (node (lf 15637815465) (lf 132507192107241) (lf 84666958954508) (lf 15637815465)) (node (lf 16980025501) (lf 9445881521099734106334) (lf 8191345245313766752282) (lf 16980025501)) (node (lf 7449731087) (lf 3318163) (lf 122060555403356) (lf 7449731087))) (node (node (lf 51129505521677) (lf 131407277777123) (lf 122052099014664) (lf 51129505521677)) (node (lf 12819226767) (lf 8389599349) (lf 140746078945292) (lf 12819226767)) (node (lf 70922862534689) (lf 141304358772929) (lf 9445723845626832846880) (lf 70922862534689)) (node (lf 118211661586583) (lf 3187075) (lf 118211661586583) (lf 118211661586583)))) (node (node (node (lf 106507) (lf 9298167940976811344028) (lf 1080980469271134236) (lf 106507)) (node (lf 122608365592719) (lf 15906726115) (lf 130849266237448) (lf 122608365592719)) (node (lf 93696104730989123072213014) (lf 1121531563521933496) (lf 87965493886996) (lf 93696104730989123072213014)) (node (lf 7047012421) (lf 3195163) (lf 15838576708) (lf 7047012421))) (node (node (lf 11812348046) (lf 53332689952801) (lf 1080990369439334496) (lf 11812348046)) (node (lf 8265006124671624773776) (lf 1135039063399366860) (lf 15570108424) (lf 8265006124671624773776)) (node (lf 1414197357364863026) (lf 141304224653533) (lf 1153042459476590612) (lf 1414197357364863026)) (node (lf 1925327) (lf 3342661) (lf 15570108496) (lf 1925327))) (node (node (lf 85232590831888008332066826) (lf 1876069) (lf 655411) (lf 85232590831888008332066826)) (node (lf 15704998062) (lf 141303419347177) (lf 999887084514967564) (lf 15704998062)) (node (lf 138551351476380) (lf 9408965512754617893054) (lf 1071944679626932256) (lf 138551351476380)) (node (lf 16040845519) (lf 3457383) (lf 140753058660456) (lf 16040845519))) (node (node (lf 14832345243) (lf 131407143526599) (lf 140746078388232) (lf 14832345243)) (node (lf 1369121227842879528) (lf 16712114389) (lf 999920069864292364) (lf 1369121227842879528)) (node (lf 141300197744801) (lf 9482770504547611443392) (lf 11811717168) (lf 141300197744801)) (node (lf 6376104027) (lf 3359103) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 147337511018506) (lf 69825498701915) (lf 1144046257351671838) (lf 147337511018506)) (node (lf 8191210140077751713934) (lf 1958123) (lf 999907975236206600) (lf 8191210140077751713934)) (node (lf 1564839) (lf 17114833147) (lf 122052099473428) (lf 1564839)) (node (lf 7047012361) (lf 3309873) (lf 1071977664975962180) (lf 7047012361))) (node (node (lf 1812111379) (lf 70925010313249) (lf 1117024664419237990) (lf 1812111379)) (node (lf 15302295720) (lf 13503516619794991923246) (lf 1062970465587003400) (lf 15302295720)) (node (lf 2056379) (lf 16980484317) (lf 10335322138) (lf 2056379)) (node (lf 15839494349) (lf 3178833) (lf 999920069864292432) (lf 15839494349))) (node (node (lf 119859250954395) (lf 15638241507) (lf 15839158380) (lf 119859250954395)) (node (lf 1433647) (lf 1153054011731837104) (lf 140746078846988) (lf 1433647)) (node (lf 8523341855) (lf 70927023841345) (lf 10738073632) (lf 8523341855)) (node (lf 119861130461395) (lf 3211631) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 52229017165851) (lf 57731273498665) (lf 1062927584632881160) (lf 52229017165851)) (node (lf 864788446912512144) (lf 974951) (lf 720654011073822734) (lf 864788446912512144)) (node (lf 141300197695665) (lf 3195149) (lf 13288128580) (lf 141300197695665)) (node (lf 14967087323) (lf 131951865495580) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 9961593105863866925062) (lf 105785658228184424664121374) (lf 1080987067951611956) (lf 9961593105863866925062)) (node (lf 10625756950164884652056) (lf 68726792478821) (lf 1153030364848504840) (lf 10625756950164884652056)) (node (lf 4362543145) (lf 2072701) (lf 140746078846996) (lf 4362543145)) (node (lf 7047094281) (lf 3408183) (lf 990900775847329862) (lf 7047094281))) (node (node (lf 10671562903) (lf 141302345490593) (lf 87964353036296) (lf 10671562903)) (node (lf 15503581351) (lf 140203773452463) (lf 4563566604) (lf 15503581351)) (node (lf 16980074677) (lf 115457138711704186634616894) (lf 10335420442) (lf 16980074677)) (node (lf 5436465167) (lf 3178845) (lf 1044957166320730192) (lf 5436465167))) (node (node (lf 51129237069845) (lf 16443580645) (lf 4563501064) (lf 51129237069845)) (node (lf 12819243183) (lf 2007251) (lf 120952453726220) (lf 12819243183)) (node (lf 12819226783) (lf 141304359002361) (lf 1153009474127659040) (lf 12819226783)) (node (lf 16376365269) (lf 3391859) (lf 16376365269) (lf 16376365269))) (node (node (lf 88521357615255) (lf 136905372803303) (lf 129749619998728) (lf 88521357615255)) (node (lf 483379) (lf 2023655) (lf 1152999578522910734) (lf 483379)) (node (lf 6778691653) (lf 3326221) (lf 655428) (lf 6778691653)) (node (lf 14967070875) (lf 131956428898400) (lf 14967070875) (lf 14967070875))))) (node (node (node (node (lf 1006706695) (lf 12839492374438441861148) (lf 138554572406908) (lf 1006706695)) (node (lf 105014166282383) (lf 1925227) (lf 11811553288) (lf 105014166282383)) (node (lf 1515701) (lf 1153058410315284712) (lf 999883785980035092) (lf 1515701)) (node (lf 15436726471) (lf 3227925) (lf 14764703812) (lf 15436726471))) (node (node (lf 113261375897743) (lf 70925010329693) (lf 1135039060378615872) (lf 113261375897743)) (node (lf 123705863905425) (lf 1080994218402152652) (lf 140746078945288) (lf 123705863905425)) (node (lf 16711622825) (lf 16980599005) (lf 14764703764) (lf 16711622825)) (node (lf 1794253) (lf 3408193) (lf 140750776959046) (lf 1794253))) (node (node (lf 12349284502) (lf 6913040483) (lf 120952453488648) (lf 12349284502)) (node (lf 15637881001) (lf 141303419363565) (lf 10334978060) (lf 15637881001)) (node (lf 105565599989916) (lf 9445881521099734106302) (lf 8781650062872800903194) (lf 105565599989916)) (node (lf 14966972615) (lf 3342687) (lf 140752253354076) (lf 14966972615))) (node (node (lf 51129237020685) (lf 128108608643271) (lf 127550328242184) (lf 51129237020685)) (node (lf 16040452239) (lf 8389566517) (lf 14764703756) (lf 16040452239)) (node (lf 70922862469153) (lf 9482770506747171700928) (lf 8781650066171335786528) (lf 70922862469153)) (node (lf 122609976533143) (lf 3219847) (lf 122609976533143) (lf 122609976533143)))) (node (node (node (lf 122891) (lf 9298167940976811278492) (lf 1080987066340999196) (lf 122891)) (node (lf 8191075032088930599054) (lf 16846266603) (lf 140746078846984) (lf 8191075032088930599054)) (node (lf 1564857) (lf 8523849851) (lf 96762392346644) (lf 1564857)) (node (lf 4765294601) (lf 3277089) (lf 15972810820) (lf 4765294601))) (node (node (lf 96767761850510) (lf 70925010329633) (lf 1117024664016584800) (lf 96767761850510)) (node (lf 8265006124671490523280) (lf 1957999) (lf 15838576648) (lf 8265006124671490523280)) (node (lf 11585104751532957909018) (lf 17249050861) (lf 1071978764487606292) (lf 11585104751532957909018)) (node (lf 1925339) (lf 3162443) (lf 15838576720) (lf 1925339))) (node (node (lf 85232590957988797898440714) (lf 59930162520133) (lf 1466448) (lf 85232590957988797898440714)) (node (lf 1917114) (lf 132507057856689) (lf 557068) (lf 1917114)) (node (lf 1564735) (lf 2105473) (lf 1153009474127560736) (lf 1564735)) (node (lf 14966972559) (lf 3178861) (lf 8781650099156684619868) (lf 14966972559))) (node (node (lf 14832378013) (lf 9076870068535266394278) (lf 693632409685573640) (lf 14832378013)) (node (lf 1369129474381430828) (lf 16712114357) (lf 1153042459476590604) (lf 1369129474381430828)) (node (lf 12953460897) (lf 9482761497348356702400) (lf 11811815472) (lf 12953460897)) (node (lf 6241869851) (lf 3383707) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 1206988891270258698) (lf 69825498701855) (lf 1080990365681238056) (lf 1206988891270258698)) (node (lf 1318945) (lf 1925347) (lf 1044943972181000200) (lf 1318945)) (node (lf 1564823) (lf 17114816747) (lf 127550328700948) (lf 1564823)) (node (lf 7047094341) (lf 3375413) (lf 1071978764487606340) (lf 7047094341))) (node (node (lf 29139004497941) (lf 70925010214945) (lf 1135043461646352504) (lf 29139004497941)) (node (lf 6912548903) (lf 13503584176538449985582) (lf 1062971565098647560) (lf 6912548903)) (node (lf 16845856923) (lf 2089087) (lf 1044919782925172762) (lf 16845856923)) (node (lf 5436465223) (lf 3211601) (lf 1044956066809086032) (lf 5436465223))) (node (node (lf 1286173) (lf 15906676963) (lf 78066265194504) (lf 1286173)) (node (lf 61026184060967) (lf 1153054011731804336) (lf 108857020432396) (lf 61026184060967)) (node (lf 17114341567) (lf 70927023808577) (lf 990879885126402080) (lf 17114341567)) (node (lf 51132995510293) (lf 3285391) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 52229017165847) (lf 8121032807) (lf 108856348934152) (lf 52229017165847)) (node (lf 1080969475564880040) (lf 974935) (lf 9530015758) (lf 1080969475564880040)) (node (lf 141300197695649) (lf 3244301) (lf 1044943972181000260) (lf 141300197695649)) (node (lf 14832853203) (lf 131951999713310) (lf 14832853203) (lf 14832853203)))) (node (node (node (lf 9961593105864873598986) (lf 8265145767599913156766) (lf 1144046258828066868) (lf 9961593105864873598986)) (node (lf 10625756967207516209176) (lf 1639378441399517284) (lf 655368) (lf 10625756967207516209176)) (node (lf 8120705081) (lf 70926889492573) (lf 655380) (lf 8120705081)) (node (lf 745551) (lf 3473719) (lf 999907975236288582) (lf 745551))) (node (node (lf 14429708439) (lf 141302345474209) (lf 108856349188104) (lf 14429708439)) (node (lf 11879653543) (lf 9372026984762366017742) (lf 5368872972) (lf 11879653543)) (node (lf 16980074653) (lf 141304358985967) (lf 999883785980477466) (lf 16980074653)) (node (lf 5302181903) (lf 3277149) (lf 1071978764487606352) (lf 5302181903))) (node (node (lf 51129237069837) (lf 16443613413) (lf 108856348868616) (lf 51129237069837)) (node (lf 11879702671) (lf 2056419) (lf 122052099571724) (lf 11879702671)) (node (lf 17114325167) (lf 141304359002337) (lf 120957017227296) (lf 17114325167)) (node (lf 1761367) (lf 3252619) (lf 1761367) (lf 1761367))) (node (node (lf 88521357615247) (lf 136904835915945) (lf 84666958954504) (lf 88521357615247)) (node (lf 1482931) (lf 2023639) (lf 9530114062) (lf 1482931)) (node (lf 1459221260487139394) (lf 3162383) (lf 122052099571780) (lf 1459221260487139394)) (node (lf 1810525) (lf 1117015862554853472) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 1543626759) (lf 12839492372788973043740) (lf 139654084034686) (lf 1543626759)) (node (lf 122606352326799) (lf 7449976939) (lf 5369266184) (lf 122606352326799)) (node (lf 16443187381) (lf 9445854497302812360888) (lf 1071941381091704852) (lf 16443187381)) (node (lf 126458200178887) (lf 3408153) (lf 14898937924) (lf 126458200178887))) (node (node (lf 97317584773263) (lf 53332690051105) (lf 1144046259633373248) (lf 97317584773263)) (node (lf 123708011454609) (lf 1135039063399416012) (lf 14764703752) (lf 123708011454609)) (node (lf 16711622809) (lf 141304224719085) (lf 999920069864292372) (lf 16711622809)) (node (lf 1925325) (lf 3440961) (lf 14764703824) (lf 1925325))) (node (node (lf 12349341849) (lf 15504023779) (lf 135802974158916) (lf 12349341849)) (node (lf 1523886) (lf 141303419363561) (lf 1153006175592333324) (lf 1523886)) (node (lf 1135012671697354908) (lf 9445881521099733975230) (lf 10737975328) (lf 1135012671697354908)) (node (lf 16040714439) (lf 3375457) (lf 130856782774366) (lf 16040714439))) (node (node (lf 10805813403) (lf 131407277777095) (lf 129749619933192) (lf 10805813403)) (node (lf 8781505959783715618958) (lf 16980582645) (lf 14898937868) (lf 8781505959783715618958)) (node (lf 11806492703664705568800) (lf 9482770506747171569856) (lf 9445732852826087604256) (lf 11806492703664705568800)) (node (lf 9076798001593970114710) (lf 3416479) (lf 9076798001593970114710) (lf 9076798001593970114710)))) (node (node (node (lf 221195) (lf 9298154428528259072156) (lf 1144046257217454108) (lf 221195)) (node (lf 8191210140627843104918) (lf 1941739) (lf 108857020432392) (lf 8191210140627843104918)) (node (lf 1515687) (lf 8389615707) (lf 557076) (lf 1515687)) (node (lf 7047094343) (lf 3326241) (lf 17180917828) (lf 7047094343))) (node (node (lf 96767761850510) (lf 70925010313297) (lf 1135039062526099552) (lf 96767761850510)) (node (lf 1876137) (lf 13503584176538450182222) (lf 15972810760) (lf 1876137)) (node (lf 1564859) (lf 17249050845) (lf 87971265249306) (lf 1564859)) (node (lf 128657491869900) (lf 3195211) (lf 15972810832) (lf 128657491869900))) (node (node (lf 119857371906203) (lf 64328745918533) (lf 974928) (lf 119857371906203)) (node (lf 15704998062) (lf 141303419347121) (lf 120952453627916) (lf 15704998062)) (node (lf 4362592287) (lf 70927023841401) (lf 891800692518862880) (lf 4362592287)) (node (lf 184724396580942) (lf 3309933) (lf 9445732885811436437596) (lf 184724396580942))) (node (node (lf 1302559) (lf 9076870067985174806694) (lf 9529573384) (lf 1302559)) (node (lf 97318524493969) (lf 991351) (lf 78069889138702) (lf 97318524493969)) (node (lf 17248559281) (lf 3547567) (lf 999895880608383024) (lf 17248559281)) (node (lf 6376087635) (lf 16107307019) (lf 6376087635) (lf 6376087635)))) (node (node (node (lf 1171471) (lf 105785658228184424664186958) (lf 1117024660258488360) (lf 1171471)) (node (lf 53330676293663) (lf 2056427) (lf 1062958370958917640) (lf 53330676293663)) (node (lf 9076653869361316282518) (lf 17114816731) (lf 129749620391956) (lf 9076653869361316282518)) (node (lf 5436383241) (lf 3391797) (lf 1153049056546455620) (lf 5436383241))) (node (node (lf 10182981059645553180693) (lf 12987084341976450695200) (lf 1144050660901109880) (lf 10182981059645553180693)) (node (lf 6912598055) (lf 13503584176538181550126) (lf 1153049056546455560) (lf 6912598055)) (node (lf 12953542813) (lf 70927023726687) (lf 1071941381092048922) (lf 12953542813)) (node (lf 6376005711) (lf 3293521) (lf 1071977664975962192) (lf 6376005711))) (node (node (lf 18143888236557) (lf 134706081112293) (lf 84664140267528) (lf 18143888236557)) (node (lf 61026184060943) (lf 111830139851395718072385586) (lf 13288128524) (lf 61026184060943)) (node (lf 12819325103) (lf 70926889590849) (lf 999887084515360800) (lf 12819325103)) (node (lf 14765695186) (lf 3309935) (lf 14765695186) (lf 14765695186))) (node (node (lf 52229017165839) (lf 7047274537) (lf 5368872968) (lf 52229017165839)) (node (lf 1080969475564830864) (lf 2040055) (lf 1044913185855406094) (lf 1080969475564830864)) (node (lf 141300197630113) (lf 3260685) (lf 1071965570347876420) (lf 141300197630113)) (node (lf 16846135515) (lf 16107307052) (lf 16846135515) (lf 16846135515)))) (node (node (node (lf 96217938927759) (lf 9371954918371161129118) (lf 1080987068354265146) (lf 96217938927759)) (node (lf 106113677910161) (lf 1639370194860933164) (lf 120952453726216) (lf 106113677910161)) (node (lf 16711622837) (lf 14020102025499227619420) (lf 120952453726228) (lf 16711622837)) (node (lf 876635) (lf 3359035) (lf 1153030364848586822) (lf 876635))) (node (node (lf 18143619751945) (lf 140752589668572) (lf 108859637678088) (lf 18143619751945)) (node (lf 15637749927) (lf 8855513644349823500462) (lf 163852) (lf 15637749927)) (node (lf 12953493661) (lf 141304358887647) (lf 120956614574106) (lf 12953493661)) (node (lf 7449862223) (lf 3342685) (lf 1153043558988234832) (lf 7449862223))) (node (node (lf 18143888187405) (lf 1892455) (lf 98312) (lf 18143888187405)) (node (lf 16040468655) (lf 2056403) (lf 127550328799244) (lf 16040468655)) (node (lf 17114325151) (lf 141304359002305) (lf 122056528871456) (lf 17114325151)) (node (lf 122609976631495) (lf 3424633) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 122606352326811) (lf 136904835899561) (lf 84667764260872) (lf 122606352326811)) (node (lf 1532083) (lf 13872528070710259515448) (lf 84666958954516) (lf 1532083)) (node (lf 1630279) (lf 3211535) (lf 127550328799300) (lf 1630279)) (node (lf 68725987057755) (lf 1135030261064368224) (lf 68725987057755) (lf 68725987057755))))) (node (node (node (node (lf 4764852231) (lf 12839492374438441811996) (lf 1144046256949018648) (lf 4764852231)) (node (lf 122606218043535) (lf 16040960235) (lf 557064) (lf 122606218043535)) (node (lf 2007221) (lf 1153058410315284664) (lf 1153006175592333332) (lf 2007221)) (node (lf 5436399685) (lf 3162395) (lf 15570108484) (lf 5436399685))) (node (node (lf 10738606222) (lf 70925010329681) (lf 1080987070233313366) (lf 10738606222)) (node (lf 8264866511433774596240) (lf 1135037413930598604) (lf 14898937864) (lf 8264866511433774596240)) (node (lf 1531963) (lf 141304224719069) (lf 1071977664975962132) (lf 1531963)) (node (lf 1794255) (lf 3227973) (lf 14898937936) (lf 1794255))) (node (node (lf 85231410240267290920763402) (lf 128658297356515) (lf 1466436) (lf 85231410240267290920763402)) (node (lf 1917102) (lf 132507192074417) (lf 87965493886988) (lf 1917102)) (node (lf 138551351525532) (lf 9445881518900173848766) (lf 990879885126303776) (lf 138551351525532)) (node (lf 13893165199) (lf 3408231) (lf 140752387571806) (lf 13893165199))) (node (node (lf 121506840682651) (lf 128108608413863) (lf 130849265778696) (lf 121506840682651)) (node (lf 1450033) (lf 16712114405) (lf 15972810764) (lf 1450033)) (node (lf 141300197744817) (lf 9482770506746634698944) (lf 96762392510512) (lf 141300197744817)) (node (lf 1794139) (lf 3539325) (lf 1794139) (lf 1794139)))) (node (node (node (lf 147336437276682) (lf 9298167940976408625308) (lf 1080987066475216926) (lf 147336437276682)) (node (lf 8191210140627843104910) (lf 16040943843) (lf 13288128520) (lf 8191210140627843104910)) (node (lf 1515671) (lf 8389615675) (lf 120952453627924) (lf 1515671)) (node (lf 5436399625) (lf 3211569) (lf 999920069864292420) (lf 5436399625))) (node (node (lf 11812470929) (lf 53332555735073) (lf 1144046261780856928) (lf 11812470929)) (node (lf 1876149) (lf 13503584176538450182190) (lf 17180917768) (lf 1876149)) (node (lf 1532059) (lf 16980549869) (lf 891797393312874522) (lf 1532059)) (node (lf 15906611405) (lf 3342667) (lf 17180917840) (lf 15906611405))) (node (node (lf 981886983952629915) (lf 130307766132963) (lf 2023504) (lf 981886983952629915)) (node (lf 59926672416781) (lf 141303419314353) (lf 122052099473420) (lf 59926672416781)) (node (lf 8523358271) (lf 70927023841377) (lf 108862389141536) (lf 8523358271)) (node (lf 14430150867) (lf 3342701) (lf 14430150867) (lf 14430150867))) (node (node (lf 18144022454287) (lf 1908841) (lf 990869989521211400) (lf 18144022454287)) (node (lf 132503030849681) (lf 1040503) (lf 693632413309550606) (lf 132503030849681)) (node (lf 17248559265) (lf 3178765) (lf 108857020432452) (lf 17248559265)) (node (lf 6376087579) (lf 83572547747864) (lf 6376087579) (lf 6376087579)))) (node (node (node (lf 9961593097067773902854) (lf 105784551419033653416149022) (lf 1080987067548958766) (lf 9961593097067773902854)) (node (lf 10625612834976808796184) (lf 1941613) (lf 1071965570347876360) (lf 10625612834976808796184)) (node (lf 3825639449) (lf 17114816699) (lf 130849266237460) (lf 3825639449)) (node (lf 7046995977) (lf 3522869) (lf 13288210502) (lf 7046995977))) (node (node (lf 2080579607) (lf 123710025212065) (lf 1144052859924365436) (lf 2080579607)) (node (lf 11745435815) (lf 140203907735727) (lf 78069889089548) (lf 11745435815)) (node (lf 16980123835) (lf 70927023726655) (lf 1153006175592677402) (lf 16980123835)) (node (lf 7449747535) (lf 3342673) (lf 1153042459476590672) (lf 7449747535))) (node (node (lf 15944730714125) (lf 15906709733) (lf 87963077804040) (lf 15944730714125)) (node (lf 11879702695) (lf 2056437) (lf 655372) (lf 11879702695)) (node (lf 17114325179) (lf 70926889394241) (lf 1044923081460154400) (lf 17114325179)) (node (lf 16376307922) (lf 3482023) (lf 16376307922) (lf 16376307922))) (node (node (lf 52228882915343) (lf 8121032745) (lf 163848) (lf 52228882915343)) (node (lf 434227) (lf 2089207) (lf 1071934784022282254) (lf 434227)) (node (lf 565315) (lf 3293453) (lf 1153030364848504900) (lf 565315)) (node (lf 14832853147) (lf 131954281414720) (lf 14832853147) (lf 14832853147)))) (node (node (node (lf 113260302041231) (lf 1843297) (lf 1080987068756918336) (lf 113260302041231)) (node (lf 123705863954577) (lf 1639378441399517228) (lf 122052099571720) (lf 123705863954577)) (node (lf 12953526425) (lf 141304224768237) (lf 122052099571732) (lf 12953526425)) (node (lf 12175328519692063621130) (lf 3391803) (lf 120959567364166) (lf 12175328519692063621130))) (node (node (lf 10330428900450345598996) (lf 123709958095008) (lf 1466376) (lf 10330428900450345598996)) (node (lf 12416589993) (lf 9372022478413690945710) (lf 140746078453772) (lf 12416589993)) (node (lf 16980123805) (lf 140203773386943) (lf 122056126218266) (lf 16980123805)) (node (lf 6375989263) (lf 3162463) (lf 1153049056546455632) (lf 6375989263))) (node (node (lf 51129505521685) (lf 108203214755541699262988326) (lf 120952453169160) (lf 51129505521685)) (node (lf 11745419407) (lf 9224480056518695862450) (lf 130849266335756) (lf 11745419407)) (node (lf 1581121) (lf 141304358969569) (lf 8191345248612301635616) (lf 1581121)) (node (lf 122609976631447) (lf 3449251) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 88521357582479) (lf 9150666052579048063144) (lf 10334978056) (lf 88521357582479)) (node (lf 1387172460663054386) (lf 141303956283625) (lf 84667764260884) (lf 1387172460663054386)) (node (lf 126458200178887) (lf 3293455) (lf 130849266335812) (lf 126458200178887)) (node (lf 12839492374438441861204) (lf 1144037460319125600) (lf 12839492374438441861204) (lf 12839492374438441861204))))))
set_option maxRecDepth 524288 in
private def p11141 : Prog := (q (q (ReplayFast.packedGroup 6 0x3aa106c331041918161468331054d177e0d783310a7f0a3415244c3850a0ac21f4c61306e20f9e1d9863a86db0db415d404b80960bb21d1c22d039908360fb80690419013603e804c83f304b406c80c4809b07e4032804c873b0a3409680c8872b070c0c0431d8ba20c9a187c28d0c090b1e14882c70bbd085e0df860a82cb01d40df822503d2085a00bc1bf002d02260f4808882b70c1c2108153028d04a61ce812881ef0b8c07b412b861e04aa0a7c15b060d0406185814f07260e5408083e907460f9c19c8165044a0c721bfc1c106fd066e03a853e809301240cd801687870cc415242e980b2130a022c2e90089085e1e182168233087c10e40e981d20464075463f83ee0aa22f4c1f700d217a231ec22d0c690c9e0df83268c7708bc0e645d380be174a1bfc01906fe0f0415943c387860e0400b463986e20bb203cc079009918de14686168c6b175c1764633844218c60da81cc8b2706dc0da85928c2b068c30a425f8166090e121825e8c5f06dc0e6462d825e0322305c1e90732089403a860a8beb095c1504203840617d41de462b86560a82314c5ab0c4f0f942c44625838e06020bfc1c502fd0f960ca84aa864f01dc1f2414581fa03ec0a242ff864e0bfa311c06b028d165e3108597032a15c2310c18b031e15e2104c06b065a08220a2c06b02de0cb40a2461f80d6082230ec24f03e50f161f483c4803706e400d42f785f20bdc15d418d832606342b8461b850a06dc1a445cf819e0a7a100c06305da1774100420f83d206d40cf42098412068c10740138b9e004a30cc28d0195175e2eb81cc8c2f04bc06542ed80c6003a14cc05b001d07660bb81d300c6003c1b7837306ea0d240ec83bb053205ea154c12f00a109f6183834102160b5c13e42a185420694154426b830e062c24d414d817209aa08dc1c70041023e0a6835502360bb40478164868b0c441a2460d801601dc0f7860d002d18560d582a28c27018400743b787020eda308c5d7001d183e0df8075003518361c083ae8c17085c0ed81808c13035400d45d983821762303c06d07c918160d782a2853b0a1414e45f783e2176a044c1bd0691011e0368127008d021e04380890229077e11285f683a3077c0e843dd837e01d400b42eb802e174400741ff844607fa025c3dd00950476175811c8c0708ec105428b85160a2416f42d3835e0b4a17ec03100ae0bf2169c2a3054e0ca41694601837e0f8215ec287038a0b0415e45ff84c6091a08ec11d04f9038e07183088bfb0c9416f45fb82ae0c5c1a343c9834206a41514109879204222f2c1c10bc917e606d83088bef07a410043a9875217d61bc800e8be703441844299853208120bfc26502fd17c61dc82008bcb000c2ec45d580c6004a025c1d302f500061c381eb009600041a4443583d600c402544338522071415ec26505790f96001801687c7033c008426184a2098412343e1800600621eac1c700450efe06a8006875b0a1406a82b28757071c00f43a780060dbc1bd80188743003421942fd801a10d212fc2f104bd05ee0bb817a85db0bb417e433985de0ce2023c00d008d012e006804a80930034024401b8016006a00bc00b002d003e004800e80270024009439f838a17921c0c3a10701067e1f1819e85ab0f9416a439b87ca0e7a1a4c3e106910e661f083be833f0eb40cf43498756067a084c39b021106ee1cc8108800f06ec00580068247048c1d3424585f209121a0c2f706810d1e17b834886870bdc1a1430585ea0c12181c2f506050c1e17b834684fb0bd4183426d85f209b2135c2f904d5079617d81e4821f09f408741f5804a071c2ea41ad838a06b20f9c1f503e504ce09982de87830f041ea45eb866a0aca1edc28505650b6603382d881bb0a4406e43d9818604520f9c1f305bd0bfe17f836a86e30f8c1b84315862a0d1216ac3d905a90e0e1ed83828bc707c42f1438d87420e320b4c169022a0c041b543d381a217aa1bcc3a106f10e2e1e9838a8bdf07c410e45ed81c617ae14880c68bd304bc027443380aa020c018843281bb037406341738b9e00420b4c16902e604522e7c5cf053d179e2e0822f0ab91796132818287230f041c845db835e176a041c00900ba003a03fc07f010604521e6c3c10799108617b815708410d1617b83448bc708dc10543af875e067a2ebc37907420eda1f5c2f50bad04ae07c812a87d30fac1f445e185ea048c182443583de01dc024443380920f7e1c3836e87bb0de41d083a8873b0fac1ce43d780b613f201fc03f01ed0e9e17a827d06090e5e17a83a686db056c15e410186da0e5a07bc0f702010e9617b83110681023e1d283df07b9022e0458113011d0f261eb83c8870b0bd4175811d060900fe01f8385072b0f941ca4421862e0d121d3c2e5060904a6187812886130a3406341d7839e075a16cc1f70099043e17a82e70611011617a85e080830114087804082e3108421983510869059e0b88167022907661ed83a683ab075416c81d88613048c18445e1824a0c22122c0b9048a09aa1c7c0e906e20f8c1c745df81ba0af22eec37507770f4c1dd45db851a06b22ecc0d50031004600480108baf0b941834019801600622eac0db0041174e01e8098800f001c00c45d186de0dee1f0837a870f0f841c3438987120f8c1be45cf879a0f041bb412981f204a207fc0f701fd) (q (ReplayFast.packedGroup 6 0x92e32a8486849306642894097812e011c04381678332161a04bc195008d021e0238097090e11dc0a2845d038e0bec0db828501060ddc1b8818103060f041d9825d04ce18c40e6821b09860ab410f80d106660f5401d843f020612bc0b38086812f011c2cb81950a1a025c265424380be133204bc03d038e0bec0db8285010601741bb837506e20f041c583b30c62073410d821f0306097413384c3055a034419983d500da025c0af84470b1a1614043c2cf010e0da2023c49b09ae165c28d805d01060dbc1c381a10a72036c0188046820b041412c80b08473095430e4235831e1884242418f830e063c2434231845e18d2044c1af0111072e0e585f6843b01540078371076618c210dc233039903d616680f481130cc4044420b845e17320f9c2310b61014602880b083db07dc03582a883cf01c427740d981b20e720ebc31f05bd06f619881af054d03d60b680f4834b01a431f41a181b6196a0c4c2cf0311067e06d83d4810f0c04043418982da03ca0bac16d0311013e027802502ea046c0a2418981820b3c07a417581b6013a0abc5ad02930654256414584d6041e2cb848e8207169c0ca84a681e300940b580db01e103ee07d81030312123a081c4a901f7065c0c585a0809f013c0c9864c809f037402784a9009e0654327406587760812027c04f0936013c032800902ee061c23681b901f611dc257863d094903ee2478441095a0a140ab816b00d607e407d84af094e089c31783b50762194c1e0847f01de10d207dc0fb0386060c0c0826703ba078c08a81030c92052412c832305bd03be068865a809f07b40ca80090b5a146c0e0804f0b4a07640f581e90a7201342d3404f832a01942d785ad03da0704142851b0b2e000c060816b001205dc02780f101a20f841bf837d06660cd41b8819f0b4e003c0f381c3046e015c10e807d0a71013e0ca85ad050a0194225851b089e165c0f68003018205ac0bb80ef020e08dc04f85a7009e09c429c410780d6055c083824904b207cc0a283190c3e082c0eb81a1030103be0ca83cb079e0dec1bc81bd001e03bc02b865b0a71041e06080b1023a041c14081f301de069409c80c482af09440ab41698272032a0abc263051d035e0f18184817702ec06b80f0828b0a1414d40518272014207dc0fb01fa050a032c14500ca193a01cc0ab007202a20a2c0650cad02062d281d30a35019603280dd059e05d4060808101e501960ab800901ba0514032849d094211d40e081d903d607a423e804d093d019616781b900120754252847703a6018c0ec840903d6019423f414582ae11b2040c0d901ae08ec17f806b065a08240a2836b06ce051c17a85fb02d2075c0f885e30102068410d415782ae07b41678175018203740ca85a5037a0df431c851a83db065427d4157859e05d411d82ff065a0824311836702ae0c5c2cb80dd03ae0e541a341bd832a16b40e083e101a203ca0bcc1c504ca0b1a07fc2ef05e20ab2044c1f700d2082a01ac0350ad602160ca8482806b02142d580850ca20e6c0678035010a00240bb849b0b5a0044142837706de065c1e68391078216a42e783d1038e060c07f85a7037a022429c865f0b4903fe12e83190572034407582af02be0ccc1a885af04720d9c069c27906c900d6042839b0aa216ac1e8864f093600bc0e383ab02360e7c03680d10b5a00d428d40858cae09bc07f839b02ee06540c386610c52033c04284ad01a6129c0db81c7030609740f6408587c60dc41b7800902ee072c04284ad01a60f540db861b01a2079c08c40ff8736195c31480ff0202071c0c1825d07c606541bb83c1095a130c068802f023504060c38195091d03fe1378187032a198a023c3d5008e031201ac3e306ee0f34067829d049a0e4407480eb050a173c1ba838b06e60e0c1e0803d00ba02640bc8183006a097407f8101055d069603580c7034a082a009c0630636004a0f6c285001200441bb836f06e20f0430d83b3055a08440e641b386720f1411a40d387c60dc41d9837707820f341b780cf087a10ec00481770366125c0e682850c360a7414f830d049a092c3328491042207b41ed82ad05aa034c1e382428ccb079c0e580850232034415c438f871e0f8a261c1b7098501ee03d804e8ca30f441cf864e837b06f432842b983960214011404f8c2e04bc03281ab009d0ade15b82b904fd198e2548661873e123a32fc07b05b1197601e851a82a7054c18345f186660afa246c2290bcd0bee0e382fa87b3065421f43d18b2e09ac24642b383d2089402f81d30be102f605e83d882330a141d983d10c5e0acc19981188cb704bc062439b8cb2135a0ddc39b0375077e02f81d303bd194600686508cb3065422e4657832a19560c984a88347068c0d582a485f70be417d8184836706dc0d984968acb088411685648c8306843204653836a19460f783488c9f16a4326c1970935192e16585f48c9302fc306464783d607a429d45cd845208cc2e64631845218c2302c1af0c0919161d986328c87175c007460d820602c203fc07f003d17ae0d7833100d6178a21ac1bd0bd50b861248319054104061a7810084e306fc3064001801a00020adc3a502b5023e170808e84bf09c412f420984760822149c05908690a3e149824684c30a3c130412385ce048a320c1a905490f0e0d783c28c77070c2fb460b82c6) (ReplayFast.packedGroup 6 0xd2c05d823d016f0394217815f074a09f418a407b816e177c05d80ad044e06d4273807b021503b6183814f073902b61a580ac81cb10bc0a9841e802f005c00840b7817616b2058c23d085d02b607680bb015a0e9401486190612055405b80e5021a04dc058820b0bbe186431b813b021d02c630c839704ae04e405840ed81da09ac05640ed81da05f2087c28907e103b605d80ad074a05ac184828d02d2043c10580ed058e02c2087c32f058e0aa2085c64300ae149c02d850481c708b4113858e815b17d405640d9860e0d0408582d7060902b60d186410bb60a8412d80bb015a0364090815304f208f4014824302f90366150825b060609e411e831502f902b6150825b04a602ec0b580d9060e02b40798303029a05c413985c8817b095c08a80bd0c1902ee07180bb021e0be208cc1a7059d035e0e180d681e306dc08c40c3830a0b4a05fc259063d002e00582fc8177061406e802904c2095c160829704ce0a1c2fa81bd058618541e482f7061a03c40618185017e0b0413a82970176099c0ea81d1017a0cfc10585a2818704741f580c3016103c60c282c104ae02ec05f82c301ba00a40f0815901e2082a0f0c185058217d412b82c30792081c13d81e0840f0b04143828a83c3061416082570bea0c3c058402b80560fe20c6c1870a99061605f80bb031a03ec2b741598b3a12640ca8576817f0a8c17c8259038a0994192831105820a1c1b682f704ae091c05f80d7017a09fc172815905bd02fe16081c5050e09941b6832505ee095c15e8247068a02fc152835d056e081c05e81e103090be615182c10be907ce194853e810f021c17c82ff03e615520f3c05903ce13c211ac42b046a10b2186c28705ee0a84197830c821f04dc30c4087821e021c2ac42ff8456088c2a942f984660bfc113855e85530e142f080b082fb05f42df84a3032e1602144c2a9098a015c2834235869a10ba105c3f708020d4c202417d82fa16540ca84b4840f0dac19d85fc835313640d484da82fb06640c9848a821f082c17c408d8bce0884144401f811a007a07ac0f5021e0d8a025c1d302fa012a0c6c18d01f615ca0bec2e1040d016603a8058817708d405d817d01f502ee19080ba8353088c27040bb831e16940d480bb050e063c184861701a2001c1be8371053214e20d4c18f01c613ea078c4210c3102fe1ad83448177063c26b407f82d6036c07880bb018e02fc0d4807e841b06bc106433984ae1812135c26b061f04e430c408984760222161c2c30c5508e611c830e841f083c32243278c6e015a189c03508d908e611c85da830f061c2a7412d845a190a064c12d01c2032217cc2ff0ac1061e0c3854485170a2c192407780ee06fc02d82ea83fb07ac1d0409d8c220272004c00903fa186a171c16f06d50a9e1538187032a1242153c59b0316127a128c2510bfd086e0d782a6813b06dc10d402d806a00b202cc0770a59008e17180588043008404e802285c70c4c1eb850e810302042bc42c784ae0a8e0cf812984ee15e208bc0cf01aa0e3a01fc2a3010500ce08b803305c600fa091c123054103de09480f68427084c02b82c681ef045c07b412982520e4a05cc2f901720452192c28705820aea18ac42b085a0d5420f4057862a015c23f43238bae0f8a190c28705820f0a18ac31500ae14e218fc28d0bb608e40de431787c617442ec431580ae0654298431380ae018c29e42c78a46016c28041ff83d20c6c0ff40df81be0c2214ec3df05250a56067829d079e0de41f1409986e20262098c2210c69032e14a8131019505660ee8184811b056404641fd83fa0b1a186c32105bd06ce1a781b2854b0d641a2412182420c1212ac255074a0a92185c1b7074505960ed816485fb0a140e083ae802f174400b40fd81b603f2174c3a700210936126844a84870fec1fe834d07fd089611284c7048612e202cc4c1099a016425c4225844a143c02e8546844b0184031850880bf089402f42a98552016c02c84be855313ac02b852880ab157c27480550a81084e25e82e909c506ce185821302a206ca144c30d0ab509e614482788503067c2be8277833e193a13ac257050109ce13a827304ee104a13ac43104ea10520efc1e90442093a04cc1b907cd017e0ef805f077a0e3404c416580060592151c5d107b90a2e1b6834484ab0c4c1a0424f83a608020ebc2c903ad02de05b80e483af075c145832504aa0a820ebc2a3054a095412781d684c7186c131424b85fa0e2419341d9801207a40df81d882e3092c0b882a908490ae61ee83b70c610abe08d82b9005d092e19982ae833f067c125430d8126123217fc22f0ac90bd60e083ac848f094c12341058186041216ac2cd0c5509a60688432848f09a412342a7859a0ca40d182a6859f0aec1b68314858f0a142e7411f83821822053c0a70152047c02142af82e20abc154c35305510abe1a6842285530d5421b417b875205ea153c3290c050a7e01a8028853705dc00481eb06920a3e1b7829885130a242e182210b5d0a2611182270b4909e62e385a7045a1702123c289048d05660108159003d005e001801681fb03f40624271838e060a137c1b907c109ae06082570161099e12c845084c70ec4317425981fa1862126c3d9088d050606082570c960504058419f832a059a04bc06d033d021e2db82250b79011e0238087012e))) (q (ReplayFast.packedGroup 6 0x4202ac18f0c7615c2029c4f30b06132c0c785890a1a15c406080cb03f2014c0f68585049614c2029c003036e07c411b81c3009a015c00782eb06e201b407885ef01a206241a1405180ba027201cc377078200e426140458bf6056c1958146800300042b4401986f60e6400c821501a217c2021c465008e115a01dc479026212ca01bc1cd07660dc414c847e8003132c00080dd006e00ec021850c8077145c01d84f6806f0004117818f01ba17e40d080370086011c28a40378a2e15d404b80368003132c2438001008a06dc0fd8051044a14240138055025a05d42a5405182d60184060806509da01c414c800f09fa014c30b812f028e050c0d580af00a101c61b7837106f60ecc137830b01a2062428c406580c20bb41b883b306160dbc1bd80c109e609bc06881890b1901861248055836e018c176836f06f6066427a826f01a2031c32d80c5050601cc2994001808a06dc0c781fb0342036c01180c7018a0a0c093805500020a3a02ac52f03ea14b2022c18f01ba152424485170aea018c17681f506de13dc1bd81b904de0344063865b018a0a0c0398534808706dc118403b81320bb201bc2ed06ea0e2c0fe85d308f500ae1a582c5001500a61bb806106dd004e031831b0baa004c1ba819d00c9007e142829a802306bc0f9858c80170044005801d810a15a2008c56b0017002c2c4800b0996012c0058011005200dc0178043038e0eac00e801f0076189200ec04b00160044014801d0055010e0da818704520c8a00ec0cf003a00da01cc25d04e100de02a84c708b200dc25b4029801600ac014858d065a08ec0b783670bda17ec31140298022002c015804b0052010c01c848b09a214dc27c831d07c500e6035823b065a05bc054803906ce05740484043805206d4021848b09a213e41f1836f06f6181c2f4404383ee01ac03c823b02de01c402280ab0602010a030c39107820dec002402d85f6111200ec65b0bd200741fa40118af2002e314804b001600440168658806f000c15c402d836a0c8c0ca809a8023002c14f8011006e06542344011853e0184015400b8b56012c0058035005a00440d2802a8023022c0f383f2801716bc01a84fb009600ac13b829f09ae08ec067801106de0dec24d800b0c020344043400b80060a1400580d506fe08441fc40878b2e10cc2d6402b805618a202dc18f0ae1002e0bb800b0bc900ae02d804b0056027c0da818f01420c8a02dc579028a00ae02d81b10096028c01a829f010e00ac0ca845e805700ac31983b107320fb40bb820f050608840da8093033e02341fc81e9038a09940d682bb02320ccc1b0835b06be08641fb8403011e1002043c1b5032a021c19140a38996012c02d8583036a0884191405b8252012c05184d707c60ddc1b7839107820dec24d84fb00b606fc13483e0814700d42bc40a18442167a04fc18f09a9026e1148480811b138c2738285041d021e11084a4808b08ec035816f00e2082402280aa80e7049c000407184760cb41714055819e0152030c23b00d605bc196803901560dac092804280b7112422684fb000a16b202ac02f07e9012e0818584805708fc046802a800b033c14280d503820a5408b85d905ea0efc08f80e9056202cc12f800502a2042201bc0cf07e9002e1c0800a8067177c02d805509b600cc2aa80370ada058c05d85bb0af60d2c04382410b62039420f80610c260cdc2058375027e04f409a838b009610b420c841d01ee026a02ac5df006600dc02a834b048208cc03840378bbe18dc01b404b80c2184c2ee804a80ab00cc02d855c806f02ec019805b006e0d2c120808700aa16c426d864700c201cc1a580bb02a6102c09f82a1046a0b9c0a0812080e702ec04f8061083e0d4410140558b8a01cc02a819508c1015604e806100a901ce267858f00c2027201bc34b010e13242b185550abe14b40db803680b7177c02d807300660d2c12080a3017602940508335045603b421740a1845602ec2da81e90142137a052c22b0696159c2bf8163066a0392051c03306960904039822b00b602ec04f83350b6a15fc26f81e9066a08ac050c24f0a41027e1a580e5085e057c1d2814f062a048c07940738066016c2a84071805e0fe202dc5df00b600cc1a580bb0482089c1a584e7066a02da02dc5df044e00cc1a580bb0482016c19a842f01ca0c1c2fd815306820e940a781130222052c0ae841d062a0b7416d842d082e103c07c80d9013e0f540c381e504da05840398071084e10a409582f3016a06ea04fc2270c9600aa02dc0330176016c03dc0bb0291016e2a485910c66018430840338bbe18dc019805b0a7616c426d8619024e0a6414e851e80b700cc27280330176016c03d834b04f206dc31786430766015c1b885250532140a03dc0bb0b96150c11681eb049e14aa02dc59301c6163c31a8510806f016c32140338bbe027c019807b015a0d2c0d48335006d027e03d8033015a18dc19a834b0176027c14680c9060e1864052840d01460282052c0570a39027e19a834b0176088c14680c9060e10bc04f840d00b6015c27f40a3826a04ec2128357086d0286217809f8142101201bc0bb051a032418380b080670d2c05d810b035e0954085807b044e0cd42178093080a029404f80a301421044203840d006e0cc419a834b086e05c408e80330835042e03d8227066a) (q (ReplayFast.packedGroup 6 0x414b803500d1000631480290002181412b804305020644138810680030a8c03486290012012c00e81e900020154031820100ca0b2413c4009839600a4151801d049a01f4146861906120384093805505da0dbc2cb83870c4a09c4128829303ba078c05c8085020a04ca002c0bb00d218a402a8277005200340028015009e0a7c00d818b020e099406b8017003a000400980090089005e027801b07c60dbc1c3837b000608dc00f8057010a00c4024806d00d6029a00ac029001a005401380110082021c0c5810702f2006c06783ee8027033c0094005802e00a40018019000a019c03081bf01ba01dc02d803b019e01bc17440058032005c0148005009e008c03c804d0072074c067802b002601d2011c1d90039006602f804b002e00a404481970046000c0c5801d01ce00ac0e9829103d200bc03f81c504ca05fc11181ff03b600641dc40058096005c014818b005a00140bf801d02ca0042016c19701f600dc03d81c500e100160c6802d007a001200bc0550052065c1408029001a00fc02c804b019e092c00b806d05b2021202cc029001a00fc073802b07c60ddc1c880cf00b201cc03a860b054e03440e282650101016601f83e306de0dec06780170c02034402c403f807e013c00d403f8006004401f804a81030a440668081057d022606e801a80df0344148862c80b30a44316806f00b101c610b82b2807301c40cb803880130a44004408181021082037c06f033500660df8018810302ec015402581fa009202cc05900e500060008080810f000432e4085800214e203fc00109c101f6000844e80f700042d94079800216c203ac0010b7901ce000855480e300042bd4069800215e2033c0010a3d0186000851c80bf000425d405b8002142a02ac0010a35014600085ac809b00042b64045800216ba01dc00109fd00e600085b8806f00042ab402f8002134a016c0010b3100a6000849a8047000426e4021800213ea00fc23703e2019c03c807d014d007600085a4803700042b5401180021542006c00109ad002e03782ea800b01d402f4001800a121c0cc80050b0e001402d8005099600340028001001600441f1836f06f6162c27983d304dd00461f1836f06f61794279400b80160014008400b80160014000800d01ce00bc08d80d1099600e41f1400b800a132c0068285036e0aac0e3800500020a5c07383e3019e0c8c0b983770072087c18c83c101a209c4157802104ba0ab4199834f0016034c1684011873e162a006c18f0022003424740118b2e00360068005090d00360cf8005000200342c484cb067202ec2c580030bb200441be400d873e099c313800509e6001426582fb038e02fc00e800500360014006401d800a13cc0e1828d05f6032406f818103c602f200dc3b300230dc40078637004500362c5862f000a160c110804a800b064c1408005073e0512004c1c900c100160ca84ad0cb2006c00480e7006a065400281b7006e033c14283e306460ddc1b7839107820dec07f846d01aa00a408f80eb012a10e2004c18f032a001400d801d001a125422d8187008e064c013849302ea00b2002c07f000a065422e81fb012606dc0048011019e0a141f1832302e60ddc1b783c106f60bd40d9811e8023006c25540098036039c1894005832a1174004801b00fe039c0ca8035036e05dc23680d5000a006c258804d0075002603f801b036e039c01a8195003e196406a81b702ee00dc002c3e306460ddc1b783cd07220f041bd80090022110c002403780360f9200fc45308e211bc00f846a805b11cc02884988037040405d8195095a00b400d8195090218ec31b8086805b065422e81b70036065424083e90949006e03d801b0c0a095c13b401b8cb2006c0db8195009a1294016822d006d00b60ca8277095e0cac16485f480370654038401185de0bc415a400d80fe007402a800102ee09340458089008a00b400884530326118c0bc845708c201d4114800d08ce18bc1d8837b01de006a016c069004e02340164069808a18a4042839f04ed01160478027090202ec039808702da01a4022408f85f6120431281af04ee01cc04381d7039e0832008c0150021022e03f801d00aa0004044863b01ba022a046c17904ed022e045802708ba00b613b848102ea00b402e8476811712ac042c08502ad022603f80550002196413b8481094a08bc309837107660e7c3178156808b011419582cd01ea0b5203fc01d00aa0004045808900fe1172044c08d011217ac039408d8cb20134038c0710949022e00e80550002022c32c807f00d617ac10d80728117007402a80010116196402784aa8117007402a8001094a117423f847704ee084c0f581d305960192006c45508ae119c2308465001a07bc1148262810f1174253821d08fd0216023848080230374008402d805a055a039c27700e612ba03fc04f0c5101ce165803280e3040c0ef847680cb003c1ba83bb02f60b841024061867a0b1415d4053835e014a02ac195000300042b44043851a0c2412280c2800300042434025804a01fa016c481013a12ba008c4530086119a000c0dd00020934008819f00b6162c2c18055031e00b40e382cb0471015602a8589008e151202ac1f500b5014e19482cd0a7d0046008858b02ce009c265854502ea1434028858c8023067c000858b0b06014c16580550066) (ReplayFast.packedGroup 3 0x85ed00060082000c0010007003402a80050012004402881c101060ddc1b783c106f6003c314800701a2000c005865b0109000e0018028800f001402882850382001c30781070096070c0c1825d0561003e004801101060dbc1bd800500a207042f983e10051002e02e800a80130a8c01480130012006c00a85968013002401480030bb20c5c1be862906e20c9c007401580d2013c31482cb00a618ec0198044802701a400481c100520074176836f06f617941f0801b01a2013c18486288013001402840018042000402880090022004c0238628802717e40004009800201f40124001801a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11141 : (runProg 5 (evenMask 217) (s11141,get4 s11141 0) p11141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h66 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11141 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2351 u38 38),(R (R Z4898 u8 8) u56 56),(R u1 Z16 1)⟩,⟨Z757,(R Z2699 u100 100),(R (R (R Z6786 u44 44) u68 68) u108 108),Z757⟩,⟨(R Z1330 u30 30),Z3096,(R (R (R Z7181 u44 44) u74 74) u108 108),(R Z1330 u30 30)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3390,(R (R Z7747 u98 98) u104 104),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2437,(R Z5747 u56 56),(R (R Z349 u67 67) u69 69)⟩,⟨Z818,(R Z2801 u86 86),(R (R Z6861 u68 68) u104 104),Z818⟩,⟨(R u91 Z1427 91),(R u94 Z3193 94),(R (R Z7270 u74 74) u104 104),(R u91 Z1427 91)⟩,⟨(R u101 Z1889 101),Z3613,(R (R Z7778 u44 44) u108 108),(R u101 Z1889 101)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R Z2485 u104 104),(R (R (R Z6004 u44 44) u68 68) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u82 Z1028 82),Z2886,(R (R Z6922 u70 70) u98 98),(R u82 Z1028 82)⟩,⟨(R u94 Z1545 94),Z3258,Z7383,(R u94 Z1545 94)⟩,⟨(R u37 Z1974 37),Z3756,(R (R Z7818 u44 44) u108 108),(R u37 Z1974 37)⟩⟩,⟨⟨Z686,Z2621,(R (R Z6726 u68 68) u70 70),Z686⟩,⟨(R u85 Z1188 85),(R u57 Z2947 57),(R (R Z7015 u70 70) u104 104),(R u85 Z1188 85)⟩,⟨Z1625,Z3300,Z7478,Z1625⟩,⟨Z2211,Z3866,Z2211,Z2211⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z2378,(R Z5161 u56 56),(R u37 (R u1 Z201 1) 37)⟩,⟨Z770,(R u101 Z2732 101),(R (R Z6846 u68 68) u98 98),Z770⟩,⟨(R u27 Z1377 27),(R Z3102 u108 108),(R (R Z7192 u74 74) u98 98),(R u27 Z1377 27)⟩,⟨(R u36 Z1821 36),Z3443,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u36 Z1821 36)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),Z2444,(R Z5843 u56 56),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,⟨Z827,(R Z2805 u86 86),(R (R (R Z6865 u44 44) u68 68) u108 108),Z827⟩,⟨(R (R Z1469 u21 21) u30 30),Z3198,(R Z7282 u74 74),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u101 Z1896 101),Z3641,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u101 Z1896 101)⟩⟩,⟨⟨Z640,Z2541,(R (R (R Z6601 u44 44) u104 104) u108 108),Z640⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2896,(R Z6941 u70 70),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z3263,(R Z7451 u98 98),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u101 Z1998 101),Z3789,(R (R Z7829 u44 44) u108 108),(R u101 Z1998 101)⟩⟩,⟨⟨(R u94 Z707 94),Z2632,(R (R Z6730 u68 68) u70 70),(R u94 Z707 94)⟩,⟨(R (R Z1224 u8 8) u56 56),(R u121 Z2975 121),(R Z7022 u70 70),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1642,Z3315,(R (R (R Z7645 u44 44) u98 98) u108 108),Z1642⟩,⟨(R u37 Z2278 37),Z3880,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z2385,(R Z5309 u56 56),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z776,(R u101 (R u85 Z2742 85) 101),(R Z6851 u68 68),Z776⟩,⟨(R u91 Z1387 91),(R u121 Z3132 121),(R (R Z7252 u74 74) u98 98),(R u91 Z1387 91)⟩,⟨(R u36 Z1828 36),Z3550,(R Z7757 u98 98),(R u36 Z1828 36)⟩⟩,⟨⟨(R u1 Z411 1),Z2451,(R Z5863 u56 56),(R u1 Z411 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z2829 u56 56),(R Z6871 u68 68),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R u94 Z3204 94),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z3689,(R Z7803 u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u82 Z2571 82),(R (R Z6642 u44 44) u108 108),(R (R Z669 u69 69) u73 73)⟩,⟨Z1148,(R Z2909 u104 104),(R (R Z7000 u70 70) u98 98),Z1148⟩,⟨(R u27 Z1572 27),Z3268,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u27 Z1572 27)⟩,⟨(R (R Z2112 u73 73) u97 97),Z3820,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨Z728,Z2651,(R Z6745 u68 68),Z728⟩,⟨(R Z1248 u86 86),(R u57 (R u27 Z3014 27) 57),(R Z7074 u104 104),(R Z1248 u86 86)⟩,⟨Z1650,Z3373,(R (R (R Z7734 u44 44) u98 98) u108 108),Z1650⟩,⟨(R u101 Z2304 101),(R (R Z4764 u8 8) u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z2406,(R Z5634 u56 56),(R Z323 u8 8)⟩,⟨(R Z799 u8 8),Z2758,(R Z6855 u68 68),(R Z799 u8 8)⟩,⟨(R u27 Z1399 27),Z3158,(R (R Z7256 u74 74) u98 98),(R u27 Z1399 27)⟩,⟨(R u36 Z1837 36),Z3574,(R Z7770 u104 104),(R u36 Z1837 36)⟩⟩,⟨⟨(R u91 Z544 91),Z2471,(R Z5969 u68 68),(R u91 Z544 91)⟩,⟨(R u91 Z980 91),Z2850,(R (R (R Z6907 u70 70) u74 74) u98 98),(R u91 Z980 91)⟩,⟨(R u94 Z1533 94),Z3234,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u94 Z1533 94)⟩,⟨(R u37 Z1962 37),Z3742,(R Z7808 u104 104),(R u37 Z1962 37)⟩⟩,⟨⟨Z678,(R u82 Z2582 82),(R (R (R Z6721 u68 68) u70 70) u98 98),Z678⟩,⟨(R u85 Z1176 85),(R u121 Z2933 121),(R (R Z7010 u70 70) u104 104),(R u85 Z1176 85)⟩,⟨(R u91 Z1596 91),Z3291,(R Z7467 u104 104),(R u91 Z1596 91)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z3835,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩⟩,⟨⟨Z751,Z2678,(R (R Z6761 u68 68) u74 74),Z751⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 (R u91 Z3040 91) 121),(R Z7136 u98 98),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u36 Z1726 36),Z3380,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u36 Z1726 36)⟩,⟨(R u101 Z2317 101),(R (R Z4885 u8 8) u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z2353 u38 38),(R (R Z4899 u8 8) u56 56),(R u1 Z89 1)⟩,⟨Z758,Z2700,(R (R (R Z6822 u44 44) u68 68) u108 108),Z758⟩,⟨(R u94 (R u82 Z1344 82) 94),(R Z3099 u108 108),(R Z7183 u74 74),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3415,(R (R (R Z7748 u44 44) u98 98) u108 108),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2438,(R Z5748 u56 56),(R (R Z352 u67 67) u69 69)⟩,⟨Z821,(R Z2802 u86 86),(R (R Z6862 u68 68) u104 104),Z821⟩,⟨(R u91 Z1429 91),(R u94 Z3194 94),(R (R (R Z7272 u44 44) u74 74) u108 108),(R u91 Z1429 91)⟩,⟨(R u101 Z1891 101),Z3615,(R (R Z7781 u44 44) u108 108),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R u57 Z2490 57),(R Z6005 u68 68),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u82 Z1030 82),Z2887,(R (R (R Z6925 u44 44) u70 70) u108 108),(R u82 Z1030 82)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z3259,Z7390,(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u101 Z1995 101),Z3757,(R (R Z7822 u44 44) u108 108),(R u101 Z1995 101)⟩⟩,⟨⟨Z689,Z2623,(R (R Z6727 u68 68) u70 70),Z689⟩,⟨(R u85 Z1190 85),(R u57 Z2953 57),(R (R (R Z7016 u44 44) u70 70) u108 108),(R u85 Z1190 85)⟩,⟨Z1626,Z3312,Z7481,Z1626⟩,⟨Z2214,Z3868,Z2214,Z2214⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z2379,(R Z5174 u56 56),(R u37 (R u1 Z207 1) 37)⟩,⟨Z772,(R u101 Z2734 101),(R (R Z6847 u68 68) u98 98),Z772⟩,⟨(R u91 Z1379 91),(R u57 Z3106 57),(R (R Z7230 u74 74) u104 104),(R u91 Z1379 91)⟩,⟨(R u36 Z1822 36),Z3472,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u36 Z1822 36)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z2445,(R Z5847 u56 56),(R (R Z403 u70 70) u104 104)⟩,⟨Z829,Z2806,(R (R (R Z6866 u44 44) u68 68) u108 108),Z829⟩,⟨(R Z1470 u30 30),(R u94 Z3199 94),(R Z7285 u74 74),(R Z1470 u30 30)⟩,⟨(R u101 Z1901 101),Z3661,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u101 Z1901 101)⟩⟩,⟨⟨Z643,Z2547,(R (R (R Z6602 u44 44) u104 104) u108 108),Z643⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z2898,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨Z1553,Z3264,(R Z7452 u98 98),Z1553⟩,⟨(R u101 Z1999 101),Z3810,Z7835,(R u101 Z1999 101)⟩⟩,⟨⟨(R u94 Z713 94),Z2642,(R Z6732 u68 68),(R u94 Z713 94)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u121 Z2976 121),(R Z7026 u70 70),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u94 Z1646 94),Z3316,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u94 Z1646 94)⟩,⟨(R u37 Z2285 37),Z3881,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z2392,(R Z5408 u56 56),(R (R Z272 u2 2) u38 38)⟩,⟨Z777,(R u101 (R u85 Z2745 85) 101),(R Z6852 u68 68),Z777⟩,⟨(R u91 Z1388 91),(R u121 Z3142 121),(R (R Z7253 u74 74) u98 98),(R u91 Z1388 91)⟩,⟨(R u36 Z1830 36),Z3563,(R Z7761 u98 98),(R u36 Z1830 36)⟩⟩,⟨⟨Z471,Z2455,(R Z5869 u56 56),Z471⟩,⟨(R u27 Z945 27),(R Z2830 u56 56),(R Z6875 u68 68),(R u27 Z945 27)⟩,⟨(R u85 Z1493 85),Z3211,(R Z7358 u98 98),(R u85 Z1493 85)⟩,⟨(R u37 Z1959 37),Z3690,(R Z7804 u104 104),(R u37 Z1959 37)⟩⟩,⟨⟨Z671,(R u82 Z2574 82),(R (R Z6713 u68 68) u70 70),Z671⟩,⟨Z1155,(R Z2910 u104 104),(R (R Z7001 u70 70) u104 104),Z1155⟩,⟨(R u91 Z1586 91),Z3271,(R Z7462 u104 104),(R u91 Z1586 91)⟩,⟨Z2135,Z3823,Z2135,Z2135⟩⟩,⟨⟨Z731,(R u36 Z2655 36),(R (R Z6755 u68 68) u74 74),Z731⟩,⟨(R Z1249 u86 86),(R u57 (R u27 Z3015 27) 57),(R (R (R Z7130 u44 44) u98 98) u108 108),(R Z1249 u86 86)⟩,⟨Z1651,Z3375,(R Z7737 u98 98),Z1651⟩,⟨(R u101 Z2307 101),(R (R Z4780 u8 8) u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z2430,(R Z5649 u56 56),(R Z324 u8 8)⟩,⟨(R Z803 u8 8),(R (R Z2774 u38 38) u56 56),(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108),(R Z803 u8 8)⟩,⟨(R u27 Z1401 27),Z3172,(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R u27 Z1401 27)⟩,⟨(R u37 Z1879 37),Z3577,(R Z7771 u104 104),(R u37 Z1879 37)⟩⟩,⟨⟨(R u91 Z557 91),Z2477,(R Z5993 u68 68),(R u91 Z557 91)⟩,⟨(R u82 Z1016 82),Z2853,(R (R (R Z6909 u70 70) u74 74) u104 104),(R u82 Z1016 82)⟩,⟨(R u94 Z1536 94),Z3239,(R Z7372 u104 104),(R u94 Z1536 94)⟩,⟨(R u37 Z1971 37),Z3746,(R Z7810 u104 104),(R u37 Z1971 37)⟩⟩,⟨⟨Z680,(R u82 Z2585 82),(R (R Z6722 u68 68) u70 70),Z680⟩,⟨(R u85 Z1177 85),(R u121 Z2939 121),(R (R Z7011 u70 70) u104 104),(R u85 Z1177 85)⟩,⟨(R u91 Z1597 91),Z3293,(R (R Z7468 u44 44) u108 108),(R u91 Z1597 91)⟩,⟨Z2170,Z3854,Z2170,Z2170⟩⟩,⟨⟨Z752,Z2682,(R (R Z6769 u68 68) u98 98),Z752⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z3041 91) 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1737 u2 2) u38 38),Z3382,(R (R Z7743 u98 98) u104 104),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2329,(R Z4886 u8 8),Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z2354 u38 38),(R (R Z4900 u8 8) u56 56),(R u1 Z99 1)⟩,⟨Z759,(R u37 Z2703 37),(R (R (R Z6840 u68 68) u98 98) u104 104),Z759⟩,⟨(R u82 Z1348 82),Z3100,(R Z7186 u74 74),(R u82 Z1348 82)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3433,(R (R (R Z7749 u44 44) u98 98) u108 108),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z387,Z2439,(R Z5749 u56 56),Z387⟩,⟨Z823,(R Z2803 u86 86),(R (R (R Z6863 u44 44) u68 68) u108 108),Z823⟩,⟨(R u91 Z1430 91),Z3195,(R Z7278 u74 74),(R u91 Z1430 91)⟩,⟨(R u101 Z1892 101),Z3616,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R u121 Z2516 121),(R Z6536 u98 98),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z2890,(R Z6931 u70 70),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u94 Z1549 94),Z3260,(R (R (R Z7446 u44 44) u98 98) u108 108),(R u94 Z1549 94)⟩,⟨(R u101 Z1996 101),Z3758,(R (R Z7825 u44 44) u108 108),(R u101 Z1996 101)⟩⟩,⟨⟨(R u94 Z700 94),Z2626,(R (R Z6728 u68 68) u70 70),(R u94 Z700 94)⟩,⟨Z1199,(R u121 Z2973 121),(R (R (R Z7017 u44 44) u70 70) u108 108),Z1199⟩,⟨(R Z1629 u30 30),Z3313,Z7482,(R Z1629 u30 30)⟩,⟨Z2222,Z3875,Z2222,Z2222⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z2380,(R Z5189 u56 56),(R u37 (R u1 Z212 1) 37)⟩,⟨Z773,(R u101 (R u85 Z2736 85) 101),(R (R Z6848 u68 68) u104 104),Z773⟩,⟨(R u91 Z1380 91),(R u57 Z3111 57),(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108),(R u91 Z1380 91)⟩,⟨(R u36 Z1824 36),Z3475,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u36 Z1824 36)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z2449,(R Z5848 u56 56),(R (R Z404 u68 68) u104 104)⟩,⟨(R u82 (R u66 Z925 66) 82),(R Z2827 u56 56),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u82 (R u66 Z925 66) 82)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R u94 Z3200 94),(R (R Z7300 u44 44) u108 108),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3663,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2558,(R (R (R Z6603 u44 44) u104 104) u108 108),(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z2900,(R (R Z6995 u70 70) u98 98),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u27 Z1559 27),Z3265,(R Z7453 u104 104),(R u27 Z1559 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z3816,Z7836,(R (R (R Z2035 u8 8) u38 38) u56 56)⟩⟩,⟨⟨Z724,Z2646,(R (R (R Z6741 u44 44) u68 68) u108 108),Z724⟩,⟨Z1233,(R u57 (R u27 Z3003 27) 57),(R (R Z7043 u74 74) u98 98),Z1233⟩,⟨(R u94 Z1647 94),Z3339,(R Z7662 u104 104),(R u94 Z1647 94)⟩,⟨(R u37 Z2287 37),(R (R Z4033 u8 8) u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩⟩,⟨⟨⟨Z300,Z2403,(R Z5412 u56 56),Z300⟩,⟨Z787,(R u101 (R u85 Z2746 85) 101),(R Z6853 u68 68),Z787⟩,⟨(R u91 Z1393 91),(R u121 Z3143 121),(R (R Z7254 u74 74) u98 98),(R u91 Z1393 91)⟩,⟨(R u36 Z1831 36),Z3564,(R Z7765 u98 98),(R u36 Z1831 36)⟩⟩,⟨⟨(R Z485 u2 2),(R Z2458 u44 44),(R Z5870 u56 56),(R Z485 u2 2)⟩,⟨(R u27 Z954 27),(R Z2831 u56 56),(R Z6880 u68 68),(R u27 Z954 27)⟩,⟨(R u94 Z1529 94),Z3219,(R Z7360 u98 98),(R u94 Z1529 94)⟩,⟨(R u37 Z1960 37),Z3694,(R Z7806 u104 104),(R u37 Z1960 37)⟩⟩,⟨⟨Z673,Z2578,(R (R Z6715 u68 68) u70 70),Z673⟩,⟨Z1158,(R u57 Z2929 57),(R (R (R Z7002 u44 44) u70 70) u108 108),Z1158⟩,⟨(R u91 Z1590 91),Z3277,(R Z7463 u104 104),(R u91 Z1590 91)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z3824,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩⟩,⟨⟨Z733,(R u36 Z2657 36),(R (R (R Z6756 u68 68) u74 74) u104 104),Z733⟩,⟨(R Z1253 u86 86),(R u121 (R u91 Z3029 91) 121),(R Z7133 u98 98),(R Z1253 u86 86)⟩,⟨Z1652,Z3376,(R Z7739 u98 98),Z1652⟩,⟨(R u101 Z2310 101),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩⟩,⟨⟨⟨Z334,Z2432,(R Z5689 u56 56),Z334⟩,⟨Z811,(R (R Z2776 u38 38) u56 56),(R (R Z6857 u68 68) u104 104),Z811⟩,⟨(R u91 Z1424 91),(R Z3181 u30 30),(R (R Z7266 u74 74) u104 104),(R u91 Z1424 91)⟩,⟨(R u37 Z1885 37),Z3589,(R Z7775 u104 104),(R u37 Z1885 37)⟩⟩,⟨⟨Z576,(R (R Z2482 u104 104) u108 108),(R Z5995 u68 68),Z576⟩,⟨(R u82 Z1019 82),Z2855,(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108),(R u82 Z1019 82)⟩,⟨(R u94 Z1538 94),Z3245,(R (R Z7377 u44 44) u108 108),(R u94 Z1538 94)⟩,⟨(R u37 Z1972 37),Z3749,(R Z7811 u104 104),(R u37 Z1972 37)⟩⟩,⟨⟨Z682,Z2594,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108),Z682⟩,⟨(R u85 Z1178 85),(R u121 Z2940 121),(R (R Z7012 u70 70) u104 104),(R u85 Z1178 85)⟩,⟨(R u91 Z1598 91),Z3294,(R (R Z7469 u44 44) u108 108),(R u91 Z1598 91)⟩,⟨Z2207,Z3860,Z2207,Z2207⟩⟩,⟨⟨Z754,Z2688,(R (R Z6771 u68 68) u104 104),Z754⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z3075 u44 44),(R (R Z7178 u74 74) u98 98),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z1765,Z3384,(R (R Z7744 u98 98) u104 104),Z1765⟩,⟨Z2332,(R Z4887 u8 8),Z2332,Z2332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z2355 u38 38),(R Z5053 u56 56),(R u1 Z101 1)⟩,⟨Z768,(R u101 Z2729 101),(R (R (R (R Z6841 u44 44) u68 68) u98 98) u108 108),Z768⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z3101 u108 108),(R Z7187 u74 74),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R u36 Z1819 36),Z3441,(R (R (R Z7750 u44 44) u98 98) u108 108),(R u36 Z1819 36)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z2443,(R Z5819 u56 56),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z825,(R Z2804 u86 86),(R (R (R Z6864 u44 44) u68 68) u108 108),Z825⟩,⟨Z1447,Z3196,(R Z7281 u74 74),Z1447⟩,⟨(R u101 Z1895 101),Z3635,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u101 Z1895 101)⟩⟩,⟨⟨Z639,(R (R Z2537 u81 81) u97 97),(R (R (R Z6542 u44 44) u98 98) u108 108),Z639⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z2892,(R (R Z6936 u70 70) u98 98),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z3262,(R Z7447 u98 98),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u101 Z1997 101),Z3786,(R (R Z7826 u44 44) u108 108),(R u101 Z1997 101)⟩⟩,⟨⟨Z701,Z2630,(R (R Z6729 u68 68) u70 70),Z701⟩,⟨Z1201,(R u121 Z2974 121),(R (R (R Z7020 u44 44) u70 70) u108 108),Z1201⟩,⟨Z1641,Z3314,(R (R Z7644 u98 98) u104 104),Z1641⟩,⟨Z2276,Z3879,Z2276,Z2276⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z2381,(R Z5294 u56 56),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z774,(R u101 Z2738 101),(R (R (R Z6849 u44 44) u68 68) u108 108),Z774⟩,⟨(R u91 Z1381 91),(R u57 Z3112 57),(R (R Z7251 u74 74) u98 98),(R u91 Z1381 91)⟩,⟨(R u36 Z1825 36),Z3546,(R Z7754 u98 98),(R u36 Z1825 36)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z2450,(R Z5849 u56 56),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,⟨(R u82 (R u66 Z929 66) 82),(R Z2828 u56 56),(R (R (R Z6868 u44 44) u68 68) u108 108),(R u82 (R u66 Z929 66) 82)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R u94 Z3202 94),(R Z7353 u98 98),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u101 Z1939 101),Z3670,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u101 Z1939 101)⟩⟩,⟨⟨(R Z668 u69 69),Z2568,(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z668 u69 69)⟩,⟨Z1111,Z2903,(R (R Z6996 u70 70) u98 98),Z1111⟩,⟨(R u27 Z1560 27),Z3267,(R (R Z7454 u44 44) u108 108),(R u27 Z1560 27)⟩,⟨(R u121 Z2093 121),Z3817,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z726,Z2647,(R Z6742 u68 68),Z726⟩,⟨Z1237,(R u57 (R u27 Z3012 27) 57),(R Z7060 u104 104),Z1237⟩,⟨(R u94 Z1648 94),Z3372,(R (R Z7733 u98 98) u104 104),(R u94 Z1648 94)⟩,⟨(R u37 Z2291 37),(R (R Z4736 u8 8) u86 86),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z2404,(R Z5568 u56 56),(R Z322 u8 8)⟩,⟨(R Z798 u8 8),Z2753,(R Z6854 u68 68),(R Z798 u8 8)⟩,⟨(R u27 Z1397 27),(R u121 Z3144 121),(R (R Z7255 u74 74) u98 98),(R u27 Z1397 27)⟩,⟨(R u36 Z1834 36),Z3570,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u36 Z1834 36)⟩⟩,⟨⟨(R u27 Z518 27),Z2465,(R Z5871 u56 56),(R u27 Z518 27)⟩,⟨(R u91 Z967 91),Z2841,(R (R Z6891 u70 70) u98 98),(R u91 Z967 91)⟩,⟨(R u94 Z1530 94),Z3220,(R Z7361 u98 98),(R u94 Z1530 94)⟩,⟨(R u37 Z1961 37),Z3696,(R Z7807 u104 104),(R u37 Z1961 37)⟩⟩,⟨⟨Z676,(R u82 Z2580 82),(R (R Z6716 u68 68) u70 70),Z676⟩,⟨(R u85 Z1175 85),(R u121 Z2931 121),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R u85 Z1175 85)⟩,⟨(R u91 Z1592 91),Z3280,(R Z7464 u104 104),(R u91 Z1592 91)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z3830,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩⟩,⟨⟨Z739,(R u36 Z2667 36),(R (R (R (R Z6757 u44 44) u68 68) u74 74) u108 108),Z739⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 (R u91 Z3038 91) 121),(R Z7135 u98 98),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3378,(R Z7740 u98 98),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2311 101),(R (R Z4855 u8 8) u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z2435,(R Z5734 u56 56),(R (R Z348 u67 67) u69 69)⟩,⟨Z812,(R (R Z2777 u38 38) u56 56),(R (R Z6858 u68 68) u104 104),Z812⟩,⟨(R u91 Z1426 91),Z3186,(R (R Z7267 u74 74) u104 104),(R u91 Z1426 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z3591,(R (R Z7776 u44 44) u108 108),(R (R u37 Z1888 37) u38 38)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z2483 u104 104) u108 108),(R (R (R Z6002 u44 44) u68 68) u108 108),(R Z588 u44 44)⟩,⟨(R u82 Z1026 82),Z2858,(R (R Z6916 u70 70) u74 74),(R u82 Z1026 82)⟩,⟨(R u94 Z1542 94),Z3257,(R (R Z7378 u44 44) u108 108),(R u94 Z1542 94)⟩,⟨(R u37 Z1973 37),Z3750,(R Z7814 u104 104),(R u37 Z1973 37)⟩⟩,⟨⟨Z684,Z2618,(R (R Z6725 u68 68) u70 70),Z684⟩,⟨(R u85 Z1186 85),(R u121 Z2945 121),(R (R Z7014 u70 70) u104 104),(R u85 Z1186 85)⟩,⟨Z1606,Z3296,Z7474,Z1606⟩,⟨Z2209,Z3861,Z2209,Z2209⟩⟩,⟨⟨Z755,Z2695,(R (R (R Z6772 u44 44) u68 68) u108 108),Z755⟩,⟨(R (R Z1329 u18 18) u30 30),Z3089,(R (R Z7180 u74 74) u104 104),(R (R Z1329 u18 18) u30 30)⟩,⟨(R (R Z1812 u97 97) u100 100),Z3388,(R (R Z7746 u98 98) u104 104),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2350 u38 38),(R Z4888 u8 8),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11141 ok11141)
