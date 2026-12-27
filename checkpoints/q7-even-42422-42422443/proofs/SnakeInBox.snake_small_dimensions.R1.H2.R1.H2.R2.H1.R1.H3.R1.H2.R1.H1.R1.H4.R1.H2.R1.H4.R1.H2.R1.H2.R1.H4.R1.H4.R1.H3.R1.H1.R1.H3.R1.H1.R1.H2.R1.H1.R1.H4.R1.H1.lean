import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36689 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16846250171) (lf 108857557385286) (lf 286725)) (node (lf 88255274378863047984037892) (lf 3441023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526433) (lf 1026915280557473836) (lf 12953526433) (lf 12953526433)) (node (lf 70925010313305) (lf 87966836064268) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 2214715405) (lf 70926889525345) (lf 2214715405) (lf 2214715405)) (node (lf 3288702989) (lf 954870334929666092) (lf 3288702989) (lf 3288702989)) (node (lf 745551) (lf 9371972920119112007752) (lf 745551) (lf 745551)) (node (lf 1908841) (lf 1062971565098647564) (lf 1908841) (lf 1908841))) (node (node (lf 14429642899) (lf 3195173) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 109958679560259) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 140749501890572) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016824881924623227781164) (lf 81369229721620) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 86441664369572614550765582) (lf 3211609) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11585104751532957909018) (lf 9150548914451132366872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 135805256138832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023603) (lf 891802890871013412) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 139105067180253) (lf 140746079010896) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1116999920173121560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 1144009971320356910) (lf 1859779) (lf 1859779)) (node (lf 140752589668512) (lf 1071946878649925644) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 663585) (lf 141304224555201) (lf 663585) (lf 663585)) (node (lf 7449485359) (lf 963877534318641198) (lf 7449485359) (lf 7449485359)) (node (lf 1794187) (lf 9298276029010826690656) (lf 1794187) (lf 1794187)) (node (lf 57731139051561) (lf 8781370833098833657870) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 101165338640532) (lf 3440943) (lf 101165338640532) (lf 101165338640532)) (node (lf 12148056213) (lf 1026938375871692886) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151126) (lf 98416626008090) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856897071) (lf 8560280123490093989908) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8191075032088930599054) (lf 3375461) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123829) (lf 7896107269240841109532) (lf 16980123829) (lf 16980123829)) (node (lf 123709890928845) (lf 1153057310265835630) (lf 123709890928845) (lf 123709890928845)) (node (lf 7852564565) (lf 9445777891021384646692) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 11074183301) (lf 70927023726655) (lf 999920069864292440) (lf 11074183301)) (node (lf 11745419399) (lf 1008913529384468508) (lf 11745419399) (lf 11745419399)) (node (lf 7896134315035445444742) (lf 8412616123096857378880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 122052099473420) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 29139004465171) (lf 3178761) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 107214464221236) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 98416222961676) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899561) (lf 891790796914212878) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 8043492070650799079562) (lf 3440961) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466519) (lf 1135032463510175844) (lf 1466519) (lf 1466519)) (node (lf 53332287348761) (lf 135800692539428) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856946281) (lf 1062934181703188506) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092321) (lf 3342701) (lf 6510092321) (lf 6510092321)) (node (lf 4362592303) (lf 1144001175227334686) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 693635708220506124) (lf 69825498701911) (lf 69825498701911)) (node (lf 974935) (lf 1044931877553176624) (lf 974935) (lf 974935)))) (node (node (node (lf 4899282969) (lf 9445881518900173848766) (lf 4899282969) (lf 4899282969)) (node (lf 128105521225897) (lf 878297596123529256) (lf 128105521225897) (lf 128105521225897)) (node (lf 57730333745221) (lf 954873079682203720) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 127550328799244) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283269) (lf 3391763) (lf 117110136283269) (lf 117110136283269)) (node (lf 7583703081) (lf 1008913531800387648) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 12013142028) (lf 6510223433) (lf 6510223433)) (node (lf 16040943843) (lf 8117261028144852451348) (lf 16040943843) (lf 16040943843))) (node (node (lf 10478164982626875768844) (lf 3162443) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8120639529) (lf 8264925054926368129048) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 135804584968260) (lf 6376104027) (lf 6376104027)) (node (lf 70926084153393) (lf 990879885126402080) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194654) (lf 792718200033984524) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445854497302812360888) (lf 120952453726276) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 9518817198302440767492) (lf 70926889607277) (lf 1062958370958999622) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 878287699444989976) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115288670369) (lf 9372080991117006307372) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010313249) (lf 1062937480237678604) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 401423) (lf 70926621089857) (lf 401423) (lf 401423)) (node (lf 7315234829) (lf 1035935128222482476) (lf 7315234829) (lf 7315234829)) (node (lf 12175328519692063703106) (lf 1117002666804641864) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 57731273498665) (lf 1071984262045827084) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7895918115861830975622) (lf 3375401) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 135799216046094) (lf 121510330785941) (lf 121510330785941)) (node (lf 130307497500845) (lf 1062930883168206868) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 122606352326811) (lf 3178845) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953542837) (lf 7379454319987958022172) (lf 12953542837) (lf 12953542837)) (node (lf 51133398294557) (lf 130853897093200) (lf 51133398294557) (lf 51133398294557)) (node (lf 1859795) (lf 1062939679261229092) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719069) (lf 1071977664975962192) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 878294296783290396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9150422829054728552500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 96762392346636) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812111379) (lf 1157564759124213952) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221927) (lf 107214061568046) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241787981) (lf 9150621013826612281444) (lf 6241787981) (lf 6241787981)) (node (lf 66527500509225) (lf 8560027918612425900046) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 32437673631771) (lf 3424565) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 1144031966183538774) (lf 516153) (lf 516153)) (node (lf 122609976533143) (lf 738678303241830432) (lf 122609976533143) (lf 122609976533143)) (node (lf 110621361578709332567834702) (lf 8117288053041151606810) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140077751713934) (lf 3539301) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12148121757) (lf 9371846795140289593372) (lf 12148121757) (lf 12148121757)) (node (lf 139103322218653) (lf 738668406630367244) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114405) (lf 990888681219326000) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 581639) (lf 141304358985967) (lf 9445732885811436437596) (lf 581639)) (node (lf 3288670245) (lf 1135014318951071772) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453701) (lf 1008911877164236864) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681061) (lf 140746078846988) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 46732801187861) (lf 3326217) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688745) (lf 878307492936286266) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989319) (lf 87964353036300) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425576) (lf 999877188910710798) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 1135033563021803622) (lf 1368215) (lf 1368215)) (node (lf 66526963769429) (lf 135801497747504) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084202601) (lf 738678304382681120) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 8412616109902717845544) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 81368424022028) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2023639) (lf 990888681219489840) (lf 2023639) (lf 2023639)))) (node (node (node (lf 3020136461) (lf 70927023841393) (lf 3020136461) (lf 3020136461)) (node (lf 1044936279962468516) (lf 900827139132686376) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047094345) (lf 8486466154184659615816) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777123) (lf 120952453791756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7822230218758660702340) (lf 3277077) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 107215269527616) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 16576610316) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930667) (lf 8117288049742616723476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 7822320290746845429784) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 135805524607044) (lf 8255168603) (lf 8255168603)) (node (lf 111225898279995991730552880) (lf 1071944679627030560) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238511067168) (lf 9298023798844391161900) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1843297) (lf 84668301131788) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 130849266335812) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 14020102025499227619436) (lf 8781650087062056714310) (lf 1335429)) (node (lf 99517413531813) (lf 878304192119652376) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933327044768) (lf 7822320302841473335342) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490653) (lf 90164517175308) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5436219407) (lf 141304359002361) (lf 5436219407) (lf 5436219407)) (node (lf 11068532859376786243596) (lf 1135014320024813612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1925325) (lf 8265105231896812109908) (lf 1925325) (lf 1925325)) (node (lf 66527500755017) (lf 1153052355081388044) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 48930482233365) (lf 3162411) (lf 48930482233365) (lf 48930482233365)) (node (lf 64324987297813) (lf 963886881576763476) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 1153057303823384590) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135037413930401964) (lf 990873288056635412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122606352326799) (lf 3293533) (lf 122606352326799) (lf 122606352326799)) (node (lf 12550840493) (lf 7379472334386467536924) (lf 12550840493) (lf 12550840493)) (node (lf 68725987057693) (lf 135805658841176) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007157) (lf 990882084149657636) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 17249050845) (lf 1071978764487606352) (lf 303109)) (node (lf 6912548903) (lf 878300893853155356) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 8412616116499787612212) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 1044931877552914444) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 131403384938639) (lf 878304193998700596) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315497029) (lf 1144050653250650224) (lf 7315497029) (lf 7315497029)) (node (lf 108807751488355205353373736) (lf 792711605111881742) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10404368998033204142098) (lf 3359031) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93696104730989123072213014) (lf 123158389456992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 98417028759584) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 131407411994799) (lf 792718202181648410) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4362346527) (lf 3178857) (lf 4362346527) (lf 4362346527)) (node (lf 864793395117523100) (lf 1144000075715706908) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 8265136760400524181660) (lf 78070694395916) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549845) (lf 1153018270220582960) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11208351879) (lf 141304358887615) (lf 11208351879) (lf 11208351879)) (node (lf 7046832169) (lf 878304192522305566) (lf 7046832169) (lf 7046832169)) (node (lf 48933703852103) (lf 1026926275673751616) (lf 48933703852103) (lf 48933703852103)) (node (lf 134706081079461) (lf 999907975236206604) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 83418980840616371454885892) (lf 3260685) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 107214866874426) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989263) (lf 98417296834572) (lf 6375989263) (lf 6375989263)) (node (lf 1925227) (lf 1152999578523009038) (lf 1925227) (lf 1925227))) (node (node (lf 15944730714125) (lf 3293509) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 138551552344176) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 135801497845808) (lf 66526963769417) (lf 66526963769417)) (node (lf 62129856716849) (lf 792721500716531744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 9371846801737359360040) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862871) (lf 990873288056143884) (lf 140202833862871) (lf 140202833862871)) (node (lf 113643749955258445950943288) (lf 8781713125362212110384) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 3154370575) (lf 70927023808609) (lf 3154370575) (lf 3154370575)) (node (lf 7181131821) (lf 1035935127954047016) (lf 7181131821) (lf 7181131821)) (node (lf 15570903238) (lf 8486511190180933402696) (lf 15570903238) (lf 15570903238)) (node (lf 128108608413863) (lf 130849266401292) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5838675991) (lf 3490073) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 1144021520621748288) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 127550328561676) (lf 14698602707) (lf 14698602707)) (node (lf 68727060930637) (lf 738671708655091732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 121506840682645) (lf 3244369) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 8486403077401597247512) (lf 16711688377) (lf 16711688377)) (node (lf 14832853203) (lf 135802974240838) (lf 14832853203) (lf 14832853203)) (node (lf 2023669) (lf 9445723845626832846880) (lf 2023669) (lf 2023669))) (node (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (node (lf 96718788228421268019740704) (lf 8265042159511796252716) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332690051105) (lf 1062934181702746124) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523833403) (lf 140746079010884) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335431) (lf 14020102025498824900700) (lf 122052099637328) (lf 1335431)) (node (lf 125906229469349) (lf 1008913529116033048) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 9150485876150976970798) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 990882084149297164) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 3288604685) (lf 141304358969537) (lf 3288604685) (lf 3288604685)) (node (lf 15906218149) (lf 864786790463569966) (lf 15906218149) (lf 15906218149)) (node (lf 1925327) (lf 1144031961552912470) (lf 1925327) (lf 1925327)) (node (lf 62129454227529) (lf 693632413309550606) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 88520954929301) (lf 3309867) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568007182266614972436) (lf 1117009268907638868) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 135799618699284) (lf 1761367) (lf 1761367)) (node (lf 62129856929895) (lf 1071938082557263892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 122606218076303) (lf 3277151) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074669) (lf 9371720694350722990108) (lf 16980074669) (lf 16980074669)) (node (lf 105181121531399715726983196) (lf 1153049056546455603) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8121131061) (lf 1071946878650286116) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4630618117) (lf 16980484317) (lf 1153049056546455632) (lf 4630618117)) (node (lf 11342766215) (lf 900827138327379996) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 9371846811632964010042) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 108856349327372) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161240211) (lf 3326211) (lf 14161240211) (lf 14161240211)) (node (lf 1071953480082833550) (lf 963877534721294388) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7315496973) (lf 16576544819) (lf 7315496973) (lf 7315496973)) (node (lf 136904835915977) (lf 78070694838286) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87421711769747) (lf 3359035) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 1144037463741677664) (lf 1515671) (lf 1515671)) (node (lf 66526426882133) (lf 1071944679626792992) (lf 66526426882133) (lf 66526426882133)) (node (lf 1076488969238724782) (lf 84668301574170) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 53330676293661) (lf 3178861) (lf 53330676293661) (lf 53330676293661)) (node (lf 1135009372759752860) (lf 8486403080700132130846) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9298167940976408625308) (lf 1044913185854963724) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16443416757) (lf 8781541988576371720240) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 335879) (lf 140203773386943) (lf 335879) (lf 335879)) (node (lf 128104984289447) (lf 107212987826206) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047028807) (lf 9298276011418640646208) (lf 7047028807) (lf 7047028807)) (node (lf 1099005867797004452) (lf 1153030364848504844) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 900827140743299136) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893165199) (lf 12013043724) (lf 13893165199) (lf 13893165199)) (node (lf 909419) (lf 9445777878926756741134) (lf 909419) (lf 909419))) (node (node (lf 51129505521685) (lf 3227975) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639541) (lf 1144052856904466556) (lf 8120639541) (lf 8120639541)) (node (lf 103971162662587912732344344) (lf 12013142084) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926084186193) (lf 1044923081460056096) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8265006124671624773784) (lf 3359091) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 9150620980841263448104) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 1071938082556772364) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956283625) (lf 1044943972181000260) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 927837190347636870) (lf 70927023611969) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1342130966965354530) (lf 1144021519011135528) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 647245) (lf 9371954905720602493000) (lf 647245) (lf 647245)) (node (lf 9076870068535266394278) (lf 1062970465587003404) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671562903) (lf 3326235) (lf 10671562903) (lf 10671562903)) (node (lf 105564995944616) (lf 1026930679290298440) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 129754385448972) (lf 1744981) (lf 1744981)) (node (lf 110016824881924623630630956) (lf 792714902841458708) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 7896161310237346398232) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846151899) (lf 135804450734160) (lf 16846151899) (lf 16846151899)) (node (lf 2007219) (lf 792723700276658212) (lf 2007219) (lf 2007219))) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 9371846803936382615596) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329681) (lf 792721498568917004) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980598971) (lf 1071984262045827140) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 155655) (lf 16846119099) (lf 990900775847329862) (lf 155655)) (node (lf 88255274414891845003001860) (lf 3473791) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953460897) (lf 1144008871808729132) (lf 12953460897) (lf 12953460897)) (node (lf 53332555800609) (lf 990879885126008844) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 3288457229) (lf 70926889525313) (lf 3288457229) (lf 3288457229)) (node (lf 7315267629) (lf 963877534184423468) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 1035937872975020104) (lf 876623) (lf 876623)) (node (lf 62129454243941) (lf 1071978764487606284) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10671546503) (lf 3227941) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 109964249923656) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 140754065293324) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127639781) (lf 81369766592532) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88521357615255) (lf 3227993) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 1008889886931681304) (lf 12819325083) (lf 12819325083)) (node (lf 1810525) (lf 129754385449040) (lf 1810525) (lf 1810525)) (node (lf 2056419) (lf 90165322743844) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 16980599021) (lf 999920069864292432) (lf 1335443)) (node (lf 8412526040113757855906) (lf 1135014318682636312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 8412553066105004310580) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589652128) (lf 1153011673150554124) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 663601) (lf 141303956119745) (lf 663601) (lf 663601)) (node (lf 7449468943) (lf 1008913530592428078) (lf 7449468943) (lf 7449468943)) (node (lf 1925259) (lf 9372063005305799114848) (lf 1925259) (lf 1925259)) (node (lf 66528037642313) (lf 6493992582353198022670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 101165808427158) (lf 3178801) (lf 101165808427158) (lf 101165808427158)) (node (lf 16443154597) (lf 117660831318102) (lf 16443154597) (lf 16443154597)) (node (lf 103367511405016791359471638) (lf 135800021352474) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826572574767) (lf 8707854076080038838292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953428125) (lf 8265042150715703230492) (lf 12953428125) (lf 12953428125)) (node (lf 139103322218709) (lf 666610811518697484) (lf 139103322218709) (lf 139103322218709)) (node (lf 7852564533) (lf 891809487940780080) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11007066245) (lf 69827243663455) (lf 1153042459476590680) (lf 11007066245)) (node (lf 15503581351) (lf 1035935127148740636) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 900825486107148352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 127550328700940) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365801) (lf 1116999922052169780) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376005711) (lf 135799618306060) (lf 6376005711) (lf 6376005711)) (node (lf 128108474212521) (lf 891790797451083790) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 8043618172539944263818) (lf 3473729) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564839) (lf 1144039662764933220) (lf 1564839) (lf 1564839)) (node (lf 66526426882121) (lf 1071946878650048548) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084202605) (lf 1071941381092147226) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 7379562412976084877352) (lf 4362592287) (lf 4362592287)) (node (lf 52232909938719) (lf 720657306387382284) (lf 52232909938719) (lf 52232909938719)) (node (lf 2040055) (lf 1062946276331094064) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9740205152083657146372) (lf 9408965512754617893054) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 828759099802173604) (lf 878300894658461736) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973286981) (lf 9150539933640156676168) (lf 5973286981) (lf 5973286981)) (node (lf 61029808365639) (lf 129749620490252) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 6641530511650192507012) (lf 3490067) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583834161) (lf 1026927930309902400) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 7986610188) (lf 7583965257) (lf 7583965257)) (node (lf 16846282987) (lf 9445426601454356086804) (lf 16846282987) (lf 16846282987))) (node (node (lf 88521223397525) (lf 3195211) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639513) (lf 9150395792063801491480) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 127555362160708) (lf 8255152219) (lf 8255152219)) (node (lf 62129454063665) (lf 999887084515360800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 3375481) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 84666958954508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153058410315284664) (lf 122052099571780) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 1106053) (lf 68727732019293) (lf 1071965570347958342) (lf 1106053)) (node (lf 99517145063587) (lf 878294296514854936) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695665) (lf 864786793483468846) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010280529) (lf 1071944679626637324) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 663567) (lf 70926620958785) (lf 663567) (lf 663567)) (node (lf 59926672416805) (lf 94565516730412) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695949) (lf 1144024264971518024) (lf 1695949) (lf 1695949)) (node (lf 66528037642343) (lf 1153049056546455564) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 1144024265844047944) (lf 1466515) (lf 1466515)) (node (lf 134705007206549) (lf 78070694699022) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135037413930598604) (lf 891794095449096212) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88521357582479) (lf 3195229) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953542829) (lf 8264898035527627112476) (lf 12953542829) (lf 12953542829)) (node (lf 68725718605853) (lf 135805658841168) (lf 68725718605853) (lf 68725718605853)) (node (lf 1859763) (lf 1071946878650187812) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1089541) (lf 17249050869) (lf 1153042459476590672) (lf 1089541)) (node (lf 8412526040113757855876) (lf 774704907143184412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 9371783757939645825076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 96762929217548) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812127763) (lf 1157564758855778496) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155279) (lf 1116999921649516590) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315529805) (lf 1117018059967430756) (lf 7315529805) (lf 7315529805)) (node (lf 108807751488355205487820872) (lf 8707601871202370748430) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 50029859676187) (lf 3473717) (lf 50029859676187) (lf 50029859676187)) (node (lf 466983) (lf 1026943873429831776) (lf 466983) (lf 466983)) (node (lf 1108007568553951430) (lf 1112479278651703328) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110620845065368920025317422) (lf 738675005847797786) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1318945) (lf 3359079) (lf 1318945) (lf 1318945)) (node (lf 16980025517) (lf 1008892085954936860) (lf 16980025517) (lf 16980025517)) (node (lf 121510330736797) (lf 792711602964119564) (lf 121510330736797) (lf 121510330736797)) (node (lf 16712114389) (lf 1044931877553078320) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2617368583) (lf 141304358985951) (lf 8781713156148537688168) (lf 2617368583)) (node (lf 57727649128485) (lf 1144021518205829148) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 9150593972437638709312) (lf 48933166964805) (lf 48933166964805)) (node (lf 134706081112293) (lf 108857020432396) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 83417800140907063963435012) (lf 3178765) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 954870335869190202) (lf 4362477615) (lf 4362477615)) (node (lf 7449731143) (lf 98417028366348) (lf 7449731143) (lf 7449731143)) (node (lf 1049465172316979368) (lf 1044913185855504398) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 18143888236565) (lf 3195205) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023591) (lf 1144040762276560998) (lf 2023591) (lf 2023591)) (node (lf 53332287332377) (lf 1112497971423395888) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856913489) (lf 738678305187987488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123705863954585) (lf 3309935) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 8486403086197690269736) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 891794094777597964) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2039929) (lf 8191345257408394657840) (lf 2039929) (lf 2039929)))) (node (node (node (lf 5167751181) (lf 70927023841377) (lf 5167751181) (lf 5167751181)) (node (lf 1044936280432255142) (lf 954870334661230632) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7047159881) (lf 9150548940839411433544) (lf 7047159881) (lf 7047159881)) (node (lf 128108608643271) (lf 122052099637260) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7822230220957683957892) (lf 3326229) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 1116998270033264704) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151123) (lf 120958292295692) (lf 5839151123) (lf 5839151123)) (node (lf 68726792478821) (lf 8560009907512451268628) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 121506572230805) (lf 3342667) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 7896107267041817853976) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 130853897093188) (lf 6376087579) (lf 6376087579)) (node (lf 111225898279994892218925104) (lf 1153009474127659040) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 15235063971) (lf 3473785) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705568816) (lf 9371810775139363586092) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 53332690051161) (lf 990876586591076364) (lf 53332690051161) (lf 53332690051161)) (node (lf 8523849851) (lf 140746078945348) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1597573) (lf 14020102025499227619420) (lf 8781695123058330501190) (lf 1597573)) (node (lf 95119098552453) (lf 878307490654584856) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 8265042160611307880494) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 891802890870751244) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 270349) (lf 141304359002337) (lf 270349) (lf 270349)) (node (lf 11879686309) (lf 1144021519279570988) (lf 11879686309) (lf 11879686309)) (node (lf 1679499) (lf 9150548947436481200212) (lf 1679499) (lf 1679499)) (node (lf 66527500754985) (lf 5682263785514463297550) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5972893717) (lf 3195179) (lf 5972893717) (lf 5972893717)) (node (lf 11363446580124630417428) (lf 1008922877850550356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 134154714497172) (lf 806234503185203220) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298226494919463764140) (lf 999880487445594132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122608365609119) (lf 3342685) (lf 122608365609119) (lf 122608365609119)) (node (lf 12550840477) (lf 7822194192156302082076) (lf 12550840477) (lf 12550840477)) (node (lf 68725718556701) (lf 1112519964609069148) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389599349) (lf 999889283538616356) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 565253) (lf 139104664527069) (lf 1153043558988234832) (lf 565253)) (node (lf 6912598055) (lf 878304192388087836) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768226848834) (lf 9371846808334429126708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 55531981545509) (lf 1062946276330831884) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14161191059) (lf 3227907) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 878307492533633076) (lf 131404458745999) (lf 131404458745999)) (node (lf 5167947789) (lf 1144052852273938544) (lf 5167947789) (lf 5167947789)) (node (lf 136904835916005) (lf 8560081961807954444302) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10404369013426501156891) (lf 3408183) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515699) (lf 1117015862219309152) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 87968916832288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773452463) (lf 84667764604954) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 35736342732825) (lf 3211625) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671697354924) (lf 9372062967922403770396) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 9298167940976811344028) (lf 78071231266828) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549813) (lf 891809488611885104) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13355835527) (lf 141304358756543) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 878307491057238046) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436416071) (lf 1116998268758130752) (lf 5436416071) (lf 5436416071)) (node (lf 1099008067021611234) (lf 1044943972181000204) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 83418980840616371656237060) (lf 3293453) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288703017) (lf 1116999922454822970) (lf 3288703017) (lf 3288703017)) (node (lf 7449731087) (lf 135800692178956) (lf 7449731087) (lf 7449731087)) (node (lf 7449976939) (lf 8191345238716696985614) (lf 7449976939) (lf 7449976939))) (node (node (lf 51129237069845) (lf 3342661) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543157) (lf 139651063988336) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 1112516663121346608) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926084186217) (lf 8560081971703559094304) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 1026913081534218280) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 999880487445102604) (lf 123710025162911) (lf 123710025162911)) (node (lf 113643749955258445950812216) (lf 108857020432452) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 9961593105864873598982) (lf 70927023808577) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1342104577880981538) (lf 107213658914856) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15570903238) (lf 1008916275210747976) (lf 15570903238) (lf 15570903238)) (node (lf 131407143526599) (lf 140746079010828) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5838659603) (lf 3162395) (lf 5838659603) (lf 5838659603)) (node (lf 97318457409704) (lf 954873085252239432) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 127555362160652) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930605) (lf 8117306064141126238228) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14832378013) (lf 3260753) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 900803495874592792) (lf 12416524441) (lf 12416524441)) (node (lf 16846135515) (lf 12013207632) (lf 16846135515) (lf 16846135515)) (node (lf 2056437) (lf 9445732852826087604256) (lf 2056437) (lf 2056437))) (node (node (lf 29140078370853) (lf 3219847) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664302850080) (lf 8486403088396713525292) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 53332690018385) (lf 1071941381091704844) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114833147) (lf 1044956066809086020) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597575) (lf 141304224768237) (lf 127550328864848) (lf 1597575)) (node (lf 125905424130181) (lf 1026927927625547800) (lf 125905424130181) (lf 125905424130181)) (node (lf 811075) (lf 9371846805035894243374) (lf 811075) (lf 811075)) (node (lf 123709958095008) (lf 999889283538255884) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5436088333) (lf 141304358772929) (lf 5436088333) (lf 5436088333)) (node (lf 129754184655012) (lf 878307492130979886) (lf 129754184655012) (lf 129754184655012)) (node (lf 1794243) (lf 1117015860944175200) (lf 1794243) (lf 1794243)) (node (lf 62129454227497) (lf 6493974567954688507918) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 101715631349909) (lf 3326251) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622757) (lf 1135023667417153620) (lf 12416622757) (lf 12416622757)) (node (lf 52232775721031) (lf 135799618797588) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826572574827) (lf 1153002877057892372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 122606218043535) (lf 3318163) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980074653) (lf 864776897878818844) (lf 16980074653) (lf 16980074653)) (node (lf 105181121531399715726917660) (lf 1153049059969204328) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566565) (lf 1153011673150914596) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2483200005) (lf 9445872513900345131228) (lf 1071986461069115472) (lf 2483200005)) (node (lf 15503532199) (lf 954870333855924252) (lf 15503532199) (lf 15503532199)) (node (lf 127008023109831) (lf 8265096210403906191418) (lf 127008023109831) (lf 127008023109831)) (node (lf 64328745918533) (lf 5369266188) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176731410574) (lf 1008913530995081268) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906611405) (lf 135805658841139) (lf 15906611405) (lf 15906611405)) (node (lf 136904835915945) (lf 1044913185855406094) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 1035953271707844708) (lf 2023609) (lf 2023609)) (node (lf 48934106603545) (lf 98417297096740) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144045712696787118) (lf 990876586591518746) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 4362346521) (lf 3195245) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671294636188) (lf 900806794409476126) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1826911) (lf 1062927584632881164) (lf 1826911) (lf 1826911)) (node (lf 991351) (lf 96762929479728) (lf 991351) (lf 991351)))) (node (node (node (lf 335897) (lf 9445881521099734106334) (lf 335897) (lf 335897)) (node (lf 101716705222821) (lf 1116999920575774750) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008066820260004) (lf 5906235404) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703085) (lf 954870336271843392) (lf 7583703085) (lf 7583703085)) (node (lf 16040845519) (lf 16576446476) (lf 16040845519) (lf 16040845519)) (node (lf 16040960235) (lf 5903651739295679725588) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129505521677) (lf 3260743) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 7822122132363240767512) (lf 4362543145) (lf 4362543145)) (node (lf 103972048106303450790821912) (lf 16576544836) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 70926084186161) (lf 1062937480237973536) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1008911880453079196) (lf 3391859) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325179) (lf 1116985074618597416) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 1153002877057400844) (lf 140202699579551) (lf 140202699579551)) (node (lf 136905641238713) (lf 1062958370958917700) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 927837191354310794) (lf 70926889590897) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1342130966965370914) (lf 878300894926897196) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 745549) (lf 8486529204579442917448) (lf 745549) (lf 745549)) (node (lf 9076843046387410583718) (lf 1071977664975962124) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10268893319) (lf 3391773) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 1035937874786959432) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 135805524606988) (lf 51132995625029) (lf 51132995625029)) (node (lf 110016382146554406048989228) (lf 792714903646765076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 52229017165851) (lf 3359063) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 8265096191712208519192) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 122057803939920) (lf 14967070875) (lf 14967070875)) (node (lf 2056439) (lf 8117360116132747804708) (lf 2056439) (lf 2056439))) (node (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 8265096202707324796972) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 87965493886988) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816747) (lf 1153049056546455620) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 286739) (lf 9372081034554964132026) (lf 999907975236288582) (lf 286739)) (node (lf 88255274414894044026257412) (lf 3539327) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559281) (lf 9298276000423524368428) (lf 17248559281) (lf 17248559281)) (node (lf 70925010313297) (lf 999887084514967564) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5435940877) (lf 70926889394241) (lf 5435940877) (lf 5435940877)) (node (lf 3020201997) (lf 1008913530458210348) (lf 3020201997) (lf 3020201997)) (node (lf 745539) (lf 9150620998433449492552) (lf 745539) (lf 745539)) (node (lf 66527500755045) (lf 1153043558988234764) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429708439) (lf 3309861) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 1117002668079775816) (lf 1482931) (lf 1482931)) (node (lf 51132995510293) (lf 1112479277443743758) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590605) (lf 990873288056537108) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88521357615247) (lf 3277145) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 9150593950447406153752) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057755) (lf 135805524607056) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056403) (lf 90165859614756) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 16980599005) (lf 1044956066809086032) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1144021517937393688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 8486340042399976734772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6913040483) (lf 96761587040268) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436219425) (lf 1157564759124410592) (lf 5436219425) (lf 5436219425)) (node (lf 91277957943850287122137102) (lf 1026927929101942830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634058124478226382986) (lf 9372081019704308629600) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 66528037642281) (lf 738668408778031118) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 101165808427156) (lf 3375413) (lf 101165808427156) (lf 101165808427156)) (node (lf 134702322458773) (lf 1117010368419266646) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 98416626106394) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438324327) (lf 9445723839029763080212) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8191210140627843104910) (lf 3424613) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980123821) (lf 900805694897848348) (lf 16980123821) (lf 16980123821)) (node (lf 123709890928797) (lf 693632409685573644) (lf 123709890928797) (lf 123709890928797)) (node (lf 7852433461) (lf 96762392510512) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 69826438225983) (lf 1153043558988234840) (lf 1105927)) (node (lf 8486285992611741450374) (lf 107212853608476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 9371846814931498893376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132963) (lf 129749620391948) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 1135014320561684532) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 98416625664012) (lf 7449747535) (lf 7449747535)) (node (lf 136904835670185) (lf 78071231807502) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 8043618171440365453450) (lf 3522881) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564823) (lf 126456924340326) (lf 1564823) (lf 1564823)) (node (lf 48934106505241) (lf 1153057305299779620) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129856946257) (lf 1153006175592775706) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106113677910173) (lf 3211631) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 7822320299542938452008) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 738671705165299724) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089207) (lf 1071953475720052784) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1171595) (lf 2105473) (lf 1171595) (lf 1171595)) (node (lf 8560118009301034123428) (lf 878304193193394216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 9371900862525073948744) (lf 7047028805) (lf 7047028805)) (node (lf 61029808136231) (lf 130849266335756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822122132367603810436) (lf 3178773) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645491191848) (lf 1035935129564659776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7584096337) (lf 16576544780) (lf 7584096337) (lf 7584096337)) (node (lf 1126030764565946594) (lf 720657308803399700) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 7379562404179991855128) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 135805256138820) (lf 6241869851) (lf 6241869851)) (node (lf 70926083956785) (lf 1044923081460154400) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 319523) (lf 3408249) (lf 319523) (lf 319523)) (node (lf 70922862534689) (lf 864785693971841068) (lf 70922862534689) (lf 70922862534689)) (node (lf 9371954918370892693662) (lf 891797393312530444) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1121531563521933496) (lf 127550328799300) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1138821) (lf 70926889492573) (lf 1153030364848586822) (lf 1138821)) (node (lf 125905424130211) (lf 878296495538143256) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 9298023799943902789678) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010280481) (lf 1153009474127265804) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 3288604687) (lf 70926084087873) (lf 3288604687) (lf 3288604687)) (node (lf 59926672416781) (lf 107213927350316) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 9372062992111659581512) (lf 1679555) (lf 1679555)) (node (lf 62129454243913) (lf 1071986461069115404) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5972893719) (lf 3424553) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 1144024264971190339) (lf 1482805) (lf 1482805)) (node (lf 134155184283858) (lf 98415820800014) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135037413930598572) (lf 8117459186528457113620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122606352326807) (lf 3244381) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953542813) (lf 756690506821730332) (lf 12953542813) (lf 12953542813)) (node (lf 68725987057749) (lf 140749501890640) (lf 68725987057749) (lf 68725987057749)) (node (lf 1728691) (lf 891802891542118436) (lf 1728691) (lf 1728691)))) (node (node (node (lf 106501) (lf 141304224653533) (lf 1044957166320730192) (lf 106501)) (node (lf 1368103) (lf 878296495806578716) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7822320306140008218676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 990888681219162124) (lf 15504007331) (lf 15504007331))) (node (node (lf 82814444134824463330082835) (lf 1157563659344150720) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458762415) (lf 1135014320159031342) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436448781) (lf 1117019159479058534) (lf 5436448781) (lf 5436448781)) (node (lf 108807456308923179341512744) (lf 792711604306575374) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 516135) (lf 1035951072684589152) (lf 516135) (lf 516135)) (node (lf 1108007568553951382) (lf 1112485875721568288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 110621361578709332567638062) (lf 738675006653104154) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 35736342749213) (lf 3408231) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980025501) (lf 9371954881531346681884) (lf 16980025501) (lf 16980025501)) (node (lf 139103053652125) (lf 78069889089548) (lf 139103053652125) (lf 139103053652125)) (node (lf 16712114357) (lf 1062946276330995760) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 4764852231) (lf 141304358985919) (lf 4764852231) (lf 4764852231)) (node (lf 3825541157) (lf 878294296917508126) (lf 3825541157) (lf 3825541157)) (node (lf 57729259987013) (lf 9298167925027583557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 108857557303308) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83418980732527781374738436) (lf 3195149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 963877535123947578) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 87968916439052) (lf 5302181903) (lf 5302181903)) (node (lf 1117020816129196200) (lf 1062927584633421838) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 18143888236557) (lf 3227973) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 136348770959472) (lf 2023575) (lf 2023575)) (node (lf 48933972287513) (lf 96762392371248) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926084202577) (lf 8707601881097975398432) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 123708011454623) (lf 3342703) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 900812291967615016) (lf 8523341871) (lf 8523341871)) (node (lf 105785658223678075989245982) (lf 81369229328396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70926621024345) (lf 8707908134668730171440) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 9887797121271134789636) (lf 70927023841345) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1044936280432255140) (lf 1008913530189774888) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15570903238) (lf 9371909869724328706120) (lf 15570903238) (lf 15570903238)) (node (lf 131407277777095) (lf 127550328864780) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822230220957885309060) (lf 3408153) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 1116999922857476160) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 135804450734092) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930661) (lf 738671707312914452) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 8265042148516679974936) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961242) (lf 135805658841156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007733) (lf 8191345248612301635616) (lf 1007733) (lf 1007733))) (node (node (lf 1017911383462019235) (lf 3506553) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705568800) (lf 7822320301741961707564) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 53332690051153) (lf 999883785980035084) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615707) (lf 127550328864836) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1138823) (lf 14020102025499227553884) (lf 9445777909713082318918) (lf 1138823)) (node (lf 125905692598437) (lf 900827138058944536) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 8412616113201252728878) (lf 565315) (lf 565315)) (node (lf 141302345490593) (lf 90165322481676) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 401421) (lf 141304359002305) (lf 401421) (lf 401421)) (node (lf 130304007577765) (lf 878300895061114926) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695939) (lf 9150593983432754987092) (lf 1695939) (lf 1695939)) (node (lf 57731273269289) (lf 666610815545278478) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5972959257) (lf 3244331) (lf 5972959257) (lf 5972959257)) (node (lf 11363716797751741530148) (lf 1035944475614822484) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1098999269653364884) (lf 1112479277846396948) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135037413527748780) (lf 1044916484390387732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421577519247) (lf 3162463) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980074677) (lf 8264916049926136627228) (lf 16980074677) (lf 16980074677)) (node (lf 105181121531399715726983244) (lf 1044957166320730163) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8121131109) (lf 1044925280483409956) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1409392645) (lf 16980549869) (lf 1062977062656868432) (lf 1409392645)) (node (lf 11342766243) (lf 878307490923020316) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 9150593965840568942644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971973) (lf 1071953475719790604) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 855780697969049742) (lf 900827139937992756) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315628109) (lf 9372081032898448162936) (lf 7315628109) (lf 7315628109)) (node (lf 128108608659657) (lf 8707655914397899292686) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10404369013426366930962) (lf 3424567) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564857) (lf 1117015865977405536) (lf 1564857) (lf 1564857)) (node (lf 53332287348821) (lf 135800424103968) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144045712696983758) (lf 1044919782925172762) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 4362346525) (lf 3309929) (lf 4362346525) (lf 4362346525)) (node (lf 1135012671697354908) (lf 9372080982320913285148) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9298167940976811278492) (lf 990869989521211404) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16443547861) (lf 891809489148756016) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355901063) (lf 140204578824415) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 954870333990141982) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745223) (lf 1135012667536048192) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041039229092) (lf 1062958370958917644) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 1135014320964337722) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 98418102239244) (lf 14966972615) (lf 14966972615)) (node (lf 893035) (lf 9445723835731228196878) (lf 893035) (lf 893035))) (node (node (lf 51129237069837) (lf 3162439) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 1135043458626453624) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769369) (lf 1112519961656279088) (lf 66526963769369) (lf 66526963769369)) (node (lf 62129722695761) (lf 87966299488288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 864779649745649816) (lf 3482023) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114341567) (lf 9150611973642008690728) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 1044916484389896204) (lf 140202833862815) (lf 140202833862815)) (node (lf 113643491687329514818043960) (lf 108857557303364) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 783713206178758790) (lf 70927023743073) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1342130966160048162) (lf 1116999921246863400) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15570903238) (lf 9150593976835685220424) (lf 15570903238) (lf 15570903238)) (node (lf 131407143297191) (lf 999920069864292364) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5838725143) (lf 3195163) (lf 5838725143) (lf 5838725143)) (node (lf 105564995961004) (lf 963880284506996808) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 127551335628812) (lf 14698569875) (lf 14698569875)) (node (lf 68726792429613) (lf 8707601874500905631764) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14832345237) (lf 3293521) (lf 14832345237) (lf 14832345237)) (node (lf 16711622825) (lf 9150485864056349065240) (lf 16711622825) (lf 16711622825)) (node (lf 14832853147) (lf 16576610384) (lf 14832853147) (lf 14832853147)) (node (lf 2007267) (lf 792723698934480932) (lf 2007267) (lf 2007267))) (node (node (lf 55528357437477) (lf 3375485) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575601) (lf 900814490990870572) (lf 12953575601) (lf 12953575601)) (node (lf 70925010329689) (lf 1153006175592333324) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980599019) (lf 1062970465587003460) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204363) (lf 141304224768221) (lf 129749620555856) (lf 1204363)) (node (lf 125906229502117) (lf 1035935126880305176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 1044925280483049484) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5436219405) (lf 141304224751841) (lf 5436219405) (lf 5436219405)) (node (lf 1433647) (lf 900827139535339566) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 1135030259722092640) (lf 1925315) (lf 1925315)) (node (lf 66527500738633) (lf 720654011073822734) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 87971199107220) (lf 3457325) (lf 87971199107220) (lf 87971199107220)) (node (lf 12416622741) (lf 1144030866671910996) (lf 12416622741) (lf 12416622741)) (node (lf 52232641470535) (lf 990890334245060628) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826572574823) (lf 990873288056700948) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122608365592719) (lf 3514795) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953493677) (lf 9371810766343270563868) (lf 12953493677) (lf 12953493677)) (node (lf 105181121517887267174711324) (lf 1153057309863182440) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8389566549) (lf 1071946878650351652) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 1153051255569743952) (lf 4630683653)) (node (lf 11745419427) (lf 963877533110681628) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044231) (lf 7822320312737077985344) (lf 127008023044231) (lf 127008023044231)) (node (lf 59930162274341) (lf 5906137100) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1026927929504596020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15839494349) (lf 98415820259340) (lf 15839494349) (lf 15839494349)) (node (lf 128108608430249) (lf 1062927584633323534) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 102814874558611) (lf 3375425) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564851) (lf 125357412712548) (lf 1564851) (lf 1564851)) (node (lf 53332287348809) (lf 135800692441124) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144045712428351662) (lf 999883785980477466) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6509830169) (lf 3244397) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1071934784021839884) (lf 69825498701915) (lf 69825498701915)) (node (lf 1040503) (lf 990888681219424304) (lf 1040503) (lf 1040503)))) (node (node (node (lf 598041) (lf 9445881521099734106302) (lf 598041) (lf 598041)) (node (lf 128104984289445) (lf 1135014319085289502) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 9372081002112122585152) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008067021611172) (lf 120952453726220) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477609) (lf 963877535526600768) (lf 4362477609) (lf 4362477609)) (node (lf 14966972559) (lf 135802974158860) (lf 14966972559) (lf 14966972559)) (node (lf 15906726115) (lf 693635711039127572) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129237020685) (lf 3293511) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543129) (lf 8264843990133075312664) (lf 4362543129) (lf 4362543129)) (node (lf 103972048137830297449857048) (lf 12013207620) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 62129722499121) (lf 891800692518862880) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1008911880453079192) (lf 3424627) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194702) (lf 720660604922314764) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956185273) (lf 1153030364848504900) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7600842271574514024582) (lf 70926889590881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1417261) (lf 878307491996762156) (lf 1417261) (lf 1417261)) (node (lf 876621) (lf 1026930673720262728) (lf 876621) (lf 876621)) (node (lf 9076870068535266164902) (lf 1153042459476590604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429659287) (lf 3359007) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 1035937878545055816) (lf 434227) (lf 434227)) (node (lf 51133264076869) (lf 130853897093132) (lf 51133264076869) (lf 51133264076869)) (node (lf 110016824881924623630434348) (lf 792714904183635988) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 52231030448159) (lf 3408215) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228341787) (lf 9150539907251877609496) (lf 4228341787) (lf 4228341787)) (node (lf 14698569883) (lf 135804584968272) (lf 14698569883) (lf 14698569883)) (node (lf 2023651) (lf 8707655926492527198244) (lf 2023651) (lf 2023651))) (node (node (lf 55528357404677) (lf 3359103) (lf 55528357404677) (lf 55528357404677)) (node (lf 141300197744801) (lf 9298113870836938735660) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010329633) (lf 891800691847462924) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816731) (lf 1071986461069115460) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 548883) (lf 2072701) (lf 1044943972181082182) (lf 548883)) (node (lf 88255274414894044227608580) (lf 3309953) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248559265) (lf 9372062976718496792620) (lf 17248559265) (lf 17248559265)) (node (lf 53332555735073) (lf 1044923081459761164) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 270351) (lf 70926621089889) (lf 270351) (lf 270351)) (node (lf 7315234853) (lf 1026927928967725100) (lf 7315234853) (lf 7315234853)) (node (lf 876635) (lf 9371981927318366765128) (lf 876635) (lf 876635)) (node (lf 57731273498697) (lf 1062977062656868364) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14429642887) (lf 3326245) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 1117002671837872200) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632900) (lf 1112485874513608718) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590573) (lf 1044916484390289428) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 105014166282395) (lf 3490139) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 9298167903037351002136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605909) (lf 130849266335795) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056371) (lf 990882084149559332) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 141304224719085) (lf 1062970465587003472) (lf 1597603)) (node (lf 8412526037914533249156) (lf 878288799225069596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 837768494254080052) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106993846205060452603936802) (lf 891809487940616204) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1204243) (lf 1157564759124410560) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 1035935128356700206) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448837) (lf 1035953266137808996) (lf 5436448837) (lf 5436448837)) (node (lf 62129453998121) (lf 738668409583337486) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1269787) (lf 3391797) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 1135024766928781398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 135800021450778) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438291503) (lf 720660608143589402) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140627843072142) (lf 3457381) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980123805) (lf 9150485866255372320796) (lf 16980123805) (lf 16980123805)) (node (lf 123709890863261) (lf 720654007852449804) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980582645) (lf 96762929381424) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 122887) (lf 115457138711704186634747966) (lf 1071984262045827160) (lf 122887)) (node (lf 1384489) (lf 1116999920441557020) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 128108474425509) (lf 130849266237452) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 46732801155093) (lf 3293449) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 1144021519816441908) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465167) (lf 135800021008396) (lf 5436465167) (lf 5436465167)) (node (lf 1117020816129425608) (lf 990869989521752078) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 8043618172539877081226) (lf 3547567) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023615) (lf 1117019164512288870) (lf 2023615) (lf 2023615)) (node (lf 66526426882073) (lf 98418102403120) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856946225) (lf 6493992592248802672672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123705863954589) (lf 3260783) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 8265042157312772997160) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 792714901499052044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023655) (lf 1153018270220681264) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1269899) (lf 70927023841401) (lf 1269899) (lf 1269899)) (node (lf 1044931881915957412) (lf 878307491728326696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5973352521) (lf 8265105225299742343240) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 140746078945292) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822230220957885309074) (lf 3227925) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524526761) (lf 105562445316160) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901350691461298487368) (lf 12013207564) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1941613) (lf 720657309608706068) (lf 1941613) (lf 1941613))) (node (node (lf 121506840682651) (lf 3260747) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 8265006119719660945432) (lf 12416622761) (lf 12416622761)) (node (lf 6376087635) (lf 129754385449028) (lf 6376087635) (lf 6376087635)) (node (lf 111225898279995991999184944) (lf 1062937480238071840) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 811043) (lf 3424633) (lf 811043) (lf 811043)) (node (lf 70922862469153) (lf 9150449846254446313516) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371950412022486253726) (lf 84667764260876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153058410315186360) (lf 129749620490308) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 1204357) (lf 68727329366109) (lf 1153030364848652358) (lf 1204357)) (node (lf 125906229436579) (lf 878300893584719896) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197630113) (lf 9371810776238875213870) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010214945) (lf 792723697592205324) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5436088335) (lf 116061638510497148659695712) (lf 5436088335) (lf 5436088335)) (node (lf 59926403915789) (lf 1116999921515298860) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 9372081006510169096264) (lf 1794253) (lf 1794253)) (node (lf 62129454243881) (lf 1153051255569743884) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214797333) (lf 3457321) (lf 2214797333) (lf 2214797333)) (node (lf 31339638464533) (lf 1144024269602144328) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960574963860) (lf 135799216144398) (lf 120960574963860) (lf 120960574963860)) (node (lf 1067481769849749676) (lf 81369766690836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 105014166282383) (lf 3277149) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123835) (lf 9150341751067296202780) (lf 16980123835) (lf 16980123835)) (node (lf 53332555767837) (lf 140754065293392) (lf 53332555767837) (lf 53332555767837)) (node (lf 9224480056518695862450) (lf 90165859713060) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 172037) (lf 17249050861) (lf 1062971565098647632) (lf 172037)) (node (lf 3154452519) (lf 878297595318222876) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 7896107282434980642868) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 999895880608120844) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10134659219) (lf 3162371) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 1144021519413788718) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241755205) (lf 1135043453861691504) (lf 6241755205) (lf 6241755205)) (node (lf 108807751456828358694338600) (lf 7305703364793423233038) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 50029859659795) (lf 3522869) (lf 50029859659795) (lf 50029859659795)) (node (lf 319511) (lf 123154631360608) (lf 319511) (lf 319511)) (node (lf 1108003719927611542) (lf 87966299349024) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110621361578709332299202606) (lf 792718201376342042) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 35736342749209) (lf 3424615) (lf 35736342749209) (lf 35736342749209)) (node (lf 16979959965) (lf 1116978477548830748) (lf 16979959965) (lf 16979959965)) (node (lf 9298167940976811344076) (lf 891790796242665484) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980549861) (lf 1071953475719954480) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10134610055) (lf 141304358887647) (lf 10134610055) (lf 10134610055)) (node (lf 7046766629) (lf 878300893987373086) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 9371954901322555981888) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 990900775847247884) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83418980840614172431630340) (lf 3244301) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583703087) (lf 1008913531397734458) (lf 7583703087) (lf 7583703087)) (node (lf 7449862223) (lf 135800423710732) (lf 7449862223) (lf 7449862223)) (node (lf 1117020815994978472) (lf 1071934784022380558) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 51129505521691) (lf 3260741) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 136352529055856) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426865689) (lf 98418102501424) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084202545) (lf 792721499911225376) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 9150485872852442087464) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195735) (lf 81369766199308) (lf 123710025195735) (lf 123710025195735)) (node (lf 113643749955258445950943320) (lf 8781695110963702595632) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1171471) (lf 70927023808625) (lf 1171471) (lf 1171471)) (node (lf 3959808045) (lf 1026927928699289640) (lf 3959808045) (lf 3959808045)) (node (lf 1646790) (lf 8412724213885960978504) (lf 1646790) (lf 1646790)) (node (lf 131407277777063) (lf 129749620555788) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2080579607) (lf 3424537) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 1135014321366990912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916691) (lf 135804584968204) (lf 14295916691) (lf 14295916691)) (node (lf 62129722662957) (lf 738671708118220820) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (node (lf 12953526425) (lf 8412616101106624823320) (lf 12953526425) (lf 12953526425)) (node (lf 14967087323) (lf 108863664291910) (lf 14967087323) (lf 14967087323)) (node (lf 111830139851395718072385586) (lf 8560280130087163756576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705503264) (lf 7896107278036934131756) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 70925010329693) (lf 1044919782924828684) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389615675) (lf 129749620555844) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347548) (lf 120952453791824) (lf 1204359)) (node (lf 99517145063557) (lf 954870333587488792) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 900815590502498350) (lf 581699) (lf 581699)) (node (lf 141302345474209) (lf 90165859352588) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 663565) (lf 141304358969569) (lf 663565) (lf 663565)) (node (lf 15906250925) (lf 878304193596047406) (lf 15906250925) (lf 15906250925)) (node (lf 1794255) (lf 9150593984532266614870) (lf 1794255) (lf 1794255)) (node (lf 66528037642341) (lf 8117234003248553295886) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84628054252200188107210772) (lf 3260715) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363716797751741530132) (lf 116561319690324) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134155184283796) (lf 98416223354900) (lf 134155184283796) (lf 134155184283796)) (node (lf 1957999) (lf 1062930883168305172) (lf 1957999) (lf 1957999))) (node (node (lf 105014032031887) (lf 3211615) (lf 105014032031887) (lf 105014032031887)) (node (lf 12550774941) (lf 9297933718055750565916) (lf 12550774941) (lf 12550774941)) (node (lf 105180088500219139439820828) (lf 1112519965414375528) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8121131093) (lf 1062939679261327396) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483134469) (lf 16980549853) (lf 1071984262045827152) (lf 2483134469)) (node (lf 11745435815) (lf 900805696709787676) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 900822187572265018) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 1153018270220419084) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176731410598) (lf 954870335466537012) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241755149) (lf 135800692301860) (lf 6241755149) (lf 6241755149)) (node (lf 128108608659625) (lf 8781442890692871716878) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10404369013426501148690) (lf 3506487) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515687) (lf 1135030264486920288) (lf 1515687) (lf 1515687)) (node (lf 48934106603593) (lf 1044923081459916832) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144045712696983726) (lf 891797393983979546) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6509830173) (lf 3342697) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671697289372) (lf 7822320294045380313118) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9298154428528259072156) (lf 999877188910170124) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16443547829) (lf 8560181059691454447664) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13356032135) (lf 140204578824383) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 1026927928028200990) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973286983) (lf 1144019866925006912) (lf 5973286983) (lf 5973286983)) (node (lf 1062977070778040484) (lf 1071965570347876364) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477613) (lf 1144021520219095098) (lf 4362477613) (lf 4362477613)) (node (lf 16040714439) (lf 135801497583628) (lf 16040714439) (lf 16040714439)) (node (lf 8255299691) (lf 8707908115977032499214) (lf 8255299691) (lf 8255299691))) (node (node (lf 18143888187405) (lf 3211591) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639449) (lf 1144050657881211000) (lf 3825639449) (lf 3825639449)) (node (lf 66526426767385) (lf 135802974158916) (lf 66526426767385) (lf 66526426767385)) (node (lf 62129722695729) (lf 990879885126303776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1008894837821505688) (lf 3539313) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325103) (lf 1035920280788975656) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099679) (lf 1062930883167813644) (lf 122610245099679) (lf 122610245099679)) (node (lf 113643749955258445145505848) (lf 990900775847247940) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 927828394254614662) (lf 70927023743041) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1342130966965370924) (lf 1135014319756378152) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1900745) (lf 9298167929425630068808) (lf 1900745) (lf 1900745)) (node (lf 9076870068535266394310) (lf 1044956066809085964) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268893331) (lf 3244315) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961000) (lf 1008916280780783688) (lf 105564995961000) (lf 105564995961000)) (node (lf 8043744303020015894674) (lf 135805256138764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110016824881924623630630988) (lf 8781388850795878055956) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 990879889489084564) (lf 3490133) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622809) (lf 9371846792941266337816) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 120958292295760) (lf 14967070931) (lf 14967070931)) (node (lf 2007251) (lf 792723699739787300) (lf 2007251) (lf 2007251))) (node (node (lf 29139809902597) (lf 3391869) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575585) (lf 9150485875051465343020) (lf 12953575585) (lf 12953575585)) (node (lf 53332690018337) (lf 738678302235164684) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980599003) (lf 1062977062656868420) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1335435) (lf 17249050875) (lf 130849266401360) (lf 1335435)) (node (lf 125906229436549) (lf 107212585173016) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 1135002771931398190) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 1062939679260966924) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 401441) (lf 141304224751809) (lf 401441) (lf 401441)) (node (lf 3288719375) (lf 954870335063883822) (lf 3288719375) (lf 3288719375)) (node (lf 1925339) (lf 1144037459111051360) (lf 1925339) (lf 1925339)) (node (lf 66527500738601) (lf 8560009904213916385294) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 828750302635278484) (lf 3359023) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101716973625493) (lf 1008923977362178134) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1112510064172433428) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856897103) (lf 8191345242015231868948) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7010483411371519295630) (lf 3309923) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953493661) (lf 7822320292945868685340) (lf 12953493661) (lf 12953493661)) (node (lf 105181121531399715324264476) (lf 1153057310131617900) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389566517) (lf 8781695104366632828964) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630814725) (lf 70927023726687) (lf 1153052355081388112) (lf 4630814725)) (node (lf 15503515811) (lf 1008892084880957468) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093634) (lf 8265042170506912530496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 64328208785445) (lf 120952453627916) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176664227982) (lf 1035935128759353396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 135799215603724) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 1071934784022282254) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6862900449933387776138) (lf 3408193) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466535) (lf 1117018065000661092) (lf 1466535) (lf 1466535)) (node (lf 66526963769431) (lf 98417297195044) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372022478413690945710) (lf 1044919782925271066) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 53330676293657) (lf 3309933) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 1008893185466564638) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034719) (lf 1152999578522468364) (lf 53332690034719) (lf 53332690034719)) (node (lf 974951) (lf 999895880608383024) (lf 974951) (lf 974951)))) (node (node (node (lf 598057) (lf 9445881521099733975230) (lf 598057) (lf 598057)) (node (lf 128105521160357) (lf 878296496611885096) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416069) (lf 8265096218100487585864) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 122052099571724) (lf 1892455) (lf 1892455))) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 1008911878976176192) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714383) (lf 5369126924) (lf 16040714383) (lf 16040714383)) (node (lf 16846266603) (lf 693635711844433940) (lf 16846266603) (lf 16846266603))) (node (node (lf 10477894764999764770828) (lf 3342663) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8120705081) (lf 7822194189957278826520) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 16576610372) (lf 1794139) (lf 1794139)) (node (lf 70926084153425) (lf 87966836457504) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1008911880453062808) (lf 3506547) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325167) (lf 783720900679024684) (lf 17114325167) (lf 17114325167)) (node (lf 8265145767599913156766) (lf 738675003700232204) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153058410315284712) (lf 5906235460) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 122893) (lf 70926889590849) (lf 122893) (lf 122893)) (node (lf 3288703013) (lf 900827139401121836) (lf 3288703013) (lf 3288703013)) (node (lf 647235) (lf 9150611991234194735176) (lf 647235) (lf 647235)) (node (lf 9076870067985174806694) (lf 1044957166320730124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546515) (lf 3178789) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 109960491827272) (lf 483379) (lf 483379)) (node (lf 51133264076821) (lf 135805658841100) (lf 51133264076821) (lf 51133264076821)) (node (lf 110016824868412175078228012) (lf 8117360107336654782484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 52228882915343) (lf 3490135) (lf 52228882915343) (lf 52228882915343)) (node (lf 8254873627) (lf 8265105198911463276568) (lf 8254873627) (lf 8254873627)) (node (lf 16846119067) (lf 127555362160720) (lf 16846119067) (lf 16846119067)) (node (lf 2023635) (lf 8781442902787499622436) (lf 2023635) (lf 2023635))) (node (node (lf 88253503491431971867082756) (lf 3383707) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526449) (lf 9298167914032467279916) (lf 12953526449) (lf 12953526449)) (node (lf 53332555800657) (lf 87966299193356) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114816699) (lf 1153051255569743940) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p36689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fe5708af110e22bb223cc03d090211fc23c85050b3a109c4c7c98f1392253a8c0d181028145660c29158a2f31ff442f4911a2f22442851c7c32145462e304859a8a5f1f2429751898c2a213c3ee88aa935f27a44d7518789da1e3a8c2c7dd069d460e00c8224a303005c03b517f813239928bec6030b2d45ee11b82b691cf278447348f391e645e64f88948a26715bc89951218f9244828bbc6e30dc21e3a03dc06500f545d68a4834f0fba22b28b9c22722e30c7c1a7516fa022402c2679004a02313142619010a2db18042ca516b9c96020c7605169804a12928a7c615229d459e42c85e2a2cb10843c7516387be0ada8b0d0971371235649d88d4931727cc4c5515f8ade178a8aec56f109e18442f1515b80ce456605890c4a2af02c42bd8140a2ab1f243e285e6a2a7123c24587c90f8a17724dac0330c72093c4da8428a2a305cc0ef47db8fb61e3a8a7c84f0bc5453640f882b0f1d452e14982eea2930ff4206834ea28f1234249914586160c24014506ba0d61bf24dfc99b137e1bf28a1ce750bfe39aa8a0c1910bbd44fe89f91410be617fc8245141a27e40ac2f59032a27f17d43058601204544f60c5818f069d44ee1188212a273266c4df45e586e6048a2f0c5e5092e178289bc1010a5943b63e283db21d9217e3e2885ea26b1e143b98512a267184c2da496b92d61222884c94b12dd1f8e3e187e28a2f1f0c28b48c593c223123f3c7c30fcd27f688489fc937727cc4dd507b8f8641ea877d0ef062d44c61bb907aa25f1c2c14d438185fe04a41c0512d93fe27f2895c7c306ea1f82894c56b02fe04c2893c345082144960548130929727cc4a55123826241c446545178d8a145a890c4ed0a5d447e46a893b12a5251e4ca89f112d925164a2894713f524a64f48928a23b031c18b493993fe24e288dc3dd056944660aa8edca22f08ec33d5115927e0fa25a6c3d11699444e7728dc9029a3b72888c6450f1d443e0d28316a1d71f0c87550fd875e1c3a875c37521d527664ec8316969b08dc17582b4965f1f0c36087e095d71f0c8754ae78f760d6487e4adf87be1ce24bdc97b165e2d344458ae692f72bac4bd888715bd25ee444888b165d24be3dd879720d21f54884897a917b22f4497431785fa0c5a886c7c50fe6216a885c08b1b6944264ff89e2921f275448741a18baa0682883c3070ffe0e1a882c94113cf27a44f3510380e22482880c8bb13d943fe48789d513d543f63ea8315034b249c4f241a183420d140d250fb82a6377287cc8bd128943de314865291df27a447750f58f861ea487883370fc143ce3e187ad06d61f824ecc8ed022d22fe45f89d90edd23b649388eca1e318a433d50ef927e249e4fc8926a1db1ffc42f4931917e24c4198490d928227a448649ab93fe26aa875c7a70fc1274e4ea89d29db7056c76d50e98f0e0d3a873cce100fe3432872c7f30f1d438e337834ea1c31edc19350df927a0fa2599c7c507be217c430878705520d3a575caeb111a2cca86ec109069d23c60aa814d1dd122ee45d88f0a1b70c1c3e287ff0f1d0c9e1828326a1b33eb44068fa8a1ab435486bc285050e38ca86acf7d0512383a856d0ad21a701fc04580891c5143464d589ff121142ee85d807f01163852867c9ff12f50aee3f9885c85730ae41a182baa19b432406650cb83d20912864c94f11d3272447450c789da144a862c5750281430e3e480fd09da14b2860c7c30f522dea85cc7c3217142fe85e8093014236c285ecda7012e3a7285dcda92143025c753465d8f86428232bc7c7047e18b433c41258cae1dd432e411d824a0ce408e50b986ea1eac3f250b7989e327c4448ca2a16b314c657886d196142ce3da8652a163226c1ea885e88170dcc13543fb88160fec1a750afa12618d44dac9510d5a22de45b89b4a15b42b405180971b5542b675880951b6126f64de894d93c22532855c3710fcd26062ae8935929627cc4c04921854a0cc449089e91269110e20e8442a1531f0c28bc3750fcd143e28787770a2d429e3b987850a192df61b980fd024509b611d867c84cf099c19b826c96f70dd43f2453596f62df45c085351709429606e8512a1470ddc3f350a186ee1f925bdcb7916fe14e45bd4b798a7e15245bc509f80ca01e284ec2430c5219e284dc7a90fbd426608285db07c214b43c2885ea1231d5c848509793e2244284ac4151196252421384f900da05242db5093882a12c431a80330851424625886350df5423e468908d9392263a845c415096218f401f8428a1131ebc3c74919916e2462843c6db0949421601f841508520814841c951120b266c48250818aee1e3a83fc8330f1d244e4f98912a0db41b4489507d8db20a8413a507b8f4e1f8a83cc36f0821276e290876f12fa25564fc89da920327c44aa48c3920227cc46150778daa1bea83ac331124a27fc4985073922227c4465506787c21fcc83348d793e2235a838c9f111e541be47a906d93e62362835c9bf1336234a481c9e1120541a62748520a0cf1f142ea889310bd419626d873ca0c71f1c11d834ea0c3137c03e505f841a086c014505d81fa048282dc7c50e664166121867ea0af1a0c3438c88a0ab08ec33c50538d061894321505186a60bf40fd8314a09f098412c834ea09b0d4c1f542138c4a199a104c209042600a23e7c7bb0f9d2d8e1a9835d16c5) (ReplayFast.packedGroup 6 0x135c5bc49558bde165245ac91911690dfe1be837f12a9496636d91b0a4af23a4468525591ce23da919c7ad246531a63308c68a4a7038c3dc80e4a4a3185c2da513b89be44ea927c70705f1493688f8428a4971b7c924c6dd0f1d491e4ac898ca48b146c21a5243850a474636c81e323a141fe25d84a50b6a1b7c83f5241a32e1e3c36f84a4a47f18c4214523d926e265a91dc6d9126d48e633c87890a5947d626591f4a46f43c439c52358db642ba919c36b0fc548c605984f681db008c11240e781da003c073522f830a01f2916c57d0f1d48ae82b82af00f2063c0c5913d209e102417b5229935a261c321518d906620848cb918d0f1d489e0c291d4a44b1b64471522382a24492910c6db052a1c3a909c4af2425487e26c909ea43b1414066521b8a02109a90cc8270f1d485e25d882d0e15485631c8428a42714142135211915a22ac907c7f310c548361ed87ff10c544463259110a41718a433c5209891612643875207a27a01dc03d804f05560d3a902c077009e0d3a901c4ed0a59480636d870ea3ff13742f151fd8ac2165a8eec56123b947ee21a91f9084d47d631c844d23e947e64808948a3ef18e42328428a3eb10a43308949120210da8f9c64d0e1d47c62e3899912b547be48088c0a3c7478c8f451ed89de02ea8ebc8b912a527c64f8884f23ad47ae42785dca3d302a40a98130a3cf03fc0818028a3cb144c2db506d80e641b413a51e391e647128f0c1e304e9477e4a4856511c547762f58596a0df41bc03951db896a20343ad86fca3b309d448d896aa3af127c39a466983d619a28eac163229d474e3c2852ea3a30a8c13a51cf8ac225aa8e6c4fd084d07a60f480288267159409951cb881e0bda8e4c15d006a01b28e3c57b13e14716282842ca38718a432a51c1909e22a28d9c041236546fe4e5872aa37b41c42b28131000e238a8c0c565026b02a409a516f8cc210da8b3c43722bb1cac8acc9cb12b9453e0588140a2770abc84f5123a09e0bda86bc18d069d42be26b866d0e7127e62b589f8a14b0abc03d50958232046c1a7506989ae1102334c6470cd218ba82bc2af09be01ea826c4d900a601f2808c0b101c92de6336844295cf13640298076940f097417c49ff896642524dac465136927e601a912293ef1e64573492f8a7224ba4f9c465215d27c626d914e93d3136c8b349e18f7e44ea4efc27f21ad23c60a888f093bb1ee485249d58aaa2de2109c7bf0425199e3df8666884f1054213442b882a10aa216c4150859109620a84248853105421445218f8214824e4c7c120d11f4e3dd87d28faf1eec3eb47d18f761f423eac7bb0fa9148e3e08522908f1ef44234433882e10ca21bc417086d270e342905686270bf4189431585fa0c5218cc2fd063110d620b8434934f0efc82649a582c645624cfc99f22dd268e26e9180933f1304808499d89b645724b1c9e912c524ee4f489a4917324ec45c491b9276246a483c93b120d23e649d88f891d724ec475493793e624da004c9f3001115b64ce856c815b2674056497f933a25fa4bbc99d12ed266e4ea89a6923b275448e48b193f222c24cac9f913ed261e4fc89a291f727e447d491f93fe247a47ec9ff11f9189e4cd8626930b266c503498393922612459c9e1116525a64f0898292b327844ac48e393e2238a457c9f1115d259e4f889c292cb27c44ca476f93be1dba4b1c9dd0edd189e4cf86268adb261c2b6448992ce12224b0c965091124de4b18488926725a424448e392c21222198c937066123864998330815b238c05648b191c202b2004c8b1001122e645c8008916b22d400448b391660022457c8af001146ee20a84650c6a00cc8cfc4b1233d44c63e19130a22f1f1c88b513789e644da15dc7c505752cbe1ba8b2ea1eb1acc87a50f18f8e43c2858c7c52161431603390c4a1331f1484c509b8f86426a855c7c321552dee3e18b7aa13b1f1c84e426d8f8e09b20a1c067028504fe033813e828b019c0a2414780ce051a849c4652125111620e8444887f107421f407580ca01d2830c06520c101f6032807c90b71f1442d4b6386be2d8a1c3c307070d218e3e2886290bb1f1442e414180ce050227bc41f09ed1f963e187e48fc31f0c3f047df8f861f7a430c7c510c102ee18580ba8cf71f1c33d50598f8e416233fc7c70cfd19de3e38676a0a31e8c82850558f8e415233cc7c70cf119f63e3867c88831074220462f884218ba0f6c30903d901de03280768a571f2429545338f9214ca296c7c90a5914c63e4853080f3137c03c50c18d8243028dcc72d0b92271c4ccc9c91331448e0a880a9224601b28dbc675048946d63e686b0a3670d3c08d831f01c546c626b84a4a32f15cc8cb515980ca45628d7c51b091210d44b189f312ad46b624584970b6146ae0328185218a076c00b80b507f2102403a91a9854e0d3a4e5c99b1395469e41f872ca28313742b786132281469626f82af0e71468e32f86caa3431b4c39650d1a1a2094a8cfc429233b26f437d48c9927623224aac3310ede2554499422b84be0d3a111c22b0022088a03cc06500a20ac403c519b86ca0dbc0715199832a0d3a8cbc5710f1d45be8b784c9099640c247ac9f311e9465601180e8a3271b3c36686290cfd46463ec88aca31f11bc365518180ca15ec0cc9180919b27cc466518d883e12928abc06722ad)) (q (ReplayFast.packedGroup 6 0x10929bdc82f0e194de61ff825b05f14ae62b7861125710f1e1e38278a5eb0d5c97a526386b21f4a02ac05524c54dde0cc8146a6eb20fc394519580824654114537384a643fe87f87d49fdf4dcc80e845f1fdd4dce23184671fcd46c620e91b0a6e3014c26c8440a6df03f42974987930e27928b4d169028949960059264a6db069418c536b808203a40118226a6d33a3c04b903ca6cf20e441b86529daf153c3cb87d29d57168c3d8883a9d5317541f088609d4b3b5c7528ea90c6a3aaa76bd3670c7218f476b53679d7a18dc75d534980fe3a625e5d349179e1a2c5e55365852a4bc29b1c0971d994d8625884a71cc54d7e25984ad1ab14d763368739056a014c2968444992f0c1c1828c96a32320a48c8535b82e60eda9acc46708c6115c7e95357a6ae400422f8fd4a6af113c2298fde8e0303d4497455181ba154207dc46308ae3f6207bc0fb01ee00a237cc6f908fa1c029aad355197e0244672535581060274687535382e6387641885b2992f05cc203883107692e1688f806c970338ec0488dac96ff19148cb4b759b4a02a46d149b5820200a22abc6730889154e20a89b48aa31ee419345458a8a38cc6dd80911cc515162a28fc3010a3ad22a2c09d01063b322a1ce1d0c7a3a1a2a0c5411cc2129c7214541896612b47f2453d8a7a150c2a08b6d0a7e2dd22a0c5470a8231d22a1c53d18ce2dac2aa8c6a8a7b14f42a18b7f0aa22e022a1c5570aa6325a29ec53d0a8615145c25351809a1334039534f81063ae29a6c4c30be6139a5eac03d26352f265ea8bc8a5231e64948534b93ce27429a4c6a50d1e32125ecc68d0d461a9c5ec5347893e125c64ac7c70f8a1cd2649c0550885324602080e2986f02bc0714bbb88b211a4235900093ab30dc5d28129177514d629a89d51922150429d8c949923324c2a58c9693ab153c4ea854719212f569a393490d4e1a645ea5349a68e2f6c3508caaa68f1a8c354869d17a52f265e4934718fa1a7c64453478d361a9463f4bc9979a2f3c34b8bc8a68b1ba4471534382f214642e5534182aa1594098533fa11e165a99ec561098624da2dcc04d086d16ce2d9848f0b714cee846859ea67320fc2e45337923209da99ac96512914c4e9898f94a6670dcc134506b897241ac036533188060bd2997c16721894cb62bd81890bbd47a62b291e8a65713fc8ee5329931e16724c9c8f913254c9e26885c6a64b232c0365323823610240ef53218b921b6491e531f884e263c2cb4bad907e2eb298ec33702414c6e2538426a6331b5413c5317809210d298ac03308c6486a989c0971c391c56430885b066a1dcc3f1470d8e1a124438a5311848619e2987c7f30ba242c28a2c57b028508f60149145047a0d3a486c90d07e11fd63fa87f709494c361bb8122a6170f3442353098d0a084a983c00b003208a2982c2b3031e01ea981c2a104ed2dee45588a90f4e2dea980c7f3112620ea97fc7990fa94bf63ce859310253b56815808b1da9487e029921e86bb1e741ae911ca5f73d5c4068f5aa2031e5c2a7811722021f4a97cc3c307d91dfe3b8877f0a254bde2a487d2a5eb031c08b49478986139c4a385c4a5e70f0c43f835f0fa644141f652f18db61c42977c7f310bd4bb62b784db09494bae2f684e6a0cb213c83246ad8d5a22dc4ae52e987c2218a973c6050e9a139a2c2c4e70b0a1bda972c1e5046609d2971c25325c3243c4955289a512453a96dc25325b6190a96fc19103b946ae0b391aaa5bb127c38752db930e242a96cc04f07f547ae30891eaa5af15d40a251eb89b647aa96ac1550aca165a244c489211a1652969c1630312453a968c7c30d91492638a870f0fea4922967c25d052a0be2966c28503c601b445988cea59713740c88076a50b47742b09284a59306440ed52c7905a185c2da849f0e154b163c486e4a5870a7403d400983c60022960c11301994afe20782f8a57b46f44b652bb91c625b24e0c28709561d5436a86370df64adc483c90713814ae641685aea56f078c10052b592b225c2959d13b00a24aaa958c565126d4abe0c89056a55b25c427351ff832247fa955d057055e44f4204825b05dd4aa62bd81a6a54f23644a58426a54b1b6c39d51578332455a8dfd1bf1265420e8418200a1230a0c8484921806612bc27e846322fa263c21343c7878e248291dc4cb24754a8e8d492a1833601da94fc4dd00ed4a7636a88e2a53725644b052998daa24da94bc6d5050609d294ac6d504e94a4e25785052426263c8fe529186b21f428cfc635233d4a3e4888428918302a401e928e819722bc46088e500c607cc065528fa4c249ec472847b20e204c2946c4b1084d49b6054926ca5171ffc1ed885ca5130f640a25213807a484a943c2a320d94a168468488a2fb13f48be5283820a14c2940c51b126b109c49a8558a1231b54848527f8ad649f626788e2a35301dc8d4909ea4f7140493090c9084d4936926806ca4f323ac4c952778a12492a93ac19b033a0d3a8d4c3dd235149ce279852ea3fb17c48fe527182d602c40a2526f841e00a2936c17b0ad604c2935c6d904e949a626f8076a4cf013c028834ea2df132c8b75199832e4662868c23121a22782932c019044d496620e9258a4c31404930501182d64042931c057069d498608880cca4bf1b4c39086faa4bb12ec419850b0b6d496e918878e96f3) (q (ReplayFast.packedGroup 6 0x30ac6148c230d2e3652081c2af09be1b6c8d2913b0e760bcc17a807b02060f841b69062a90718842da54418f9204141a752d1905e4bba65dc7c725a132de0499481196e4b3c04982fb28820bfc18082fd00720a7415382ab197634ba65bc093196e520617a84031a5d32de967809305f6510417f830105fa00e414e82ab1a5e100c0c582f9048e32dc8274cbb88060be41239481196f32ec65b86d904f60a14a2281fea903100c17c92cf00ca413c02780770916125424c87110e1e20d441186450f1e07b405b8029008651fe0b7909503a94b3e32692cf04ba1c341d08222a8f306548275441855e137c36d8c9522761cec179807b02060f8482751338cda4692697c0971a5d361e04b8d86840b0c0417e8039050a18e410294789b3312ec41c8173226536566ca883f1b31259e4b3896ca34f133c8d34c2585fe0bf46158c270e3a3092a16c7af0cb150a61ff82f8840b2454481820497ab14045ea541f8642088a929c10124a5420e01f9082a59b00dc96651e3807a478a93dc03d24f5503e8869428a8131e6ca0f537590fe502221ac4c908694b1e2679374a20312ec963436386c64402979c79325e54b9e26292e6a3eb00fc8fa5261807a49824f8c4db13e123060a588c0a7a712bca20535986b250b200fd09b003d4d5e30a93d2a5ef21eca0751cd806647325ecd35926ad03ee23580fa97972f645e551f78f2e4bda8f9c03123ed189e14a91f28607106c31340ad860602b2458c3031161471601e91c493ef0bf44fb54218d065082a03c359280d16e626685b88aaf135c2ab536189664d829a9c61726a54bfe1ac92fea61b03f4986530589be4c128e4c4b72391471e0c491c6a303054c8c049e18d1227828cec4b1233a10a2a3ec89d226115461b485508dc303f489046698dc219a289bc7c9226d2cbe3d48b2ea8f71264388547985fe0c0413cc6d904f14f8625d93e0a8ef100c17c5475889a45baa39d10908514ea636c93a8a8e315d40b385b4a8df0f4415e546d90725172a35c18303a951a614291d8a8c30104a30525381fa149c929546789fa112c9c854658f6e194a56fcadf0e69350e1428d42a8c7184c2d853a580824e92a30c32103d24254648515b82d6456aa2fc4c108a64e3aa2ec57502da16daa2dd10909cd4a4e0ac9292a8b305941c18187027d515e1c7839b03a951560c494549a23363c68180851a2151562bd945382ca0502a28c29d00e5513e1ee82b6a89b1934112544b86ee1f8a8bec4af22f9512627f8596a88f1124845544592062452a21c4cf237d510627e91dca87f413c17c517183d245c2a1ed2330d9d27d645f89f51025459620f9164a4db052c93649c180622702a1dc7ab0fbd50e620b85610992238aa1bc7390e6e0f8437194358baa217a4e0c24f13814b4e2bd92d2a107420c214528182264a02a19c4ed0a5550c62b0927ca33f10548cf542f88b245ba39ec4d509b619da2d0c5a10a1d1cde39e84990e6d50b6a0381a5252150ae058813e83d3107402b81e8a48b1324922542990c243b41ea83b6a84f1fbc40954258f361fbc3768810a8471e8c18b54198f365062a10c2330e42084aa0fc6f5102150763ca869f28370d843e854198dea1fbc4084ed786c63b5aa0bc3610d4a1f5aa0ac717108d504e3c987d2a82303c408b4313928224a41428312a81f1e4c35287d0a81b08bc129540b8f3e0c5aa04c35f0f261fbc1f689451021501e3cc8314a80b227c1b8907aa8070a1c70454018aaa498e3cc9262a7ff1e9c3ef53fd9b4a025c9a453fb8e4621dc3f8930aa7f30f7c43053f787ae0e1a00fc01f001a4fd691990a9044d4fce41c829707754fc649e912d108d4fbe41885b4a7db0d2415f53eb8f72431a9f4c3670f6e086419347e58f5a1f92486c35b121a094a3f2c36b0fc94f9e14e82f6a7cb20bc38853e38f0a21729f0c8390e214f7e14484b900d94f764a68960a7b74f6c72d808b1b654f6e04b807f1d894f6620e841f26dd4f5e2458076a7ab1eac32e53d390a6064c2f153d186920ada9e7c1e320f94f3641b878e815702ac0778130a797014c01453c98b6a16c42528837104a14248b253c78636097c11053038db24c0a9e2c6d922b9171e26c805315ce11040bc85190b8d4f0e0528f5a8e5f014c4ba872f1396121c394533d89524cf29e0c04d22dd4efe24e8028a77b0abc90f53bb9fce025c72252bba576139a929d2530a1a03929dcc4cf107e15848dc51838016460a9dbc0190cae110a9dac4cb271d4576265915d271d4ece39589cd923627329d8c6290ced4ebe0408ebca3df47bc03153ad821617a40ee53ab821607528a8c40322a14ea648c8278a74f02d40c18140a74b0c8411053a380a62de29d0c16922ad4e7e0b7840707754dd636c9374a73b1944324878ea37301dc84f8179053a46e2397c4d912ea25b44e589650b9217140bc851900fa111414e865f0e5d4e6e0e38ae6a5bb123c96e5399898a129c909910925cd4e5e1b480dd024145a6033857f070a45a28e6c46323994e5636d84bb25da45e425251f186461e3a21ac4570092146c8f88434a58705e496153938066117c98d5391896600e4213538f809210da9c6c427131f263c2ca538b87a20ada9c4c07703ba013c0289148a70f056c4905385820a14b29c1c64d0e194e060c28ae6a67f0a1499f806ca6ff0644573537d929a) (ReplayFast.packedGroup 6 0x20f4aa58e2700a654ac28c95030b89552e217851b08de14c463355499c6619a471784a7082a25bc4a593151b8e26946f089f18ad64a62334c4a7032219a471685ff239a25244a6890112e24b2c9bf84e7008a389c3ac8745086e38dc4f88e348cd3064426e91410c2615bc28c85e3107a19a471a9549262e4dfc71355498e8a25744e591a12a8f0a74613466983221374309856f0bc6450428c803319ae129caa289e910aa38dc3ac860b09ce25bc4b6894b1202422c9c99093262a10a498b8e0f09f238c46e386311c4e05c402985250a5219b482685b1056219a2aa2c1911339451e36a856b27ba422a334c6690fb6330402091468fb70d3c11587db0d9127c632f89f08dd713f42ff84a7082a4d344b786eb2679550e28c9140a5d7130c975532f912a0aea28fc185265d0dfe28f837eaa8325c49a6553f906222b2a9ec065083a136490f8ae7031e44f411e8243226e1112a9dc4b1085226f437f553981c63b9aa9bc049248954d635a8444aa6704540878f0eaa631b4c26588e293b71b4c26589368a0712bc8e644fb8a0613ec4ed50c9a426432490e55178a3614ac57a54c7aa2e531aa97c3d510c145c602091709ef718f4143919c9ef33dec27e8f78aa5b146c088533ba676253aa95c441088a19b423b55298cea1112a93c4770885549605881a2aa4707ac317417d82fa1722a90c66d0889262e36986fc8dd7121c4a5898b084a1bac2ca551f90aa2012a8ec6310849546e0759519804608a2914c6252452199aa8bc0a3014237e2a8ac41d08d9535ea6b908aaa27078ca8454e7a9ce3852a88c65f107a1cfaa87c19915cd044608894fca4f702a40a5927aaa1b0ea411340018eae00029e8c34527a1542e4a891390df1542631e9082aa0f213c30888aaaa0b18f4a725503a532265a145c03f0c7a0a2c8ce5501860a0c2411354ff92024912a7ec03d0a0224d2a7dc03f242953e61a181a2a9ef0a7484854f58a161e3aa79c1690289536614194d920fa18c40f08321044d53c607c834ea9df522c4b64001853a0002a76c83d234153ae84589511232424636a828723c1000631a86d505064244000919ca9d346648ad54e7a11600fca6bc63d29ae2542a72c6d32339538e3aa87451f9d2f569a6910917a945f63a88763209545862b2814f22f942468489161252d53861eb82b6a9bf008c11054dd856641328b8c06502d6456c05880eb032a065c8b854a989b252a2a6bc28b22721b54a6b94d8a43b053c019810f015248726c3c4dd0332361c0a354dba26e00a2a6cc28320ed44960a59124a9af246448292b705924782a6ac44f2011534ea188988a9a30c6c110422b84ae08aaa67c5750b6d432e33790caa99b118c80f54cb88c640628fec15923f953260588169192147f628291fca98f37fc04f8e28a89f2b9ca27921ea98b0a7490f54c382da050aa60c45f297f11942279006a97b39842268e4aa4e3117ca4351338db644ca794c57524e13b6e155807b07a60bd2478c8f11db6055c0ae8f289db723c476d8ee0a4df087c93740ed801e03b2a5dc305061208a2a5bc4b300720554a5b908f00d94a8602792a0a973024c69854b78aca05542cd5061a0c2005c0a354b58f8a1f240c885e6a9670c840b794b188060eeaa57c48f093e1c42903d207069252b602891a8a957014c573818b235152a63e387c900a61112a53c1850285526e14a864d04ba32ec111830529355296276850ca94713143a6860b09cd447e036911f084d5286155818f00e9527e90988f323d1526e904949b054e0aac614949d8812098417c549ba13e01ec179804f031e413a081c2af184e4c1436d84df0e76040c17a8787081e217aa4cc297292f20e43865495a426447c8e44f738bda18147b954938c723dbe0f190829dd73dbc0ae8eeaa9230a5c9f0526b83c649aa920c4bb248151ee245947aa91f13143a584e6a91b132c98b548b898652262b588e2a90f118c232901aa4fb158436c927ca8eb0124a3a548584b60beaa40c5650ac23cf2a2bc305060e0ee29ebc30b060e0512824c5fb0c1e4122916c077032a46a26a1c909123e0a92102c095040a0a5c6a1520589ba066403b51d782ce06146cad0c51b0f005c03b4d4d91a201b2102c205012a350e04b8d4c9a7302c40b48041064203aa69bc57f2459342e27c80e6996f01248eb4187830e07a48d94c2ba4ee16da102c07f040a025c6854c2789ba064403d4c258cc24572611c013004e08825f0c61903b5200629785e6860320e41db42fb8636088a102c0932902024c17d8103196e12cc01c829d184618c41809477007212cc65b82fb0206024c14e8c230c620c0484e82ab054e0bac102821904b6200441782bb10460bec6c38c27184a0d3c9ce839b070e15f49d34801876636543bd8801227a0d3c388804f27ad0c0617f83011a7234dc36c827b08ca4a3a102c2ff05fa09a4102836706e632e46ca882f057630ac5f08c251a8530ae6ca839b28ae30ac0ef4d95877634be1d98d2982ca0e1a65cc7730f061962611c09305f6040c65b870d18460be420183a104460812611c70d105e208c90482ab054e024c17d8103196e308a615c185038e0e1c1d842059a7234dc1028d2898470bec6c38d2f1846309c614d13d2409309e04b8cb8984743ac42e836706e6308c573945704da3092611c2ff05fa06440c28387184e)))) (q (q (ReplayFast.packedGroup 6 0x1b4c01c84b3082a525427e8eef251a252447194310aca3e4c9698f2caacf135c33695691926559c82746fd8da61d1437e5581851e544aabfcd37028d3b0e7618ec508963b02761c45b08923b0aabec17926a155ee36a953aaaf3103caab5577aac61ebc367557588be5592ab9c63d2116254448289192ae353dc17b956f848e4adaab6d02909fa407aab5c64f0f66088aab4c4d70cda2de43668c9300ae1f741a79567855a214439b55638d9e1b34314865aa7cf103c03f80972ac64f9cab2c4631d89558e13e828f05f2097485d5561a76a497c84853e7812e01fc20784b30daa5584753863d2116078c4a890831232091c9f38274aac3103caaec25d2aaf0a4c17c55538f961572aa2c10b00c5162e01c84b312a623540368949082a1b4ca98858b2a75533e0298440a99315d40b685b486070c84a6441e783ce0c0a5c2c16b299d27c62a883ba800355740008b851f850006000955d13e2025c7dd536b8e8a53924f8c9f1170b025c00049f1aaba00042598039082a118c4f88f77051e422c04989511292254c7a88919120223545c295531df64dac0298fb32a6e3efca9ed4f7184d4daeaa292cb1f8a3efc369955693e3118caae8001096600e44f88efb262a024c4a489531ea2240446a8b850512554a5c2c4d909ba3ecca9b8fbe93e30004144955d1aa2353c00084b30072024c7a8936b002e013c02880531f6627c47df819125a6309c798953d1f7a140c0aa8b84aa7b05c430991b307a2076a9b5c04108c635446a784b300724b2c7df89f11f662b9c0bc818f03160614a9e8f31066e0c7c08d856b26d625244a9907111aa01b40a481552366039c7de80a7080204dc0ef837b0b460ed29b5cd511a9e12cc01c909308524e447e0863109f208ac9b549f188c612cc20a95370992255c4a585031f7a26944f88f30aabf1b0c23b532582a249fc992555d812a0002aadcf670c7a3d2aaacc61322bd38760ba8e1caaaf50c493f8fbd134a3cc2aa9c06d2392554aaaad4e71291554e0a88fbd2aa3475c798554589be53dc84f5525815e5492a95c1670aea529aa73c4c9291153660498f648daf1b5c81b451d9f32147479654d78e8e1d5c81b54c7884207ac0144f958c7a18d47ca46d7889a402a2b4c6d70ad2238aa21c7af0cb527f64fe8846a87305cc2d953ab86ca0d3a8cfc755233d4cde2318f38a6073eec2258fb2a52f3ce42258f36a3c715948f151db8ad6510a334d21f0486513a000c0010cd2118c72d4001a3b6000433494c726c2398c7148de71cca1b4c0c28e5b082a0a0c15092971cba473414189511292246493e93031cbe0dec0b29144a52f26940b385751b9a529c1bf837b266e25428edc0010cd2531c7318e291bce061472d92971cba140c4a4890112a244e436a828323b6399c8e38e5f2a6e392c0299268a52f061428f801724d1486e9d5806293d313f499485028517252428140018cd2531c9b08e631c52396c000800b0056535c70a80410516373498a894912024b2c5738e5f2a6e392a145c1911cbe062c0bc800b1cb610540208dcd262a527c4a48e5d120254dc72584d9051654ac732851d8da649fa145ce5f1cb61464296954d09da17d49a98e66800319a472d8e291cc64d84a638415000239943a3828b15ce392c4f48e5f0a3a39748c4c5030aca55424f4ce5b082a15ac28d89db12ae523228ecae71c9613743098c27053a1472145c6691cc638a40008e650da61d1c1458e151cb633946709361298e10540c781910316397c2b584cf291225ac4dc894912360dfc6e690931cc208aca6c437f807a486a159c11302a60332000c6691c52398c9b094e709be19a472d8ce519c238a47319361298e4a5c982807915ce01ec6148e4b0002398436a8283056639748e68951129244e4a1c91db1cbe399c2039188856719a426f929700ee013ca638ae708de4c147148e6326c20acc72f856b06fd0ace7318e2909be01ec0b982b293ab184c2b789e885670acc26f81270c2615bcaa285e31cce21543ad838713a94a5e26f86691cb633946708e291cc64d84a638179031e06440c58e5f0ad601e41bf8e5d293e17ac6e691cd086a253c725908d00a654ac9e99137029246ca1bfce5f1cb6105436a837f008a014c72584c9235d0dfe6728ce109be01e472d8065213e0a741bf8e4b083a54ac89b802903c24a5c48a894d262a37340b891b2aaa354c44a448f9a44a252231dc4dd032201f228ec4cb228215bc28c85e3291a20f44ae89cb23410dfe9828ce509be338403c8c2906a200cc66f8ce3082a4b2c03b909f1cbe05e40c2829d09921b541418de70ad6522494c91d912d625244ab800503ce079447c8429262e04dc31d851d06fd553e39986c8aa0b1d14a82554d822653f2aa5c17915cd552636a919c8b0b25c42c255038aca14140a98596a9df442498d5345a9de4d327b7c21101cd38ce31c827f1edd19a622f86688dd724dc4e24669a98e028c33484c10986389c9bf8e2e8cd3028c7158e33094e531c20a86691c5e17cca818e2d09fa1bac8e685611292253c84693450b29540e05194c71c6638ac3348e2f094e1054a818e350e8a1b4c9a6896f12da252ca4493151bc226946e35503814638aca638e330cd238bc2f98cd519ae129c20a84df2a924d343aa87591c6238dc8eb930500f2185c6f08c290ad60ce420687dd1156) (ReplayFast.packedGroup 6 0x12f42c084a4a3b71b4c01c91db233a18d404b9038a3b71d14aba506b812e3632685c6d3091200e42598d0b081e5664214919d12a21d0448289192ae24c4a685c6d31f424dacaba919c8a3b557414e828920d63a9468582e905ce147415582a7051212247cf80971a7e35047c684cb25be4cdc8ed834ea66f35043ee92aaa5bf0aac15384dd0c2a4b7c614846f06ee464a955c46f2325342e28e829d051241ac75282ab054e342c19c8341069a013c61492cb097e476e04b8f8f2ad256b47c880b50a3d342e75282ab054e025c69f8d41293a0d3a28ecea505560a9c14e828926fe52a45738185031641ac04b86d3007212cc20a8d3f1f263cb41a7851d264a2524777928d212a05bc18e8d0aa0d7422c488926a9f3f025c7cd4c01a1223e7a37cc1632b1d122637c80970912521a4e3c8652aea1d4c81b46f98512025c2448ea50df20abc26f905700f24c1490f8c27030a271c60087531b0235fc614840904b60bda600c489012e0a2437c8ea5055e137c90f8c2720ae06144e380392b0a01e46c08d7f05264aaa4e3c039096610547ca842912922404aa48753200e40b479f84c9271e522432f86d10e711be6144809709121be481b87530daa46ea37cc489012e0a2437c8ea500721d0ca728635180211c44e34c019afe360426c94ab17a7096caab46f98dce00e425981251f2a10a4a728951206e3e6489c88b70ea6093c37c8c0105da2f4a4e3c29317e926ee149948493170d849b945cb812e34fa244c98b0b963a944dd848917b2111c9d194cc93772f649bf94ca9317172c40688651d4a00e44dd825d0512262c4e3846f20d60abc26f9057260a53dc17b818b0da21024a9d86312b4541ae2e582891316271c23789bb0b06219483586192b6e17bc1498bf0a0d7172c14489bb101a21947528039287a18c4abd49c7901a3a949bf8ae7243e061415795b70bde52dc04b8f429317172c14494951376097440688651d4a00e425984150da653944c58631012e26e4a1e943123aa3c4a4ddc5cb101a219475280391376271c83584df29ee5534368916d8c7a54ea835c80d0b0600e425995b10c7a422ca85953b129e1d64243908d2ada45b480f49c7901a00e425984150da653943a1898b0c7a41ac4dc913902920554a1889752b5e4b9c4d18f2c9377172c14789bb012e3e3a4ddc80d007212cc30084fd251a01a499d45cb9376111c75285cb27462f622e5c9bb088e3a9425984152b72532c5ec94cd107e1364573921f00a6533c22186d30e86133c0bc8185053a146432f91a723b6271c99b89990bf2172aa66c45f2999532e22f94caab734dfc5ec49bbaaba26eaad9c403229556564b391a6a87b0974965937f00160064237943d044d53de1578c27260a3254aca873a93770a247528039137653dcaa65595a4561e1c42f554d812e54f66a08d3f24554f8ea51910906fd26ee1448ea5096656544dd953d1d4a00e490f82e90daa56e43ac95731f3126ee4328ea5007212cca72863d13764f8cad780971f223e3c7c685f52b5a146c4d2954d1ddd26ee01c94e50c7a1d0c36988651d4a12cc20a937f15ce487cad78185031e0a7417484cf107e21848d38c57138a272c4dd929912ea262c2b5888509ce3cb2acac2891d4a12ccad995bb2a7b56c431e908b12a225244a69139123224044b8953d2b6e56f43ac85f92b2956f68059537203d56ee75284d929521b54adc8759293a3624a5555b98072467431e95b0ab6f025c81855b385121d0cadb95b8a7c74f8cad955b988de2fd2adbc03929ca18f43a188651d4a4dfc573818f10c256bc41f8c02ab6b17e427353e38c264f8aad9c0971f2156c604b8f98ab5b56bc25984152b5a025ca9b8f2d12ae15ac4ed55af812e3e4aad6c0971f194f8e9659141032215bc26e8c27009e14bc2f182ab27c53e8631e86351f4144564939114ab5718f431a8f9eab5313444714489899e1222ad3c80d1315569623190209d8301fc76055a38d961b3c65d866f0fc61de41a755a182e60ed2069c94f11d2034aabac7410e8640e2ab7c07f1da141de03f8eca9d4b01fc7524489901a1b4c25984150bde1584a1884891372108c6284ea5aaea01fcab78289007212cc31a842912a244e4752809720ee3b42ab7c07f2ade567e04b8ecaa3bf477c909559b80aa14a422247d58a9e1f52628c6d30e861bda37cc7530df2566c628559d8f8a1cdaacdc87f0d6141de3a99076ab3318f431a9312ab2f3a640a88e94ab2b1bec24184e6ab270e540a25591860a0c1c1d8558f816246caa85c63d2a16422aac6c60b0eb2139a4c5c743131555be144807f2add53de31e908b12a2241495b82472116254448c94f6aadf557401c80971d4e18f48458951120a2464753956f2b1953963a194e4ab1b3a9ca7bd4f72b17100c17b41878aea4e9c0c351d58526507a0c3c1710082019c2ba91d50162061aac4c8072965555e2019556aabb100caae55878f861f1445555499f2a5522ac2c6352a914f9e0ef883127cd560eac481de9d4b01fc75253e7ab0a16ca752c28927ce025cac39583007212cc3738ea5085225444828919081e55c4753558981f2076aac1c289012e4f9cac1958788ca3b2aac1c09727ce00e42598ecb0c6a10a44a988d500da55ec0a4840f100e560c76386170b66077cac2d3d51159560e40394951d2a52ce14994b2aad3)) (q (ReplayFast.packedGroup 6 0x12cc01c90bf1856025c6878d0d1d8e47344a988d500da05240aa9349052e100c05882f928b24ed2615c0971a1e0a5c61554cb905a185c45454b7852e4deaa42cd8f0e7151ae24f85b6a34718c48d15445853a4782a1ec83929325244a5786dd24ba1962a18c0b102c6038a9dac259209e4254a3553ab816210a4213863109f24b743868145072a03aa9b9c2851e953d361428f4ca6c719348ea5339a5ba15f48885183a3064cdc190827d04ba088c326917380fe45ca99bc07f2b3d4b7e41c84bb0e25476e1428f90985705bc2019591292e524441c84bb0c96127c615518380fe428614290a0a2e707849b145898b12109a8a7c4d30ad605fc99c50ef907e1712865ce95292a3b1a835d2330fc61ea41134fa187aa1cea6c7c2a91b1d3e7e0b4914e9f2b1de43f14ea58f8e1f0c36640c1818201b274ec40505f1367618283090441366e2028a069b1f0ab41a7458b809e0f4c2c54d898852109c31884f900820a4c19081752a3534fe1ff91989a17413c1794c41849e4ada618c293076d162e65d858a982b41ec3f187ab0b6d300602095010032013c8b94bf587fe0bda2c5c227040f0c149d541e1812e122401c84b3082a078431a909312a225244a9890511aa232404994b900fe34d474e82890f1601b47b482af09be44ec03c921f00f6005c00580451eba081c7a586d50b16096c8cc92751e4e539c7b142078292093c1038063061a030c085953883c3025c0f0848929b11e06020832123aa4e9401181eb216603aa2c0c29302da03b486241e18126025c24484b303c2091c12e95811e9507862c0878103c2162e1578bf483c31e042c08097091230047ae82891a6234d401c84b3082a3da4369858b03c23b9ca4a8f61182a18c432786470852465c4a8894912a644e448c89012a6223549da806d1862497c13b4c3182920dec09681431e4d3056244828903c23b9ca4a8f610da600e425984150526460c076807709ba3d8c9928f2702da43120f0c1e100ea006414993a483c300e4259829d05264e948ea81e10c624a3c94a458b812e12242c082890f023da42c58ee717ea1b4c244803909660a746858489054e1b4c6988d35007212cc20a8c1518823d8a2c5c09718020a243c08bf509123da43698f5d007212cc20a829d23aa18c421489511292254c2c589192a6223547b0827700da0dec0968f291e4d1e062c08097091234c469a8c311ed20abc26f8780986312cc04b848918023d741448f4b211625244808951123244e4373955b2ac1300604b85810912014c600913b1ed13006259803909120a243698c011e962b9c90f829d054e30c4685c63108525394a9d895112a63dac403891911aa09dc036837b02920a4c20283b6986312242598039051230047a586d31a6234d420a8c151ec630c47738c41a64a3c9c4dd9198986312241448c0123aa3d2a60acd311a6a26ec93a4c01a116254490f8919053a49aa5fac29305e51e0689d807900f60bdc02783d307fe0d3a3bec25d23a91b9602890ca8b9722749194581891212fe03f90be89133a94244921f17b212fa244c48924e212fa244c58104ba55e425f848908be56922c0cea5053a12fc37380390b02091c144845f0dca34fc2e546e58c7a4244a2292b68b97111c13082a70dca2b9c5ec45819d4a0aac15384bf088e1b9c144858117b213649bf94a915ce533c0c5852d0eee1e34ab187dd1851160614e84bf091200e42c0863d21222454481805f256d160622f8f9a8a3b05940ea44bf8a3a3a9425f9057030a0abc613921f0b02103c17a8289052600e425984150daa55cc04b8f951e5a3e347c995550851160628e8ea5097e0abc82b930500f2137c24480390512172c36a877d081216048cf8d8d1b1e30a22e5cea5091212fc144851d055e487c238807903560b043738039096604947d08429182a254c46a806d08060bdc620826906e60d9c1ba83c106a22dbc6188c7f07e21e6406190ee8a3b3a9425f8289055e00e428e840f2396097404b95732a79147675284bf09be0abc6139305091253dc371885f0e6e1f1c835922a897f14747528781097e487c6138097206e40c48498949120256f225fc7810a3a3a9415382ab0b962fd412d8097206e36246c5913d1852424c57384bf09ba407c4a4900b2062146c480931697eb555c2e5c29d0f0214741448489007212ccad585cb0852103c36a8951120a24646009571233e3e623c0c51d09121e0412e95790b951e0628e8289091200e42e5840f2ae656c22e5c097207d160620784091b36367489e451d8b023a9428e921f051212248ed840f0b961df614982f48b9711c401c878b0da61b9c25981252b323054214936b233a2524803872112024ed22c0c51d0b020974ad945819d4a147490f8c270512160420782f7048e0964130846f0b9601ec03a8497002e514c2599513012e1df22e5c2470dce1b943c084b3227a544c2e5477dab5a3e3a372c18f031644f483187710efa1f0c32d86c68b03122401c8f9f0c7a422c9b589492066403448095372041147628e8ea50512342c2c084710dc91e2e36986350e824672372c2a70cfa0aac149937917e62fd438e87450e822fe48038d811afe30a426e901b205a218c28d87850a562fba2c0c489051214748ed8ea51a160194373841d09b24dfca548ae7030a0a4c9bc94ab0f1a1e1c3c58c970dca) (q (ReplayFast.packedGroup 6 0xbc2864c8b104ba13ec8748dcd1bfe397471d844f252643246f3857b134648146c3800b00320e4c1cb8220a39b48146f350e9a39a13ec87494d928ea255c4a5809309663b9c98a8f5ea3eb0a543269496a39b43a445884fb089e078486595bca1d3024c7aa84fb89f6025c87480a10892129c703947512ae252cabc4581937646642c050e9814213ec4588097089210bc8658e090e8a370c08e8e0108de044c5b94d3389ba4a8a27dc0a109f525f61498d9a916322c44be80ad1a6a2db60498ce492fb028404b83e50892129c21787171b8604742378e012aea55e408990a112922dcc287890109ca54dc5b686111c0923de202953e91c312ecab048b191623d2c459c0931c2922c604b80a11bed211625492e69087114caa095368edf20b43864663809250ba31fc0a9259918ce0bd926d0ad656122c4c9cb258d158e0508dfa87cb0f94290cf5509f7025c6fd43e58126028471d42058996146ca9b883f12b626642e2417da352030682789f4815b56dc92f80c12586081473182972af639746ff844f007e132c20b86d9015a15940a788e3129226242148631296e1c3447b8e66815b078c36c8297009255ec72e8ce319be37fc22780bd007e132c20b87171bce02c40b491571cbe17c42b095b124fa48ec4b0894912ae265c4598429271e523407984eb015a18c431f86330cca52dc38692dd0ede05f430f940f1cce53cc42183e5071e313a0bec4eb116225f44708521108a17c42b0817c840b4b3c02484b323ea024c7b28f611a6634c414b8205089e00fc26584170e2e4dcc36c81e309f605240aa8f2722ae3d8c8748561129247649d5829d001651e227dc44f09961b642c48957271e198ca4684b3009200fc20b806d259a232c46780f324fa238c4a68563084e473427d52cf81263d9a961c0c124be01940ba95bd052e20e4a2b918b28791ab622786390cc2093c3569474a4d710d472d518b907205d414b84bb292e5244a57947b0c8a192c24e85b70a124902060d5b724be030422795bd23163b9c9678dfea3170a5c024844f01263734670957b1cba4a4c86491f509ba379c730857b03323b6c4d185671b0e04f4827955491ef201c8c540cb8af606640a040c1ab6e00fc92f8417089e0124ade829701963b9c6ff84b3292e0a14318842912a6078c46a88b901824212065c839052e12ec024844f007e105c03281e301263734670810f23de3984a4b9491295e51ec31886450c96127492095bf08f623dc9358de70152052c065526b885e05b4a2e80b9218a431c0cc811d08de396c5b5851b1cbd23de0f18049089e00fc20b93a91bce02a445988f7122a4494961926aa75320e425d816d28ba02e40a284f906f64ea421555bf9b9a012422784170852252448088af291a029c05485192b4613daadecf672b77024c731547985ea0bcc03a83d328f1497eadb925f089e078470a55b9848e018a92fd5b7085e2f6484589491202132c9c782872116254489c863d0962497ca7555b7ab563d52ad8c4170ac24a6ca9b43fb85ee01441fd55a7896a569aad7d09323f251d2ad6c80d18a147be22c8049049e47bc8b755ab812638eaad2c36104a5568e217952d1bce523426e89a3033214642d285deaab70a14aad508f82ba4724847932aab3f125c0a3430188060a5c1805593897212ac71d54698db2078ca34559188661c649a653b38db24ecc935554192b25502a9dc28705123842950d0972541511653d81f9150d50a607e8530a543511490f427983c609e2809c621193d27d614b94288daf0a1c95b45698dae112422e90128acf13749504311850e1e2a0f3d08b12a244e44a486d30c7a133c01f841503c653ac143856911c6497c84294e52a76159c0f3831113e9541601f9504998f18c49044cc5998e33141a7558f8842123424e8711285a1c3aac2c8f5132e1722947c03f251e49aaac0ce050ac2380a9d4d3a912a152f6a5e844908ba394a949cdff1b9a397c9498e5caaf7129c2578e5caaf3370c1bf8e00aa5b54b46ff55759c16370caba8e00aa5b37347258e5f1cb617dca965575a7c63832ab9c4c509863a0aab8c75f1d2126063e68980940f103c50348cd8ebe56d22c4c4b300721054466894b126e1624036451d830a1472ab6d27d12d955a6207861703bd50f614b817528793a7614b8e9c8e53272c394556190725322aadc06d20e649aa9e6c825279955560a38141071a0e5c17c50498c0e4122aa6c609204543a67b08f6324fa3da23bdc77b21d155260b78321076154f628480b301c94cde1909336aa732f2c6448c830d262f3299bc041266d061e0b88186a5534aa40a2551b875203a2a89c22301da564aa85c25b04aa0d3a99bc429084e18c427c951a985730ac99b53ada426253c84688e90a0a527c054950302f24eb40665501885218c438654f782e6100c14b8839077652649f49476a59f3d2c7b082852929432e14a92ce847b08f4120834ea143044c2808b68985745cc61590a100fe025c86590bf052e53da850d17300fe09f496790a0a9ef100c25d8839293205cc9c192f10c9652c49f4832705e24ed619b93b4a99b0a5c3875463a26250140ef53b5866a0afa335c66b088930ae03f8c2aa4b712ec92e85b71042496a9a4c631210530ae615959e9a1b15bc0b89462985730ac686518382de100c0ef4d0d812e3b12615d1732306) (ReplayFast.packedGroup 6 0x100c8ad829302e620ec1d94309812e0c2267cc495213d339e02984d908850c269738cf9011632f4976845f261a02f43bc83330f1a0d041828ce70a260484850847708de4b0c0218308a61b33e497689f3198205bc96752ed81463352973c09719b14b3e183830508060a5c1d84e1d852e3872961c29504ba193411152a3907250e2949c7e30d9148761258e32a3eb0a6470e430980ca0c24185841d279545c60b3860ca2c31b6c25d92eca2b70c1c182840305260ec247bc307060a0a5c47b50f7857e0bba808c307061606147bdc165027d38761838305107205cc1dc4d8985320eca6c3c4bb02ea20e42b785b6999720bc3854b6f8e0e196a4f9c0a1012e332a49ac8b5263122ce0ba88b291ef20bc1d948b39072515a3bec4bb24b11dde22d927a8d570abc26f86db0e7115ee2bd8d868cd705b430646118d721112306c57527ad180e25b84b31fc1160614b825d0c9a4e0c1d682228aa712ec92488330e190c963259240860711a42338e6c848b117c23484671fd9079e02984d9083a0194a6793b729b50046050801082d7117c0f04011815a00440f3411181620e14a7940118126014c26c81110da61b9c38b88b11c76004473084770e8246ec22193b704fa197c2a989f31c2a091c0208221044a0c9487b4011812638ec0888e5b08c6045401988b100a6136438b80111cba140c30184fd12a2253c49a91391306423428c855d299e11143e586b50d7a475470a863d2b5a399c202816b274245846f3416b8c362dba008c0931c76044472d8463022a00cc670805309b252a4008816b1c2a18f4845894f1306091414394e51cce184470e88f709f2554a122cce10bd2183473384051062387447b9191115213e428487cb1096156c3c785190cd505ae0ba8053295209748ea829306421aac3238509279a22ca008ce3b082a22c408886d31cbe00446f3927f1292422c6c48e14802338ec67081110da600440b58f7b1c2905aea5483031a72430c2c04011a2b6065467094a9032e413c38b8f29241a014c26c86e70e8605ac73384051062229c35c87dd088a53a40919203054e091400890108ce3118c0f0416ba2b606547948307032e52a4827816b00a61364a6784430a5a19c43bb85090efa45c4ab1930d06d6039a8e6d2030b6d462e3158678a0571edc3c745f1a05617c48194b6fa42222ac15583e12099044605081108b0b056471f4111815a04445b78fd3297e16125b7c1110126373471d8e61021e18d471d8e6108ca373426c811d08ee396c5b790a1299e1ed48634111815a04440f3c0931c950446088805311621b4c0498dcd1c76385431e81e71cba47148c5894f1cbe23a490e91cc83cf385471d8ce319be014c45885831cb6118c93d8de703ce481472f411191621b4c05680931b9a38ec725810f00a6044472e81590a0a462c72f811d0a1e2d6c90281768223043c6708ce51cb6118c98a927b0a02253c6f389830b021464088855b0bd218343e588f71ccd160602984d90526533c22286b50b01462e20a94d323f92dfe9708314916312c4ac9477da3320d3c155807c8b0b392c0f08fd289f717fc27340ad815a13ec21788b10b0a11c404b8453085e1c5c7038dfb0cc21d2cad784a70aa638246fb8041052a09b46414585916202b427d85850efa025c2298e091bf6380c0198b7f1c0656042b293a11bb92dfe36c84a70996105c91d88e312de2524973842921d238323bec585116202b427d8065012e332c667918b1c11161645880ad09f62dfc229877d0512114c3be84ab0e8a1b4c26584171bf6380c01982871bee09748ea8631085225444a4894d22721614a984b7f9162114c05684fb0efa0a243be827d02ea12ac6658ccf1bf600cc1438df704ba0c843558d8923aa14244a686471c024f344b894a307761014706477d8e8a1b4c04b8dfb006654148ce8df70c621df2458c0ad09f6105c6ff8f55005a113c25981e11ece22c414a8b7f1eca198c4ab894b24764cdc6c481691ec215947934b7f916202b47aa844f1bfe07847b38c5109f522c605688b096db192c5bf426d84da4ec432b8224815b028405646ab80820a4c12e83210d551ca6394895c937b125c2db46ab81d6008c9d240adab56028427d80ad0db21aac4de8b6d1b3712ccabd4b6d98a20a4c5b680930066113c26584171cc2198c4ab894b126e4cdc2b281691bcd314612e936296db024c72e49bd889e4d845b695bb052600cc22781e12b5e398412e8d9b23aa399c3188429137a56b25b6ce5d03c2409a355c3210526113c0ba8b6d10724e0c1dd840518a212cc2a08e670cc2198c3a4949912ba18c445b86ab0f9a396a628c033089e36244a4890128ea024c7304b6d8066113c02493611b12252448094752b7636244a8913902ea0c84149804103c233946708e6104ba366c9d291d51cce008c00c863101d631448fa88071cbe22ce1dd83ff1a6502b64598b6d015947d627c84271cb653fc4a450e98c6252da864c4a9267a25bc9754b718ace030469948b19e9634d405640d381a6109a27dc4fb21d222c473084591b9a37fc0878661085e1c5c08e84751cb62dc433b87890eea38ec28990a0916313ec87488b1219247d471d93611c76113c6e68dff085e0474a96846f1cb615bc93d837f2142252448095a28b0315d412e80ed044605b42c08145054e0e24178525f8742))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5e73c8e3f0c7a38626e0cdc121f6370a6e0c159029e3702772cee51e0a055c7ab4ee582b605747724d2b839201da682c0931d3d2ff604a8bfc99a7356c04e8cda97ff00048564bfd812e3ef25fdcd2b19a60204682423984722fec5fe8bfe97f7164c2c88bfa97fb163c5fe409b8132026c6a853bf89464efaa01d4031bed435614190d4a95b3d640ab8f06a8d70a0486a53af80ee42b2985cccf19ae029467252a9869652b2934ce31049e383a821cdd11e22027477f4f539ea605540a98dda9ea739f40a88f249d37026c04e80851d3528e6028807687030f241c04a37946e28e40144eb38e464c2a74fce9f012a025c7a84e9f9bf2028c6ff462d8dda18b43b3469d8d4a506a046c69d1d3e02340488f649d3f3b2c0528e9e8d3b3d4c759808f1f811a6634c869c937b122c4de45e38916123c2f14241856a49a415b420787a209041035041a086410287fc05709ae54a2656cdbd011e382a655c48d093616c2654c22f1315329e11795a506c21e5c87f4c839c1602b46fe4c7fa17e2f6e04580871bfd2f5e248946a979709149388fe493871f0c3e288a4833f067ca9c8bcb0d221aa45eb413f87a604fa34ac8050f1d067ea9c8bcb195a1a545ed413f827e067a34cc9c30d32321434b8c8298fb18c4ae595c898f74ebc7ad469d8d3a31ec65386a3195131ee348868d19551a7663f8c7b0d1631f234cc6990d3a32b209fd2a9027d11ce20e868108e62eec57c89c315f9572e34f869714e5572653a8b4f0d362cfaae3c5930b222c4aae2cdb91c0e023c73055c380a20a9c03a5479a8f23a5a9a7d5c117032e0404e934eab8338947d280851d591d763ae8faf0e8a3e923aec75d0e8e3fa25cbc4b5097238fa5c9c4390a5d08e65ca8b970b1a2e4a11ac23904690ace01784ff05652ee622d93e28b7f16fc5dc55bf8dc61292841c639049e420aadec4b3085156de25794ceab631f7c84d87a70e1556b649992bb11c644e44a486f70b1a1092a08c547282108d611a8028ab471e5434b87d0ab271fec42d558589fa180498f5581882a12bc93e42bd846e0af2abdc46503c1421e03284df210d533e0a994ceaaf3185c41685b2aaeb0dc460a55638c7a18dc7f952878db24a1a8acc2a322b131060188c40a2db00fc8b654e5899253923c1c7730f051dd63c487750a1955865bd82f6a41f483c3e847838f06196aaa9c6bb222d550638e8a02aa7f280c7f6c71720b103eea6080fb1fd954de3918a03908e1da4316c9d3140508fe11f862d03d91a8635081f9262527a625789e8aa075414923932aa89302a42b2802f289147462b584349f8f0a1c8e84e379c6e3f1a866c0a9007a054486693909c6f025c71b54e7896254224e8c9af13a1483e9a58768902b20543b6881887e70c141b3834e87df0f7c907432987e60ca41f74c2f88ae146c617510f8f32443c94850b587d6441494850438b7644fc8214cb39f9242d46598c56a4a3092412893129f9320f47e4508f897649423bbc4a70eed2f5625b908e8dcb116c5ea425784ae1b924e3c759138d538e20b94e6a9af12bca8154b98eba535a37ec4ab0df945f63ae917ca5d71d74a714f7389524baa303c6071ee54de61499378a79f27cca5c5337a9524cda9bac3bf26e948ee20b923aa3c712bc8f1528984fe4f3a317c6490c5d02c60589288a63b1e9498e48f7880a23da301c4ad0c0527560c989d4a96b1374a5a5531852a4e0a97bc36125ed471625791c4a9a70414a695273820249ca698c9f31a61360e1848d82a6bb135c9ae53c982ea4f228dcc4cf237151860b794608e5f133c397552d8db24a6c33145898cc619842c4895caa1b1fec252550588ae54daa7fc9571296140a8f7c03123dd31a628d845518d1512627f944924f20acaa24c4a90bfe5122a79c4df29d301e49828c28a9cb115cad84645882e54c2192c645064918be0f586730c5d536e41694af24a1342e89d804f055e3b6c68552d9a27601e496c4e3388be5412125c24b095e38caa6cc73515be45e2901c4990e15230e03188c3188110fe21f8c932405075e0eb81db06de0482a69c5d32405533e01e93aca97f01a45cf4fff87761fe41c34fb19f623fdc7ff87611f593ec6a5f8fab0ea63ec2a5fc75b0eae3feaa55d23301c545669e091590e82198436984cb0e55525ea868224a8f3020c77f5475a6c60adaa1ed43d1c7e13fc6e4543d8a0213f46e851fd996642d465accb319693f268fe90b519663f228fec86f10ee21a462c4cb5910632d2659c88910e632ca7e4c86f10ce3152659c87f19653bf67d38fc90a0a3bf23c6c3410f1a14b22a1c5430c6a18e470f518b895e47f2398c7310486462a088c57f022149464169250a85f0abc8e553d7a40a06642bd805129c201ea8e0c61523814f2e41792f0a57312ec95c53b7847e18b433d53ab8d4a4a429d4c3710f52228c3f1537390fe4d6298ec357018e0c628f6d1ed263a312c43b8ca297ab129c5ea531d90ea223462d51ed9112221c4378c4ea08b01041908228a087411482185ed204141162f785f9202d410689f904520321814820462f8dba18ba09cc3492639035607f813901aa47b29b1d09f07ba01da775d3631dd6381a9b1d3631cee055c790536382b2056c6ea533d897620b4978533789b252aa05dc4f3020202ea986c7ab0fc51e1e18486e713e61e1c3bc8307060a) (ReplayFast.packedGroup 6 0x1e4c3e887d30d021a2c29f8c8718da18a411d867921e210ec95286548ce71ed410a83ab0e0e30cc81e9263252250043a0853f0d021a2c5bb903f18da195464386730dc157c6afd95f0ac0b3b5cb01cbe916ee58060e78ba8abff31141718c8aabfb084413155fb877e0fb2afcc2cb07820fc22a3d0b918c914462a3851109da31b2afbc3c107d557d64448c8a9217242c4939406abe70d7c1f891052b4557c61cc8c3893a31c84a1089d10ed15036597870c85870b0ca0655ef80aa1112933d26700f957b61ab940a9dc3164c77055eb819203145075113a22607fc6fd814b1bc557a63e38243069d579e39a82430e7557960508e06aac74edc33d8421005151ae36d87349feb3fd4ab18f86a31312c420a9188a56f01240898062a33f00fc36a8287233d435601f92b697d700fc9c249dfa1aa51ac4ef8e1e97cf2f9c5f549038b6e2f5c24d8902abc3024c6ee55cb88c630aa9cfc82f06420a649cf5543846e36329f7c2990e19491e41c93e1248e572a941cc9b193a21fc62451c18c2e22b2880c61727dd301e603908e9813101c8e04c0796da44025f7c9c5234d240eaf0870a8e531984394866283ff07fc04b81511e710806227917283ff01fc603809702ae05446ee80bd012a33f4acb8f3103fe3cfc693922b1e86240c1008f37293a4cda100cc090401240e14b8f4109123cca100c4572a0a5234aa18f3c83ff055c0a88ddd012e02f4acb80951e62100c67e8c07006a05245f78f3700a64cdc90f94a122760a747a186d925063cb4142824f03c6478448a8903040207fc31b830d1e820a5caf2528388060a4c18d95e497df025c0a88bef1e86198c604c957129630247994bef8d0210bc23a804908d6025404b81511e6202f4acb811302ae377401a9057255e4a0c79e95050a3601a44af8bef11920a4c031824f1e5957961d894b1104a0e1a604c4b32629301e0ae809702a23cea602c7850ee6200c8f24be981920c5a09dc3350672071c09d81a297cf30145f4886717cd3016439886d18092fae6048beb10fe301aaf1c8392b95546ea8d80e4abc315c425084970649577eaee87108df71b5414386faa08b0a64822510f86b2443a413c7b10a19206e40d882722c95776411883522c925562b0880d12a957561a1833504d54e1631c92b68baf175c9c2421384661c9c10955ad8a3e061400b8074ab2311748cf5585882a12a4ad6550981520acaa78d50b05ed50be44c885c87031fbc1c0540386da08dc13151819d3e34140508e289e9b3d34a0148f3a30223cc8e253cf82da4b5a284c0b30a114e5629284448a1301040ba83210a1203aa923c49f24ba49da60bcc1727f2322a90bd363034519d690b93948887541492391dc80af015c33a8442a6bf08543634f27880a229a6eecf271bb9342e26f8d0a9e4f025c79340d38db65242001c501022600c41bf80d3129e254c0f988e9119203340018062a5f318c494752e7807205542b2931ea59f11dc9b851df90461e3a7a6c2891e99162e157825709be097489d807b05ee002c00c858aa2b71d54a2d90929db7427c02782f31db6542a873c2fd078641d46bb489191224bba808c1ad25f1069e1ec80f90baa072c9068079034d23b6476911c9c3b0dc43f048a386e2228c9864d8d87ba53c26bbc79f062926d63d5944a92e71eb41b58326820f041c4da465da14619743d388a892b7266c4954725ab264434388471b864203a2219c51b090e11f424184510be6256c4cc85c50e361c949a692b50865256e228851b08fa120c4ad89732b2108162fa82049a03131c2628dbc99fb11e49734ceb881e470266ac3091ab133462278c2a91ef168c286447988f20c2487384790612338423c83091ae6118c0198d83174a4d7c47b8d8d19a24f3c70e8d7719aa5612668c29702924b3ca2b8d311072056c6bb4cbd8db2132c4b547878ad654b22c4c7490b1111e623c95d5279e338223cc4b1174a27cc244878719fa117c36a8cbd19a2105419f833d06660d0418383050526456c201814902e605bc0b283b319d63304662880708f132f65d289f309121b5422f8033096218f40f18287233a54243ac82471a0250bc65e447988f2477a3c3cba513e612243c395db19a11e1e5d289f30912117c65e84c50da612c420a833f067a0ccc1a0901122b61e1c64b816f198a33ac8ef8cc0abb70a1c71955d9854653aaaebc4b329270a14a4955d5974a35642448ce0840b115c10251fd830a415a57dc68b15f5335666a85611af531767e491fd18b9549e0e680769aff0c246bf537785123362985c05309b2549a976c3091add457e26e86130322457a973d2e71ab1353e65e90e6983b219c4358c1c9a4b24fc19440998132338265ec08b012e32f23c6c78d08893356183830b0abe15949bb8d24971f2e3c5d2ccd5012e353a5c7cb8f013a4bb25c7c09519c1176e2ed83e1020a217c3c28532971b1ce442e409b81364c2a5c4cb89171e2e9c3538bae97132e945c486a317192e9635486a51749574e14182891c495746210849d2b99023e0478daaab9f107c24685b50a29573624687110cb5572e5eb93e0ab930f5442f4c7f897e31fa772cf99050a39926e0c3d5113210422c2cee51bf616146e448f191e237046f58dd10296380aa9cc4dd147134b66f18e3f02a6372204dc09b1a5a027469a5529977603ea87dc63d1bed)) (q (ReplayFast.packedGroup 6 0x110427892588c572f3c5e28549178d18a633d867d0c56216426d873a8b23196414a86528aa303f45c945478996459a288c3732a850f361e682cf2a6d10ee1ac95a287db031caf641ad97d206b488a439386be568c88295f687230a2478b4317955a21fc55542d1a6fa2582161c6b527610a4607e80f90bcd0a363cb87d4846b03bc1e18930842f0f44175841084171e7c0f9831525c20b0a0fec35701861e7c4ec41bf85d6500a0dcc3710fc5058618a895b20a5057e44182df07d5047e0e7811c822f48f42e440f78a7603c497a40e1836a0ca206cd0f90651035e06c8bf9022e30cc1d580d917f2323408b8c3301ae27944ca8c4518f2222c647879307220ea461c8ba90b22509a06ccc8d022e30cc06b89ef21f227944ca88fb188a31e4445835f01b2323c3c980e117520e4c61c83bf0fde0fac141881081c306e42c88329102a0b4414686f517a205842a38c8081b30eb45d481b905ae0ca206bcc4518f2222c1af8b0f161647dc63280d916ee15543e987d70f2a1a0464080f717a24fa41b3821901ae038411a826881ef505c64540d9988a0d7c63c888b23ee31945878b0b06d2154406e80d917a2507407b8c8081b331141af888b23ee319406e93e919021e543e9853f01b231b208bcc8d188a31e4445835f022e047c8fb8c64823f323463c8c451116045c931853f18da057c5bb879906be57fc0df8bd101b202f406d83171752249c0dc8d2481b30dcc07e80d9023d06fe64693ab1915045e6468c4518f2222c4f790f9022e2ea40dc95ff0651045e4f790f9191a222c08b81c10651045e646835f13de43e444581c107da0efc08b415f8f32222c1af9401037e27944f7892721f20c5c19483ed01860efc5d4811798720e5c5fc82d9191503de107821f01ed0366aff8c4503562c3c585843b17f207f4646835f022e31e4445815f186603640ef83291282279c8fb8c650aa2037410582170e31057e445835f0f320ca44a0892913ce414418b91f70fa6320405e8c650a7e1ed48638c6c81b307f46468c4508762fe40d5815f075a036464793e919021bd41c993751871057e0fe8c8d188a045c63c888b06be57fc0d58b770aaa0ca44a083ad13ce504c647411783fa323421d8bf92bfe31140d586291902057c0e781c716ee2ef407783c306be0fa44a0892911de4144619811705224bcc1d68c8e8523153c63287b90b4a144208bc0bd01be045c2a78c6482bf057c3148c4503fa323421d8bf92bfe06ac5d480690caa07bc6408943123a0a443778c8a82bf07f4646862919021e5421d8bf92bfe31140d5865d1866057c3dc87b318ca323c43f86f50652250449f89e7132a3b5c40c8b770b2658020afc65d18660d9c0fe8c8d08762fe4aff8c4503560c9c05e816f175201a40af8c39072a323c43f8329128224fc47788fb0cf205842c98c6482bf10ec5fc865d18660d9c193816f175201a405e81fd191a18a46408795188a0d7caff81ab077e0fa44a0893f13ce23bc47d867902be31940948bbd03962ddc3ea86810d0a321c11d82688cbb18a46408c4503fa323421d8bf92bfe06ac8288927127e1952314cc4503fa32341af95ff0cba250449489e70ce630cc3cc8317017a18a40e78b77223a31943da85a50a2257d43e94629988a19cc61981fd191a1e641af95ff08762fe432e894112520c5c5d480c918ca02f449f88fb03560eec314850e8e330dcc07bc0f7024119ce0fe8c8d188a10ec5fc95ff0cba25044948673127e23ec47789e703564fa405e816f175201a40b0815f0cf231942c98c8f072a30e40948bbd03962ddcafa8ed68cf331141af81ab0aa22ddc0ea941129a631b2339c1ef0432501c61946298b0616a42d18ba918ca01a43cb816117d218a232ec1ab0cab57d419446299866151e05e93e883fb10ecaff8c450caa18a45fc865d191e0dd40d58b0d0f361bd42a38c65261a42e443286810d760ca46458c871282250c49f86251276274c4ca86430c821d9c3b58815281207f425784c50e324c6c3f693dc8a8f2fe432e8c8f0dea06ac64588830652250449f8929132a19cca0c8815186630e42c985468cbb0dd444e907a8cab10ec5fc90c11902322c3778c7909ca311444695ff03560ca44a089431252274c828876b18661a043f24629a18232022a3c393175110eeaff8c45191610ec646854718f222342728629191e22a471b8b2f052e3204376903c8c53322c62295ff087632342a38c7909ca22341ba87c319fa06ac1d58c3306a657c44a189d3075e077c0ed95431836197434086bb0ed21c84643454786ea151c432888320f6323a2a3c1ab0c52323c1948941125219543f28c330a8e19ce3cf835306ba580a32ac6c119021aec6438681135e508460d823705ce0ca43768943127e274c4ca87670e2e5384a128c388c530eaca3e889d18662ddc71b90eb165e0d5c17386bb190257c460d8c87128226bca10443b991657fc62281ab06be222421d8629075657c461989410f32279cad187d119021a0434582150f5e1c1c8e18c868c533114645888906be1f2c0d58c8f114e1e4c71b82e718360f04afc95f31282320449489e7042a1f44340868b190e18a411d867921e2135c95286550f6a1edc6329605186510ee6228c8b11120d7c3e58c791156139471b82e718360f04afc95f3128232044f3821523ee31943da8673191e) (q (ReplayFast.packedGroup 6 0x10745868e8b1cb213040458dbf00ee4b2c89d81851d0a3a443c38df4961b025c4774777893a123414b95de82fb1a043e78e3711de1ddc0be8c2b11fb022c6df47718f72144a0bec17d0036125484f829d0f9e38dc03b818b11de1ddc67e877111fa2c346cf94eb1a892c3600d8495213e0a9c210841d227619fc9b1904f231d23f600d8495213e0a9c210841d227619fc013801304ba32ec11386c906d646a23b8c17d0f9e33f471b84210ee2557432d47718036125484f82a7227601dc0c59363083a1dc43d4904f255505f63e78e37093a123431388ef02fa025c71148f384fa52720bec7cf1c6e006c24a80772276062c9b18cfd11e636840be48f38f9e38dc00d8495213e0a7489d841d2596267c03b8185031623bc253877719fa104c4798df51a063a140f186d9235215aca4e827d23b123ce71b8285094e1274246928f0c625332477d0211cce1074806841f0036112c479868108da01fc4778ed091e71074806844b1cce1f3c71b841f003630ac23788efa596545c819480389361dcc5c947cf812a028c7334777883a1ddc7ee84511fe11dde224845b201d165e3cb87ce8ab32c4c58c8555883e10742aa853f142e4dbc58844d189ba01942bc95be884b0ce489341e59bce37340a98e5c8303019c2ba877c81a313fc08984670bfe1562055c1651345012e318864d0ca219246798e4319ee10946ea84d1273a012c73f80ab1cee47142b08949129e2594846918b1c0e39b428793d30bd605240a98def061615f40a084f702f2061428c93271b7102ae3268649053212ec9b380ab25e23a22055c6490c9a4d9c67b865119e6465c25d804b1cfe10946ea80d11bde39b40548e43015616d40a481731c0e49b492a92608157390c05586170eee381a068c64d084a375447080d11d16185c58640d19cda390c2a08bb91cc102ae2a08e6117723a2a025c64d009637bc67b86310ca2192421284d106165154586404b80960dec32684251baa390c318880311e6381c6cc8e76809716ec3268e43084a375401e841519ea33c40f786310b2e37bc05488031c0e366473b8505238a23cc8f1856502a625244a7837d11de41c447480cd01a202ac1ab879f062a249447e89310302012c0f288ae900719342128dd5179e390a3bbc7771cc1165e3268cf719e618c43288649084a13441858ba917a255fa268c2991c86375401e8cf719e61b7c4118803177a39dc28291c51292253c474908d09a239fc2bc880510963a2c2cb8def1752381c7758bd12afe029c08780cc97a30664ae24ba982ca06248a245979752535a268c9650dbe560474484d1100a123c97844d1a316381c2b08505095e20f43fe88491d1617bca6b85971bde0524a5381431b7205e426885c8977b33dc6799197177a2c32401cdd51c860dec40183851bde23cc73b8bbd1c0e2f3e73087771cd92ef60b98b92975318147304b9389761e1441091e481bf16bc06f85b4884b193473087d50c9a39b47218e6108b6150467b8cf30c92194431884251cee465c0198429129a25c40518e31052a57940b88103211e3a24a518e8a884b390c73685411cc2116c27e8425129a25c45c98e8b129202847038b77052a33dc679840f02060bd495f8e890556542cac085671cfd2e4e22d88451d12028470382990146040c7184b77814638c2586ce07014239824d7c85725490c2e18580b92739003632684770019264e3318e509287264c91148cd895e15842f7938c8feb025c72447d3898656d239ec4c311991c0e79285f91e3d19563af8e368c5707fc88c8f048b9f12bc9c6400d8436004c006800b0c92193438187050c56250c32a882f0fa60ccc19f8aeb033e1cf487884a50b9e11023e9c21b12861954417864d0e061c143fa89ae8cab086c4a1862b161a22740cf87d30ca92c3631588390c312c2e04a8fbc8cab086c00586490c9a1c1c32a82f3215a487c84f84df0ced276604a8fa4935f56c40cf498fabce43c439a46558c92193498882430caa43c24a1c62b0bd220e4020864d100e18c44c789af012e250a4d7c98f001619344ad498f8c56010432688070c62263c73085e9096e3c547f2815d0a0a4cec8e2498f9072193481249439cee37547218e7f0ac212bc282898f238918ae41c80410016193440386310c56250c4d78e61204a3c547f2902d02ba14142b088ee935f398403f80931d964b2c7b249438c5620e4020802b001619344a1895b8116025c0508db92596381a4a1c8070a82025c73b8dd51c8639fc282845f0ac217b49c647f7855e0bca32ac00d0e061c148d89347001a1c0c382865523621fdc9ce491d80fe3ae2477c4af2652471240cc89f1c3918ae32687030e0a18ac41795b0902b17fc62f462b808220e4287821b0c9a2054122881911de18ac48e80971c7d1fd63e38013001a192432687030e0a1cf425287f5127f15dc9ce491d89fe025c71e462b8a1e3c0c782862b0bfe31cc3528c7491df20e402088ef123a025c6e8493b8af24e7248ec4fd012e373a477c5010a0a20e404b8e68902b143c40a88ef123a405c7878505103320645e2491d8c56206427e88fb8a023c42477c50f1fc23f7c780862b09fe206663086a518c5205693887d788d63f7a3eac08b1b710a7e7d7829f1d7d1f4e3738719861219e66708d59012a11e2339c2f9215919761a1867b15bd1956006800b09ae) (ReplayFast.packedGroup 6 0x1ec42d18514934302f40638be91442047c523412d82fa199c0968cf09247199c096817d19e2342491e86e7083e1f143f98cd52221199e684812d247a04fc0be849d091a107c533866725e629f467c87c50fe61c3c32691111a7609fc6a34667825a299c684817d15d2199c4918c648ccf04b46848a6707562acc3838ae30f462ba418b8c1b0dce05f4210841d20b60f7c57282bb25de189438b8641134226ac333832b065e3ab44918aec9d5b16ec20f888715c2174456e892f15b623de3d888f69a1304b491e817d1a122a5c61c4d3d96ae21b45aa4d09825a05f469e8a66862f04b40be831714ce342469eca77110629ca684c17d027e04b418b8a671a121f0c53087a714e621dc1668a791a8e4552684ca6714ea22245394cf998ca2ba219ec87316a50c5e096923d02fa33e454d833d152e0c5a19ec17d1a122abc3e2849d092a577419e82bb15521ce444486bb1555342643b8aa899f304b409f817d093a125467c8d091a7a1f0caee873b1a8e0a846b54d3d98ca33c45744d098dce1f1497a4cf9825a48f409f817d0036125488c8a97053e01f467c8d0916aa222c4398b371d522d62684c17d24c221fc4368ea916ad33e60be8aef15da219c43e8af11d522b8254bc49d091a1b04385429f853e0a8c1508eac92470dd483d42e595360b8c554412da47a4aac69e931b04fa0f8c09f817d0936104c012841d05320e8c1c5814519f23dd47c08f2b1c22500c88c8f8b0e9e0a8436c84cb05ca2a5c5178923025a3e0c25688e299f3009491e92ab1a7a4c6c1c5849b0746051414c827d027e10746848fa31e5e078ca0191191f5e41b467c8eaca0db132c36c804d054641b454b8129145d446624e848d092a1ce435b870a9a13342491e92ab1a7a4c6c1c5836d027e05f424e849b091a107c88c8411067a0f5440291110e15446624e848d003612541fb91190e161b0435b8d250e72073411b8240a2330fdc24e848d22f633e488c870b0d8240b2684c13f092a1f1c1a3834b0f8a3524a3582b719b633e40418d08a637127424687109a7b4aac91e813f02fa0e9469e4cd399a6352269ed2f30dce1274246870f0c9a34f497accd52bb934f63e28d491a7a09fc64752f3893a1234360870ea5c334f4aee52aba5c229e4955817d14e621bca028a74a5c34aac09f80130f8a57741d28d471b3a34ec13f8a5ea57f0cccaee52ab82fa29dc24e848d14e61c2c43d888114ea4ea453651b1a51e46c453b528f94e60db4574526d90fa2b82930c87f110a2cd2924ca2110fe284a91ecc1b027e3eac0518fe499f3006c67c51e5814a3d628f1c077269d46c643d8a74a353108420e8ae5222e299a8c5d515160d40ce2e8852a9e3f2d1c34b8b3a983704fc0be91e31835197624e8421092a107432e4c1b82fa1a046ab9033027e108420e8b45222e19ec539833f066e0d0c78f8c7d18362ba420895dd1a4a074c02d8a1ea06746c48d4918b02fa04fc81991e38ec21d7c7d251c5842a0992819c17d0d02355c8d891a9177a197c09f8b3d169e2ba43e6836d20663574aee503382fa127424684950e222d4410a8867197209945a98343046e2e326abc49d092a32546ab4bbd977a40cc5a751a98d023c7c8d4837115d21a3c53351b18d02127424695b12361470e341868914e546c660d918b8d0a1a0c5a74c1b87c604fc0be918b183546a61ba8f1e98371a0420f8b4f18722cfc3b08c650e0e351c6a48c1aa3170f8c340817d083e1f2c44487cd10e630e459e8b530e0e1f143f9958f1aba4e728b3c7c522ab1fcc8b24d7786a635da776c0c71dd945167d29127812e389288cc2a1053d0c5e18b8a9a9fbb3f7453b51158f521962882c46d14d1355e20e84210cee355c6b28d6d0cc21d245a250c7804e004c87990b9965e088281ecb4710de2d2a5dccbb9169e2d14819c69314e53aee7fc82a31d7540b65548aab10f62ab27f8c48d0842107c611865924913c7e24e848d15d61f843d4870a9ac30ccc3bc87e08c4f2c1c3528a68869b11b4581413f8c4e05f424e84951e3e359409f8c951ad904fe20e8d570f8a1f0c1a687c7093612540128661168e2d2c4338873107e2d245728d6108060e3c1d39155015a04fa7eeca6710fe29d2792cad9160e21fc5844f1f85823c92313c2c102fa127424686271e3e3c9667e87769e3f0a5c3e187c51a7a323c1428cda9dd71fcc6324ed798fe388c61ccc3916a22d3c43f8ae89c47006c24a82e9213d34966928b35166e21ec5984da1949229146cfc87b148d351620e8fe108a63f5a692cd2516a2221c5aa4d25910221f45a74cf595ee2c244408b0299e71fcc678cc6516a621cc5a74c8f95262a344378a8e98cb319443b888916ad321e4378aae9903320443b888316b132065a9886d16a131e60308a1e98cb2bc44378aec988b01845114c3998722bbc43d8aec987322244418b549867222459a4c1bab1e1fcc9ce4bf986da085a5e8c48d0842107c9e6945c97731a042108bd114e21a6c3528b3b17722d1a5e8c4210d161a3c3418a75177229ba5dec68b0d1e29d25dcc7a90b2105f60be8bbd17712f3e3d98226977b025c0508e0c977305f473380931ed52e4e2d280db81b6143a586cb3d14de1a9459f48ef8f8e0d1c1a587c5056a1cfa3faca0d145a030c53d417d82fa1e1e3fa8fea82fb05f447784a70f9e38dc209801b092a)))) (q (q (ReplayFast.packedGroup 6 0x28b41a58d630b62355c4da87c30fea345e68b93cc98f701f41248403025a05f40d08a911102358c5424aa780fa100c09683a1034205f49198c7a849301f4201812d093600945538a8d1e9e34ec1d08389028a342419082489e9f006c24a8f2f838a478a69dc4031e5e004c01280e31a753cbe00d84950392478a69dca45151a100c24d8421083e009469d838f028a574c1a58d671ad24f3269dca8d0806126c012824902820614ae98544954f01f4201849b004a0e741d1838b074a05140408249948a126c246834b1ac616d2040c17d0026009407180eb03a626d4692407d810204b403e8aa704922a3469d825d1a1134ee5468d3b151a126c013802507120e7c0a28a451a124e948894ebd804e004c1b8906a979f009c00987af179d368639d82af18fd355e5428887151d34ee6968d09aa763422696c25d1845336624e8495155f0f447d04aa782fa04b4553807d003644ec63f4aa7954e1d643a18fe8954f3f9c3a68ffc86cb07ec7c4429f8dda2a1a124ce2318fd01f60be849b0026009412483a3073a0e2c1d2814500fa10441b8836f1a7501f624e801b092a0f441ea83d30e7601f414f8aa9155e21a45564249825a05f424e84210036125420e824908220d0c1e883d507a61cec03e829f0cfe2aa45578aa70e3a3ebc3ad8ffc84930204096817d004e004c19d833306e20dbc1b293c719b2277c1244cd993be31ee5488a8f10f62a32586ca8514da2a8c55d820b166d09262108013083e00941d393cd145a038c2c241b9a13e31fa0d0d5d327750206096817d0936108420f80251aae06840dc838f074e05140408a8d148a01a466c8e451bc64f34ae98e3f0806053c6fd408183720e9c0d0812d02fa006c7d8840301023fdc7218249051228b20dcc12d02fa2c3424e81a118f60e7c855812d02fa108400d8495083a2d445a78d2d0372219c329862b00ee2d4c3b99117169a0f545c640818ea61d247228f5b1ffa020489d8ebc837331ec1cf817d215634940d0812d08422d445a78d2d10ce194c5a98773037131ee0be90ab1a4a06846ab849b004a515c6d08f2f028a05040e6824918f62d445a7886716a63cd62ea90ec98f704b40be801b092a3ec41ff922d0ea631ec7224f2f82fa42ac6d08d25034204b42108013004a3cbc79a838901d642cc5868d2d9a5a2a3279ac17d215636840d0812d07720c8479a8a8d00d254ec7224f35825a2c340be41a1a15604b40be849b0842004c012839d07460e2c1d281451a4a368479780bd01c603ac1b781d3216606847d882ed0c8209261248e42834305f46928ac116a22d3c5688b3d10ce0d64a118b53124a0f5449c84110702388c0d08a589e5f444c2018d63827e4d3a696cb51167a009c00982290dea342672282851f11306e7228ebd010a3f9a586cb0d0ea61d647f24b0d9fee1d7c7f346a194ee2c245a086a11589200e59e86f516a1190663e8b0c8c5710840138013024a194c1918220869718ac69642499eb2358c6b294ad029a056c79a8ff302222f442859164825b04b491e41b98baa572209fc01b092a549a096c249093a1234684870b0c9606e424e848d1a121c2c325864d0492306c096813f02fa107c797864110060d2c8884641825a04fc320434b893a12541a3834b192a35b415b82a12059200e24e848d0e220e2c1d1839d02fa349424d8013083e009440283d5082206ac0e981cd01c6200c28a82e1169e2d445608a1f148a296458b854f01de07f2797c49d091a1c44124817d00261254012833b06660dbc1b29165074610048b48d3b81c6444c6d04d09825a091c7978d0904920e8460d812d05c22a3456081f31a764b82797c3a504913cae4378b3e9ad71ec428a466795822b0c4378ac685932c6458b886f1639092660d8667025a091c0be8f2b1e5e092467c87c515d230e4164874f2bba1c1c54d954f1ad509263e186e725ea199c7978f2b0532306c096817d093a123420e870b1246367c1248f809e5f3cac14c812d24a2306a795cc1b0cce04b46a4c2d314f9342601380132899306e24e848d183634243854d47a88a07cc0fa8abc9a1304fc6a38d492bb9306e09f8d491a8e57746848c1a9b3f2bbc0be841f083a30e457490f5110221a45728ae115e210c48198adc9a1304fc7954c1b82fa199c60d813f1f56248c6cf8d471a92107c888849d091a1c445818cf5275234226cfc13f1a8e306c7d58d49083e4444325817d093a126c24684210026009435f87111a4a34245a78b5110ce2d4c86d839d15a20e8c7128a45028a07fc7978ef9029a04a40718f4f03922962684c13f02fa127424684951a120e8c7a791691c4a3cbc0a68d9f1491342600d8495039a01dcae0492395b21afc61c4667983604fc0be83e30cce248c7d58d091e563ab461c88830d7e2c22795cfa5083a11447d14ead98721afc5814d098cce1274246870a88a311447d34c45988a2c22678c09d1bf533561ed9106935349845aa888b166d248e16e812c8ccf04b409f86e725ea0b746a446419a8e092469d431794da2234539412d9a1204b43e192bf20f504b63338d09062e306c373817d093a1234210841f083a248c096905b07be1c3c97783ab0b7619041af888b11122cc483385d114b22c8c07a892f134323dc58b4641883e2cfc5a78b471586223431283530f462cd432089a9117a508c05e89a11632) (q (ReplayFast.packedGroup 6 0x18c40d0807d02fa0c8c562835d0a9a1a8420e8a7703f218c42108c8116a21b2c16f905b05ee3dd22a6c35d16121e8c0d0835305b2160c2cd817d0c56169458d8c810dea2c9c27485370a0e25e445e905115221534a25911d144518ae0be8397966e22345a8435d86ba145c53b435d83420d4c096817d03f23e241ae93130d722d445a482df0e8643421aec17d0ea62d42191c1f503420b642cd817d0646220c56081f902e63d240498e10864707d43cd81a102fa221444182d90b06166c20e8c8115822cc453986f50b4a145c5918b17160613a429b850712f222f41ae8a1f21463c1c7ea41f583420b642cd807d025a05f41918c39149207d2191c4210b520c8ca218b2b11162cfa191ca491656223459e41f59682220c59e41a180fa04b40be8421034207d432d8a490f5e30e20fac07d15c6068416c859b00fa04b40be841d15d20c8c5778c390dda3f6c7c481f500fa05f47a790a88647108420f85a915c221d457887c5279a0ebc6b3937714f906862cd80270026068419183ad075e08a2191c07d03422b8c577812d02fa10745748c39110221a43768ae115e23f6c37a8add064648cc3154323804e004c9fa41a183de0b642c1859b00fa06841d783a9072e0a4c10a8aef15662b24533879f0fde0d5418a88bd13f6205c03e812d02fa10745748fb10eb6248c6cf8fa28343166c16c816d00fa04b40be8421083a29f40d08aef17020c8c329892315d2367c3798fda97032bbc0be802700260ecc1108b2f15da219c66a8af0834310849b383ad1a5a068216cc59b00fa04b40be802700260b645c08aef075a0ebc679822104521ebc597883b1dd62ba2679c07d17022bbc09683af1a1229f25c0c07d025a05f45c08cf3024a2b8c7fa880d277533ce0be812d17023cbc6a2807d19e629245718f4f03eb299c0fc81f51e053d3e35d86c515d22b9456c888110d210c45708af10dea2b72781ca7d07522aca5c0c17d100e01f461c817d025a3514403807d15d222044348ae115e21bd456e923300fa2ba40968027002618ac7d88293218e08a2315c17d004e004c315892315b21b14113462b804e004c6cf8431044e1aec57242d98b3604b40be801b092a0b6444188850c560ea46798f03052643641f392fb1662071c03b8b809e0705f40968f2f1a8a22144418807084210745248c8116622cf456086f5164607e453985171e0e2c0c88b8f029e5f3e244068f869e0f145c35d8b031e0710c45a24d45883a3f6c4068fd68deb107c20e90328c5705f4441812d0c5635145248a8d167a1bd49dd4d4582fa21fc0968a8f277620341438f868c5705f40968883100e01f401380131e06525c3158ead277620346a24f0382fa04b44418027002633cc597822921e609740d08a8c99e705f4403836485b3166c03e812d02fa009c00982d91e060eb41d78f0704521ebc679883a9e0f04b41d7817d1a122a3c4448a8c9e070b643f34edd9a122a426abc7b70cb51f9e0be836580fa30e216cc59b06ca0b641d48991158a0d4c76e83750fc615360968a491682004c01287ab16361f9c5118d572a36031c78486371e0e1b14781854d16111f9e3d58b1b06ea107c20e87e726de145c35d8b2716122d2429b84311fa93b76562812d14922d043d1817d083e107453b81f91f123e1c76e8377136a2c6c3f3936f1f0a2c9c29b84ff16120c6435c892516a22d24776c9ab0e86278276ec41f1aae358e3d5850c9aaf288c00980251636546c7764a49884229224c8c12d0842264459787a914ee194c35f944b188926460138013004a2d049198ac5044e0dd4986851716362c244c88a2301d2031c2a68f029323145c58487a306a607bc0be841f083a428c12e86bb26de2d445a48b2702c210c43ad8fa285b30d94096802700262a444c88d57168208a411290f304ba2d4416c86ef1f59355e0138013165e48cc1104a498f52196a4c8c365152204b468443658b3604b40be836510ee0eb41d7802700261e9c4df82291a122a321b2c59b025a0eb41d7802700261e9c4df822910761fcc5498ac713222d0c3778364937f1084329865b0d82308a4c8c7a7025a20ec3f98b528b3701f4096817d146a355c6b18a470b36221443c8a4914961e9c3f9883a8b37358c523859b246628c22cdca411ac6291c6ab807d146a04b40be849d091a004c20f8495004a0c347978a0901c63d3c52487a70a2a20ec9808a3b22d21fe452580c7076221dc7848f051dba09f425a85650b36264436a89be9e9f0c346b18a471aae01f451a812d02fa108420f880710da292c1da93bb21b620343d58f05018e28ea797cd63148e01f451a817d28fa29244418a449ac701f451a8d6302f9355e03e8a3502fa355c5238d63911229126abc07d146a05f46ab8a41111a29126abc07d146a31eca3e8a090b4628ec012801301ca126c246841f083a30549198339146214bc0638a3d0a763c0a63dc17d09361234009841f004a29242db887f148e26d491987ab0feb038c2894249969e2d4c4338b50810321c45a7407d80fa05f424d8025080609243fa839d07460e2c1d28145010231ea69dc49b0f56573a63dcd63093612342da834b14922a9e4408a408feb01f4201801b092a3cbc553807d0806004c00d8495004a1fd407181c9275d1fd6553807d0492100c096817d09361234210841f004a31ec1c781450342) (ReplayFast.packedGroup 6 0x6be0d0817d1106108420f8a4519022aa452c833d0dea0f0458b8b230f8203d41b28b3d165e1ea4539944b21b60d6c11782c7143e2b440d782ff046a437a1b2c17d110601f42118b030a2e29cc919835b045e2b040fc90e6867b107c2d28d6282a305f41f18151187205240098025067a26d491980ea867b0524009802529550c9e1f0943482a305440d0c17d07c630e20a8c151029205f4441802700260cf4287923303420c9c35f86c5167a089c58b8ac114e607e42c98ef2864f052419e850f02fa220c03e841d162e2c0c2c9844f1e190b662118b2a83eb01f459781b3967a108c58b41a1834205449198149067a143c03e841d2a2a06cc6ea844d08ba3c2a0d9c17d110a2bdc55a8af3161e428c1a9940b0dea28544968af5036622ec07b41a182a248cc0a4833d0a1e05f444181a10b262c5a0d0c149067a0f8c1dd807d083a3c3422780951dfe0a5c0f08f2282a30544919814902fa21fc1f1807d083a26a43b88c3303fe06840fa8b190a0a031492482d90f6e2cfc211846f1e490b661b4877102920f8c210841f21b60c9c1db821105263f7416e8e2c83eb107c3dc85148343052424d848d083e1b820a8c14902fa0f8c0a8833d187105460be88830a1e04b2061d5eb156e030c50b412d962e0324560407d82fa0b641cb8c81034205240a8839706ca0cf40fa807d025a05f45778ab32776203478280c30192284c4da8ada8a9b0d74578887515d10e5e1cb81510f8606840a4849b091a108420f8c1506664f321cbc1510f4e0d940d08149025a12742468495107645a41a5436583ea05440d081490026009407589b501c50b6616c815103420524096849b091a1e9c3f9916710760ccc60a42d982a206840a4849b091a004c01281f506ca26d42db80eb05b10d960d0814902a207d4009802501c60b6419ec49b091a107c2db87ab0a250b6659381a0851b0e5c4418885166107d6919815180fa05f461c828d03420d9416c8ad302a200940a4849b028a05f44c8906714b604a469091670b0a1ecc0fa42d9851a05443f3833d106e0c143d99166851b01f40be8c3900fa2bb40a882d9025a05f45c091670f5e1ecc571828d0d3e1a148d4433d82a206840a4817d002600942a6828d01d61f343d88d5d22cd054601281a10292126c1b2814500fa05f419e8aed15e2219c57781510b362fa41a5459b80fa0cf40a88ab315da05f4578886715de11fc0d08149002600942d180eb0b5105460be807d067a2bb4578886702a22bba19ec17d00fa319419e817d00fa31945a741f5883e209c0fa4585834205242108013083e00942cd85a3279a2b0c0758b19019234621b2c1a1029201f4096817d002600941b28c6508fe16143b887f9072a3aac0758837169d16160be807d06ca33e223fc62b08fd0d9603e817d0842107c86d90ed06ca16144d48aed24da2bba2c2c1a10292126c2468013004a0e543d880eb0b620d2ca2a858486cb06840a48c3319a90b660be82d906c933ce84f90ac9867126c01281451e6a05023b8cd3d10fe21cc5ac46e18ee216da16cc68105b20a340a8c54d004a06840a4849b072a05140a8834a8a9b04b403e817d07560c842a68d0910e629f22a6c3050f66459c1d583211a122a4a146c1a1029201f40be8013004a107414680eb01c61ec43708be90b46153456e8ae10a7e21c46ae8d5f22aa2bc25f4c1a10292004c01280eb12ef1ec420f850c851b068403e841f106e2acc1ac87990b520a344f2892717d235ac56d428d86b24bfc2878adb051a14e450993d915b916a60be812d00fa06845c0897715e221c457085a315b603242d44b819ace2ba43ad8cfc92ef1f14191483782fa107c4398889106e1ec42894837834220dc4bb8923164f16140d08149093600941a5814528aa43b24bbc1a1069604b478481a10292126c012814507060e642c28dc928aa0a249778a92906f068424d848d029216c4210841f004a20dc2d489230f8a419c86d93cd0282348452c812915a1248e58e80c9158d16a6210841f0b510b660d0814900fa05f42108013083e0094576899105b2168c58c859b158603ac06485a99a32345a2cdc1a1029204b424d8025072a05142cd8151860a108420f93cd1a4634640a88cda85b3107c41382d88b370eac190892285b304b40be81a100fa2bb44c881490936004c0128b4f18ca4c0483387b3028203ac1a541f58292004c01280eb0292126c01281450695068603e817d0b360b640d081f5187216a44bb89918fde2cd24bbc17d00fa166c16c81a103ea30e42d4854d911622245984537987205f2283c42128c90d762a6888d10ee2ce20fac1a102fa0d740fa8507190107d60d0817d0b360d740fa8991110601f40968421004e004ca4b87a90ca6512c7568a1f00c229ca283cb2f034205f42cd835d03ea48cc4c88885110607bc16c858315822cc459e87a31aee169437a8517125a2c5c5918b0312ee13a429b850692f3009c00990b9045107d616c859b03ea25e40ba897292f307d40d0859b025a05f44bc887f075a0ea476e497983ea166c09683a91247342454741f580fa05f40fa8c3903ea068416c859b02fa16a445ec7ef102f30cc59847ef911a222c5a7462b8c562ce44398b348c57222c43c8b5683eb0d740fa454d96a621e4598435d8f860b64210841f279a0ccc83d43238842107c9e641f583ea))) (q (ReplayFast.packedGroup 6 0x29ca0e8c0f701de05f4078887b160607441b78c79251d07f65ab887b16a5072e20e8bd881f303e407b837101de06bc03e817d093a126c2468495004a072c22395150a2e1ae435f92330fc63af438587910ee607f41ea8dc1064e50bc39c91a505d245ccaaa83870772082c10bcd4714de298c0fd8a5e8417385c70f8df71bbe12c4406927b1c3205d46e241fd96a629e45a58b43158e1bb41aa81f902c1072e07c815101ee06bc03e81cb27520d920e5c0ef01ee03e41b88dc10f8601f4160847903fa108400d841d0396416c10586cb1c3a31fc3b98d332161082e07c93a901ed07f61b881d18036125409f40f981ee0dc4077801b092a03e409fc217037103e607b813f0f56387434089b501f203bc1b8817d035e0e5c6e087c300fa0b0423c87770842107412481d103fa34ec1d184e9137e1b2c82d82d91102287c5398aa906ae082a0fec17d01de03dc0d7839706e237043e1807d058211e43bb80f9027e26d43d58e1d049207443408421092a123424e849b00260084012841d2792038c1d184e912f226fc7a686cb03fa416c16cca1906ae2c32124c41f08421eac86d848d093610741cf839d0b6a573c27483211e9a2924365905b03fa2b3c1378aa283fb2204304860f167a476c7ab413f82fa03e467a80ef01ee0dc40d783971b821f0c03e82c108f21ddc24d848d004e16bc09f8a4905262cbc9d289790f52126c210841f004a436c1cf814511e22a9c522413f80fa05f40d9888105b22c4a07cc07d01de03dc1b8817d035e0e5c6e082c108f20f543e1849d0936107c24a841d027e42ac9b787e30d721dccae4885d0bbe1ce407c8d8e827f03dc1b8930d02fa009c0098025027e0744879839f073a1b1435f80e5044a25ca0e8cabb11022b0209fc30d01de03dc1b8817d035e0e5c6e087c300fa0b0423c87770936123400980250b5e03a409f8b1314322cc406381d12b8e203452083a309d225e45248ef503f62caa0e8cf230dda1d4c59586bf1e4104fe1868013004a03a44408b17027e287a0e5c01b092a06e207bc0f102fa072c29b80f101ee2acc3cf817d15d2074456c95150a2e1afc34086b914ce2b8c572835503f208c4376862525b61d3c91441d181e2054456d807d08462b8c59787a914ce512c0308a1281ef48cc29b40ef81e205f407780f703972b844408ae8827f16342a580c71e3903de0d780f101de2bc412486f515ba04fc0a88adb039e284c3ce81ab24662acc1ab88ed01ed04fe07780f10492054456d81af15e21bd456e807d09361234009801b092a009451a85b70b2604fc919944b2146072c55980eb0f521a0403b80c915c63a5c6e88423010630ac77f413f946a2b6c009802514260394062853b1e3903be124849b091a004c0128371086205440e881d3027e16dc072840303fa3e5407741fd891a054424d85b7035e48cc58e8a4b158e164c064858481df100c1fb81d1004a05440e9849b039a050409f83710f86006c37a8109069e08b488380ef24660bfa077c151035648cc5288a1115622b2c5198acd01de14ec0fe42ff804a004c072849b02820bfc5278a0f14622adc09480c51dc10bfe17f8025002603941f680c30b0a164c50b8a5516220d5c07795ed0792148a2c2d4791ba10fb617f8a3b144e282451e83c906ae03bc1f685238f8241d2274ca8511022a32218c17d083a2f642378cf4872f2d4c4408b3886d7299402d8a10849309242018536849305f461c824902f90cf609480711b4a07fc7494331944a0c6602d8a7885bf016c539424985be34920d7c17d107a06bc0fa824885bf04fc85642c7951e0a361378ad2846b1074a6041f590de21a45aa41af80fa05f40138013035e07d40a8828d24660b1c56287a521564ea45a08423046a2c22163c17d03ea0544146879d10d206bc03e8027002642ac9d481b3160608d628b86b9044e08d2146cb1b10d22c5a11ac83d092a127439a807d02fa08d45a08b51158a29dc5a4835503f21c744f08f9d135a14044938318846b20f424a849d0e6a1ef443487eb15822cf45398b4505fa0d540fc8625046208d49ec8b2309d222fc4928314846b2b041aa82fd09f21ef4009802501d2287c063931d1dee3bc44928841021a24c20fac1f510d221ac59841f596a221d459b41af81e205f4577886915d103c60be80f1107a32020d0c41d08dd03c60d080f1035e2cbc3d48a772896311435f9514835f03c403e817d16820a345a8815116361e842118b092a2a145c34086b914ee48cc5a4835b05be08c4562862503f2094c96d8eed12110546009841f004a26d43d5930d067a0dac3fa40f182fa0a340d78151034208d4078817d110601f4210841d19022c5c59e81b30dea416c3ce8b0316462d1428b87c109d2470c3128a7324662b0417e81f91aee249449588bf1336202432140f182fa220c1f18421083e107459787a921ea512c6408b1714e6287c5a286f521b61e741ad87bf04622c8c56884e901e214ec17f83bf12620cc4492897f223a148c56084311d5a43ca0d7c151034205f444181af058e08d40fa8c8102fa220c03e849d092a107475483270ee6512c2c2839721ea1ce22c2c4952a2a1ae4a1b439796060e5c2118a6f00c2286a1cbca6b00c2285a0fac51703ea2c0a1b2cb0f1686108c58e42c7851a05f20d7c17d051a05440d74235883e1eac19e8c7b0a19) (q (ReplayFast.packedGroup 6 0x8d42c8868b231518962838125083a108411280c70d02445c12c94c10d021644341951515f11646a8a8afc8a0f10742108225018e1a0488b8b450a0e2d3c12c8b3d0d0e0daa12cc49d091a108434d87a9042a0962283c41d084208940638681222e2d14348836baa2a2c0a092c41d084208940638681222e127424695152a522c0c57e868b0d062c1c57c81250f520b9c12cc7110ca5049657e8b03092a127400d909f0e721f9c54e40c785820894063850704ba09641b5829f05da0b9c24a801b213e1a7c2c8862503421074092462580fa219424e84950dda2bbc55687bd0e722d244e8872101163afa2c8c07d10ca1274246870b092a2d0459e8ae3154a1fd438b873901ee1af43128b3f0b222be23facb3d0842107433f8b3b0fcf1c8475f808b1fd11a7e063836b053e141c112825d092a006c173909f0d3d1efe87c83ea8d3f107485d863d08de2f6457c436b844a127424680c70e16006c24a93bb06d60bac84f8569880631fa1b5c7bf044a141c1308259093a1234063870b0582107423c836b03421b1c3e18bd90d3e006c24a841d26c630a42b480a12b7515a664180971ecd0dae16084790f7e141c24e848d018e1c2c00d913b06d6111c34f436b892a127439a8c95091a1c2c210841f0d8e15a4078884906d51efe112850704b2127424680c70e160b04210801b083a03dc33f86bd187244ec0be8c1b18fe15a445381ab20b62f645818b07153a2be41e095f28f7b03c44328421083a03dc33f86bd16aa1c5c58487950b230d7c271920e8ad310745748ad909c65352283c49d091a031c385811f044a141c0638569167a0b9c554841d0842445c24a849d0e72006c84f8ebb052656622b4c495093a10742108225222e141c1738739018e12343858591167615a45524591883a108411291170dda2d242b48aac8a0f031c24e848d0e16047c14fc50715220a7c546450790061bcc3778b40823f3a1c04b9034818f089424e848d0842125420e80c710ca03c403081af15de2d6417682eb07aa1c4408f91170ca61ce43b9885c823f127424a825d0d6e1e0c5c640c7844a107406390c1169e047c361812597b22c0a08fc2c10842049417682e70b222ba455487b7023d049624e848d0e22049428381ef26b22b0208fcac1078203ee1af90b4818f03ec1128421083a4304063811f0b221e44236841d0842445c3de94c109c63f923decb070f7a2bf208fd0c1093a123420e8711024a141c7fb81ef2982545458393591569031e11290c101f605f424e842104ba1adc36181cb16122c1c57e87930f7a57343da87b715e62ad48878405077602f406388ad023e28523dec2c105da0b9c56c8a9d06be1c843e8934b0ecd03ee11282c108421b9c86080fb04ba1b0c32d87b703962c245838ab50de60d649488a7f13de0bb417390f915b21e86afb8a9c81f71b9c20e8125042a545407d8b090de629fa3cec7170ecd189621087910f361e4c32d8b3e844b1894030840504491dc63908b4a8c5b07bc373865a86d71f643c742258c5a08943128061083a108417b88a720b60684366415f80b6284c510835b25ee27bc87c836b077e057a316c2c119fa1894030822505ee1b8434088650842107c3e187d90f1e1fa43b888970f3a068402f8ad9161e0d6c1e287a10c5a028457e83f10e3a4fc2316c68100c22194210841d20b21acc38b8af90c5a211a3d0c421083a55045018fed15f91e7620e846f0eef017c58147718842189403082250fb2107c454841d05ee416c3e182c119fa1e3c17c829705261e0c8c746e1883a11bc5ec8a688d131074524846f14de29a43768fee844b0894315c41d2a524412112c62500c22194160849d091a108400d841d044a07bc34486e70c561c2c32c8cb90d361e44a94847116062c1ca0d89eb13a61dac3b387170cee2bf4390871d153a2c3c4ad83df10c51a2611281ef0c4a18ac0f78125083a54a42388af916061bb481a8ff7012e150a112c49d091a009c00986890dc2089411087110a0d1b8614986888d3f45cc6dd808b1cc51a26989862b8c4a0184344849d091a18ac34f81250d362ee4388469f967a1a3c59d469b88424452315c62500c2108420e867b048618aa344c49d0842125420e86890d3631f45a2867b0cee090c39d889905ed190e34082530462017c5a486b9161115a600d8495083a0a74390909f1ff215a48b98e888c57101417b462594ee0d0620e805f08de2c2217fc34105fd15362f4854c8aab15242aa46098cd62f422ebc173220116c625a89548b5311748cf45a5852e4f922cdc4171979164e43b8cb482a7054ca24420b88b6082a2c6c0392b7916161bb905c8a6f12c45cb42578562095a291c7a7103113a627885d680af135c02b443187aa4cba030c80700c10fb60a993ac879300d4992439f8ae2520a1cbc03913fd0d5e257931e864f014460042ff8672566a16ccea52325092625d94da802306ac0084187a2e2061a105c4a727c507f623190a083a3105c4ed413fa2e246aa07cca7700be2c2207bc421083a554a030c1a100c103be0fc8b4280c303e407b80ef035e03c40be81fd07aa0744583813f08220db41b791b100c2288209fc0f903a203dc077801b092a082c53a836d027d082e0e880f902fa06bc0fe8b07048e082c0778ed705e5082e210841d20b61b34a9441d182fa21ec58181d100be) (ReplayFast.packedGroup 6 0x2ad457e82e106b635dc11892e281ef1ddc53940998f86031c24e849b0842107c44c838b171e1a5202ec0c7093a1254112823700ba018404c8161035e07bc0df83d1034a085419680f7113207d2196c06110ca108420e843b0dda2cfc55e93590d02445c196443b884210745608b4f26b21a0412cd1170d05069611281bf06da06bc0f78161013201740308865046e031c14f8259034a10ec5608b4f26b21a04135443b80c2219424e8495083a1bcc21d86810eae1d543a0898f1f89069614f81ef00c2108420e905b1136018443281a508761bcc5609359169d10ee53d9359151d0696373806110ca108434090b3034a1bcc544868b151d06965608b31169e2c5c1ac9407034a47da0dfc1af03de058404c805d00c221941128421083a06fc14f8259114e416c21d86f315822d3c5a29359069b1a04348834c887701844328a7b15122a34547868b26b106fe0d78161013201741128237018e127424a8215037e03dc1328735044a017404c8161035e06fc030889707be0dd43a886e7046e031c24a82b5000210ec2708d591c7630a4682443b80ba202403042658036125434f41bf83de0184210841d114e416c342832d0c4906be11281bf044a08dc06381af06ea098a0d7c1af04ca05841d980990dce1512132c05d00c2229c456816101321b9c063801b092a0a6c1dd8511275d06be1128237018e098a0b0c09902c206ba108c4211aad06be24e8421053e08643db95cc82c30d9c1128237018e57f204cc22500ba01840d7849d091a08443858259114e0f7c21088ad0ea2058411b80c7083e006c15a824122f61754424809903460ed486d83870f6a18240c2861a8347108420f8305205502662ea841f038e068c1329111174a34c418480988347071c19c81a302da186a108c1af02c208441b3854508760eea2a2c0c7053510ee02e8061035e08441ba88a7115a0d9c063801b092a0ecc21d85118baa04ea108c225046e031c0b08262835f05840df822482c3123424e8161042a1c44063854500024eea0b0c05d00c21a343a881af093a123438581ef044a08dc06384950e8e1b0c108816101ee0dd456f8511056905860308421083a229c82d8625065a05823a8c7c30f8a229a3a3c421083a41640f782370d86084415c80010a223ff47f3874706ea18923a3c75111d91b0e0138013045215141b385108d1b1274246870b044a08dc063836d0d1a51bc0008d690a211a361b6849d091a1c2c1128237018e125464a8b4d0a23360c00d849500ee000489e8fad27863f9a0d7c49d091a1c2c11280c7003612540d7843b1b061f9a0d7c49d091a1c2c6c18225018e006c24a81af0f86144421dc0770a8906be24e848d0e16360c02e8061044a08dc063801b114e1f141ef8511048105860d7879b00c221940b08ae515da2acc8298987087505863cd8b630d1a2d1c0b08ac28d1b1e6c03088650fa24dcc4f58abf1336414a342c1ef053e084431286ed035d1a0e1968b450d0a2cf2327c421004e004c20f8229297647c2312cb4515d22d3c59e877b15810cb678f86830d162cfa0fac735056d01760d0841d08420894196905b16922d440fa82e315de0b6c548805d018e2c24271868d0c4a54a43278899152e05f4000875b0a89193e20e952926be06fa312c495083a108482d849d192a107c03e8d591fca212444c878f0d8e193c0df432d844a125424e805d046e1cd43a381cb161107d602e8b51044a08dc063849d092a10740fa87350e8e0cb20fac0c716a210740fa832d9612138c4208fb283eb1074210822520b62d240638ba5092a127402e8c950e2e2d4424695150d021b0c362870b16822d543ca81f510ca0cb4577889b166e13947e18625241e0a7c7bb8359117d0cb61af95a313c626ac984832d2be606ec0d88a230a2229720fac3df02fa349437a81f48e8f108420e881883eb08dc00d802501e22fe41b681d3039a437202ecb51044a031c24e848d0842107482c8b4903ea1c745ac83df057a0174385874711db00043ae8fac8e8f2d4406387510e8e00047f3405d844a2d4447684950036031c1128421083a41645a48b5103ea1c745ac83df057a01dc3e28ba50a22288c02e8b090d8611b20fac2250842107482c8b4916a2031c0fa825916aa1a2c4848fcf0d862c242718fc4921307d45a8822511db0b6c1718a9115de08540df41f596a2089411b80c703ea0b8c9c58aee917f084456241f5844a108420e905916922d445a08683093a12343858237018e3ee47d78fd11f9e0a7c31e94e11efe2b541088ac5089e2c243628b5503ea458c5ac41f583ea0f2c3f889fd25210966360825889c322fc59884e1160522fe27184e515ed22ee15182a11d6121067d2844b1f7520de11d88198d7a19ea404c41d115a1b1423642e585ca0b2c1678ae8844b125400d909f0449156619c834904d515562ac85550a9e152c59a4555943215545104803846e4e2a3fac35926da498a3c9c79f0f262b0a3bdc68526e506a600d84950ef606a411b909e8fcf072404d8510837b1f9c0dd81bd15c11f9e50981c114311ef65ff807c8d3f51d415c4687a13e4d8c8bd46259f4a18f47e145079f66116c7da4451883a00047d184511f49089606390ac835f2d045718b3f26e62af2078c0f100c22bba092c061035e2d62063c225084210740638681222e049428386250d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c3938b4480c301f454790eb0d8a1b0403040f789361084009841f004a0e8420183a7279a03ac0a288f1145e28cc1378a2c81e3200c02c83a5071e031c1638aaa818f501402c4061950e108c53f405d80b205f4450805d00c229b444f8a750a921a0453984e5112a29e424e8495018e1cd4538871d203d031e0be88a114da227c53a85490b2e27ac4e98a7309ca225453c8421083a031c16087690e2e1c8c82c8a60818f05f453988a114da139444a8a7908421074063905914c206fc3918fc4818f05f44508a6d113e29d42a4859713d6274c53984e50e2e1da416d83a514bd018602c817d0842107c03080c70f8e03265c7914c818f05f4203805902fa225424a849d0e6a018463f801b092a1a1a030c01b092a103c030405d82fa101402e406185d606e202ec05902fa228444f889500ba10341fe862b083a10840b0867702fa12540308473018e03240788b5316622d3c5a28b3d0a92165c4f189ab04262aa415e8237185200046b240f181e23f04a5c903481e345f49758fcc81930cfc13540c780b21b9c0638d7f1035031e6a98d81013a33da030c05908421ebc3298b8f10360184046d3551a0e335c0428d5080c3006c24a917b213d017620e842100b222540b08677113e017423987af105e194a02ec059011a0174417800080bb3eac8f28fe480b303240788061115a0164063841f083a11bc02e87b913ba14340e58a150c2e2b640dd8e9e80c30324078806100b2031c24d848d083e1eb402e850d0a26037c30b918080bb017406480f110ca1d440308059018e127424680270026006c012841d08de072c5848af315b203dc385871103461fa48c081ab075228dc97e8945065103de7d68fc30002022c75a405d8dce016402e841d08de03dc0e58b090dda1bcc57c812f14fd04ee5a78539164504be10e82108193123424e8059073a1c4406480c7024b101c3de40c9818e01848c04099966a32a4551406180b2017407c806114e60b6c1ce8a5e80c3016402e80f905a60b841ce8a8c80b3017402c8225034a1a0404c812f0f2603e4063806114c60b84560406180c22194887935903de04941c5838d042e57440fa87b5019204b416d8a80824b0184432935903de101c24e848d024a0e8c38889df14be0b845464125824a07d2097ca7505c22d3a092c025093605140308865091a4a4488789e5017a265447885830b6a204ca13889b0fd62b5a02cc059024a017453b8061080e031c8c04125834a1a0402e809900b229d45398a7710f6298c1ac87930fa227bc87c8061018e2e943a888a7115a299c85a83292bee269c1e181b5037629845328a4d1452282c0d385d50276363202cc099083a017c02c846f160d036619481b5148d016602d8059034a1a04063809900be04941a08793283627bc87c836100ba11440be8421083a229c0d086cd15b2416c3d0405980b2069434080c70132036402f812506821e4ca0d89eb13a605f419681ef00ba108420f8a0f143e28540f986b5141a04bc44d815f21b6192c14d412f943a287c24e8495144a1cd438e8faf0ed21d9c04586e700023ada02cc1a50d02031c04c80d900be04941a08793283627ac4e989ed02fa0d8419681ef0842104c20e88ad114a0f542888a0f143e285450c81f103ee1ad42728a1d1f4a1dac9078fb300b21b9c37486f121161c5c38f87210cb61e0c00089490f6a218c75888d7120222bc4718a170b764d44a4684eb025e1fb42c3856c8a23031c228c01b092a42b46959180824b219461c8d2500c204941ea836b00b6288a1b5c1d320f10cb606c81a50d02026402e832d14ee2b145aa805f16121ad45a4823112165692196c0d9034a026402e836b00c221940d2868101320174196935914e90cb6030886501321e4c19680d9034a1a0402e841d00be114494889eb121e274cad2822d03422c0c3ce82d888a30d543408b070d6a2d1c118843b96fe094a1b5c68114c62b045628ac300be4bdc55a89eb0d6a243c55f82312b490cb637380c7065a42b40008e24865b031c19680971f490cb63738bfe853f00e492640d9818e017414f80270026089c24e848d0e16036214fc0270026089c24e848d225d089602e8a7705c22d420dfc2e1059e29820d2c05d034a06fa0faca2905c229120dfc099018e0a7c0df805d03ea089453986a906d508960fa80990d4608920fac05d013229d45a786a703e90a7e02e80c7083a38947138e31089a07d41b5422580ba07d6a8a8626837f025c7e041af977a29c45a286a5168d069620e95150c5654a41708b0281b30a7c10b8f7c8133017404c8c2301b1026604c80d882c31274009802100361254012841d2bce558c39a40f981f229cc16e8ae881f30b841718a6681b3017424e848d02c21c2c34d86bf01f21274246870b0d7e1b9c3e1805d018e107c030886501ee072c5348ab505c21e7c5d291110fd2460440881ab080e27ec06c8ad882c30174063841d1492058423895290c561a840d28b0282c3292402e80c7083a058423780f703961a240d2caf9156a0b840fc86ed1ef9058602e8a7716a22b145a082e106aa1e8c0fc8b7f0c85026602e80c70842009c00982270f52026453b8b5105c20a6432986bf16121144856409980ba009c00982270f52108404c82990ca50266030805d004e004c11387a903de1a0435f86b3013203dc0e58a6915b2) (ReplayFast.packedGroup 6 0x1f423c817d00ba01645898b1710ea221c58e8b19025b1e9c8b34061858201f423c801301de017402c8421083e009403080f1163a28ec3e28c33074203ac20181a481e30164074c41f11ed018641e82c100fa11e40be801301de017402c849b0842107c012806107420e3c1d28403028a04b49e680f1114651f451d80e911e103c620f80f0825b21bc41e849d092a1f1c3e18c95207a291c647871d00d233fa078c827059102664bb805880c3017402c805f883e268202ec0590742004c27c802501de03ac04c8cab00be017402c801b148a04b459881b70b1e01846e88f1120863ba468e8d1f010a1c0c2048d331d2d01862108865113e2b045988b4f0f4a15243fa81ef00c207e40af8b3c81df0e9c02c409980b20e9c02c83a1002613e401280eb00b2017c02e82470936009c1c783a5028a0884030809903a603bc478812d0842107c6898d15279903be02f8a448133004c27c802501d6026402d8a088133091c01380130442030c6e2805b00d22832030cac103e62a3202fc059280a0174170805900be228403e847909f2126c2108013083e009403080f100b628840e98099071e0e9c3e29067028e069a04cc4950036017402c805f1142026434082e100fa11e4077806101e22b0c0d1807706aa04bc12384f9093610840138013083e00940e9836b074a55541d3822117f6069e52380eb034b4f3447841a383462aac1aa82e100fa11e40be81a51256243c129822d0462016c81e8a210f8e0dbc6c641a58f4a0c520d1c7a506aa0b84117843a825f108420e8343077a0f4466c83d307aa2aac33f8a5b045e04bc0388d4304a503c61d0805880c3016402e805f11420264340817d06c221bc03083a111422b1c1ea92ef20ce4c3c2dd81a280c3016402f88a102fa21bc02e82e100fa11e404c868101de091c24e848d084210740d487af179e1b24030827d0e1e03c482d81a681e309f417989de80c31a04450824700c20f5421892ef261e553c2dd80f10a720e9454140f18f2e4bfc653898b13c62a8419790cf139101860be806115264bfc65389e5034a03c20d4c8a102fa21bc03e847901de459c0d3c06113ed069649383d105d24c741b58a2480c3153c03040ef914205f421081ef0742069407787af0cb6459c383866703e6323a0d2c1ef08422b0c0fc81f3167e2a3c0afc7af16dd026602e82e100b2017c450807d08f205f4123852302c202641d0815f0f5e03bc56181f9167d03be1d088a102fa0d8443780ef07aa4bbc833930f0b76068c0fc8a570e022c820d1ca4f0e022ae2077c0ef0ccd057e0f7842122ce196433381f91e562d0a04cc05900ba091c170805f114201f423c852302c205f404c815e82c3108420f81af0c821f1c0d087af21c9057e02c88a100fa08d4291847902fa4c4c5e7916716ae05840d0903d0e3a3f3c744805922ce05846cb88a100fa0784615904b1c460e847f8409985c2091c352879710de4c4c5e79167034240f4118805b13160186512853927b22ca202fc05d05c2016467e80c700c21a943cb809902be1a744f5890f034606840d295a500be08c42c841a580b201740d1842103de0e84a16805f2a2a2be40fc8ab483470174030879700b20b8467e80c70132057c34e89eb13a61a9421081a309ca1dac37381a503de510c063805900ba018435282e119fa02640af87970d3a27ac4e981a309ca1dac3738247034a07bcabb844707420d8490786d30e2e05f440384210036125420e86c91a8e416413e909f22da1d7475c840f010e3d520d2c2e10d4a1e5c1b084e5241e1c5c34e89eb121e091c20e95a5045a11bc16c41a380ba01843cb805905c233f4063809902be1a744f589d3121e278c89683610d4a091c2108b39034606940d381a9165a08c438e82530c5a1d9a0d4c421083e10743e382c320b21e3c2708aa30fd20f320d3c49d092a1c5c39a87690d6a13820d2c421083e107465d86c90f1e1fa43fc8eb3159e2a8c1e5941520b1068e02e806100b20b8467e80c70132057c415817c82bf21bc4438b3881331e5c352824709f2107c44a843122ce05f403e87af0f662f3c4438b2b1576108c0fc8af726261b24aa780990aaa14e42a88b1e80c3031c02e82e119fa091c02c8b3509ca018421891670f5e1ecc5e78641167e2b0c0fc93131eee553c1d282f280c3031c59a84e500ba0b8467e824700b2108420f8b5710ea05f403087c703421a040af80f721121b3a0d0c421083a058433b415f80ba0b8467e80c7166a2d5c43a817d00b2091c27280610f8e108420f86810d6a2cfc07b878f10521ecc5e78ac303f23e447c184fd1f1d03de210841d0fd21fe41e68ad315560f2ca9f406196ae33f402c849d092a1cd40d78b470e3a3f146c590371fd2206c366903b088e0784732405d8036017443286e100c203dc89d856881ef33641b6807d00b2127424d848d003612540128411074e0e3c1d2814501ee08dc5a682412596062c0d495c90002058439a86b70e1d03de02c836d074a125424e8c950842107439d87390fe608ec88b86b70c9e098a030c86500b210c403080f7100603c4432806101ee125400d829d19e503de3e5805908620bb41758c8f071e03c41378ad110de2b5a078cc871551018602c84f901e20bb41758061071e03dc3e1828d155503de17682eb00fa0b0423c80f6825f04bc3b88b52825f)) (q (ReplayFast.packedGroup 6 0x1c7402f40c3810202340618058818f020404680c506be018402c889310ca2d4c17180c7019227bc87c83f1036a0eb452540c9818a0264030805911262d4c345808d06be21943e8879701d22c72063c059010202340308893072a03ba040c0c5013202340308059112621940408b53158e1a2c171929113de43e44d38ad707360384525408180b20184063805d01f20b0424a849d1126026432f873501020b92063c08d078a031c064808d078a03141af809900b2219420e80d915a203dc1f8894113ce0d3494840f7836a0e6c52240d9818a02341e2835f0132219434590b481930234062835f0132018402c889310ca2b04558868b019204943b687d113de43e41f881b5073628c2064c35f140228144f390f90fa20fc43cb81b503762adc5188b93141d031e04683c5018a026432f806100b2227443287f101b22b0406380c881b30d7c21089a7216a2504340847312521ebc32c81ef280d031e1af87bf1409031604c808d00c20164449889d10ca2d3c5ab82e30e3a0f140628ac3018e2b4c3f893f1134d031e046806100b22274062889316ae02645a7871d05c6125424e865f0e6a0e643fc830715860d4c1e28865093a1234210841f151e0fac4a0893d125244b48288847167e1db43d783150f1e07bc6aa85a50cb503160308059112622745ab8099169e1c7404682e310ca03141ca8ad2818b0f143f88847140a43e41d680d8813302340308059112622744328421083a02645a78b57168e0b8c1e281a10d02031c3f487f901ee2b4c2718b070d7a29d41ad80c507d5031e0308059113a02645a387c70842107c0638ac3060a1ecc3c740c780c2016444e8099168e1f1c0468b4f05c6224c5ab88650842107c0638ad3060e4532063c3c5084210744d387f1018b24f489693fb108e3fb45554099811a018402c889310ca108420e8099168a2d4c0d083c50d02031c560929113c644b40628307067e2b4433f87f12829031602c87c70189031e02c806111260684340808d16a60f143e3835f10ca0174210841f083a0c143d9878f0fd2207406389e313de44b487c884707d61c5c82c82e4818f1f443cb90a7162d026604c80c70f8e0164210841f19fa4532063c2e30119030e1d5809a81330264046835f00c20164449886516960b8c1e280fb157e030c1f8894113ce1f443cb80e91629030e0da83ad14850266030805911261a0435181a10b21023602c8061112601744328ae915e22274576808d018a0c141838ab315920d643cc80991402279c34e87d10d021a2c8d440998fe20f2c210841d1d66211c04c8a9a811b0174030805911262bc4574849d092a1f1c64a8ae50e3a35b40468d931b22017402c84fd12ee2b6a046c05d00c201644498af115d21f1c572871d0f922b7424a849d192a227457685a315b614e46c8406180b20184061817d103a20a402e808d15c2108420f8ae92b0e139433c878e8187219403e80c7011a017457480c31b061d6c23c40c780c220e402c408d825a219403e805d011a018402c8421083e031c1f384792799031e063812d00ba023403080590842107c9e6806102e634c2063c12d10ca017402c8129025e34c4a3180c6825f0164030805d025a0234191412d80c20164418817c825306d40e08a40824b04945604081846e0992030c0610582017402c8421083e33f4061808102f9049656380c9884210747598847152a1c5c38e9059157d030e02e8059019204b4063406180ba0184061817c81df0f141df8ad680c3017403080c7917a031c570406190ca018402e8059093a12343d380ef165e03243f990fd107503be02c8061025203bc1d78124825301643d3805d174a459c064412580ba352453340ef85ba0c5a072ca6700b6284a064c54d06ba2b8204dc2d705c62a3204cc7170e3a416457240618132017403081bd03be34c402c809b018b108420f914c8133017403081bd03be34c402c817d01322b84062916706b9031602c87a701dd02660be805d00c2077c0de805900260094062809901ca03243d387ee819321e402e808d1a6201648b3812514962c7449180c8824b12742468421083e125418291670f1e45a44788a4a818b017403081df037a01644bb8a13146a004c01280e515b6163c0628ee88193163c774406180b20184064817d226203be02e881715c1032602e80c380b2108420f8b8f0103561c8a6406180b2108420f808100c201740be80c3018f2bb44438ae8818744c402c408180b202040be91310fdd02363e187c508fd020602c8421083e01864178b8f229a02340008cd280bb017400d849526c60184856405d80c203bc02c849b0842107c012838f074a051402e80c308220cec19980c701024f344788a2c8187017403080590842107c04d80c880bb01641d2838f07420184077805d083e006c24a80c3039201dc0928827004a126c0a28013147629540758acb15020cf40948069153e37845a682d314d50496203807d00b2018441c8bfe8187016402e80ef002601841d083a501861ec401280e3083e145441c81248187009400980e314762a0406180691986371c66082832bba375a063c013004a466a040c3a507420cec1b695dd1846277a030c40500c205f409780c7010221d44378b3481030204598412f80c20b0403e847900b204bc3d8916702fa2ce45a98887280a2d5a097c0610582) (q (ReplayFast.packedGroup 6 0x93c7bb4323a4a249a218cc333067e09ac6ce40138366004c49f4317868643c456f43159cc64dec7334307855e56b217ec55f244d0bb626f94d903650b9e13e92b285cb0a4c3c041d982e60fdc0ec42e190724fba16fc4bb28d90b7628592768223142469c811129e90b4e14c92de859b0a649bd40f593aa103cac380f5133a541c0c687dd1b1e51043379064859336dc11a8e7e858f471c6df42c3864205bc64880e7004613e4a8e9044857b129c2548e3e83f71b7c0fd429b8dba548a146ce6b0416374a141c4a723e509be13e938484cb1d2c3b18e3484c736cc9578e70837706ec4b742598ade019495784dd0ace45048af8259034108f611e8dac84b314bc3fd92c484a712ac2548e78849b15cc0d042418e8a1d34747423d858233f466d922b1c8d08d61608cfd19de48ac7414233858233f47488d03245508c61558567209d08be14b9330845b0abc092922a844b1b440d0421d83c624d210bc4f9019d002601d80088427100ca674211905a270c6034209891e122c42c81930bcd07d626d81f483f715e40d041f78532507a0fac5790dc606820dfc4df09761b6c0d98c9516da06fa0f9c56f09ba06820e9c2af0249072e4b7896d1296240421491a3086d072626d8c95210206820e0c45d242906fe41c870a8277013409d41bd852e208c97841bb922642420dcc58b18fd004e00984d0836f004c8f341b5802608f2083c013020d06ce0099086835f004c8b041ad80260c920d4c01324dd069e0099240834b004c83f41a38026417a0d0c013094905f600982088053004c014416182aa37720afc6071ee1054614c9382828f18144a6875f2559051605b939c82770a8c36c8546825f1b9470040fb89fa53bc07840f39d3637e40488da681e312a427d40ef89fa17fc1ab40d984c22fd2064ce9f18fe025c64180c91992333407d86e70116028c06c80490982114c20b8dfb01de04bc6fb94470c7a25444a4890512322404a2f93171e9a1b540f186d725ca22bc12680f301e104be04b8e9f18fe0abc26f8ccf13e604b61498eda81f7004c04b80d908a627cc0968e9f18fe38247038ccf1906019435584df00f20abc36d865f21e201ec952945f07c2255c4a5812f1bee19d407d94fb1bf504be14a8eda825b025c4f98e9f18fe38246678c8302530a5c68541258f8e567207dc4a9095a380a07cd27524cd03de14a92c32a620974157925e81eb15bc8f540f183c60a1c36a83c7212103be01680331bf503a60bc819923d23772072d045018a4e92070d50b29a1036604b8dfc81931c5c04b8c82818f058ca1540c584761adc87840c38f6a461a04dcefd01363ea42808efe813713f427f8ef88133116c273408d889e141a040c4bb10722e1203ec8890725018600991792a1a217a02fcbc921e2067a01ac03503fe01b202ec51b0b89016e20b8561235d01660428eae804f101c4564025846e1ce2010c45f089e401200dc2cd2bed004e02e806115d20164013805b00c22d3c040868100be01f40be805d0026008400d8025083a21cc5a9916706660cfc23c9563058203e404d91c508e502063408421083a1de43d7825902c1018602d80270d02017c03e817d00ba0164210841d0ec2319423c916702c21ebc88b847280b7009c340805f00fa01643d395151ac244ac8b382350c560684581868f15f9009e02f807d00c2017402c80c3004e2b8c040815128fa2b6c509842315b2145c02d408180ba02040138ab305fa030c571808d00be01f40be806100b2127424a8c6515da1fcc83387bb06b202645298adb08462b6437a8add01ea24bc29c85bb25fe443442f89e3077a0f7c32e8adf12622a6c35e822f14cd009e061808d0102017c03e817d00c2016444482e308f20314833916701321e443d38b1915862cfc52d842305fa0d4c0d883c3160e1bd459287c101ea031c0648b4701ca2aac1ef802701b207ec54781ad075e291a013c237004e004c11482e70036090206cc05900be01f423c91670f4e2cfc211849500360184833807701b230ac07040e584661c8488140e1967e01643f9805f091a0f7c173885d151e48043778e1e81b30164030906700be01f423c91670f4e296c24a801b00ee3a8c7a3807115560f7c97786131ef10326210841d106d031e046805f02fa222402c80610102030c062906700fa0b8c23c91670f4e296c59f8ac3092a006c03b805d084210745e78a7503f24c4c364905b15560bdc0388ea2818b017c0be887700fa018402e805918ca0544a3e8365144a145c18c40c3811a017c03e817d00c2017402c87af018611e48b38c6528fa2cbc07288770661016e02d8a66818701643d7805d084203e417182db14fa08545b7408d80ba2ba402c806100be05f40468b4f10e62d4c8338a59078606c43f9808115820d4c04c8b170dea2c8c09d80f5125e4bfc2dd89ef10be43e41ef82e507d102660788060811b017c03e806100b20544a3e8a1f011a06cc581851705bd023602c806128fa287c02f8b2f05bd020602f817d00c2017402c83050f66459c0408ae916a621cc2e58b4e810301643d9830522ce017c0be806100ba172c632405f80b2018444e809901021ecc06480c3011a03141af8865018e0f1402f83ea8193197c2108681177a11cc10c865880bf24f4896894113ce02341e280c506be026402c806110ca1f443b68797108e) (ReplayFast.packedGroup 6 0x16602c916b1f65016602c8daf0122389a02cc09d00b100de64a8eda805700ac159803700f2137c36d82c1055e44ec67e8c9500f64a9402783e1069e0a5c1ff82f4806f31fc015c6db0056060c1d38b8f067a0dac0c184df00560e9c5c78079260a0cf46148339028e00dc21782510532100418d83ab2a520ebc301809505923bec7d28e3702ba533c04d8f3101563efa128c18309be00ac1d38b8f00f24c1419e8c290672051c01b839b1c523984128829908020c6c13483af1b9909a671d803300923974909835f12a61474464954483071b6c85694910056051c856835b052a0d7401b842f2a520b0467e81830c064de4201822f2aae0aa41d8807f1a1e3b1c7688d8f06ce09a474a436782ba533c04d8e9906ce3b221adc35b1d71060e01b842f005642b4a9482c119fa051c6d88e6119ca01349bc8403045e555c6c782470306373408cc041064205bc08c8c36830738ec0198e5d24260d7c0c189528763100c14a94b7105e0864a3d83aa86bb0ab41fc82f4828f025c1ae86e7061200ac1d3833d0db6051c1b5c4bb036615cc2b8939d05a5051e01b802b06ba0e9c5bb84df0dce0c2403c9305067a30a419c84c1085e54a415e83a90532100418d83ab028e0dac1d7c16f2a921be47ff43ab85321b6c166882f131e0eec1d988491a51051e05181471c590ea60518e24874f0a54081435d8db642b4a48809706b90d9e05a945486bb00dc217802b215a54a4373830926f2100c1179557055a0aa4123808b197e36b46da8d8f06ba09a46d1435d80660124909836112a636940c1c8c902ca060c90d426980820c840b79095186d026e2f785610135099e884873c828f38dc0a392128137141401e8356805700dc217802b09be4c1403c826904ce54a42388b8f067a30a4200809b064a2f0c1a082e317990d067d28e291eee575c7e0409b814609a421780370056137c982807904ce2e3c19e8c2906ba0dac23895290136449c1a080971c1d0d76200816f212a0c740ef80e706f250ec30b88970eea19eca354341812e00ec20b8de11c6202a40f18cb70505026e200835106ba06140b2851d03b6268c08d837706d2026c30c850f176e30b461e8c6310ca2f141e190b50d4a318219ec34101460cf21a0cce5012a354219ec09719ad09a601582af045d00ae8568037085e1b6ca94834129220a5c201822f02de19cc14e82ad0552091c134933306ce075407383a507760ec40bc84f910460e1ca18802b074e0cf41ad93511b364a9a1d3c097085e54a41d390ba868300dc36d9491052e100c1178673053a0ab4154824704d24ccc1b383a50682025c03f833c868310bca9490bb074e0cf41a08e611c760d7c6cd94fb02ca25240ea88d72af90e9e26082bd011600c46d68db91b6a36fc0a381c0874b100c14b94b7105e32e41d1cd2f29610e763ea808b1b4636cc6df81130ebe2dca1cdc4591cc10e56a608fe48727136c156862915bd0cf66d88eb91d960cf4753435f9bce38ec72e844d1b36533a1a0cf151dde3c046e6833d889a575a14fc4b3053d07d64178c0883731f3428d8c6a806f00dc32681f503720aca0fac0370c9a1b6c0fa84df29364c1403c8c95171e30a417dc25f04790b265858e5c847b0a6417d41f5806e432c856403783ea00dc63f82af058233f4092812883eb1b6c01b82c119fa0d040fa833d21760a5c117949d012e00c465f8d8f047a36940b2835e847b08bc14b949d0db60d0465f8d8f292236d438b823d05520ab4201868106c215946d1816f212a560c0ea85e902f2063416484351b650cf636d8037058233f41a0833c806f00dc159ce9f013e460201bc2b30db642b45c784df260a01e40df8c95212a30a418e840102de039c28e81d503be13e40bc81910bd200dc05180971bc238b47178565086a38aa01bc5e9215a06441c98f771c523cc47de8037096e15940aa933e872717a40bc80951bce397472f856524d50ace15986db215a2e3c26f930500f206141ae8c9500ee30a400b8f7b02ca1004a2a83850282076c247857d2222332c30c436b81460daa159d0ad171e06fc15980a306d6025c6f08e2d02a638aa1b5c0971b8d0d964398bb086c312a422483ec856742b45c781bf082e0acc7bb8e291e623bec7de804903fe02a425b92cc856742b45c781bf082e0d8404a8de71c2a397402480310152078c45788e50566396a1b0c0951b990cf60fa833c86bb12ec2ba81b283eb07d403790ad2aba31fa0fac08b03ea0d360378c7e83eb0134266806f0d021b6c86982c129220a5c201822f19fa527414e82ad05520d6c6cd834d06ba00fc0fa835902de0d846728de71cba363c84a8565089e560c0ea85e902f206340398e5f11b2236c46e894b12b2266421484370b9218c432f883d24121cd21b0c35b00de1a04668435d852e0d6ca4e82c119fa08bc340816506ba33946c7835fa74e15fc99c435d80de33421a6c34d1c290d6e03f8e3a83eb366c0fa8de71cba113ca6741f5809a01bc20b81ff0c7e07d21acc07f1b990d5628191f92a090d4e4a485031cb50d366688f8286874b44386433d8d0210bc19e434189be3254915433d9b623ae47618c2a83eb1a042179297185507260fa81c8866717bc73340e5a76e0392198c29906424652197c89325dd0ad639c8adf05690cb618b9178865313f41ab4327aa160c9a192d2511f82)))) (q (q (ReplayFast.packedGroup 6 0x18142fc8e75010a3b4a1f6c887111a31621f5c4d7078e53721b3d28306ce32844448c4c87cf014c26b909f114e1ccc98543679106220443d8c4a85c721a44408c4e85b711a422f8ffa85af00e488f42cf8af2547a165c6050bf20d9a162c4d7295223ba041cfc101063982079c0f305b60b5c1628c0a81e703cc5ef82cb17c903ce17182cf17b9023e0798e9b014a023a1eecae721590f4e03c8c2887a3064485643af89ae1ccc1d784ed08890f3604b8b76879722b44249218804b1564012826a878f0f841ee873a804b418c01243af8f6243920e2c1c505f10cce72e83331cbd09be26b826e828334dc0a04109a94a04221b5c21905f10af625682bc86cf025c73a4359a3da42dc64d887318910d0e04b88fc864b0104a8c8324815f010400b8023015e542c110831f069e363c8db426f810e0a541374341869e01549298322864b0104648930701d6430c191c47708810c0e14182f885d3529483442b19f923174659859310f6316a141c25b00aa068a114c6db192a0a540078023016a02e41108229273a096ca858d8f135d09ce156827284ff4ef463f4273a54a0f54178426f855a4a941ea82f4849751040f6c05520d1057e824815e835f49c47f54129906a1c4a077c19310b21782060c4d7055e08e482692a5017f0f84977408781de021c70a80bf012a3dda05fc087217603bc043802b277a3e32043c08701de00ac72580c1005603bc0438e4b1d82021c077802b017e35c46b78128817f03bc01580871c9602fc060c0951f6502fe077802b010e392c05f80d3200502fe25b802b200e078c1428fd32a52420a043c1af215a07b407781af1b6202fc67084d70db619b456f946b192a021c14b80c11bfe100c339949d209e557caf78529068506be05f80ef03da38ec26b866d28d620f491a829d00a644cc0d784451c52396c72e85190a0609fc4a88949123225948f08483090e0acc573937f02f2173472f41ed83da02fc07790ad0d0203042238273123903061608cfd09ae1b6c3368adf192a2de464980c100a907b605f84d70db619b456f946b192a48d4032805322660ac42228d05171e2b9c614937f030a062c84c840125a244dc9ae917510921e240e3838703da0ed4014831d008506fe7de8fa50a063eea0d7c66d09ae019402981bf035e1e32101cd3724b102fe0778203017e38ea101c20301de02fc4ec4203817e03bc9de835a817f03bc05f82031cc211940698e29215a487413f847d0c72310495088fe840702fc07780d3050502fe077826f1cba398423280bf049638a205fcd9b01de09bc73091f312a623244a48951120a11941278639007e10549de8db1008e018c63f810b03c6080c4578403061a029c05f835902de460c07380e303aa534c005835c84df09bc0778283864a0a0c232809506810a0e04a8fc084df366c137824f08ca524a137c0ef277a41da077c02b04de03bc04b8e1281df09bc07782e904de4ef485d40ef879603bc3738309277a52a402980650302135c04e918100f22b9c9b18367185109be07786e7061200ac04b830304de06fc1d7426f860600ac04b80ef1ca638e412784690062129c1418951129a022c48289711b5e01940d78e510e7a09bc72c430381de1b9c1848303037e0f1a181c09706060dac19183bf812e0f121b5c3bf0b7603bc0c084d709761b9c184806500a652a40d993bd0ae615c4051918100f22b9c9b1818b06d644f2191c0ef078e129c1df8097006203bc9de832316ee0a0c4a8894d120a25c439e80a31c6e09be137933c877f0efc1e5c0ef078f034c85643bf812e03bc03293bd035e0e960518e2e870302547db435d88ee41a2077c0ef217603bc01580971c264ef4174c0a31c1d08e626b823884e744cc6154271905e22a211cc2af036641342ec92a481df025c077910b01de0efc9de80a31c59060e28c85c481df0efc077805309ae028c0508ae722763a7c0bc818526fe37847178565098617b411c8b770cda38ac893946b0a0620f40c142398146028474f937f1c5e17b42618ae7030a37842b28681224e0a0c4a4896508ee171a0c1d3350b9103be85680ef077e135c36d8c950dce0c240458db703060e046dc418381de022c6db8c7f078a117c12782830c72254445b8db30d0217fc23b81831b7e1d7c8da4183909e18542078b7b178d03be2dd83bf078a00c426b86db192a1b9c63f808b030636e4857866d053a0ab4a3581e3107a09cc6df90ed10be4bbc6d985610bda130c2dd845f082a12a428184fd01f603bc30c90a7129223340a48c3b11c6220c1388c4705d208e2139cdb90cda15842f684c308be0b0425484d706121c5c4328db30a0613f407d827301dd060e2dd80310d02093c14186390306254448281e317d6080c13e830d06ba0e921e2c08b1b590e06857866d055a0bfc0608d8e84e74e343b389511292273c48c8965127217242e283810a3209cc47995ee877f025c01583bf078a028c71343c5855e028411780c8877f00ac1dec097075f022c6d7439ba42e01da1b3c77d0ae613a41c3836686d70e1c29683678efa15c425d86db0aae069c8c6870b0f6e1004ad0435f9cc2396c3e68e66847f08fc22242c9a182229a134c02b00b1094623494c11fb1020e0418eca830736e46d48dad1b6e36fc01f8639094e1174a39873c828f43fc1a7409b8ec61952048cceb1b7d) (ReplayFast.packedGroup 6 0x454c24782990c5e135c386883510461e3c29280ee82530054159401f802a0acc043800d002a2e3c00f915310aa4e7429284d7091e03be1e885de804b22041f6401f891e135c36d95e70bc61cec8ff911a802b0034043862f09ae1b6c1608cfd192a007c0de9221273a194429281c9002a0c8a00fc087001a0b0467e801f09ae1b6c64a82990c5e0094166870d137620d4411878f0a4a188c060c20908ee07b2012c4930e0a09fc1608cfd010e0a6426b8477004a4a9417982190441009620184d70db6325414c82f926f2086c1068140803f003426b86db192a0b0467e80870c5e007c0de922126ca08e49ce865105d214942bb81c9078e177400e801509ee0ebc63f8403031a53c200fc087001a0b0467e827f091e135c36d8c95053218bc00f870d137620d4411878f0a4a43fc2ef80ef21ad007e26b86db192a0a6431786510e0a007c5d49455070a0c2a00fc48f09ae325400f95e70bc617741e393792881007e20184d710b2215411083870f1e08641db8525038a177a006c08701822e3c012801f001a0a649e584d70252014c0a384250735051ea5484d7080253a2094d0ad018300340438299004a4f2c9b280c10ad10036043800d053200949e586188167057c2f88f6a801b021c14c8025016600349e58176803f021c14c862f0db6019c92c82c50afa15fc5c78d37273a04a2006c0870532009436d870f0166021c14c80252796135c36d81471046003418c8c95003e4e7492c84f1259e42b2101c5fd0bde3d820a3c025010e0a64978401f803e25ea059c087053200949e58619016502de05b820e81ff183c30385f91ed902ce043862f09ae1b6c64a82c119fa00949108651040606f49ce936505324f2c06080ff016e083c05984d70db632541608cfd010e0a6413782f9028e542c00a852706b9083e63f83431daa0d6c78d95b71e8903fe07f8087058233f426b86db192a009491081bd273a25ec92c84f5028f135c36d8c95058233f4043829904de0c0a07fc087004a488414c93cb00ef2cbc17c4025810e0a6426b86db004a208c382882f00ee0e84ae482232bce1cec1b682eb04d501de012882f0db601dc97783eb04de42b2076cfe10bde3f8a03bc025105e186403b40af891e03b42d084f680ef009426b86db010e02bc03b8b8f105e1c142478299041e2bac07f8223075a544c82083591c6e051c5c58bab05aa2e52107c025010e01dc4178705047a43ac820835902ed06be30285f9050239d205bc2db035d01de36d802509ae1cecaf38c95105e1c144118835015e123c043862f058226ec1568cfd15d60d3c3c78527016e13dc2d082af010e0a64373807706b20b2c199807f1d8e17bc7644077868601da0a3cf531bea07fc77141018bda3a1207fd5d50ab209ac83182370e7d01deab783148053092c2f786051f7d00962478493010e0a6426b86db192a1c3401283050636083c10f807707122abc02a802901fe04040a383fd0821092e7e585f91f79040626b8c95155e015420295c90f0a0c8c080852c81ff1b6c64a95e7100a05141a74077810e0a643868025043e083c18d830509ae1b6c64a849300ee03fc0a3824b0565051e4248851273a015401480b709e6051a125c0870532009403b80ff21da43cc1db83f902ee0916820836681ff03fc114c7e5114d03fe879822880ef021c14c870d06d60096043829909ae1b6c03b8b8f01fe104caea802507660dd411483e721d908a645382b102ed03fe03b82b300ee2e3c26b86db192a03fc1fb840107f9070e12294870fae2f2a07fc47701fd05de3e78e3681ff021c14c83bb02ca0ecc03b80ff19aa0fe445440ff810e0a641d980af00ee2e3c26b86db192a43b439d83d701fe0154125844120ba18640ee40ff85320eec386909b03860de207ecc9f193a21b46244077810e0a6438684d70db632540578493058233f407e825b04e609bc141950b00aa08a405b80ff02ee4e7403b83b907761ffc2064273810e03f412d82990e1a083410d82c119fa135c36d8c950926088439d84770281088620183b307b61ffc084414189ae0ab46c78055020e1102084c403074503f60438299083a135c13982c119fa1c3432886db192a02bc317814101fa0be41ff8405044204241dc90ed1b41088626b8c95058233f402a832309ae32540828439290905060438299083a135c13982c119fa1c3432886db192a02bc31780fd05f2186c1ff84051c3a092c8208109028223c45c48bcb174504260bb838d2afd03f6aab8086815f08840b780870642010414c862f09ae1b6c64a80af106a208c38281f729764c1c3c7835d09da2df419840af88ee08840b7808705321c341598057010e194426b86db192a01042498299058209bc67e80af05064e9400c844105f20ffc125834f01fa042438d4221810e0a6419083250772124c020862f09ae1b6c38682210ca2579c0f480b321b50c9604383210532135c38283248443135c36d8c95010e0c8414c94570e1a0eec3288341082608821a0c08705320c841dd83b9079e515c02084d707fe0d02174c6510c5e135c36d81c90942107c9ce4221883a010407584771922015c205822100320ba220fc5250bbd107600794de882757541b6802487bb219c64f420380ce080a0e1c1c307b910365a6873a87fb0f4c856424b80ae092a1f3c3e721590fe69cd90ac87e3)) (q (ReplayFast.packedGroup 6 0x2bac875823c80fb007c26d86db192a021c14a86e700560034976807d055e1aac17c823b0c52096c07c407d801a021c02f829508e200aca9480df00fa1b9c976801321d61a64072801f09b61b6c64a82550726542c96e82f50e66060404b8291073901f611190f31791007e00f802b001a1b9c97688390025007e04382990dce00ac00692ed0026007c0bb80c521d65754977861908e254a406980af18ea30fc43980d6803f1b9c015800d25da004c06290eb00be021c16082952a5211c40948103055e187c00f8c1318e631d4637807d187d04a600680c508e254a402f86e700564bb400990eb01be186409441819d82392a094d04118e631d434b8c6e81a754a42388bf117ee222c5f140af815e00a2062c05f005600340628471179205f2062c6e70056003497693ff0025017e373802b001a4bb400980870db61924328870501a6136c0e4806500be43ac0628739046e0ad4a948471160a037c57d8afe80bf1b6c373802b001a4bb40098705010e192432880d30392019402f40d3801a1b9c01592ed0026034c382805901df1b6c26f81b3065a263a069c6e70056003497680132a5211c406980ef21d6031441c861f003e30fc6388c7318ea1a2c444901481df0034373802b25da493c00940d3801a03bc06286e700564bb400990eb010e54a41d380df08e2034c30c904118ea31c43458c7281df00ac0068087074e017e37392ed00261c1c3394013801a021c36d812909b6004c427898f0599004e04386db00be004c14c87128027021c02f93650252004c0d7405f810e4fbc0c682b300be04a400681810f8a03bc20084db29d1063602f8087001a04a426d80ef031a1c243fb405f810e003409484db01de06343848475005606bc02f82a905e5004e00680870056004a0c6c6db08260a541758255246e1c3202fc18d2136017c06f41bd81923d72077c08701de4fba0a0c1911001004e0098d4b014635c2077c0870ca21924094814100ca003426d86db192a07244c7831701de1c2442a81bd056606440e382192596005c0e241c782821b6c043864900ca04a432881c90e12136c64a800d131e215407783170322071c18d94e8838f10740e2d453070e36220dec00d0d56031417c4141810e003401581410252136c36d81bd010e003401582150432263c02c822118fd05060a0870c837b021c006802b0ce6050614a8058825305040de8129038a101c15941c5837a0acc0948087005600340de86db28f632540e2831b29d201620e2c087001a1c3436d947b062e0eaa0dec1290db651ec64a870d037a071417c92d918fd071600680c50d5631fa0dec00d0db6021c09483a7081e51ec3868317076219ca0d7c00d04d1063612894c11fa503fe27980fe83031b6c245898e82fb401c04b8e5282ef403472c809d1c6d051e72885f91c9504a609481418532021a094c70d00560034094815f028211c436d805900ca137c18b898f00c21c240a3841300f2017a0a3c00d0db651ec18b898f21da32540158129010e051c02c415f8702394a0a3c3b306360f4c15941418252003487a802b0db6050438482ed00b1050604386511c3a43cc00686db28f6263c87683b28253021c14a947b001a1b6c386898f062e217c3c29365097600ac23895290c32426c85390410a56317c63b8c7318ea319c43d8539201d01de70e807681ff041c29940df9ca630ac7ec400d810e1b9c00680df0e32135c336946b0fe61b6c56f8c950c9a18bc07f82ff109e08ac36492330f4e49949ca878e81ff135c36d866d15be51ac64a864d246a18bc977832f11222254aa783cb04be08ac29395ee81bf00340439531171e003436d80870c9a135c336946b2a622b7c64a862f01be0bfc427885504561b249199265088a14943ed82572159037e00686db010e193438584932706135c336946b2a622b7c64a862f01be2124856866d09ae014c12b8445226e05f436487dd0fb20d3c293878e81bf135c3368adf10be1e143b980df056a0d2429690fe81bf135c3368adf00a6095c222935d226e0ce40be9292818316bc06f93ea817717d43058fbe801b02ec00682b2817709fc006c0870176003436d82d28177021c00680d323ea02ec0a390ac8177021c00691f502e620e414c8651030212ec317935b07760c8405d8345068e0f648cb85b7272e075205dc173107212ec6028386816743cc8548222815f06bc140833280af30344358c0e803f02cc07f82032a9a3d8a00acc9b07ba3272006c08705321b6c02b870f0176135c043862f0532015c00a8b8f001a007c05786db192a1c3441a91de815f0a6429290ff04d607dc05740bb80ae021c14c831b260e005419d8b8f001a18bc26b870d106a208c3c785250645015e00a800d010e050400f8015001a135c36d8705171e325405d8aaf0182015c02a83228183005420082b28177135c36d8c95002a2e3c382801f001a02ec02b80c10251015e26b86db192a021c2e8852500ae1cec9ce83d7059d02ee00a82b30e0a021c14c831b07760ecc24784930ca2007c006862f09ae1b6c0fa8165039e071c0b7909b08ee0de428780bb0bce41a486d801709ed02ee26b85d101761cd421e81a2803f021c14c86db003e1c3c043801f002a00340a0cb8f215a52a400940ef8aee24ea00fc015003e0aca02bc529069e11dc02b401f810e007c00a8b8f001a) (q (ReplayFast.packedGroup 6 0x527414e82a7055607046bc90031f2230a4227828525f248220e0c22f05560a9c14e8297293a526c2b08415099e5604a3489491f1a35042278c29198e16320d7c7491b0206ba0dfc0150e9233f407e8013037e38a40d48e60837f03dc00980fd002a026ca54841519fa06bc0d48fbd2b0225240df41af8e92133c432800d00ae409411780f30ac20a74a34931281ef33f407e8015002600347d280f7010e0216a4d8f83099e3f842b081a91fa6105c117809b010a38ea0d4d33704c227d20c1c4d900a61d342fc84cf107e25d44b6872f1396259432f91a7088a121c0c141a392da1f4a07ec0a301f9042628d8c98820f4fe490f40fd820e00543a685f9099e20fc0098865001a00c407e84a708be1f4c4b789751296272c21486310212322c237805309b21cbc84f865f053a11143968519090e251a07ed127002a1d342fc883f10ca0034043822f27f203f2084c861221a4fe40c7801f00f5041e04b80150e9a00340838e111c1e1054253845f010e1f4cab68e18820f00543a686e70612133c0848e25094e00cc22f87d312de252c214863105c2041a084c01310ca0034201822f01e6526c9fc87c3295254a4238810883031c9460141458252327c1f1910d0e2a0d9a00ac145001a399404a8014828b028c00ac00d19fa00547e2800d00263fa46c582970806021c117809b05f20a9c155824701e63e6477281e300fa40dca4e93371852402c904844f269103ce11782ab054e0a5c20182f900ca4de4a858c29009e4824a3d81a31046051200ac00d002a021c0d94015802633f4006809b0352060401f8015036621940068297080608bc17c82a705564fe404b8cff1d1252746149209165e03ca0d4c013013600340d481af0367025c71a41af90ca003414b8403045e0be49fc81af0d02117439e896f129606cc73d85031ce106ce432858d0c621c3487580f2835f025c710949b1d1106a60068181812e391a041c6d901064a22094cc9f2a5e3122009c0132159041e71680fb1c5503f630c8c9e80270034009808790ca20e4a488173052e100ca58959324660ac2041c9cd0e59005622e82670251004e04d8865058233f40098083002a42ec1998e5d1cbe15846d8804706b600fc0068415052e100c1178673046e39946d884d3057e078c36c893712d6265c45c914f014e51646f34085853a51a200ac08310ca0b0467e800d080608bc9fc80850d020054079408580fe0d6cab28c2a8107025c1e2910b10ca0b0467e801321760034ab9803f011636f43a6807781f636ca00ac297002a43aca3b4057810a021c0c08fc0802b004c006807700ae03f4a978619001a020c00a82b9020d03f630c824480af004c03b90ab001a00ac04180570c3203f2083c3f1020e22ec60f8c1d1841015e04182b907e2041c45d8c1f110a015a03bc00d052e100c3868cb910b60ac43d48076833f47b41ac819f111621e4658419f86b247b462b887118a5020e0428087010506063a790368027004c856404b812e012a009c0132aba20e42018180831b0a8c6d8418180aa004c006829505f243ac88680f282ef05940a14109988632244398c8a820f40a42f7903081ef3f943a48fe881e7410430c8358816f2ebc1b28b9a80270544009409b8c06366c15e8e3a810f1d243b08fc4810b1d9404d874d1f9d01561a18ed100fe399a025c08b197d00ae430885b066a1dcc3f0401f8916480a009c0130532003400f84bb27c205cc5eb8725287600ac20190ac80570a64386846d001a4ec41dd82b10432067c0259039010a3b6200fc013215a0a64386800d0ca252cc2019529003e2184015912b04320ac41dd8165041d00ae20186728027004c85687c50f86100c1588d1080270a643868651295e003400984bb27c205cc5eb80ef0e4a128c92586df0b6a13bca1d94f7057200ac20083f7039a514c02a838703520ee2015c2b101e638da009d0ad00561b7c14c870d0ca2492c251864928f60034a598403003e004c084914b043e0c6c98882bf00aa111427981e8805742b414c871109261c34328864928f60034a598403003e004c339401f88061c3419a87e1003e0bc49f4822107660ac41c180b6803f0cd41a2840307ae2ccc1db82b102ca02da009c20d04b64154a85821b020e57ba006c0870026007c26f86db001a1b9c01592ed192a03dc32682b305f653ca088c66b02210266253809882eb132c39440e9832203a207dc45b01f503be45980ee81cb129c07240df8996037a07fc00f01fd02ce84d80b282bf220c171414189660b5a094c4a70381030e3e480c2818b115c062405f867e017a081c4ad04a503e6324829a81df05d492340e588ca456a001c4630005037e20b952c81af103c8e040d389565632062c02f256d02be25b92e680fb1194841405f86924aa202cc4d3250d007e015800d006d004e373802b001a4bb4009882f003d00de1de8180803f021c373802b001a4bb4009805900ca00dc03e801e806f0034373802b25da004c02c805f010e007e00f803709be148c36d847102be104c5e4405f8e0a03ba01bc4df0db60a54157803680b300ac006805f00b101f636d86490ca21c140e4405f8ad2007e03e802b001a11c402c815f010e1b9c015800d25da004c02f801f015e136c36d8c9517921a642ac95d50476445c1f9878905324b7498382b309b618ec3998140815f) (ReplayFast.packedGroup 6 0x101c9f340e3a26e038c07540278c2e20c401340fd97760e5207bd50924f24caa071d0c301c503ce1bd83b481db1ce41e390e28047008c07f40bb868a048205bc0a30365029651c8c288057219464f952f221a00ac1b3409982f210d2042c0970109023e02f8c28810f025c0434085811636f200ac015010a023c0498e5e811f0284042c013002a008670280971ec5005604c801300420052041c62111c1008605288e0802b00540108099011e020c05d80ed099e20fc25d8299016e38a470a874f010902de36c80b681db02ec267883f097617f49f086d101ee02de267883f082a17f425980f301da3cc2047c099004200540098865001a17f4047883f0c4202da07bcce51bce03bc3198dcc81e715ac0bd8116816f12ec43282970e4a20e4a579499016e16bc65287b510f6057c65183ff0fc502ee006917f1f8902de4328129193e0f8c88693f906ce503417840998106008400a808f01263974ac08352811f00340498e648107008400a95aa804300540098865001a3da47aa883f099e023c0108f510e9e12ec0068f691bfe0a84140808303020a647a54021802600547aa808f001a3da441f8865013212ec20a800d1ed2133c69a8d3110720a5ca4894990042060436886df0c6237fc7b2828509663d2c9ce839f02da3774a44894908ca1632052c8650c410266432808f001a3da43a48f650043105469a8d31001a3da441c829729220544077947b09461b446ff8f4b1dce0084259828507923772047c00d1ed23d84ac0828b1ebd0176ac9885b0ffa068200ac015002600340528765098617e4064805d19e2027470580570132380202ec2c1011d00560098097016e0054432800d1c6a37e441f80f2802b005407b80b7012e004c05084a7001a01747054015816e02ec04b8013002903ce31085f910ca03ca00ac8650bf20034656883f002903de04b80130ac502ee04b801310ca003430f80b7017602842fc88650192382c41f8107193d03ce64f812910c20f840d88bbe817717e443280bb107e051205dc0a101163a8205bc013012e00343a680878142382a02ec0c900ae117c3e9405789b2014c41f84c30bf225b40c1872f12ca0a7432f904d26861112014c29701dd008625d8839293205b41cf81ac802b12ec00682970e4a404a009c0150042004c02b8e5e802700340438012804300540068013012e021c1d24013802a004c01480211cbe219402e8057812a3efa010c0130052026c00a8057012e39d40068e830e9a1814ab984152702008436c939925760bf46e9405d82ca06142018be080af025c7204029802a004c0148fe320463cf4a409023095e105472f8039001a40c472f815500ae3efc14086d900da234c465891920e2238c83e899f000a552c9a040579cbe00348188d7d1af608bc079829d2ab63e4a014c015001a026c04b8e751bda55cc7208e830c0a15943a684150db24aec22d8e6a802b219400a883f099e03f4014874f00ae02ec02e84bb001a20e40b980b70542020c70a829905c20544a0786510fbe0d7c65840b7801a12cc05b82990502060205dc05700262194006851f134a54ac05c928b02ce183441c82df0efe144c3da87ab0aa60e2c158405d8176105400a802901fa03dc6f3856b00b903de05d841500ae12ec01480fd002a03b63a784cf107e219400682a10502017404181810ad60a6479640bb80ae0054014874f01fa133c41f80131ab602ec28f952b070a02dc18582e0817703f471d80fd1e660054014856b0e9e133c41f80b705320a04545805c816f3e0c042c2a10105015e02b802901fa005404d8e5d1c76158420a805c80af005401480fd0026180c02b8415010a06140b2874f099e20fc432800d05420a0402e80830abe15847c8814305324a2c6014085882a071c02ec74f099e1b6415080f680af180c07e8fe101da03f400980150052158402b8fd30e9e1b64150923b17dd015e26c80530e9e20fc0d7402981fa0214714808501fa004c00a805700523e9405b84b31f6612ec41f8865001a20e40b9805d0abe15ac2db8f31286654ac7dd928b021101767d984cf107e48ec4cb8fbb0176017205bc4d900a612ec006883902e602dc79885752a5648bc9d394e1239a090c22240b78db220e426c803909661054267856b24fe06fc49989491eee272c14c92c72bc6540432f8447087d02160068087005303f40428e2901fa00a40428fbd002a07147d240858052015c67e80fd002a004c0428415016e07020e3d4810ad63cea0e0c4cf045e026c72e829d0db2158407bc6eb234d02de3018013002a03f467e8029010a015c41f8865001a08bc0e093f908e254a464540859fa602142c48fe48053015c67e80fd002a20fc009805309b202dc01480f71f7906be36c91b8816f1364029883f10ca003499b94a110c202dc1998e5d01ef1b642b091b8816f102414b89f518060dd4034819f273602da02bc0fd002a004c07b81af097621940068087107238a402b81511eee3eec14281c71f664c0c10295050abe24041cb41c7899e13640df856b2aa106fe2598415298a51a20d7c1bf01ee00543a48cfd01fa004c04d81af19ca39747148e611c9603cc14b822f1c2a527415382ab006256042278c29129248fc90441af8026026c0df80f7082a33f407e8015035e07047de81c59f6656044a494671f75070614b822f2936))))) (q (q (q (ReplayFast.packedGroup 6 0x6d4a2a84091bd20d84a3f8dce8207016c0b58e4f2b5e39dc12e8cfd019233b43a286d300ca07bc22f84a708de39a44218e7503224b2c2b38c272b86005c005829d055606d48ae84090cca06b46e8850f287a082c5e28c3d02062eda0d6cced28fd069e078805b19fa069c05081ad010e088e5e99336835b05ac019845f082a13143698745035a03ec700937f219239aa0d6c7450da613140b5845f094e105470181ad26fe25b412284e683f737a49c08e00835b380c9bf93811cea49fc6f541a780b606960b580331a02022c042910b0e8a01da078c05b02d6117c67e80f1034a028406481a71cf6388472b820f02ef422c0bb8948834f05ac01984c50e8a576c70c80fb1c2d03c602d816b08be069c050921f053a03c4a758e2081e3487c14e816b08be1054369874501e253ac70c90c91c3503c63a286d3098a487c14e805326fe481470180f11bed069e02d81a5a176576c042405b80b6449a060d30b08ee195c060937082eb06b4a4c41038786243206ac6d90471016e04b805b19fa0f142b1800d1c8a12ac9de822d255e38e47218e410eaa210c71e40c3801a39e408193bd045a4abc7278e771cea1d54138405b80b633f41df809702e9030625d84d900a601942b7852503f6068436e87312496415482688330ba6069c06081a501aa0b7406193bf00860a5c111421b88ee0a820d6c4d900a601940d685252a6a4dc20bace3f0ac6391c1488e430e960aa472284bb044a39042348e3d08ee086c23d847d054238e40ba8661040a20f48ae8e49053a185c207956085434cdc673937106720cdc91c422580ca13742b7822505410aa6721874b09561b4c1508e410437390c3a58469098a38f423b85f3269a210c4b68e3912ca086c24285c685434dfc8af8e39107a05d2148ccdb0522526c077c403052e05cca4c8839293a0eec07790e08523391414d8e411c7a391c3a284ab08ce210c1488e38853705cc201861325910a46723874509564dfc720934d00ae3924145c617081e014c9bf933729421f7490842838c2e301c207958685031424a5991d50c8e4f3213fce6d04d647446f7427b9ce2210c741427999de210c67442739cd6522c6f44271908639a2137c34929f109ae73685f31cfd069e2b785250ba6069c134c8330b5d099e8488e1a84c3212c454424184823a3212fd3f70765095e6dc874b1b79095612a874b2ae1095600a8e8a84a739ec3a58e7684a34834a07882f076d092e73785f31d0109168a185f31cd10276006809c80b7016c89342439c6a015c717423ba7a2136402994a900ca0adc19b8243088a44dc0da42398546469a114c297105e08a41dd40f189520a1c0f1909123b224642b2897501e237a20a9c40319ba13740c8929f184e28e400b82ab28aa51fc6f281531b9508de36c8453082e12a42c182370e9606ec8649142820302b420184530db2040426e8191253e309c51c8017053a0aaca2a82390e96309211cccf71cda37bca3f81531ba9040636c84a9020208de73f94e51cd9040622984a90e9606ec0ba85e9020220f41384221815a105c2548e6f04423a042b0822b8866045a110ccfb080613740c8929f184e28e400b82ab28aa51fc6f881531bad01d636c91e104f20a741bd807500f6005cacf421fa08e27047ce420f99fe3a0c047c4dd0322309c96595c3055639c400b808f081233fca2a947f1be6054c6ec420d8ac212a420b86d5022e39c20bbc9012a0a39c2094ce531bde39fc2b285ed086a39b2048c807101a024202dccfd041a025c10783c5098a336c70884a9014237ec02d8e4126fe309c2b381911c720a7415382ab069e38f42378453082e17fc0dd86d903c6390c827812912de244c91d92b104f6157c6f1837b02ed04a638b88451c921f7416c405b825238e422984a90092131436c805b1c7906ee33192b5291d04a62f680a11bf63844254921f053a087c0d48e45037613147088e451a121d149d9812909cd087e36c8e430e9611a486484771601086e9c0937f1bc6390410cc6d92915083e04b8cfd1c8e0f14050820f1bf508561c19094841f336c254800d277a4abc9158e451c72390472195290daa105c26085ed0ac21d5495d420d8b0633f4149820d012e0f1466d80a11bf652cc20192b32a92391c3fc82150db238e41078e4304ba31444be956b107508569c093f7243d08360508293095233f404b83c519b637ec9598e47098a1b641068e43293625f472482410c0a085471c841708a6432495d8e410aca02ac6f14215a6fe014c26c93b91c81083626285830e9611a41078e3927020d2c106420f88d21d2c20b80490cc243242a395471c810836254937f27022b9c7208de302f24af47b9420985122f52101d29d03ef232c9ef41f5a34e259c3e941ed9bb239c43728e8283d33a146ed86e51ce504063028100839f116c27e8814839b41cc8e441c9898e130c6db41c789561304224945b288d07164a891390df506fe0df88fb202d070620083f7069d06fe0df84ff0a0a3f7a0dfcf0f09fa3c020d9c18902ca076a0d8c61702e608420d7d581129106068fc93c082f7239ca84415f89fa173a0a2c943265502760a2809d02a32ffc8934145813a2ffc7d24143a4aa488a094c4470cbe339a08bc4c925365412084c4d72a410276084809d17fe0ea2084cbff012a38ea083c5f30bf6380207fc61702e6) (ReplayFast.packedGroup 6 0x25444a48087053a272c94e85bd2341038e9de821a812305ac07193bd0122049c9c08e051b86382c3a286e503f5024690f829d277a038c0b5845f094e1054048874501d638140978dc281d7117c07a40e382d6136402994a900ca117c253841500822b9c9b180e32a4a531c0888e05277a024436987451bba4d1470040e38082097426c8053266e05c408d8409063e038c1bc861126e1024670586d51be63a0c145948b012208ca052c16b09b2117c07880a5277a475c07587450436487c14e93bd01eb0a2c25381e9051a060c3e940f182d6136422f84a7082a02949de921f23ae4cdc0b8811b2ae603ac14e84090da61d140ef85e909ce25bc4b689131296099c845927f1bbd03ae25384152ae638846f991471d05034605080d081a739b42d48e1681a302140258cfd01a6025c06880c9199e014c9bc8d3281a3159c26e856f255e45040c8937f22be184ca5a8c2701a214bcae1825905561e14614885d08124e2496485850b5a035a069c0850096016c04b829b014b00cc22f80c91c124ef40528e0b1e9a4daa068c56f228206449bf8613296a05c46138567259649cc0ed91210016081c07540a582d643ea042c097010a012c02d8cfd011631fc6db80a51b7600340688db904ae36cc0068dbd0066117c25385f3269a25bc4ba894b130a10a48f986311b520a543b795011b7e201c3e6883f111d034600a8dbf02e60a0a052cdb7039202946dc80e50be636ca052c0d10daa00cc22f863d29d60a1c0f1829d233a539c3ac8247239636fa048c7590345021604b80850096022c63f8d991b75021663f809100b605ac0258033094e33f4309808b010a36e43aa8635212625444a7913911d2029436a91bb0dee09f440394b302e6100c8a881b32872368ca58810b16ea034a052c16b011636e42d490ba810b021430980f506861d6405280d1aaba42ea052c45f094e18f40e2908a812331fc02d804b0c2603440b5808b014a368c3a286d30066117c25380911b7218d4849878b12a2253c13e913911d205cc20191510dee06cc085880716ea0eeca1c80d3861a085a048c6130e8a13140b584a704ba02446d9827d262a082c4a88dbf2272272c20786fd05ee201c14e94ed115102466d9820b012103463a286d308be129c85d863d211638cc4a8827d227205cc20191510dee201c4f885b28187100c14994b32a9256cc41293f6814b4b4c0b886132bb642ec2018293296655240ed882503260e1a048ca071b7d023e02984d915ce0e6c082823f036d012e04b805b00960034019845f094e33f404782af09be028489d93bd00f603240bc818f030a0644061822d012233ec72a8e811be213042f68561293e375c0528429129224044b294e328be17243689510814b013c31883270a85024626f82af00f606440c293bd08be024484987550c6a25344b88f731ca237b426086d50aca5612048c22d09be0abc03d8191030a05e49de8128811f31fc025805b0116442c04781c91b6e00346dd8561094e105494e89490a0636ca047c00d011636ec88587170122098c0068dbb0066117c2ff84fd0a06173c4a684810aca25c46d280d3058d012e02d8cfd01e2012c04b80a101a202940438e7b011e3a0c07d8e7b0202023c10d4101811e3a0c0d480fb9cae0d54738408f99fe023a052c0a1012e117c2538415098a029407d81010192381c029921f0e960a7436c90c91c0a4c2c902865f1bba15948df410188be1054080815327021b6411b8e531ca21d2c8644153894e086c0a98ded1bca37bc2b080de82a71b6426284a7082a159447189490a0608dc03b4101a6fe04040a9807681f7025c05080a501f6069470295811292140c70041a5819213640299363199e2dc207dc0970066117c25380fb002a06b49c08297080614740d282f9021618c412384291292254c46480630092560472841ad802a1314019845f094e06943188429129206b4ac08dec835b10540d3c5652449069611782ab054e0a5ca4e94b72412340c61440fb898a117c253841526fe06449658567184e11bcae180170556515414b840305f2527482795e9198a1f0c67485650db21b1c27e863105a1029622f84a7082a380c0528e7704a603ec73a81a51bd64e040c28e4f08e2570c0dd866101be19f42df41a58db239d4262856b048a4aea07dd37f184e393c14e866127890296019845f094e029473a80151cfa103c07d8deb052e0594081d4b7105e3a7412882c881f71b6420a927f129243a421440a599da1314019845f094e13749bf81912596159c6138e4f1cd211bcae180450556029482782d903961f74a518e7c81a339e47048e8d01a237c49c082211ca9034674686d9098a129c20a856511c625242818e6e80ef11dc726937f0541012e078805b19fa025c0458dbb012e3404885808b0066012c12b80768097025c885808501f613943a6808b217e025c6df910b009600cc22f84a7082a36cc27e85031292253c4c181a51b6e18540818da30a1e084c0688c5f1b4a146423784d52659069693e80848207103c96986151b4a15942e78357100e0524454958310a6413c74e40fb812e022c680803300ed03c602d8cfd02d603c40d381a50142032407d8e7b1cae083410740fb8192016c67e84c50da61d14081803301f601940b5845f082a393467490c91cd606449658567184e570c00b800b0556)) (q (ReplayFast.packedGroup 6 0xd7c41f8097049e385414a80b308ee30649fc8c8c812f1d240238063012e231a060c56b02fe41bc054813706f60c02039c01f1b62398472d8dff1c521c5c731874108d601cc30986171cbe399c41f82a308ee305a039c01f1cc2396c2358dcd005e044c6d880471cc6134c6ff80c11cbe032406880d31bce15d49d381d702f201cc06d85011c75036e23587410da6237c46d89cb118a25a48d0872b00c61a4c2ad85c10ab9034e00f8dff1b62134c02380d1005e1d0436980a90ad605fc03988d911be236c47a894b1396231409b9093234e018c1bd8787049e103c4188c311c29034600f814902ce379c054817f20de44a2064c01f0319030600f8e6108d600bc0898db1008e398c3a086d31bfe135404c90932376254c4a5827d11920134031829d048e0bca026c4d311b2271403991a102f220f4aac403d814602dc01e801f017a1c5c6ff8e291b62396c7308e4b02e2013422a866122de255c4ae894b116e030471d846d0192385414a8041049209b41af80b319090326019866108aa1ab4127863923de1d24357842b021a0d8a060c01f1c96398472d84551b6201348b789571296398c8498098807b00f4051c2c1215900f60518099016e007c725801f1c52007c730801f0cc252f46d88dcd1cb64f04280803d12ae252c21586310c72385414a876f1cce1d2409d40a38146007ca608db11b9a396c9b08e611c9606041bf40b7803e3972052c01f1fc1028e00f80fd0142007c75c8fe522b23f9a050c01f1fa5026600f8e3a812f272c06a409182d20b92047c34527d9022e48386fa810f20b430b85ae810b011430c40778e62068202dc1132199007e051801e80af4e8c938404f842a031a022c2970205010e9c0816508062ea4a2a92d303120e0c05a81d5027204841b990f6803f01140458097003e016c22f84a71b562ffc717800d009e010c71b87d312da090c4808e272a0a38aa021c01f012e016c5ff800d1c6a011471784c3008612ec0508df9094e1054416861728e237842b580570b6613e447c939280af025c00f8043014205cc6fc404f803e025c02d8bff001a38d402180a11bf233f43a682651c6e06c41e640458116028404b8043003e016c6fc8dab17fe13740c8915f184e003451c91628087007c159801f008638dc02d845f012e38b47158503129a25c404588451b5638d400680008087007c021800d012e02dc71680451c5e38ac02d804b835e140a022c097003e0cf48568cfd09ba064430a856726fe4e24a9c914903b638b402d8e2b08de036c0e7404382a2007e042804b00b633f402280a1012e013c00680430192129c00f80ff04aa015c13d8e5680af003402780430192007c07f825500ae117c25381e9051a17e404881bb00ee1b946e54057801a1054253899f003e117c07f8255006626940788057084e13e404385e909ce25b4480808f0122198c10c8de48123394c4218e6c811f264c73f408782e24c8c8d6920680af25244a6890112e2139c1358663028e396200fc00d2936005400f8d0301dd007e25d882d0c2e103c14180d71386464445481710fba481c24b801f0b5e1b0428982f70f0a0aac4314043812e013c22f8043001a129c043825501c638147058e0d1c0e015c39e408789760034416921f054e4c2c90587310e15010e26c80532952013c006806508be129c00a8087051620b470295310122010c6e18e01020e044ca7e8519011e4dc4222922d0d7a27d2048d4a90051021e0d48e0c809f02842b784bb001a013c064914122be184c6138567224216bc15592b90575013e00694a902ea0302022c0850096016c67e80d10142021c022804f012e39546eb8e810066117c2538e6f04960262027c045010e0324027809102d6129c20a80fb060e415c0bc80a504fe1d5484980f512921b5413940a58986394c72685f301c902460b580331cfe394467795af1d061b542d4959105ce386a027c16b045a02440278e571bb200cc22f84a7014a07b2027c091009e1d14369816b08be0974253897d2b6607a414e81f48123013c0b582350e8a0a344be81e8809f08b4027845f02d6267c01984a7012237640f68e57014b39c427280998a024a02048c16b08be129c3698745014a03c409f95ad0bd2185c14e84e72b2a07a2027c22d0121011604380c9094e10540228097134a3a0472a8df1009e39bc125856b0132415a027c9a51d0239546f88e8d0ad608ac7374045810e03240b8816b01d6011406980fb055e44ec03c9305002e013c09291b281f7129c07d8e891cae39c43aa884281f71d1407a8e4d2b5e39b207ac4c3094e17cc42180fa81e309e466e40d39cfe394467795af1d0644ec03c9305002e013c8d9404582d62694019845f094e150c2148949120203c426180a501ea44ec02280d30be6491407dc0e51ca503d672b9505043d03c6253845f006610a44a4890112a222dc70d8e7f1ca239ac127875509824c5c358853f038d03ae4d2822d01d6030e12e80c281d7267c0b589a508be02440528e5702ee3882052c45f094e1d140528de910863792052c7450da6129c20a856b29164aec4a485f32116385a048c16b1c36576c74140878122021c07180971c110246043845f094e025c7408e09277a0a2c90f8e6f1d1a0904747829d03064d32043c4a7082a05ac052809101c6381470384c30eaa424c07293bd243e) (q (ReplayFast.packedGroup 6 0x2642318273069a07a40df8951008e03ac31e827e808f026423181e90226011c0198273037e254c4648063048e0a4eaab834c84ff2414a75828721aa0a74123958a84f320343a986f680cf019c2ba81a084530bd417c82ad2a1502062ba806703420b7404042118a5650a4a9e41fd8c6e0a1c620414f829e056c12c41cd8b0612dc29b8272802701fc00941a78226000c5af401397b601fc009404b83e254240bf4013834e004c10a804b013106ae3e68bf700d22e9a0d3c1ab00de01fc163402b8e2e00aa0c4c165173d004e0d5806f00fe004a076c12501d9045e2028228811f105c08b4089805e4b02043c617042101c685182d080bf12ec04340438b760052011c33700bd007600e802280270224009807101b60b2c2c184d30e2e026404d84150a06252436c88e30aca0964149804280e30b2c0d380db04ba0b141658717013211bc0948503129224042dc865f00e24b4c12c918904e6193436540718132140c4a788e909fa160c0f4850f03fa542412c8189176e01c40478c10834f026409480d529fe0b3a066c6d929c9023e9da808f0241001e9958989131a49f44738007019904e645583ef11590166488850280771b4ca724013802601fc131401380fe0b2c01d80130132026c281894900b2560410a40598132140c4a4841509a64b4c0d38258807700ec13180130352073c0e680f4807701fc85680eb03d200ec16580470226016420182970132118c28189530ce62324adc40cf8b3e11ec2cc405983d2044c02382cb09fe03ac01d827f04f2134c38b8273096a1b4c20182a303c63f1c1438059122a245c84b817911ce42344dc95092b4e096412b816503aa076c09c85e90c2a08548ee856123b2165420d80070832201c405880f019e258c186830f12820ed48088383057e2a620e6c285039a490a168d0f32876039a009c58300fe004a167c45527810b36330845517e50b2e16382c9835631fa163c0b70027004c13142bd8442118c8a24013857a004a162c45708c638e215ec27108c60262062c0c52a0906fe2589314818b257c46480c4803f007c0df42bb803e520215cc01f0721079600f81e4856b007c77242b1803e565a154c01f2a650a8600f903a8523007c81b428d803e349a145c01f1b090a0e00f8d788503007c670427f803e337a13dc01f1cc909e600f8ce284e7007c7314271803e396a135c01f1e71099e00f8f6884cb007c6b94263803e37fa12cc01f1bcd095e00f8e6684ab007c78a4253803e362a125c01f1af9091600f8d748487007c6874241803e1da211fc01f1f2d08e600f9008846f007c8174235803e3d9a119c01f1e2d08ae00f901c844b007c7e24221803e3eea10fc01f1aa1086e00f90268433007c80b4217803e408a10ac01f1cbd084e00f9018841f007c7f1420d803e3f92105c01f1d71081e00f8f0083f7007c7ef41f5803e356a0f8c01f1e2507be00f8f1883db007c78841e9803e37320efc01f1e35075e00f8d1a839f007c77341cb803e3bea0e4c01f1e1d071e00f8fe8838b007c80f41bb803e40c20dbc01f205106d600f903e8367007c7df41b1803e3d420d7c01f1e7d06b600f8f6a8353007c7b041a5803e3d7a0d1c01f2041064e00f8f32831b007c76f4187803e3d020c1c01f1e85060600f8f2c82ff007c79e4177803e3cea0bac01f1e8905ae00f8f3682a7007c7984151803e406a0a3c01f1ec904fe00f90388277007c8054137803e4012097c01f1e1504ae00f8f8c8253007c7254127803e400a088c01f2001043600f8fb2820f007c6b84105803e4032081c01f1f1d040600f8f8281fb007c7c940fb803e3e6a07ac01f1e9503c600f8f9081d7007c70a40e5803e3e62071c01f1a81036e00f8e2881ab007c73040d3803e3392068c01f1d29032600f8ece8187007c76440c1803e3b2a051c01f1d89013600f8ec6807f007c6d8403d803e3b32009c03d007e0134856801f19c23394009825d050101ce28d8c6c8027007c6d880131cc6385400f95d91c75004e00f817119c233946038012809b007c6d890ad25a6030c026403f803e00f472d8dcd005e42b46d884d30e2e00fc72f804d219638ec7319361082a1404369928d12a225244e595a92912157c6f38167274e01cc733874301a901ce12e840f2ad20bdc9da8120809b007c6728e151c7603bcaec8e628027004c733403f803e00f472d8dcd022600bc8568db1008e134c01f825d219638ec7319361082a1404369837f1292253c46b88e311d201346f380a9019a04aca2895b2809b184c2b78167274e06240eb403f803e396c6e68db11c76007c70a8613005e044c0238ce5082a140420180ef0366398c6f3908b015225244a78953115e23a446480cf03e2018a015c5f5107e00aa01ec01f00e600f472e801f215a37fc6728db11cb639840b88e3b08c200fc70a81871bce11dc02682950492399c1af80b30e923222026c01f008e105473193610da61d048498949129649fc72f84d50546013201fc01f1cb6398471d846109a605c401f8639014612ec14b82491cce0d7c3a48047049e1ac44d989b1136e252c4b288c923e610ac031847b09f214ec2a58d0d21de397a051c01f007e0c44731409781ba460a039c0a3007a02dc00f87171b9a38a46ff8db11cb639842698073008e044c017846b1b32397c15180d10182379c2ba908f1cce) (ReplayFast.packedGroup 6 0x2b9c0bc819d0336487c699835107fe0c74a1f80050ba64b3a002c147053a0a5c0ad80bd058200ec0d686010f9a057c2b29071212e04cc098837b06fa00141d9827527fe312c61a831307d100ee14b882f0452097a00cc00b05760064131814f006b248404c4019803200be0178093037900be056809304cd00660ad84b715ce05e404982671bba1b6400c91bd099e008200cc94901260162005c045001607342018019270206140b2851d1346042c017827304f6085401d8128805f267c0178035054208240dd403582ba13fc01680a3000e02bc9ef855f119e0544a294019880607341608cfd00321374613819126fe54e414e82ab006a07a413d8259025215940779508806b031c016804b006a0a840c181bf27bd00d627f802d006a061c14493df11a6233c48c88e7252a00140444035805a542401a88e904fa3532025c0c703de063415c812f0aca01b446a859a8033073400c81e904b2079407b82148033031c15d8019005e021411b81370096239432281ba810b13fc9958443131a05ec0b5402f83de08cc0f8803b025d006601680c715ce05e4066801909fe044c5ea800705120a8200cc0c703de08cc0c686d3099e03ca005c403001606140b280ab0109002e14b8403008a002c0f4827b04b207940178565015254244729071120204c40bc8ae70252105c0249505115e07140f180e2801702cc96580190016309c15581912a72159c9bf84dd080603840f781830276115cadb81c681c3031c25b829708060b0467e8111022600d4146816b185250fc0d791ef01c2060201ac4ff096e1594a8488e511d2239c475907111a226342cd8135006a1674083837b050a201c61483b3063604aa088c2c119fa075c0c6812f287e159406f8254816702cc063c15d02aa0632059c0c702f22b9c25b80b303de06eca81813a81670aec25b80b3009604dc077c8eb0b3502ce36c802d096e5394059812e818f0aec25b80cd018e07bc0a28182819b0aec0f8804b028605fa063c6d9005a12dc26780b3096e06348de89490a06081a059c4ff0226001a057c137082e080a051c237019a08e2022c2c119fa026c20180450146061406383832b8651fc14581f50ce2034a051c0a32776071c04c81930da600b40aa856527be232c32280a126fe2b9c10781790221028e0b784030a0625240778565015e09cc13d86452b02028c09440af8a06253c846846309fa19c40aa80af27a617a49648236808b05bc2018045030a4b4c042c08503b501160b7840301360b0467e80b303ea02640c98155019e071c14b804504a21864107913f175a1e1a059c4150a0625244a680b301de15940aa827b0db256044b0821509960702077c403058233f40c1828d2b02033c0bf40b38806118c281895311aa253c846803309fa0b0467e93d30166034c10a80cf89ba309c0c88023055651fa059c29702de100c1608cfd00da0a140718477173e03bc9cf81192966088c0599121100e2e9c5d0853f019d03be0c080fd01de17a496440e3858233f4a4d82f505f2038c11880fc838b035410a866303834dfc094405180a20aca0d1c1c308ee2da20afc94900b3140c290405180a22ff405b405180a20164000809880b3014402c415191ce029c0444111899e46f2077c4b725a90166000807c80a301d4028827b00b207a404c85031292253c474950904b20594ac089a30429016602c829901a60a0413d8065273e05bc19082570132026c30084150066140c23189490db2560410a92d304b215940af88e3100e132c1dd812907ee518490f917b08390166075805904f5014607784b700ea025401680510396044c27f815d000e06cc0c881110156054a088c1cb096e1594a8488eb0b362b9c086405182de451415e850300a225240a993a12b0206ca028c503129e423427e821f174a055405793d30bd206cc9658567032201440e081da8207180c98a80a481df0254112405981b6026402c928881474dfc10a407d812a451203ac0a3038a0974034822b00ea00440d2407580fa09c2034c069039209c2034c07504ba09940e28069052a526c0a8829b080620e40b982130776092418d81a3266e1624088406980ea09741388245038a0a6c0778403052e20e40b982130776092412887e503462f9c41f8069176a2e7443f8bb280eb09c40e4827104ba01d4115807d891207ea03ac219096e097403a810304ca0714a4d815100fa037c111811080fb15842b28213015609aa03ac25d006208640e28271096e01f411586d300220a3c0d281e3045e09ac9c0818502ca044403a89a3082e132c48d91cf042508be25b81550aca4f7c46988cb1232191494a94c5022101f603e81c98126069203ec21904ba0a140f184b704ca09140fd807d02a2100c14b822f293a0aac1539337227a51fc5ec949503910976138809504410586006822a82b7056c0b0407f84e6424c06a401380fe004a023c1472af606c2009c2710026011c03f827a8453207c13041f7891242b2023c00d008d06fe92b950881e746f40fb406f8c6e093c14388c2808f01fc03790ad0132118c9b08273069a1b5402381bf01d618f414381e3211645b48428951100e0c3448c840302de03cc98c41bf837e035412e8292837f011c13986d501324d8414080d3069a08a40df834c845309f42018119045106fe8498951227218d4ac486fe808f)))) (q (q (ReplayFast.packedGroup 6 0x3405683d5097a018204dc03701360b0467e80b3000d03a60cf80cf84ae024c0d640b389be0abc05940c3806e1fec1608cfd09be469442b866f0145004600893688167029482b8197224502ae01b837701360b0467e84df014a048a00dcb8316c22d9c5c383c1110609044e789d7123e43e4055832b003502b601b80b3015a001a059c0cf01660f9406180550025033e06180b300ca20b404d8297005210140b682510776045c793938312e5030e01b80ad858233f4157812509be0294059806507ca02f40618271042a045423180cb0a6211bc094851b16d644ec2f280ac81974ef401b40c381660f9404980bd806e003413180570469017601b8013022a00ec08e80ef00b9008601b8021046d02ce01b8185081e415c00281670c2e076a057c0930075011e1608263008e08d2056c3fb006d029601b8339068a065493340a3806e4664933409b806e030405681d304a5025e06080ad04a5022e09c95872309021614b949926f61872036c1610025019601b819909ba01348528004809b00dc2bd89a3027a013202ec037039e08cc00881ee80ab00dc01d8671009d013601b816d019500e62808038807f019401b403d8bee474201bc03700fa31fa01bd0ad00da004c01b80550116026c02e84f9007e021408985f5014a12cc23195cb13024c5201bc08b0136017427c8037009a00f425d8c7f007e20b430b947101464f6c01c80a48117017427c803d18fe01b404b803f005a02142678037009a05c405293db082a12cc23184271292022c847855f2449022e01e801500a9017601b804d007a12ec63f806d012e00fc04290ad27b6022c04d8171014a55e423195cb00aa1a043e6883f00e211dc582805d1919022e01b804d007a31fc95190ad007a0a5c0368097010a00dc0268c7f0c2e015441f80b3007a12ec0458173015d02ce05e803d007e00dc02682df016502be5cc8a2b00b9022e04590bb050a00fa045d3db215a00dc026803d18fe00fc14a80a508c61404ae580390d02028c23b8167297e2fb201ecc7f007a00fa02ec05d221a26f2036c06d007d022631b808b03f901b663f800d007b033c01e4037a15a00fc052808900aa030c006803d1a9e02bc8b982012af6111c01b956700d9022605282c9011201f404280c3001a00f4074894f211a16c427e93da81a3158406840ef82ae2d72071c24f2bad01f603e90ad00fa00fc0718583014a1224022803c81d3140c9ed40e380fa013403e803f00fa038c6cc803c81c701f406740c98066113c8fd407da6fe01f400380e92282038c03e84dd0ace474c06440e980fa457c00340e381d2137403e80070ade4d5c03e819109ba28e407140e980fa0a6c00340e3856e309a03ec00d255e01f2070c095013101f6000807c81a317ac19440c990ba0674064407d80fa0262067c1f701490336974886301930f7c03d40c780a619a422240c38b06001a060d4a9020d01d603281f280af0784223805717b1004e0098074800b004c00240b380260ac2057c013048502ae00982a4814b004c10540a380264ff204dc01301a1025e00980c88113004c85e40858026030a036c01301810136009804c807f004c01f403d802600f202dc05b04c607fc0e7405b80b609640a581e880b707fc0a6818c80b310b421584b3089604a2028c093039d013e0498234809708cc097800d015a07ba003c013000d0086010801103750116009800d000d007e3698743234d001e002803f003e011425f8005009a03442878075000e057410584fd2b96118c34084770311011600f8005007e12fc03a8005009a032496980c3099e158410586d90095007e03a8005009a082c27e803f27fa007c068803988c6016a00fc00527fa082c003804d00ea00e485e8489003e00f201cc565270d007e002804d27fa05542b2820b007201d427e8007080605bc14b95cb08c627a43408357100e11dc2f483bb012e2e7a003d0ad000b01d40288005036e02dc003801f058233f41418127015a01140f680ab042e54144ab894b020501160c295c302c6100c02781d4803f02dc0bb801f024e05dc0568283058233f404d86d90806002c0678216801715ac0474007800e002c05b4007816e001c0bb801f83da044c052801f08c64332003c0b7000e002e9c0800a800f06dc0bb80b7014a026c33884630436001c005c0930351001e20a82c119fa4cdc9bf921f0236085c14e856b099e1b64a34927f01e22524161400580a201d40058005000e00ee1318273002209ea003c05100ea024c002800b046a19c42904005801600d4005803b023a001413181e9022a13fc0ac829703d2143c04d8099034e068c5ad858101d5001604984b70076014c002800b04ce073c01684ff02ba044c0039205004100ee002803b04f64e8410a8561099e1b6404d8045013100ee04980050016099c01d814922ae00842b084cf0db21484025c4b7008b10549ee8502807712dca87861b004217ac267829702d228fc5ca86d9250a0a1427c8d3901e900160058005006b0064049802f84f602b4094400580160014478802f04c607a412c85652a122394838954b224900be049802d096e099c6ee81cf2a1213fc08988e5000e41c401080e915cd0016005800504c609640a78565006900160058005005d006613380ad0379001600580192bc2024c14b94a900a60b0467e82670db2) (q (ReplayFast.packedGroup 6 0x2e01b80230082004c00f800d00d200440d782910a8211dc0f386d9001605f2011c0370082004c14a800d0d0211dc0f3826d004a00dc009800d0d02079c034846b003e001c0b880230422092409d81b500e206e2012c0370026003401a4023806e004c006868103ce01a4235801f000e00140b88211049201c463481ab0209007e01b8013002205fc107800d00d2001401c81f1049600a40034013800a007c009802300fa12241074023803e0014010802f0349004e002802d0392004c0118005003e12e40124013805a004c01081bc805b007c00284890026008c25c80a103f6009636a800a802700dc011856b058233f4002801f097200c49de8489266e2b9c009800702f2071c01282890f0e27e430b802d040d00c6002801f0196004c017c67107c9008e008801f000a09ac3388192803f4eec002804f006e00140368011030e0a2c00f84b3058211e403e933729e608dc11c82a10ad61b64047401f806e01b4011800509660b0423c841500220cec19b8335030e086c01c8233004208d403e840902e2425411b93232ad207542b585e926d205e421a8239277a0a84267801e805b05c49914023804600b40088186805b01f4002802d02aa3fbc03680d1046d008e02780048043024c002401f907e4c82002c037000a007c0118021055e137c06982c119fa04b2002c037003e008c01082af09be09c413181150252115c024800504e6004412c80d3058233f4075803100de035403c807b02f2036493a803d0429008e00f812904e201f410a950512ae132400882590ad6105c002827311624a6200fc03700a6136400282730022096406982c119fa4ef4573921f00464d8c13d803b031644f403e8409042a15ac0038271003e009412b808b01fd009601b86d300a6136441f87430bea46e200fc03700fa0854369805309b217a430b8257107e1d0c8dc4005806e00340028057006e00bc09484bb0022096400f807d042a15ac006804704ae103ca6580cd109a0092023c215001a09ec1028270805f00dc160801f19fa4cdc204800d00fa12ec26c805329420094a65801504ad009601f88630ff6093200fc037003e05e4006826300220964069800700d2026423188c1005207a200fc037001a2b9c010401789760202008c037005e0094157800d09be007c0088017015a0b0467e825701a60354094826304e6012422c87530daa0f94019807f2376254c13e88c9008e07a40878063048e008c03d8d3f05dd011e01b8011004a003413988b1002e035400f83e50c6a1b54056825700fe254489c8279016e05b42ba8753011203ac1608cfd055e137c06980a50162542c048402f806e4ef4012c037004a066400f8011015a00ec31088e1000d009601b8ae7004900ae5738036804b007c0088021805e00da00fc0370022005c056807d030a4e0410a825701aa04a482b858904f5004601b801123fa0044049800d002e011c1f24011806e005c056800702da01940128185009a0044010801f002618842fa802b0522099c3e6805d00e2326a026c037004a06140038065015a020a012c037000e05b4862806500aa136400e80b5014e02b42ba94c321da0dec7cf8025080656b428e829d02420da41b993f32aae0be413e804c804b0194056862111c2009202ac037000e05b46ca401f938e0a843a4811e802f00dc1608cfd002e08b400380172aba00dc03080172b5a0a7428f80a7134a0b0467e822d270201f40568055082e0124033825704f609cc0f480eb042a007c00489c480cf00dc03080172b5a0aac14e938100fa147c00e80b5014e02b4a9590ed06f60614ae182c119fa08b4026827d05125274145834e80c300dc00b91d700af1264a48404d805a015420b8049009a01840338057043a03f2033c21d01f5018611f86d903c622d413b4057907e1d0c25c801f178232644e285c303a1015609d8105026e08e4095801f139a4242026c2a101ca0ad410e4025806e02bc00c4011806e02b40d680110369006e90f8036802f005c03080ad00ca004c31083e511c2015200bc037015a0abc00b80530cda413408490990e6d005e01b82c119fa0abc09280610aea02b4026801700361cdc337802500ce026c8cc83ff00ad019e01b8025055e02b40308575009a005c00d838f00af18840744025806e0abc26f80ad00c215d4026801700361cec2488737024a0b0467e87a70d7645dc05c816d279e55d41cc82f0803743b405f809a802f00dc02682c119fa0abc09284df014a018438b85750d0202b401280170156015c248873b234a0f9487686b91e52026c0768371017a0aa45ec862116ca006c4468b7280af013403094c9015a1882012c0ad019d005e01b804d055e049426f8061015a0b0467e8025002e019c37195c90e6e19bc02b83cf07fe028a02bc037055e02b4026802500c2137c00b80670dc6572439b866f0aea0b0467e81251a7e026a00bc037009a0094157812509be01842ba80ad09221cec1f290ed2b92026c06185db06de005c05985ab0a6a01b402b827081673ca489a85b2802f00dc2d392d7002e44ea012c0ad0c42009204dd061006d01360268060804b0d9c012809b110a21f4629409b804a31544458cae80c3019401b80610009025e04b803680c300dc04d82c119fa137c1578125014a018439b866f07fe0b0467e83f5069d018601b803f09be) (ReplayFast.packedGroup 5 0xa4102803e80c30384016405f8dce01b202ec053000d00de02182628007000c063803680b7000c9eb803680af030401b405580ea00da029c00301390146001823b006d013e001833c809b000c159404b80060232023c003171d010e0018d04807f000c71b403daa5600da000c0370006000201dc51f006d00c6001944f006d00be4d28036805b000c8a2402980060892012c0030441008e00181ca8043000c0d9401f800606c2009c00302a50046001810c8017063c01b40098006036a002c4d9006d000e001807d000a0044af0803700260034034800300fa0f9404b8007058233f4002803900a200dc25d807505ba361a001c013001a001c41c803700060084009800b003e003400384bb00d2001400880150f0e05d40da80fb082a12cc23182850db249fc1cb40038042000c0098009001a001c1608cfd010e103c30b805f01ae05c4a6591910fba144c3c292e910c602ec0ee402180260034003849f2921000e0098009001a001c25d82c119fa025c001849f16da008c3854003807e00dc009800d000e12ec00181a109b20092001c0370026003404b800b000e01a41608cfd000a0044011802109f20b7402d83e5005e12cc23181410302000c0c640238026007c0068007105a010c01140218026003404b8009000e12ec1608cfd120616bc01480370292002c009800d00d20014008808507ca00bc31884b308c606040c68003053d00260048013001a001c25d801988ee00d2004c02d0016040401b801f006215ac0168013001a001c034800907ca071c10680a102e247bc102810b2ad21e1a004c037003e00c4009800d00d2006412a817d0152105c02495050012255a00cc037003e004c0068069049e006409d80c503dd006601b801f006215ac009800d000e01a43738019009604bc10280ff03bd006623a9529006e001400881ff002600340038285004200640b98297172100c60168011032500b623b8013001a001c25d8035006e004c006806908c6002c002802d0256038c0be402d806e004c006806908c6001400f80072a0a255c4a5858d0c625262005c037003e004c0068007097601a40028011005a11dc0e1800b0062064c0c684b306fe25244809505006a05aa018c013052a001401d84b3006100ee01b8013001a001c25d8477006a15ac0348005038e0834050820501be1e1c035876f27620b3201ac037007e13649b88ce7243e2b9c2748076806300dc017856b08ee004c0068069058233f4002803903de095406f812f266e339c90f825b213a08f2017c03700260034034800507ca00e401081ce805b00dc0098295001a001ca4d864d0ede0054011c0210359))) (q (ReplayFast.packedGroup 4 0x114000401980a6001c0208171003201f400a8033007e33f40434033808e00340038171003200bc02b8c070f9d00660208045006600b400084bb005e00640084033806600bc04a8128806711dc02084bb006900be0198009005e00de04f80368067010c017c05d00c200bc02f8000805f00bc02c807d006613e4020800d273e0184024821504b215ac033404980fa10bc006899f009212cc064851b012a0082020c00100c100ce0b88061000255e4000800d00d6000425d81710b6e20842178059008201f4108923124ba00344cf803308de115c024804f008e496c925939d03d603e432f938f12be2324032824700c61c3c0858f6e80cb089c9198bc9002a1b3c09f4059809201f4217805d005e05c403080010066113c373800d08de01b403895050a36255c4af894b119201a402c84f92af2039c085942900c630bc032847b0ad610a40fc818080b301f42178001001a267c2278033009203249c8805908f60a0407580670c72021c06a406980c20004373842f00ba01b4038851b08de01f4006899f02e20124182806f09f250cc06e80c908f601a430b80870fca14f2038c07d0042025410a406f80c20004373805d00da12ec00681712af220e42db806b8abe0192034c001001a0196032809500cf01f410a827b040a095a032c07d0042) (q (ReplayFast.packedGroup 3 0x1c0018256800f01f400a4005801a20e425d8007009a01f4013817326a6175c64b8617010e4f542b988a9000a218a003c4070099001600581d880070254000c02d00020034003802d0012000c0118005002600e40124005805a00040068011000a006c02d802d000200240068cfd0126007c01e803b07ae003c02840118aea00b40008009001a00a4049801f00fa00f401d81670042483400e908f007e20fc016800900960044049801f00fa0084012846f00e5000e001802f025202540084003808e006401583e5000200cc25d800d000a00bc02b80170062000c13784e900aa174c29282dd04d2492a019c01907ca) (ReplayFast.packedGroup 0 0xba01040008037000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36689 : (runProg 6 (evenMask 217) (s36689,get4 s36689 0) p36689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h70 h85 h94 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36689 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3149 121),(R (R Z7769 u104 104) u108 108),(R u1 Z6 1)⟩,⟨Z906,Z3883,Z906,Z906⟩,⟨(R u94 Z1644 94),(R Z5495 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2447,(R (R Z6939 u70 70) u108 108),Z2447,Z2447⟩⟩,⟨⟨(R u8 Z355 8),Z3278,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1098 21),Z4336,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1879 37),Z5778,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2647,(R Z7028 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z554 91),Z3489,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4575 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2132,(R Z6098 u70 70),Z2132,Z2132⟩,⟨Z2779,(R (R Z7249 u98 98) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z749,Z3726,Z749,Z749⟩,⟨(R Z1470 u30 30),Z5033,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,(R Z6616 u104 104),Z2325,Z2325⟩,⟨(R u121 Z2938 121),(R Z7522 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3192,(R (R Z7802 u104 104) u108 108),(R u65 Z30 65)⟩,⟨Z930,Z4112,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5583 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6957 u70 70),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3306,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u21 Z1152 21),Z4392,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1902 101),Z5850,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2663,Z7080,Z2663,Z2663⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3539,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u94 Z1350 94),Z4628,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2193,(R Z6254 u98 98),Z2193,Z2193⟩,⟨Z2813,Z7279,Z2813,Z2813⟩⟩,⟨⟨Z772,Z3775,Z772,Z772⟩,⟨(R u94 Z1539 94),Z5149,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2366,Z6712,Z2366,Z2366⟩,⟨(R u57 Z2954 57),Z7563,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3220,(R Z7818 u108 108),(R u65 Z69 65)⟩,⟨(R u91 Z979 91),Z4164,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1813,Z5711,Z1813,Z1813⟩,⟨Z2562,(R (R Z6996 u70 70) u98 98),Z2562,Z2562⟩⟩,⟨⟨Z465,Z3351,Z465,Z465⟩,⟨Z1201,(R Z4456 u120 120),Z1201,Z1201⟩,⟨(R u37 Z1959 37),(R Z6034 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2688,(R Z7137 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z666,Z3616,Z666,Z666⟩,⟨(R u91 Z1385 91),Z4688,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2230,(R Z6372 u104 104),Z2230,Z2230⟩,⟨Z2860,(R Z7374 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u8 Z797 8),Z3817,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1558 27),(R Z5309 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,(R Z6901 u70 70),Z2388,Z2388⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7663 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3262,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1033,Z4260,Z1033,Z1033⟩,⟨Z1832,(R Z5757 u120 120),Z1832,Z1832⟩,⟨Z2600,(R (R Z7012 u70 70) u104 104),Z2600,Z2600⟩⟩,⟨⟨Z505,Z3403,Z505,Z505⟩,⟨(R u8 Z1220 8),Z4528,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2029 8),(R (R Z6070 u70 70) u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2738 101),Z7182,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z697 u30 30),Z3661,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u27 Z1403 27),Z4972,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R Z6552 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2877,(R Z7462 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z830,Z3854,Z830,Z830⟩,⟨(R u91 Z1598 91),Z5431,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2431,(R Z6920 u70 70),Z2431,Z2431⟩,⟨Z3100,(R (R Z7742 u98 98) u104 104),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3160,(R Z7773 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z910,Z4052,Z910,Z910⟩,⟨Z1649,Z5508,Z1649,Z1649⟩,⟨Z2451,(R Z6943 u70 70),Z2451,Z2451⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3282,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u21 Z1105 21),Z4352,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5783 u120 120),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2651,(R Z7032 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4584,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,(R Z6132 u98 98),Z2150,Z2150⟩,⟨Z2798,(R Z7254 u98 98),Z2798,Z2798⟩⟩,⟨⟨Z754,Z3742,Z754,Z754⟩,⟨(R u94 Z1527 94),Z5078,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2336,(R Z6622 u104 104),Z2336,Z2336⟩,⟨(R u121 Z2942 121),(R Z7528 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3196,(R Z7806 u104 104),(R u65 Z34 65)⟩,⟨Z934,Z4128,Z934,Z934⟩,⟨Z1735,Z5595,Z1735,Z1735⟩,⟨(R u121 Z2516 121),(R (R Z6974 u70 70) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3314 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1181,(R Z4408 u120 120),Z1181,Z1181⟩,⟨(R u37 Z1907 37),Z5854,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2667,Z7091,Z2667,Z2667⟩⟩,⟨⟨Z621,Z3566,Z621,Z621⟩,⟨(R u27 Z1363 27),Z4648,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2214,Z6293,Z2214,Z2214⟩,⟨Z2827,Z7301,Z2827,Z2827⟩⟩,⟨⟨Z776,Z3783,Z776,Z776⟩,⟨(R u94 Z1543 94),Z5156,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2371,(R Z6887 u70 70),Z2371,Z2371⟩,⟨(R u121 Z2974 121),(R Z7646 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3239,Z7836,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z1001 4),Z4184,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1819,(R Z5734 u120 120),Z1819,Z1819⟩,⟨Z2574,(R (R Z7000 u70 70) u98 98),Z2574,Z2574⟩⟩,⟨⟨Z478,Z3359,Z478,Z478⟩,⟨Z1208,Z4472,Z1208,Z1208⟩,⟨(R u37 Z1969 37),(R Z6041 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2695 u120 120),(R Z7147 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z671,Z3632,Z671,Z671⟩,⟨(R u91 Z1390 91),Z4704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2235,(R Z6456 u98 98),Z2235,Z2235⟩,⟨Z2864,(R Z7401 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z809,Z3823,Z809,Z809⟩,⟨(R u27 Z1565 27),Z5376,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R (R Z6907 u70 70) u98 98),Z2406,Z2406⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7667 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3266,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1039 u68 68),Z4276,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u4 Z1837 4),Z5763,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2621,(R (R Z7016 u70 70) u108 108),Z2621,Z2621⟩⟩,⟨⟨Z509,Z3417,Z509,Z509⟩,⟨Z1229,(R Z4540 u120 120),Z1229,Z1229⟩,⟨(R u57 Z2067 57),(R (R Z6076 u70 70) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2755,Z7196,Z2755,Z2755⟩⟩,⟨⟨(R u94 Z703 94),Z3668,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1423 91),Z5012,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),(R Z6560 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2884,(R Z7466 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z859 65),Z3861,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1627 u30 30),Z5462,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2435,(R (R Z6925 u70 70) u108 108),Z2435,Z2435⟩,⟨Z3105,(R (R Z7746 u98 98) u104 104),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u30 30),Z7789,(R u65 Z22 65)⟩,⟨Z920,Z4076,Z920,Z920⟩,⟨Z1657,Z5542,Z1657,Z1657⟩,⟨Z2464,(R (R Z6949 u70 70) u98 98),Z2464,Z2464⟩⟩,⟨⟨(R u8 Z363 8),Z3291,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1121 u30 30),Z4364,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u101 Z1892 101),Z5789,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2655,(R Z7036 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z578,Z3517,Z578,Z578⟩,⟨Z1327,Z4592,Z1327,Z1327⟩,⟨(R Z2166 u108 108),Z6168,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2803 u120 120),(R Z7266 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z759,Z3747,Z759,Z759⟩,⟨(R u94 Z1531 94),Z5092,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2345,(R Z6648 u108 108),Z2345,Z2345⟩,⟨Z2946,(R Z7540 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u94 Z3200 94),(R Z7810 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z945 27),Z4140,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z5611,Z1773,Z1773⟩,⟨Z2541,(R Z6978 u70 70),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z437 65),Z3319,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1193,Z4424,Z1193,Z1193⟩,⟨(R u37 Z1911 37),(R Z5870 u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2673,(R Z7110 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R Z640 u5 5),Z3572,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1377 27),(R Z4660 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),(R Z6318 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2845,(R Z7335 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u8 Z785 8),Z3793,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1547 94),(R Z5189 u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2377,(R (R Z6893 u70 70) u104 104),Z2377,Z2377⟩,⟨(R u121 Z2978 121),(R Z7651 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u4 Z1008 4),Z4208,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1823,(R Z5739 u120 120),Z1823,Z1823⟩,⟨Z2585,(R Z7004 u70 70),Z2585,Z2585⟩⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,⟨Z1212,(R Z4500 u120 120),Z1212,Z1212⟩,⟨(R u37 Z1973 37),(R Z6046 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2700,(R Z7151 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z676,Z3639,Z676,Z676⟩,⟨Z1394,(R Z4716 u120 120),Z1394,Z1394⟩,⟨Z2240,(R Z6464 u104 104),Z2240,Z2240⟩,⟨Z2869,(R Z7426 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z819,Z3828,Z819,Z819⟩,⟨(R u91 Z1584 91),Z5381,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2414,(R Z6911 u70 70),Z2414,Z2414⟩,⟨Z3074,Z7685,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3270,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1051 21),Z4296,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5769,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2630,(R (R Z7020 u70 70) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R u27 Z522 27),Z3437,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1249 u120 120),Z4552,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2102 121),(R Z6085 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2767,(R Z7208 u108 108),Z2767,Z2767⟩⟩,⟨⟨Z710,Z3691,Z710,Z710⟩,⟨(R u91 Z1427 91),Z5016,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2307 101),(R Z6572 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2930 121),Z7478,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z885,Z3866,Z885,Z885⟩,⟨Z1631,Z5466,Z1631,Z1631⟩,⟨Z2439,(R Z6929 u70 70),Z2439,Z2439⟩,⟨(R u57 Z3118 57),(R (R Z7753 u98 98) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3184 u30 30),(R (R Z7798 u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z924,Z4096,Z924,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5548,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6953 u70 70),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z367 8),Z3297,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u94 Z1139 94),Z4379,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1896 101),(R Z5834 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2659,(R Z7060 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z592,Z3524,Z592,Z592⟩,⟨Z1331,Z4612,Z1331,Z1331⟩,⟨Z2170,(R Z6196 u98 98),Z2170,Z2170⟩,⟨Z2807,(R Z7270 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z765,Z3754,Z765,Z765⟩,⟨(R u94 Z1535 94),Z5101,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2352,Z6697,Z2352,Z2352⟩,⟨(R u57 Z2950 57),(R Z7544 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u94 Z3204 94),(R Z7814 u104 104),(R u1 Z42 1)⟩,⟨(R u91 Z970 91),Z4152,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z5671,Z1799,Z1799⟩,⟨Z2557,(R (R Z6992 u70 70) u98 98),Z2557,Z2557⟩⟩,⟨⟨(R u65 Z450 65),Z3327,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),Z4440,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1915 37),(R Z5922 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2681,(R (R Z7129 u98 98) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z645,Z3589,Z645,Z645⟩,⟨(R u91 Z1381 91),Z4672,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,Z6341,Z2226,Z2226⟩,⟨(R Z2855 u120 120),(R (R Z7370 u104 104) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z793,Z3810,Z793,Z793⟩,⟨(R u94 Z1551 94),Z5272,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2381,(R Z6897 u70 70),Z2381,Z2381⟩,⟨(R u121 Z2982 121),Z7658,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3257,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1022,(R Z4240 u120 120),Z1022,Z1022⟩,⟨(R u4 Z1828 4),Z5750,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2591 u98 98),(R Z7008 u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z497,Z3384,Z497,Z497⟩,⟨Z1216,Z4516,Z1216,Z1216⟩,⟨(R u101 Z1997 101),(R (R Z6062 u70 70) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7169,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z684,Z3645,Z684,Z684⟩,⟨(R u27 Z1398 27),Z4732,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2245,(R (R Z6538 u98 98) u104 104),Z2245,Z2245⟩,⟨Z2873,(R Z7449 u98 98),Z2873,Z2873⟩⟩,⟨⟨Z826,Z3833,Z826,Z826⟩,⟨(R u91 Z1591 91),Z5409,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2424,(R Z6915 u70 70),Z2424,Z2424⟩,⟨Z3089,(R Z7737 u98 98),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3274,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4312,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1873 37),Z5773,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2642,(R Z7024 u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z544 91),Z3449,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4568,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2117,(R Z6090 u70 70),Z2117,Z2117⟩,⟨Z2775,(R Z7228 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z724,Z3715,Z724,Z724⟩,⟨Z1446,Z5021,Z1446,Z1446⟩,⟨(R u101 Z2316 101),(R Z6608 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2934 121),(R Z7505 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z898,Z3875,Z898,Z898⟩,⟨Z1640,Z5472,Z1640,Z1640⟩,⟨Z2443,(R Z6934 u70 70),Z2443,Z2443⟩,⟨(R u121 Z3138 121),(R Z7764 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3150 121),(R Z7770 u104 104),(R u1 Z9 1)⟩,⟨Z907,Z3884,Z907,Z907⟩,⟨(R u94 Z1646 94),(R Z5505 u120 120),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2448,(R Z6940 u70 70),Z2448,Z2448⟩⟩,⟨⟨(R u8 Z356 8),Z3279,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1099 21),Z4340,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1880 37),(R Z5779 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2648,(R Z7029 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u91 Z555 91),Z3491,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4576 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,(R Z6100 u70 70),Z2134,Z2134⟩,⟨Z2784,(R (R Z7250 u98 98) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z751,Z3727,Z751,Z751⟩,⟨(R u94 Z1476 94),(R Z5038 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2329,(R Z6618 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2939 121),(R (R Z7523 u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z3193 94),(R Z7803 u104 104),(R u65 Z31 65)⟩,⟨Z931,Z4116,Z931,Z931⟩,⟨Z1726,Z5592,Z1726,Z1726⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6958 u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3309,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u21 Z1164 21),Z4396,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1903 101),Z5851,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2664,Z7083,Z2664,Z2664⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3545,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u94 Z1351 94),(R Z4636 u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2194,(R Z6256 u98 98),Z2194,Z2194⟩,⟨Z2815,Z7280,Z2815,Z2815⟩⟩,⟨⟨Z773,Z3776,Z773,Z773⟩,⟨(R u94 Z1540 94),Z5150,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2367,(R Z6884 u70 70),Z2367,Z2367⟩,⟨(R u57 Z2955 57),(R Z7643 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z3225,(R Z7822 u108 108),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨(R u91 Z980 91),Z4172,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1814,(R Z5713 u120 120),Z1814,Z1814⟩,⟨Z2563,(R (R Z6997 u70 70) u98 98),Z2563,Z2563⟩⟩,⟨⟨Z471,Z3352,Z471,Z471⟩,⟨Z1202,Z4460,Z1202,Z1202⟩,⟨(R u37 Z1960 37),(R Z6036 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2689,(R Z7138 u108 108),Z2689,Z2689⟩⟩,⟨⟨Z668,Z3617,Z668,Z668⟩,⟨(R u91 Z1387 91),Z4692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2231,Z6393,Z2231,Z2231⟩,⟨Z2861,(R Z7375 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z804,Z3818,Z804,Z804⟩,⟨(R u27 Z1559 27),Z5363,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2395,(R Z6902 u70 70),Z2395,Z2395⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3263,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R Z1036 u68 68),Z4264,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1833 4),Z5758,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2606,(R (R Z7013 u70 70) u104 104),Z2606,Z2606⟩⟩,⟨⟨Z506,Z3408,Z506,Z506⟩,⟨(R u8 Z1221 8),Z4532,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2030 8),(R (R Z6071 u70 70) u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u101 Z2740 101),Z7187,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z698,Z3663,Z698,Z698⟩,⟨(R u27 Z1404 27),Z4988,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),(R Z6554 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2878,(R Z7463 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3858,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨Z2432,(R (R Z6922 u70 70) u98 98),Z2432,Z2432⟩,⟨(R Z3101 u108 108),(R (R Z7743 u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3166,(R Z7774 u104 104),(R u65 Z19 65)⟩,⟨Z911,Z4060,Z911,Z911⟩,⟨Z1650,(R Z5538 u120 120),Z1650,Z1650⟩,⟨Z2452,(R Z6944 u70 70),Z2452,Z2452⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3283,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1108,(R Z4355 u120 120),Z1108,Z1108⟩,⟨(R u101 Z1889 101),(R Z5785 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2652,(R Z7033 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z565,Z3509,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4586,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2162,(R Z6137 u104 104),Z2162,Z2162⟩,⟨(R Z2800 u120 120),(R Z7257 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z755,Z3743,Z755,Z755⟩,⟨(R u94 Z1528 94),Z5081,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2339,(R Z6624 u104 104),Z2339,Z2339⟩,⟨(R u121 Z2943 121),(R Z7529 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z3197 94),(R Z7807 u104 104),Z35⟩,⟨Z935,Z4130,Z935,Z935⟩,⟨Z1736,Z5597,Z1736,Z1736⟩,⟨(R u121 Z2525 121),(R (R Z6975 u70 70) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3315 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1182,Z4412,Z1182,Z1182⟩,⟨(R u37 Z1908 37),(R Z5857 u120 120),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2668,Z7092,Z2668,Z2668⟩⟩,⟨⟨Z622,Z3568,Z622,Z622⟩,⟨(R u27 Z1364 27),Z4652,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2217 u108 108),Z6296,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2829,(R Z7310 u98 98),Z2829,Z2829⟩⟩,⟨⟨Z777,Z3784,Z777,Z777⟩,⟨(R u94 Z1544 94),(R Z5174 u120 120),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2373,(R Z6889 u70 70),Z2373,Z2373⟩,⟨(R u121 Z2975 121),(R Z7648 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3240,Z7849,(R u1 Z100 1)⟩,⟨Z1002,Z4188,Z1002,Z1002⟩,⟨Z1820,Z5735,Z1820,Z1820⟩,⟨Z2578,(R (R Z7001 u70 70) u104 104),Z2578,Z2578⟩⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,⟨(R u8 Z1209 8),Z4480,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1970 37),(R Z6042 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2696 u120 120),(R Z7148 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z672,Z3633,Z672,Z672⟩,⟨(R u91 Z1391 91),Z4708,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2236,Z6460,Z2236,Z2236⟩,⟨Z2865,(R Z7403 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z810,Z3824,Z810,Z810⟩,⟨(R u27 Z1566 27),Z5377,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,(R Z6908 u70 70),Z2407,Z2407⟩,⟨Z3052,Z7673,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3267,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1040 u68 68),Z4280,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u4 Z1838 4),Z5765,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,(R (R Z7017 u70 70) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z510,Z3420,Z510,Z510⟩,⟨Z1232,Z4542,Z1232,Z1232⟩,⟨(R u57 Z2080 57),(R Z6078 u70 70),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2758,Z7198,Z2758,Z2758⟩⟩,⟨⟨Z704,Z3670,Z704,Z704⟩,⟨(R u91 Z1424 91),Z5013,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R Z6562 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2885,(R Z7467 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z866 65),Z3862,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1628 u30 30),Z5463,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2436,(R Z6926 u70 70),Z2436,Z2436⟩,⟨(R u57 Z3106 57),(R (R Z7747 u98 98) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u30 30),Z7792,(R u65 Z23 65)⟩,⟨Z921,Z4080,Z921,Z921⟩,⟨Z1659,Z5544,Z1659,Z1659⟩,⟨Z2465,(R Z6950 u70 70),Z2465,Z2465⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3293,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u94 Z1132 94),Z4368,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1893 101),Z5793,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2656,Z7037,Z2656,Z2656⟩⟩,⟨⟨(R u4 Z580 4),Z3519,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R Z1328 u30 30),Z4596,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6178,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2804,(R Z7267 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z760,Z3749,Z760,Z760⟩,⟨(R u94 Z1532 94),Z5093,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2348,Z6668,Z2348,Z2348⟩,⟨(R u57 Z2947 57),(R Z7541 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3201,(R Z7811 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z954 27),Z4144,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1786,Z5616,Z1786,Z1786⟩,⟨Z2551,(R Z6979 u70 70),Z2551,Z2551⟩⟩,⟨⟨(R u65 Z441 65),Z3321,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,Z4428,Z1194,Z1194⟩,⟨(R u37 Z1912 37),(R Z5871 u120 120),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2675,Z7114,Z2675,Z2675⟩⟩,⟨⟨(R Z642 u5 5),Z3574,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1378 91),Z4662,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,(R Z6319 u104 104),Z2222,Z2222⟩,⟨Z2850,(R (R Z7354 u98 98) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z789,Z3794,Z789,Z789⟩,⟨(R u94 Z1548 94),Z5191,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2378,(R (R Z6894 u70 70) u108 108),Z2378,Z2378⟩,⟨(R u121 Z2979 121),(R Z7652 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3247,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1011,Z4212,Z1011,Z1011⟩,⟨(R u4 Z1825 4),(R Z5747 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2588 u98 98),(R Z7005 u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z485,Z3378,Z485,Z485⟩,⟨(R u8 Z1213 8),Z4504,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1974 37),(R Z6048 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2703 37),Z7158,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z678,Z3641,Z678,Z678⟩,⟨(R u27 Z1395 27),(R Z4720 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2241,Z6480,Z2241,Z2241⟩,⟨Z2870,Z7430,Z2870,Z2870⟩⟩,⟨⟨Z822,Z3829,Z822,Z822⟩,⟨(R u91 Z1585 91),(R Z5404 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2415,(R Z6912 u70 70),Z2415,Z2415⟩,⟨Z3075,(R (R Z7733 u98 98) u104 104),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3271,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4300 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5770 u120 120),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2632,(R (R Z7021 u70 70) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u27 Z528 27),Z3441,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4556,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2106 121),(R Z6086 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2768,Z7209,Z2768,Z2768⟩⟩,⟨⟨(R u94 Z713 94),Z3692,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1428 91),(R Z5017 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2310 101),(R (R Z6602 u104 104) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2931 121),Z7482,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,Z3868,Z894,Z894⟩,⟨(R Z1632 u30 30),Z5468,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2440,(R Z6930 u70 70),Z2440,Z2440⟩,⟨(R u121 Z3132 121),(R Z7755 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3186,(R (R Z7799 u104 104) u108 108),(R u65 Z27 65)⟩,⟨Z925,Z4100,Z925,Z925⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5550,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6954 u70 70),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z368 8),Z3300,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4380,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1898 101),(R Z5847 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2660,Z7070,Z2660,Z2660⟩⟩,⟨⟨Z603,Z3525,Z603,Z603⟩,⟨(R u94 Z1344 94),Z4616,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2175,(R Z6204 u104 104),Z2175,Z2175⟩,⟨Z2808,(R Z7271 u104 104),Z2808,Z2808⟩⟩,⟨⟨Z768,Z3756,Z768,Z768⟩,⟨(R u94 Z1536 94),(R Z5144 u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2353,Z6698,Z2353,Z2353⟩,⟨(R u57 Z2951 57),(R Z7545 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3205,(R Z7815 u104 104),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4156,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1808,Z5673,Z1808,Z1808⟩,⟨Z2558,(R (R (R Z6993 u70 70) u98 98) u104 104),Z2558,Z2558⟩⟩,⟨⟨Z455,Z3337,Z455,Z455⟩,⟨(R Z1198 u85 85),Z4444,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1939 101),Z5946,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2682,(R Z7133 u98 98),Z2682,Z2682⟩⟩,⟨⟨Z647,Z3613,Z647,Z647⟩,⟨(R u91 Z1382 91),Z4676,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2227,(R Z6362 u98 98),Z2227,Z2227⟩,⟨(R Z2856 u120 120),(R Z7371 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u8 Z794 8),Z3811,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1552 94),(R Z5273 u120 120),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2382,(R Z6898 u70 70),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7660 u104 104) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3258,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1026,Z4244,Z1026,Z1026⟩,⟨Z1829,Z5751,Z1829,Z1829⟩,⟨(R Z2592 u98 98),(R (R (R Z7009 u70 70) u104 104) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z498,Z3385,Z498,Z498⟩,⟨(R u8 Z1217 8),Z4520,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1998 101),(R (R Z6064 u70 70) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2729 101),Z7173,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z686,Z3647,Z686,Z686⟩,⟨(R u27 Z1399 27),Z4912,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2247,(R (R Z6540 u98 98) u104 104),Z2247,Z2247⟩,⟨Z2874,(R Z7450 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R Z827 u72 72),Z3835,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5412 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2427,(R Z6916 u70 70),Z2427,Z2427⟩,⟨Z3093,(R Z7738 u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3275,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4320,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1875 37),Z5774,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2644,(R Z7025 u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z546 91),Z3452,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,Z4570,Z1254,Z1254⟩,⟨Z2122,(R Z6092 u70 70),Z2122,Z2122⟩,⟨Z2776,(R Z7230 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z728,Z3716,Z728,Z728⟩,⟨Z1447,Z5022,Z1447,Z1447⟩,⟨(R u101 Z2317 101),(R Z6610 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2935 121),Z7506,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z901,Z3879,Z901,Z901⟩,⟨Z1641,Z5474,Z1641,Z1641⟩,⟨Z2444,(R (R Z6936 u70 70) u98 98),Z2444,Z2444⟩,⟨(R u121 Z3142 121),(R Z7765 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3155,(R Z7771 u104 104),(R u1 Z15 1)⟩,⟨Z908,Z3886,Z908,Z908⟩,⟨(R u94 Z1647 94),Z5506,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2449,(R Z6941 u70 70),Z2449,Z2449⟩⟩,⟨⟨(R u8 Z357 8),Z3280,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1101 21),Z4344,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1882 37),Z5780,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2649,(R Z7030 u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z557 91),Z3495,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4578,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2135,Z6116,Z2135,Z2135⟩,⟨Z2796,(R Z7251 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z752,Z3729,Z752,Z752⟩,⟨(R u94 Z1483 94),Z5039,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2332,(R Z6620 u104 104),Z2332,Z2332⟩,⟨(R u121 Z2940 121),(R (R Z7524 u98 98) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z3194 94),(R Z7804 u104 104),(R u65 Z32 65)⟩,⟨Z932,Z4120,Z932,Z932⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨(R u57 Z2490 57),(R (R Z6972 u70 70) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z373 8),(R Z3311 u120 120),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1173,Z4400,Z1173,Z1173⟩,⟨(R u101 Z1904 101),Z5852,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2665,(R Z7085 u98 98),Z2665,Z2665⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3563,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1353,Z4640,Z1353,Z1353⟩,⟨Z2207,(R Z6262 u104 104),Z2207,Z2207⟩,⟨Z2817,Z7282,Z2817,Z2817⟩⟩,⟨⟨Z774,Z3778,Z774,Z774⟩,⟨(R u94 Z1541 94),(R Z5153 u120 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2368,(R Z6885 u70 70),Z2368,Z2368⟩,⟨(R u57 Z2956 57),(R (R Z7644 u98 98) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z88,Z3231,(R Z7826 u108 108),Z88⟩,⟨Z985,(R Z4176 u120 120),Z985,Z985⟩,⟨Z1817,Z5716,Z1817,Z1817⟩,⟨Z2568,(R (R Z6998 u70 70) u98 98),Z2568,Z2568⟩⟩,⟨⟨Z472,Z3353,Z472,Z472⟩,⟨(R u8 Z1204 8),Z4464,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1961 37),(R Z6038 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2693,(R (R Z7145 u104 104) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z669,Z3619,Z669,Z669⟩,⟨(R u91 Z1388 91),(R Z4696 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2232,Z6400,Z2232,Z2232⟩,⟨Z2862,(R Z7376 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z806,Z3820,Z806,Z806⟩,⟨(R u27 Z1560 27),Z5373,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,(R Z6903 u70 70),Z2403,Z2403⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3264,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1037,Z4268,Z1037,Z1037⟩,⟨(R u4 Z1834 4),Z5760,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R (R Z7014 u70 70) u104 104),Z2613,Z2613⟩⟩,⟨⟨Z507,Z3412,Z507,Z507⟩,⟨Z1223,Z4536,Z1223,Z1223⟩,⟨(R u8 Z2031 8),(R (R Z6072 u70 70) u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R Z2748 u85 85),(R Z7192 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u94 Z700 94),Z3665,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1421 91),Z5002,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),(R Z6556 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2879,(R Z7464 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3859,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1625,(R Z5460 u120 120),Z1625,Z1625⟩,⟨Z2433,(R Z6923 u70 70),Z2433,Z2433⟩,⟨(R Z3102 u108 108),(R (R Z7744 u98 98) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3172,(R Z7775 u104 104),(R u65 Z20 65)⟩,⟨Z913,Z4064,Z913,Z913⟩,⟨Z1651,Z5540,Z1651,Z1651⟩,⟨Z2454,(R Z6945 u70 70),Z2454,Z2454⟩⟩,⟨⟨(R u8 Z361 8),Z3284,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1111,(R Z4356 u120 120),Z1111,Z1111⟩,⟨(R u101 Z1890 101),Z5787,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2653,(R Z7034 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u4 Z574 4),Z3510,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1307,Z4587,Z1307,Z1307⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6138 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2801 u120 120),Z7259,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z757,Z3745,Z757,Z757⟩,⟨(R u94 Z1529 94),(R Z5084 u120 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2341,(R Z6626 u104 104),Z2341,Z2341⟩,⟨(R u121 Z2944 121),(R Z7531 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3198,(R Z7808 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z936,Z4132,Z936,Z936⟩,⟨Z1737,Z5608,Z1737,Z1737⟩,⟨(R u121 Z2529 121),(R Z6976 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z429,(R Z3316 u120 120),Z429,Z429⟩,⟨Z1183,Z4416,Z1183,Z1183⟩,⟨(R u37 Z1909 37),(R Z5863 u120 120),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2670,(R Z7108 u98 98),Z2670,Z2670⟩⟩,⟨⟨Z628,Z3569,Z628,Z628⟩,⟨(R u27 Z1371 27),Z4656,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2219 u108 108),Z6304,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2830,(R Z7312 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z780,Z3786,Z780,Z780⟩,⟨(R u94 Z1545 94),Z5177,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2375,(R (R Z6891 u70 70) u98 98),Z2375,Z2375⟩,⟨(R u121 Z2976 121),(R Z7649 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3241,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u4 Z1003 4),Z4192,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1821,Z5736,Z1821,Z1821⟩,⟨Z2580,(R (R Z7002 u70 70) u108 108),Z2580,Z2580⟩⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨Z1210,Z4484,Z1210,Z1210⟩,⟨(R u37 Z1971 37),(R Z6043 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2698 u120 120),(R Z7149 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z673,Z3635,Z673,Z673⟩,⟨(R u91 Z1392 91),(R Z4710 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2238,(R Z6461 u104 104),Z2238,Z2238⟩,⟨Z2867,Z7408,Z2867,Z2867⟩⟩,⟨⟨Z813,Z3825,Z813,Z813⟩,⟨(R u27 Z1571 27),(R Z5378 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2408,(R (R Z6909 u70 70) u104 104),Z2408,Z2408⟩,⟨Z3069,Z7682,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3268,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1041 u68 68),Z4288,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5767,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2626,(R (R Z7018 u70 70) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z511,Z3433,Z511,Z511⟩,⟨Z1238,Z4544,Z1238,Z1238⟩,⟨(R u121 Z2093 121),(R Z6080 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2764,(R Z7205 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u94 Z707 94),Z3689,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1425 91),Z5014,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2299,(R Z6564 u98 98),Z2299,Z2299⟩,⟨(R u57 Z2915 57),Z7474,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z878 u85 85),Z3863,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1629 u30 30),Z5464,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2437,(R Z6927 u70 70),Z2437,Z2437⟩,⟨(R u57 Z3111 57),(R (R Z7750 u98 98) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3182 u30 30),Z7793,(R u65 Z24 65)⟩,⟨Z922,Z4084,Z922,Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5545,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2471,(R (R Z6951 u70 70) u104 104),Z2471,Z2471⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3294,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨Z1134,Z4372,Z1134,Z1134⟩,⟨(R u101 Z1894 101),Z5799,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2657,(R Z7045 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u4 Z583 4),Z3521,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨(R Z1329 u30 30),Z4604,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2168 u98 98),Z6180,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2805 u120 120),(R Z7268 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z761,Z3750,Z761,Z761⟩,⟨(R u94 Z1533 94),Z5095,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2350,Z6673,Z2350,Z2350⟩,⟨(R u57 Z2948 57),(R Z7542 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u94 Z3202 94),(R Z7812 u104 104),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),Z4148,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1787,Z5635,Z1787,Z1787⟩,⟨Z2553,(R Z6980 u70 70),Z2553,Z2553⟩⟩,⟨⟨(R u65 Z443 65),Z3325,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1195 u85 85),Z4432,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1913 37),Z5872,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2676,Z7115,Z2676,Z2676⟩⟩,⟨⟨(R Z643 u5 5),Z3575,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1379 91),Z4664,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2224,(R Z6320 u104 104),Z2224,Z2224⟩,⟨(R Z2853 u120 120),(R Z7358 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u8 Z791 8),Z3799,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1549 94),Z5192,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2379,(R Z6895 u70 70),Z2379,Z2379⟩,⟨(R u121 Z2980 121),(R Z7653 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3251,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z4220,Z1016,Z1016⟩,⟨Z1826,(R Z5748 u120 120),Z1826,Z1826⟩,⟨Z2589,(R Z7006 u70 70),Z2589,Z2589⟩⟩,⟨⟨Z492,Z3380,Z492,Z492⟩,⟨Z1214,Z4508,Z1214,Z1214⟩,⟨(R u101 Z1995 101),(R Z6054 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7162,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z680,Z3642,Z680,Z680⟩,⟨(R u27 Z1396 27),Z4724,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2242,Z6488,Z2242,Z2242⟩,⟨Z2871,(R (R Z7445 u98 98) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z824 u72 72),Z3830,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),Z5405,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,(R Z6913 u70 70),Z2418,Z2418⟩,⟨Z3076,(R (R Z7734 u98 98) u108 108),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3272,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4304,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5771,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2639,(R Z7022 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u27 Z531 27),Z3443,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4560,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2109 121),(R Z6087 u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2771,Z7212,Z2771,Z2771⟩⟩,⟨⟨(R u94 Z716 94),Z3694,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1429 91),Z5018,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2311 101),(R (R Z6604 u104 104) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2932 121),(R Z7502 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z896,Z3873,Z896,Z896⟩,⟨(R u94 Z1634 94),(R Z5469 u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2441,(R Z6931 u70 70),Z2441,Z2441⟩,⟨(R u121 Z3136 121),(R Z7756 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3187,(R (R Z7800 u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z927,Z4104,Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5569,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2484 u108 108),(R Z6955 u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u8 Z369 8),Z3302,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1148,Z4384,Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R Z5848 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2661,(R Z7074 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3531,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u94 Z1345 94),Z4620,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2181,Z6210,Z2181,Z2181⟩,⟨Z2811,(R Z7272 u108 108),Z2811,Z2811⟩⟩,⟨⟨Z770,Z3763,Z770,Z770⟩,⟨(R u94 Z1537 94),Z5147,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2354,Z6700,Z2354,Z2354⟩,⟨(R u57 Z2952 57),(R Z7550 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R Z7816 u104 104),(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z4160,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1811,Z5708,Z1811,Z1811⟩,⟨Z2560,(R (R (R Z6994 u70 70) u98 98) u108 108),Z2560,Z2560⟩⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,⟨Z1199,Z4448,Z1199,Z1199⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R Z6030 u70 70),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2683,(R Z7134 u98 98),Z2683,Z2683⟩⟩,⟨⟨Z650,Z3614,Z650,Z650⟩,⟨(R u91 Z1383 91),(R Z4680 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2228,(R Z6364 u98 98),Z2228,Z2228⟩,⟨(R Z2857 u120 120),(R Z7372 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u8 Z795 8),Z3813,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨Z2385,(R Z6899 u70 70),Z2385,Z2385⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3259,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1028,Z4248,Z1028,Z1028⟩,⟨Z1830,Z5752,Z1830,Z1830⟩,⟨(R Z2593 u98 98),(R (R Z7010 u70 70) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z501,Z3386,Z501,Z501⟩,⟨(R u8 Z1218 8),Z4524,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1999 101),(R Z6068 u70 70),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2732 101),(R Z7178 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z689,Z3649,Z689,Z689⟩,⟨(R u27 Z1400 27),Z4914,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2249,(R (R Z6542 u98 98) u108 108),Z2249,Z2249⟩,⟨Z2875,(R Z7453 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R Z828 u72 72),Z3837,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1596 91),Z5420,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2429,(R Z6917 u70 70),Z2429,Z2429⟩,⟨Z3096,(R Z7740 u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z352,Z3276,Z352,Z352⟩,⟨Z1095,Z4328,Z1095,Z1095⟩,⟨(R u37 Z1876 37),(R Z5775 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2645,(R Z7026 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z548 91),Z3460,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4572,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2128,(R Z6094 u70 70),Z2128,Z2128⟩,⟨Z2777,(R Z7231 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z734,Z3718,Z734,Z734⟩,⟨(R u21 Z1461 21),Z5026,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2320 101),(R Z6612 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2936 121),Z7509,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z902,Z3880,Z902,Z902⟩,⟨Z1642,Z5479,Z1642,Z1642⟩,⟨Z2445,(R Z6937 u70 70),Z2445,Z2445⟩,⟨(R u121 Z3143 121),(R Z7766 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R Z7772 u104 104),(R u1 Z16 1)⟩,⟨Z909,Z3891,Z909,Z909⟩,⟨(R u94 Z1648 94),Z5507,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2450,(R Z6942 u70 70),Z2450,Z2450⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3281,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u21 Z1102 21),Z4348,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1885 37),Z5782,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2650,(R Z7031 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z558 91),Z3496,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4580,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2138,Z6124,Z2138,Z2138⟩,⟨Z2797,(R Z7253 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z753,Z3739,Z753,Z753⟩,⟨(R Z1499 u85 85),Z5040,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2335,(R Z6621 u104 104),Z2335,Z2335⟩,⟨(R u121 Z2941 121),(R Z7525 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3195,(R Z7805 u104 104),(R u65 Z33 65)⟩,⟨Z933,Z4124,Z933,Z933⟩,⟨Z1734,(R Z5594 u120 120),Z1734,Z1734⟩,⟨Z2511,(R Z6973 u70 70),Z2511,Z2511⟩⟩,⟨⟨Z406,(R Z3312 u120 120),Z406,Z406⟩,⟨Z1180,Z4404,Z1180,Z1180⟩,⟨(R u37 Z1906 37),(R Z5853 u120 120),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2666,(R Z7087 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z618,Z3564,Z618,Z618⟩,⟨Z1357,Z4644,Z1357,Z1357⟩,⟨Z2211,(R Z6264 u104 104),Z2211,Z2211⟩,⟨Z2824,(R Z7299 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z775,Z3780,Z775,Z775⟩,⟨(R u94 Z1542 94),Z5154,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2370,(R Z6886 u70 70),Z2370,Z2370⟩,⟨(R u121 Z2973 121),(R (R Z7645 u98 98) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3233,(R Z7828 u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨Z989,Z4180,Z989,Z989⟩,⟨Z1818,Z5718,Z1818,Z1818⟩,⟨Z2571,(R (R Z6999 u70 70) u98 98),Z2571,Z2571⟩⟩,⟨⟨Z475,Z3357,Z475,Z475⟩,⟨Z1206,Z4468,Z1206,Z1206⟩,⟨(R u37 Z1962 37),(R Z6040 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2694 u120 120),(R Z7146 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z670,Z3620,Z670,Z670⟩,⟨(R u91 Z1389 91),Z4700,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2233,(R Z6454 u98 98),Z2233,Z2233⟩,⟨Z2863,Z7399,Z2863,Z2863⟩⟩,⟨⟨Z807,Z3822,Z807,Z807⟩,⟨(R u27 Z1564 27),Z5375,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,(R Z6905 u70 70),Z2404,Z2404⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7666 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3265,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1038 u68 68),Z4272,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u4 Z1836 4),Z5761,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2616,(R (R Z7015 u70 70) u104 104),Z2616,Z2616⟩⟩,⟨⟨Z508,Z3415,Z508,Z508⟩,⟨Z1228,(R Z4538 u120 120),Z1228,Z1228⟩,⟨Z2032,(R (R Z6074 u70 70) u108 108),Z2032,Z2032⟩,⟨Z2753,(R Z7194 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z701,Z3666,Z701,Z701⟩,⟨(R u91 Z1422 91),Z5005,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2287 37),(R Z6558 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2881,(R Z7465 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z3860,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1626,Z5461,Z1626,Z1626⟩,⟨Z2434,(R (R Z6924 u70 70) u104 104),Z2434,Z2434⟩,⟨(R Z3103 u108 108),(R (R Z7745 u98 98) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3175,(R Z7781 u108 108),(R u65 Z21 65)⟩,⟨Z918,Z4072,Z918,Z918⟩,⟨Z1652,Z5541,Z1652,Z1652⟩,⟨Z2455,(R Z6947 u70 70),Z2455,Z2455⟩⟩,⟨⟨(R u8 Z362 8),Z3285,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1114,Z4360,Z1114,Z1114⟩,⟨(R u101 Z1891 101),Z5788,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2654,(R Z7035 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u4 Z576 4),Z3512,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1321,Z4588,Z1321,Z1321⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6140 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2802 u120 120),(R (R Z7265 u104 104) u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z758,Z3746,Z758,Z758⟩,⟨(R u94 Z1530 94),Z5085,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2342,(R Z6628 u104 104),Z2342,Z2342⟩,⟨(R u121 Z2945 121),(R (R Z7539 u104 104) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u94 Z3199 94),(R Z7809 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z941 27),Z4136,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z5609,Z1765,Z1765⟩,⟨Z2537,(R Z6977 u70 70),Z2537,Z2537⟩⟩,⟨⟨(R u65 Z434 65),Z3317,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1184,Z4420,Z1184,Z1184⟩,⟨(R u37 Z1910 37),(R Z5869 u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2671,Z7109,Z2671,Z2671⟩⟩,⟨⟨Z631,Z3570,Z631,Z631⟩,⟨(R u27 Z1374 27),(R Z4658 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2220 u108 108),(R Z6317 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2831,(R Z7333 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z783,Z3787,Z783,Z783⟩,⟨(R u94 Z1546 94),(R Z5187 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2376,(R Z6892 u70 70),Z2376,Z2376⟩,⟨(R u121 Z2977 121),(R Z7650 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3245,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u4 Z1005 4),Z4204,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u4 Z1822 4),Z5737,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,(R Z7003 u70 70),Z2582,Z2582⟩⟩,⟨⟨Z483,Z3375,Z483,Z483⟩,⟨(R u8 Z1211 8),Z4488,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1972 37),(R Z6044 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2699 u120 120),(R Z7150 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z675,Z3637,Z675,Z675⟩,⟨(R u91 Z1393 91),(R Z4712 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2239,(R Z6462 u104 104),Z2239,Z2239⟩,⟨Z2868,(R Z7424 u98 98),Z2868,Z2868⟩⟩,⟨⟨Z816,Z3826,Z816,Z816⟩,⟨(R u91 Z1580 91),Z5379,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2409,(R (R Z6910 u70 70) u108 108),Z2409,Z2409⟩,⟨Z3073,Z7683,Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z300,Z3269,Z300,Z300⟩,⟨(R u21 Z1044 21),Z4292,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5768,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2627,(R (R Z7019 u70 70) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R u27 Z518 27),Z3434,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),Z4548,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2100 121),(R Z6084 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2766,(R Z7207 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u94 Z709 94),Z3690,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1426 91),Z5015,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2304 101),(R Z6570 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2929 57),Z7475,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z883,Z3864,Z883,Z883⟩,⟨(R Z1630 u30 30),Z5465,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2438,(R Z6928 u70 70),Z2438,Z2438⟩,⟨(R u57 Z3112 57),(R (R Z7751 u98 98) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3183 u30 30),(R (R Z7797 u104 104) u108 108),(R u65 Z25 65)⟩,⟨Z923,Z4088,Z923,Z923⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5547 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2477,(R (R Z6952 u70 70) u108 108),Z2477,Z2477⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3296,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨(R u94 Z1136 94),Z4376,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1895 101),Z5820,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2658,Z7047,Z2658,Z2658⟩⟩,⟨⟨Z588,Z3522,Z588,Z588⟩,⟨(R Z1330 u30 30),(R Z4608 u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6194 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2806,(R Z7269 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z764,Z3752,Z764,Z764⟩,⟨(R u94 Z1534 94),Z5100,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2351,Z6696,Z2351,Z2351⟩,⟨(R u57 Z2949 57),(R Z7543 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u94 Z3203 94),(R Z7813 u104 104),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z4150,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1788,(R Z5668 u120 120),Z1788,Z1788⟩,⟨Z2554,(R Z6981 u70 70),Z2554,Z2554⟩⟩,⟨⟨(R u65 Z447 65),Z3326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1196 u85 85),Z4436,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1914 37),Z5898,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2677,Z7116,Z2677,Z2677⟩⟩,⟨⟨(R Z644 u5 5),Z3578,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1380 91),Z4668,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2225,Z6333,Z2225,Z2225⟩,⟨(R Z2854 u120 120),(R Z7362 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u8 Z792 8),Z3800,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1550 94),Z5268,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2380,(R Z6896 u70 70),Z2380,Z2380⟩,⟨(R u121 Z2981 121),Z7656,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,Z4232,Z1019,Z1019⟩,⟨(R u4 Z1827 4),(R Z5749 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2590 u98 98),(R Z7007 u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,⟨(R u8 Z1215 8),Z4512,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1996 101),(R Z6056 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 Z2714 37),Z7167,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,⟨(R u27 Z1397 27),Z4728,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2243,(R Z6536 u98 98),Z2243,Z2243⟩,⟨Z2872,(R Z7447 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z825 u72 72),Z3832,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),(R Z5408 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2421,(R Z6914 u70 70),Z2421,Z2421⟩,⟨Z3077,(R Z7735 u98 98),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3273,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4308,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5772,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2641,(R Z7023 u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u91 Z541 91),Z3445,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4564,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2112,(R Z6088 u70 70),Z2112,Z2112⟩,⟨Z2774,Z7213,Z2774,Z2774⟩⟩,⟨⟨(R Z719 u70 70),Z3713,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1430 91),Z5020,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),(R Z6606 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2933 121),(R Z7504 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z897,Z3874,Z897,Z897⟩,⟨(R u94 Z1635 94),Z5470,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2442,(R Z6932 u70 70),Z2442,Z2442⟩,⟨(R u121 Z3137 121),(R Z7763 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u94 Z3188 94),(R (R Z7801 u104 104) u108 108),(R u65 Z29 65)⟩,⟨Z929,(R Z4108 u120 120),Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5582 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2485 u104 104),(R Z6956 u70 70),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3303,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u21 Z1151 21),Z4388,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1901 101),(R Z5849 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2662,Z7078,Z2662,Z2662⟩⟩,⟨⟨(R Z614 u108 108),Z3536,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1347,Z4624,Z1347,Z1347⟩,⟨Z2188,Z6212,Z2188,Z2188⟩,⟨Z2812,Z7278,Z2812,Z2812⟩⟩,⟨⟨Z771,Z3773,Z771,Z771⟩,⟨(R u94 Z1538 94),Z5148,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2355,Z6708,Z2355,Z2355⟩,⟨(R u57 Z2953 57),Z7562,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3219,(R Z7817 u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z4163,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1812,Z5710,Z1812,Z1812⟩,⟨Z2561,(R (R Z6995 u70 70) u98 98),Z2561,Z2561⟩⟩,⟨⟨Z462,Z3341,Z462,Z462⟩,⟨(R Z1200 u85 85),Z4452,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1958,(R Z6032 u70 70),Z1958,Z1958⟩,⟨Z2687,(R Z7135 u98 98),Z2687,Z2687⟩⟩,⟨⟨Z665,Z3615,Z665,Z665⟩,⟨(R u91 Z1384 91),Z4684,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2229,(R Z6370 u104 104),Z2229,Z2229⟩,⟨Z2858,(R Z7373 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z796,Z3816,Z796,Z796⟩,⟨(R u27 Z1554 27),(R Z5294 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2386,(R Z6900 u70 70),Z2386,Z2386⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3260,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1030,Z4256,Z1030,Z1030⟩,⟨(R u4 Z1831 4),Z5754,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2594,(R (R Z7011 u70 70) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z504,Z3388,Z504,Z504⟩,⟨Z1219,Z4526,Z1219,Z1219⟩,⟨(R u101 Z2000 101),(R (R Z6069 u70 70) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2734 101),(R Z7180 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z692 u30 30),Z3651,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u27 Z1401 27),Z4957,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,(R (R Z6544 u98 98) u108 108),Z2276,Z2276⟩,⟨Z2876,(R (R Z7461 u104 104) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R Z829 u72 72),Z3840,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1597 91),(R Z5427 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,(R Z6918 u70 70),Z2430,Z2430⟩,⟨(R Z3099 u108 108),(R (R (R Z7741 u98 98) u104 104) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z3277,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R u21 Z1096 21),Z4332,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1878 37),Z5776,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2646,(R Z7027 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z550 91),Z3488,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4574 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2130,(R Z6096 u70 70),Z2130,Z2130⟩,⟨Z2778,Z7232,Z2778,Z2778⟩⟩,⟨⟨Z739,Z3722,Z739,Z739⟩,⟨(R u21 Z1467 21),Z5029,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2322 101),(R Z6614 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2937 121),Z7510,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z904,Z3881,Z904,Z904⟩,⟨(R u94 Z1643 94),Z5492,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2446,(R (R Z6938 u70 70) u104 104),Z2446,Z2446⟩,⟨(R u121 Z3144 121),(R Z7767 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36689 ok36689)
