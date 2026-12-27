import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s28310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 57349) (lf 57349)) (node (lf 106113677910173) (lf 9150666008041444212760) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 990900781685899334) (lf 12953575611) (lf 12953575611)) (node (lf 8121098345) (lf 999880487445594132) (lf 8121098345) (lf 8121098345))) (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 8855446054063609479208) (lf 57727649128457) (lf 57727649128457)) (node (lf 860169) (lf 1152996279988322312) (lf 860169) (lf 860169)) (node (lf 62129722499121) (lf 96767761055776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 783720902490964012) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 9150593984532266614870) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967253) (lf 846753702739410956) (lf 8120967253) (lf 8120967253)) (node (lf 8523833435) (lf 108863462883376) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129237020685) (lf 963865987433283630) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 12013338638) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 108857020432398) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841393) (lf 8781541995173441486908) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 8264925057125391384604) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862567457) (lf 120958292394076) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429734148749317144620) (lf 7305649328194964455450) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538393350157) (lf 8265006130714777223212) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 666609716033650700) (lf 5436465167) (lf 5436465167)) (node (lf 2007267) (lf 8707709967489032486944) (lf 2007267) (lf 2007267))) (node (node (lf 2214797321) (lf 1080987065200279648) (lf 2214797321) (lf 2214797321)) (node (lf 1466531) (lf 9372081028500401651824) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 9445723834631716569100) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 13288210502) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506840682645) (lf 1080966174814896186) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 135800021647386) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510223393) (lf 1153043558988234766) (lf 6510223393) (lf 6510223393)) (node (lf 70926621089857) (lf 1062958370959196230) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1122437) (lf 3277117) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 9150548916650155622428) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695665) (lf 6493920521460625080328) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574767) (lf 8117360110635189665818) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 116557897359444) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884109) (lf 9372062976718496792620) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 6936696424625011425292) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 1062937480238268448) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 1008889889079164952) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857884217955877012) (lf 98415418343432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709890978005) (lf 792718200033984526) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527037) (lf 130856648556636) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52229017165851) (lf 1144046256412147824) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1112497970618089508) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 8707583860102396117012) (lf 15504007331) (lf 15504007331)) (node (lf 141303419248833) (lf 1071986461069115472) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 7084333437505344225310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9127657480) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 1071941381092147226) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 1080949681804935196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 9298239979323086733370) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 9395896332) (lf 6376054855) (lf 6376054855)) (node (lf 2040055) (lf 891802891542118436) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 1008893187614048286) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 990890333708189708) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 12616957966) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711701987074490430) (lf 999895880608383024) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1318945) (lf 9297870665461944008728) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 15973376110) (lf 139100905906333) (lf 139100905906333)) (node (lf 108203214782563847118569510) (lf 7305703368091958116372) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3260685)))) (node (node (node (node (lf 548869) (lf 3391773) (lf 548869) (lf 548869)) (node (lf 106113677910161) (lf 8855148809891132719132) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325103) (lf 1062958375723958342) (lf 12819325103) (lf 12819325103)) (node (lf 7449976939) (lf 1153002877057892372) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 101716168319113) (lf 8855473075661373751336) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 792710503452491788) (lf 876635) (lf 876635)) (node (lf 70926083956785) (lf 122056528871456) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893319) (lf 1080959577409585198) (lf 10268893319) (lf 10268893319)) (node (lf 132503030800529) (lf 9150666047623862812768) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120868889) (lf 891789699013197836) (lf 8120868889) (lf 8120868889)) (node (lf 16980599003) (lf 11812012080) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397525) (lf 1080959577745129518) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 990890334245060628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 1071965570347876366) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 990900775847329862) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 7896017197248293535772) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 1062971569863491678) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127639781) (lf 96767358402586) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477723173) (lf 9371810775139363586092) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 5903651734897633214476) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8707755003485306273824) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 1144037459983581280) (lf 88520954929289) (lf 88520954929289)) (node (lf 93089501971846011145191444) (lf 806225706286743560) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967070875) (lf 1071933684510949388) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 129755660517446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 1080969473349779520) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 12013797408) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 1071986461069115406) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002353) (lf 999920069864292432) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 9298167905236374257692) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595545776) (lf 693629114774667272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332567638062) (lf 7305757414586021543962) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 136349106659448) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877965025420) (lf 7084387492795500675124) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 981902380739747986) (lf 720652913172807692) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712114405) (lf 108862657576996) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957988797898440714) (lf 783712106733486108) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 806225706555179020) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 84669374873614) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 130856782774366) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882915343) (lf 6346382606463792283672) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 98417297391652) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971941) (lf 738671708118220820) (lf 59930430971941) (lf 59930430971941)) (node (lf 9482770506746634698944) (lf 1062970465587101788) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740061028098481635332) (lf 3195229) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 8855446048566051340318) (lf 11342766243) (lf 11342766243)) (node (lf 126458200178887) (lf 792708308187611144) (lf 126458200178887) (lf 126458200178887)) (node (lf 62129856946225) (lf 9445723842328297963546) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 1144000076588236828) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 9371954901322555981888) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 129751768203276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 8781541981979301953572) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 783718703803252776) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 98415686778892) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 851982) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887615) (lf 8191345257408394657840) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342749209) (lf 8855211858086892765208) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 135801497845808) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108016365720846534) (lf 792714905257377812) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211535)))) (node (node (node (node (lf 548871) (lf 3244321) (lf 548871) (lf 548871)) (node (lf 106113677893777) (lf 9150341751067296202780) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 12013338704) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 1071938082557460500) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988891270258698) (lf 3539315) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 792726454291169416) (lf 9372026945722454507560) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695883) (lf 999876089398542348) (lf 1695883) (lf 1695883)) (node (lf 141303419347121) (lf 792721500716531744) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429708439) (lf 1080969473014235200) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320592) (lf 9372063005305799114848) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 991257) (lf 990868890010124300) (lf 991257) (lf 991257)) (node (lf 17114816699) (lf 108864268189756) (lf 17114816699) (lf 17114816699))) (node (node (lf 86322065875085) (lf 837768496401563700) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261234) (lf 12013748250) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329633) (lf 6979977230) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 1071965570347958342) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 7084387479601361141788) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 76974940848136) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127590573) (lf 120956614574106) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97317584773257) (lf 85771571781660) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 7305604284502109274124) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 1062937480238071840) (lf 2056403) (lf 2056403))) (node (node (lf 101715631349897) (lf 1135043454868357240) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447573) (lf 12013600776) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 792714901499052046) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 14898937936) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 1080980468466057300) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 1112492472791433248) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095008) (lf 7305604288900155785236) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358904033) (lf 1153042459476590672) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 9298239962830412316700) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 720650712538939400) (lf 581699) (lf 581699)) (node (lf 140203907735759) (lf 891797393983979546) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 1116976279800709144) (lf 1220629) (lf 1220629)) (node (lf 61026184060943) (lf 8855401024664405458996) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330785941) (lf 6493992581253686394892) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 11006705700) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008776339) (lf 1080949682140479516) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466535) (lf 12013633548) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 10737680398) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872510601273245884) (lf 130857722298476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122606352326811) (lf 6641539518842936737816) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 16577511494) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443613413) (lf 108861583835156) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1062971565098729566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3342685) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503515811) (lf 9298239963929923944478) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575865442438) (lf 891787499989942280) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 70926084202577) (lf 1062934181703385114) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136316053) (lf 1116979578335592478) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 9372026958916594040896) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 792710505600253964) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477940) (lf 1071946878650286116) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51131384569883) (lf 864785696119324716) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 1466382) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194702) (lf 96762392346638) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 999895881279586352) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293661) (lf 8855247886883911794712) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 990895284127760444) (lf 4362592315) (lf 4362592315)) (node (lf 57731273498665) (lf 8707709960891962720276) (lf 57731273498665) (lf 57731273498665)) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 8264916049926136627228) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356162593) (lf 130853897093200) (lf 35738356162593) (lf 35738356162593)) (node (lf 68727060930667) (lf 8117288053041151606810) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 702640716170477700) (lf 3424633) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 128657491869834) (lf 5682263784414951669772) (lf 128657491869834) (lf 128657491869834)) (node (lf 140753663525040) (lf 8781442900588476366880) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1677910037) (lf 1008922874092453972) (lf 1677910037) (lf 1677910037)) (node (lf 483379) (lf 9150666050922397696102) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 1071933684510752780) (lf 6241869851) (lf 6241869851)) (node (lf 2072701) (lf 12617318460) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1116991673299042356) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 1112497969947000858) (lf 1548349) (lf 1548349)) (node (lf 70925010313297) (lf 120953259130894) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889525345) (lf 8781641079862801956934) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 8855301932278463594524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171361) (lf 9126920200) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135037413930598572) (lf 130852219371546) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96767761850508) (lf 95667176431662) (lf 96767761850508) (lf 96767761850508)) (node (lf 130304007577741) (lf 9150666019036560490540) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965263) (lf 8781343810401557757964) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 990879885931806752) (lf 1728691) (lf 1728691))) (node (node (lf 828746454143238280) (lf 756688309945958424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6936804533563976614036) (lf 74772159815688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839366271999406669852) (lf 81370839941134) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 17180917840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414155484147122316) (lf 1135030261064368224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 1112510064977739808) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 87970862596116) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 1153043558988234832) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7084306415907579953182) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1736836) (lf 8781388844198808289288) (lf 1736836) (lf 1736836)) (node (lf 8855513644349823500462) (lf 990876586591518746) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 810733704162213916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130853696299174) (lf 9298239976024551850036) (lf 130853696299174) (lf 130853696299174)) (node (lf 134705007206549) (lf 8781388846397831544844) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443416757) (lf 792723699739787300) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618171440365453450) (lf 774706006990356510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023615) (lf 1112492471449255948) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 792723697592205326) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023595583) (lf 891809490222497840) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 999887088878043286) (lf 7895918115857467949080) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139101174472877) (lf 1466472) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260004) (lf 9932963860) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 9445804944504986124382) (lf 3260681) (lf 3260681)))) (node (node (node (lf 756683911430455428) (lf 3318163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 7084387486198430908456) (lf 1384489) (lf 1384489)) (node (lf 581641) (lf 1062924286098538504) (lf 581641) (lf 581641)) (node (lf 62129722695761) (lf 90170691190816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 783718703467708456) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524526737) (lf 9150666041026793046100) (lf 97318524526737) (lf 97318524526737)) (node (lf 991319) (lf 8707655913298387664908) (lf 991319) (lf 991319)) (node (lf 140754200477880) (lf 8781650068370359042084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 33537319477261) (lf 1135001673762045996) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 7986610190) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918370892693662) (lf 1071953475719790606) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881518900173848766) (lf 1153018270220877872) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756967207516225564) (lf 8855401009271242670104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 108857020432435) (lf 4228341791) (lf 4228341791)) (node (lf 7047274537) (lf 891794097059708948) (lf 7047274537) (lf 7047274537)) (lf 3277077))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 90117) (lf 90117)) (node (lf 123705863954589) (lf 9298239960631389061144) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 999907980940656710) (lf 12953575599) (lf 12953575599)) (node (lf 7584161833) (lf 81370840432660) (lf 7584161833) (lf 7584161833))) (node (node (lf 122891) (lf 3309933) (lf 122891) (lf 122891)) (node (lf 92919941079177) (lf 9371954888128416448552) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 666609712007069708) (lf 745551) (lf 745551)) (node (lf 70926084153425) (lf 103364830920736) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2080579607) (lf 810742500255236140) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833297) (lf 9150666042126304673878) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256153) (lf 8781496932788888633356) (lf 6510256153) (lf 6510256153)) (node (lf 8523833403) (lf 11811815472) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384569877) (lf 1008901983707070510) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622809) (lf 12013699092) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 999907975236206606) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 8707854098070271393852) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 8265006124671490523280) (lf 8855220867485170778140) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35737953509409) (lf 1062970470351863900) (lf 35737953509409) (lf 35737953509409)) (node (lf 13429788193594314407980) (lf 738675006653104154) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59927477755949) (lf 8855301941074556616748) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 8117234002149041668108) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 8781496943784004911136) (lf 2007251) (lf 2007251))) (node (node (lf 84626873552489231146975240) (lf 1080987063388209219) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466515) (lf 9372081032898448162936) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 999876090070286348) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366109) (lf 120959567364166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638221) (lf 1135009370343440442) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 1062947928685772826) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838113) (lf 129749620686862) (lf 8657838113) (lf 8657838113)) (node (lf 70926620958785) (lf 1071965570348154950) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 9371909845535072895004) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695649) (lf 666607517010395144) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438324271) (lf 8191147086930162090010) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 117657408987222) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580074636) (lf 9372080991117006307372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698586323) (lf 720652911562194956) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 1071944679627227168) (lf 8389566517) (lf 8389566517))) (node (node (lf 85231410240267290920763402) (lf 1080947483117223960) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104730989123072213014) (lf 135798813687816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 891797393312530446) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 140752253354076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18144022421519) (lf 1135043455203901560) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 98417297195044) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1053968771944571042) (lf 90169885884436) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9482770506747171700960) (lf 1153052355081388112) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 891803995751907463) (lf 3277139) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 8412526040113757855876) (lf 8855220868584682405918) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6912925767) (lf 130851011411976) (lf 6912925767) (lf 6912925767)) (node (lf 62129856946281) (lf 1153006175592775706) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235091) (lf 1080949679992627228) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189365801) (lf 8855446067257749012544) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 120955675049996) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 8117459195324550135844) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477275) (lf 1080950781652107294) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 1112510063635562508) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 13288128526) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985967) (lf 96764003221552) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 18144022470681) (lf 8855193843688383250456) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 17181335680) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 792714903646765076) (lf 131407143526599) (lf 131407143526599)) (lf 3293453)))) (node (node (node (node (lf 90119) (lf 3440927) (lf 90119) (lf 90119)) (node (lf 123705863954577) (lf 7084306414808068325404) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325087) (lf 1112519963132674118) (lf 12819325087) (lf 12819325087)) (node (lf 8255283307) (lf 990873288862040084) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 101716705222793) (lf 9150620980841263448104) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 846753699786244108) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363565) (lf 10738270240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429659287) (lf 1008905281906409524) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607889) (lf 9298240000213807661152) (lf 132504104607889) (lf 132504104607889)) (node (lf 991329) (lf 8707754992490189996044) (lf 991329) (lf 991329)) (node (lf 16980598971) (lf 129754184122416) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397517) (lf 1116988374764159022) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 98416223649812) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338081) (lf 1153030364848504846) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808577) (lf 999907975236288582) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 729663413244969092) (lf 3375413) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1017911383462019235) (lf 8264952078723155656732) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241696) (lf 130849266532403) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091621) (lf 103364428267546) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520417976457) (lf 3408255) (lf 88520417976457) (lf 88520417976457)) (node (lf 59926403915789) (lf 8855392013067104190508) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 84671790792716) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 990879885126402080) (lf 2023635) (lf 2023635))) (node (node (lf 88520954912905) (lf 1117024658312331376) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568025198314593337380) (lf 806229004821676040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 1152998479011577868) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768237) (lf 130855172161606) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572181645) (lf 1116998270368809024) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 16577200160) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490593) (lf 1153052355081388046) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 120953259130960) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 95119098552453) (lf 9371954881531346681884) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595480224) (lf 693629116385280008) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192090855) (lf 8117414153830718210074) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 138548129915004) (lf 14161207443) (lf 14161207443)) (node (lf 1062952877763625100) (lf 8855274923874838855732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 8707583855704349605900) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 11006509092) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 810733704497758236) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 1112470481216372748) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520916) (lf 1062934181702746126) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345000124) (lf 15838576744) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 6641530511643681980440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100906021045) (lf 12013928496) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676963) (lf 8781388850795878055956) (lf 15906676963) (lf 15906676963)) (node (lf 9482770504547611443392) (lf 1071977664976060508) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 84122371432583) (lf 3244381) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745435815) (lf 9150593953745941037086) (lf 11745435815) (lf 11745435815)) (node (lf 117661570228358) (lf 8781442887394336833544) (lf 117661570228358) (lf 117661570228358)) (node (lf 70926084202601) (lf 999883786651680794) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516339658901) (lf 774706006654812190) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 8855473088855513284672) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 130851279847436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 990882084149657636) (lf 8121131113) (lf 8121131113))) (node (node (lf 51129237069845) (lf 864783497096069160) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543129) (lf 135799082123276) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 15838576654) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358756543) (lf 990888682024828976) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53328528793625) (lf 9150359763266782461976) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298010295745849426076) (lf 1112510066051481648) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720846502) (lf 8707655917696434176020) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 6641602571436743295004) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 16576741456) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 87971265249306) (lf 16040943843) (lf 16040943843))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828755251310133384) (lf 6862999537914772619308) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 76972793380876) (lf 1925339) (lf 1925339)) (node (lf 140753663541484) (lf 8117360113933724549152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642887) (lf 1116998270033264704) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497287824) (lf 9372081019704308629600) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12691900407449786155032) (lf 999876089399083020) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16846250171) (lf 12617121852) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 864790094165835828) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 846775146571595802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321745) (lf 129749620490254) (lf 6510321745) (lf 6510321745)) (node (lf 70926889590897) (lf 1153030364848586822) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 8855274910680699322396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 6493884492663606050824) (lf 141300197744817) (lf 141300197744817)) (node (lf 1135039063399416036) (lf 122056126218266) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 792721505079361672) (lf 86871083409438) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 693631313797922828) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1071944679627030560) (lf 2056371) (lf 2056371))) (node (node (lf 6789122479188201341064) (lf 1144050654123114616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 16577003528) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 846758097832804366) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 852048) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 1080981567977685078) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 891811143248035872) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 693635711844433940) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358772929) (lf 122052770775120) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499013) (lf 9298275991627431346204) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 90169080578056) (lf 680003) (lf 680003)) (node (lf 140203773452463) (lf 891797395594592282) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 711654512359882780) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221927) (lf 8855446060660679245876) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916693) (lf 6936714439023520940044) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 129753378816036) (lf 16980549813) (lf 16980549813))) (node (node (lf 6862900449933387776138) (lf 1116978479159509020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466519) (lf 16577036300) (lf 1466519) (lf 1466519)) (node (lf 1135030266232471708) (lf 792721498568917006) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2089087) (lf 891809488611885104) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326807) (lf 6862900447727854010392) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138589) (lf 1466448) (lf 106115557138589) (lf 106115557138589)) (node (lf 134706081079461) (lf 9932767252) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 1071978764487688286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001391241) (lf 3162463) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503581351) (lf 7084324435803647606824) (lf 15503581351) (lf 15503581351)) (node (lf 663623) (lf 990866690986868744) (lf 663623) (lf 663623)) (node (lf 70926084202545) (lf 1071941381092343834) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136348821) (lf 1134993976845107230) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126824) (lf 9298276011418640646208) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167513) (lf 8117360102938608271372) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 1153011673150914596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888187405) (lf 963864887921655852) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 135801497583630) (lf 12416622761) (lf 12416622761)) (node (lf 8265145767599913156766) (lf 990888681219162126) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106334) (lf 8781650074967428808752) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53330676293657) (lf 8855301930079440338968) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 1112510066856788028) (lf 4362592287) (lf 4362592287)) (node (lf 7584161895) (lf 8781496937186935144468) (lf 7584161895) (lf 7584161895)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 8855211860285916020764) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738222010401) (lf 135805658841168) (lf 35738222010401) (lf 35738222010401)) (node (lf 68726792478765) (lf 720660609754202138) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538393350181) (lf 7084387488397454164012) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 7305757417884556427296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619751945) (lf 1117009265149542484) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 9298240003512342544486) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 1152998479011381260) (lf 6376087579) (lf 6376087579)) (node (lf 68727732019293) (lf 129754989428796) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730843) (lf 1135006071808557108) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 135800021450778) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555735073) (lf 1062970465587003406) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889525313) (lf 999907975907491910) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 9150449837458353291292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557105825) (lf 792708304429236232) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135039063399366828) (lf 140747824168986) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 96767761850504) (lf 98965711314996) (lf 96767761850504) (lf 96767761850504)) (node (lf 103915460010125) (lf 9298239971626505338924) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096337) (lf 9445426597056309575692) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056518695862450) (lf 8707854082677108604960) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828750302635278472) (lf 783709907710230552) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759972) (lf 74774777298952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 1062930883167813646) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 122060555403356) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615890572) (lf 1144037460319125600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33538661785629) (lf 98417028956192) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 7305631310497920057364) (lf 15504023779) (lf 15504023779)) (node (lf 141304224555201) (lf 129749620686928) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 8855193846986918133790) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1867908) (lf 103363220307976) (lf 1867908) (lf 1867908)) (node (lf 9372026984762365821102) (lf 999883785980477466) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371656237074) (lf 837755301926486044) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130854635831471) (lf 8855301948771138011194) (lf 130854635831471) (lf 130854635831471)) (node (lf 16443416725) (lf 96766418878476) (lf 16443416725) (lf 16443416725)) (node (lf 991351) (lf 8781442902787499622436) (lf 991351) (lf 991351))) (node (node (lf 8043618172539877081226) (lf 810734804009386014) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1368215) (lf 1112497969007476748) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 90165322481678) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747998) (lf 8707755012281399296048) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 999903581619609754) (lf 8264852997332330070040) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472861) (lf 2023528) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 1071986461069115496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756688309476966532) (lf 3342687) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786647049) (lf 8265006128515753967656) (lf 26940786647049) (lf 26940786647049)) (node (lf 860241) (lf 1071931485487497224) (lf 860241) (lf 860241)) (node (lf 62129722695729) (lf 738678305187987488) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230218758660702340) (lf 1080956277062172683) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 9372026969911710318676) (lf 106114751766697) (lf 106114751766697)) (node (lf 712729) (lf 8781442889593360089100) (lf 712729) (lf 712729)) (node (lf 2056315) (lf 9445732855025110859812) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 810743600102408238) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 16576544782) (lf 12953526425) (lf 12953526425)) (node (lf 9371950412022486253726) (lf 891816085010481166) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 8781713125362212110384) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516225560) (lf 9150548914451132366872) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 108863664291910) (lf 4228243487) (lf 4228243487)) (node (lf 7584161893) (lf 8781541973183208931348) (lf 7584161893) (lf 7584161893)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 9372026936926361485336) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575583) (lf 1112511167039520838) (lf 12953575583) (lf 12953575583)) (node (lf 8121032745) (lf 1062930883168305172) (lf 8121032745) (lf 8121032745))) (node (node (lf 221195) (lf 3342701) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 8855464068462118993960) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 693631310173945868) (lf 876623) (lf 876623)) (node (lf 70926084153393) (lf 10738073632) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268893331) (lf 1008900883859898412) (lf 10268893331) (lf 10268893331)) (node (lf 106114751733905) (lf 9298239994716249522262) (lf 106114751733905) (lf 106114751733905)) (node (lf 991317) (lf 891789697402585100) (lf 991317) (lf 991317)) (node (lf 17114833147) (lf 120958090969136) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569869) (lf 1026916382216585262) (lf 51131384569869) (lf 51131384569869)) (node (lf 9150449853405299277976) (lf 98416223453204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 108858631045134) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841345) (lf 8781641074365243818044) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1204363) (lf 3260721) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 6862999529118679597084) (lf 1335331) (lf 1335331)) (node (lf 70922862534705) (lf 1153042462899437660) (lf 70922862534705) (lf 70922862534705)) (node (lf 13429788191944845590572) (lf 8707601877799440515098) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416781) (lf 9150449846254446313516) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 666609717644263436) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 891800692518862880) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929301) (lf 1117015862219309152) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 806221308240166920) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 8707863078881247084556) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 122059079008326) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 954868683783176256) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 1153057304628690970) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010214945) (lf 130849266532366) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926084087873) (lf 1153030364848783430) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 8855446047466539712540) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197630113) (lf 84671522357256) (lf 141300197630113) (lf 141300197630113)) (node (lf 110621361578709332567834702) (lf 792718203792261146) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403094675) (lf 123154967126112) (lf 10403094675) (lf 10403094675)) (node (lf 1062952877965025444) (lf 8855446057362144362542) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14295916691) (lf 8117288045344570212364) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 96768029491236) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590831888008332066826) (lf 711654512695427100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 1062947927477813256) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 84667764260878) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 14899019870) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 34636831121423) (lf 1144050654458658936) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 135800692539428) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700928) (lf 8707863122861712195676) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122313) (lf 3227993) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 8264952079822667284510) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 140746616209416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70926084202605) (lf 990876587396923418) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516339626131) (lf 1116978478823964700) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688749) (lf 9150593972437638709312) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631447) (lf 122055186694156) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 8191246171619522560036) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521691) (lf 1134993977180651550) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 999897532962947084) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664121374) (lf 655374) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985951) (lf 1062946276331094064) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 35736342749213) (lf 6641602569237720039448) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 891811144321777712) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526567) (lf 8117360107336654782484) (lf 131407143526567) (lf 131407143526567)) (lf 3326221)))) (node (node (node (node (lf 155655) (lf 3178785) (lf 155655) (lf 155655)) (node (lf 88521223381137) (lf 8486258964412544385052) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325179) (lf 122057803939920) (lf 17114325179) (lf 17114325179)) (node (lf 16040960235) (lf 8707854076080038838292) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6789194545579406164104) (lf 9150666016837537234984) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794255) (lf 891789696731037708) (lf 1794255) (lf 1794255)) (node (lf 132507192107185) (lf 129753110380576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 1008908580441292858) (lf 14429642899) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 9372026976508780085344) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 794649) (lf 8781541968785162420236) (lf 794649) (lf 794649)) (node (lf 17114816747) (lf 130853695766576) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914654638235) (lf 1135002773273673774) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393243) (lf 1062947928283119636) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 120952453726222) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023743073) (lf 108858631127110) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 8855247889082935050268) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 135805658841192) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507057823917) (lf 108861986488346) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 3441023) (lf 97316510998665) (lf 97316510998665)) (node (lf 59927477723149) (lf 9150539918246993887276) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 6493947545257412608012) (lf 7449731087) (lf 7449731087)) (node (lf 2023603) (lf 999887084515360800) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349909) (lf 1135039056821846128) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568025198314593337364) (lf 806232303356608520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 9445795892225754628108) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768221) (lf 140750776959046) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730837) (lf 1135012668878323776) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 806241101060374560) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 84672327663636) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002305) (lf 1062970465587003472) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 9150620974244193681436) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933327044768) (lf 6493974564656153624584) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203907735787) (lf 846761399320805402) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 139647641542782) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 9297996781644673400884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820693) (lf 8781370831999322030092) (lf 6241820693) (lf 6241820693)) (node (lf 16712114357) (lf 120957285662756) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 864776900026302492) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 806229005090111500) (lf 2023609) (lf 2023609)) (node (lf 1008927827197329564) (lf 1071941381091704846) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513899808129212) (lf 15972810856) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521357615255) (lf 7084252369413516525592) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 12617932860) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681061) (lf 96766955749396) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482761497348356702400) (lf 1153042459476688988) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 92918464454791) (lf 3277149) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766215) (lf 9298167906335885885470) (lf 11342766215) (lf 11342766215)) (node (lf 126457663250566) (lf 846751503716155400) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856913489) (lf 8707863086577828479002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525703317) (lf 864777999202385950) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 9150666030031676768320) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 140746884644876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034793) (lf 999889283538616356) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537051025421) (lf 1080956279210246184) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 1062947927746248716) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 15972810766) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824415) (lf 8707854091473201627184) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293663) (lf 9297933715856727310360) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 1112518862144634928) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108012517094375590) (lf 7305757411287486660628) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3293473) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 6862963500321660567580) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751483038) (lf 129754385449040) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16846282987) (lf 6936696432321592819738) (lf 16846282987) (lf 16846282987))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802173576) (lf 7084360466799689891884) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794187) (lf 1062926485121253388) (lf 1794187) (lf 1794187)) (node (lf 132507124990128) (lf 8191147090228696973344) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7895918115861830975622) (lf 1135012668542779456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827363070096) (lf 9150666049822886068324) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1794139) (lf 76972793921548) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 1008905282241953844) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 1112492472388780058) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838173) (lf 130849266335758) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590881) (lf 8191345269503022563398) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 7896071240443822080028) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744801) (lf 630578719991365640) (lf 141300197744801) (lf 141300197744801)) (node (lf 1080994218402152620) (lf 10335617050) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87970662154376) (lf 86871082819614) (lf 87970662154376) (lf 87970662154376)) (node (lf 103915728511117) (lf 9371954890327439704108) (lf 103915728511117) (lf 103915728511117)) (node (lf 130856783569094) (lf 8117261023746805940236) (lf 130856783569094) (lf 130856783569094)) (node (lf 1859795) (lf 1153009474127659040) (lf 1859795) (lf 1859795))) (node (node (lf 720660063086346376) (lf 1144052853146370172) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996881045) (lf 806241099449761800) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057693) (lf 891794094777597966) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 15838576720) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939732) (lf 1080987065535823968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221912093) (lf 98417028759584) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668512) (lf 8117261028144852451348) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224751857) (lf 1062971565098647632) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 9372062967922403770396) (lf 125906229502117) (lf 125906229502117)) (node (lf 811075) (lf 6936714436824497684488) (lf 811075) (lf 811075)) (node (lf 9372026984762366017742) (lf 8707755000186771390490) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 756690508633669660) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458762415) (lf 8855473082258443518004) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 7305649320498383061004) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 130852890460196) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043492070650799079562) (lf 1134992877669023772) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564839) (lf 1112485874379390988) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 87966299193358) (lf 1826911) (lf 1826911)) (node (lf 70927023824991) (lf 8117459201921619902512) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 122608365609119) (lf 7084261376612771282968) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 2023504) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676901) (lf 120956211920916) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 1153043558988316766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 6198790635083801870468) (lf 3211615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503515783) (lf 8855211866882985787432) (lf 15503515783) (lf 15503515783)) (node (lf 7047094343) (lf 999873890375827464) (lf 7047094343) (lf 7047094343)) (node (lf 62129856716849) (lf 1153006175592972314) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 1144001176099864606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678124) (lf 9372062987713613070400) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 794711) (lf 8191147079233580695564) (lf 794711) (lf 794711)) (node (lf 1153058410315284664) (lf 8781641061171104284708) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477269) (lf 1008900884195442732) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 135802974158862) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194654) (lf 999895880608120846) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106302) (lf 1062946276331290672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625612834976808796184) (lf 8855392002071987912728) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 103366106349628) (lf 8523358271) (lf 8523358271)) (node (lf 8121032807) (lf 891794095449096212) (lf 8121032807) (lf 8121032807)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 7084274890716363292816) (lf 9297933718055750565916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 140754065293392) (lf 35738221944865) (lf 35738221944865)) (node (lf 68727060930605) (lf 8707583863400931000346) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907479523466) (lf 3187075) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055082509) (lf 8855274919476792344620) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 6936642381429482881036) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 8117414157129253093408) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 1135023663659057236) (lf 2214797333) (lf 2214797333)) (node (lf 1482931) (lf 9298276037806919712880) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 990868890815528972) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492573) (lf 130854501072956) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521223348365) (lf 864793392700719162) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026797) (lf 990890334647713818) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 122052770775054) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 8781650087062056714310) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 8855392004271011168284) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728433) (lf 74772159512584) (lf 141300197728433) (lf 141300197728433)) (node (lf 1957999) (lf 7305703371390492999706) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 102264246198330) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304812884133) (lf 9372026947921477763116) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 87970325725196) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599349) (lf 9445723845626832846880) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635262088) (lf 864774701003046936) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857885867424759956) (lf 990890333439754248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492372788973043740) (lf 738675003700232206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 14764802140) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1302559) (lf 1117024658647875696) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 12013830180) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 720657309608706068) (lf 15772459235) (lf 15772459235)) (node (lf 141303956250849) (lf 130849266532432) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 8264916051025648255006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15302557828) (lf 9127460872) (lf 15302557828) (lf 15302557828)) (node (lf 9372026984762097385646) (lf 84669375315994) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840616371454885892) (lf 864776899690758172) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1071961176731410598) (lf 9298023806540972556346) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1098999269653364884) (lf 103363488743436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 7305757420083579682852) (lf 1040503) (lf 1040503))) (node (node (lf 1286173) (lf 837756401773658142) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 98415686582284) (lf 2023591) (lf 2023591)) (node (lf 69825364451359) (lf 999889283538255886) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 8781541988576371720240) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999903581619609750) (lf 8855148807692109463576) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 103915996946589) (lf 15839158380) (lf 103915996946589) (lf 103915996946589)) (node (lf 61029942616135) (lf 130851816718356) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195149) (lf 1153051255569743976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 756688309946753158) (lf 3457383) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 57727649128485) (lf 8855301938875533361192) (lf 57727649128485) (lf 57727649128485)) (node (lf 663561) (lf 990866691792273416) (lf 663561) (lf 663561)) (node (lf 70926084186193) (lf 8707601881097975398432) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957683957892) (lf 1080956278874701864) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390276241) (lf 9298276022413756923988) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120885273) (lf 7305757406889440149516) (lf 8120885273) (lf 8120885273)) (node (lf 8523849851) (lf 8781713118765142343716) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 837765197866680366) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 120958292295694) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 990895278289027086) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8117459208518689669180) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516209176) (lf 8855446045267516456984) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 108859637760070) (lf 8523341871) (lf 8523341871)) (node (lf 8121032805) (lf 9445624759837960749076) (lf 8121032805) (lf 8121032805)) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 8264852999531353325596) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 135802974437446) (lf 17114341567) (lf 17114341567)) (node (lf 1925227) (lf 1071938082557263892) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 97318121808009) (lf 9150611973642008690728) (lf 97318121808009) (lf 97318121808009)) (node (lf 647179) (lf 9395355660) (lf 647179) (lf 647179)) (node (lf 62129454063665) (lf 120957017227296) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671562903) (lf 1080958477897957420) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 8855473106447699329120) (lf 132504104607913) (lf 132504104607913)) (node (lf 696345) (lf 8117459182130410602508) (lf 696345) (lf 696345)) (node (lf 16980599019) (lf 122057602613296) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 1035923581471342638) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11585104751533025091634) (lf 135799618797588) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510338129) (lf 1062958370958917646) (lf 6510338129) (lf 6510338129)) (node (lf 70927023808625) (lf 1071960072790016060) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 7084360458003596869660) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 122057804021854) (lf 70922862469153) (lf 70922862469153)) (node (lf 13429788193594314358828) (lf 9445471640749164757018) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9961593105864873598986) (lf 3359103) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538124849165) (lf 9298023798844391161900) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 8781316788803793485836) (lf 5302181903) (lf 5302181903)) (node (lf 2056439) (lf 891800694129475616) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 1135030260728823904) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 98415417606152) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 1062926485121990668) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419772) (lf 13288407110) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719763613) (lf 1008911879311720512) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 806234503990509600) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 140746079141902) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002361) (lf 9445795924111591833670) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1155205) (lf 3408193) (lf 1155205) (lf 1155205)) (node (lf 125906229436579) (lf 9150593952646429409308) (lf 125906229436579) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 6936669400828223897608) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110620845065368920025317422) (lf 8781442897289941483546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 131951060148336) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 9298239972726016966702) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 8191075021639542636556) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 103365099356196) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957989897477251082) (lf 774704907478728732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 98415686041612) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 999883785980035086) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 129757271130206) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165839) (lf 1144052853481914492) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 990890335318802468) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520101) (lf 7305649324896429572116) (lf 59930162520101) (lf 59930162520101)) (node (lf 9482770506747171569856) (lf 9445732885811436437596) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2751668233) (lf 3178845) (lf 2751668233) (lf 2751668233)) (node (lf 6912598055) (lf 8855301933377975222302) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 792708306576998408) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946257) (lf 8707854079378573721626) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525670547) (lf 1134992877333479452) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 9298167925027583557696) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 9396092940) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 8707755005684329529380) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 774711504548495400) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 76972793683980) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 14764703758) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887647) (lf 1071953475720052784) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528793629) (lf 7822194189957278826520) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 1112497971423395888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143297191) (lf 8191147083631627206676) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)))) (node (node (node (node (lf 286727) (lf 3211553) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 8855193845887406506012) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 135804584968272) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 1062930883168501780) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988890263601156) (lf 3424627) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 828759099802173604) (lf 9298239969427482083368) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925327) (lf 990868890009583628) (lf 1925327) (lf 1925327)) (node (lf 141303419363505) (lf 130852622024736) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546503) (lf 1008911878976176192) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 9298276029010826690656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 9445624755439914237964) (lf 8120967193) (lf 8120967193)) (node (lf 17114816731) (lf 140749300564016) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506840682651) (lf 1144009972528431150) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 806234503587856410) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332689952801) (lf 122052099571726) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023743041) (lf 1062958370958999622) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 9150395794262824747036) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 6051162634893771505672) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104396091565) (lf 10335420442) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97317584773261) (lf 83572548526104) (lf 97317584773261) (lf 97317584773261)) (node (lf 103915728511141) (lf 8855401020266358947884) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 6936669403027247153164) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 87967910199328) (lf 2056419) (lf 2056419))) (node (node (lf 101715094446217) (lf 1144046256076603504) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447589) (lf 9127223304) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 738671705165299726) (lf 1810525) (lf 1810525)) (node (lf 141304224768189) (lf 14764703824) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730829) (lf 1144019868133081152) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 1112485875721568288) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668572) (lf 6936669407425293664276) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358969569) (lf 1071977664975962192) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 9150666010240467468316) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602263833815416992) (lf 6936696422425988169736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203907735783) (lf 8781496940485470027802) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 1008889888743620632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 9298023803242437673012) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 90169349013516) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 122056797306916) (lf 16980549861) (lf 16980549861))) (node (node (lf 102814874558611) (lf 1008892088102420508) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564851) (lf 1112477078286237708) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520860) (lf 1153006175592333326) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9335178535360133824700) (lf 17180917864) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282395) (lf 8855139800492854706200) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 13289021510) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789605) (lf 103364025614356) (lf 15369789605) (lf 15369789605)) (node (lf 3514795) (lf 8781713149551467921500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 3293533) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503532199) (lf 9371954882630858309662) (lf 15503532199) (lf 15503532199)) (node (lf 126458200121478) (lf 891787498379329544) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856913457) (lf 8781650062872800903194) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 1008893187278503966) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 9298239982621621616704) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553853078) (lf 7305703363693911605260) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 1062939679261327396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069837) (lf 783720902826508332) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 1153057303689166860) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 891809487940616206) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824383) (lf 8781641067768174051376) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 35736342732825) (lf 8855220865286147522584) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 891816092325429308) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 8117414150532183326740) (lf 66527500755045) (lf 66527500755045)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 7084324429206577840156) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 135805524607056) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 720660608143589402) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828759099802157192) (lf 8855247897879028072492) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925259) (lf 1071933684510212108) (lf 1925259) (lf 1925259)) (node (lf 140753663541424) (lf 792721502327144480) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1253401) (lf 1144019867797536832) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 9298240002412830916708) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 1062926485121794060) (lf 6376104027) (lf 6376104027)) (node (lf 9372081034554964132026) (lf 122058407919676) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 1080962876280012852) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 891811142845382682) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321697) (lf 140746078945294) (lf 6510321697) (lf 6510321697)) (node (lf 70926889590849) (lf 990900776652734534) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 8265006121918684200988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 630578721601978376) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135039063399415980) (lf 129752707727386) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96766755176584) (lf 94567664803884) (lf 96766755176584) (lf 96766755176584)) (node (lf 130304812916909) (lf 8855473077860397006892) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510223439) (lf 693631315408535564) (lf 6510223439) (lf 6510223439)) (node (lf 1859763) (lf 8191345248612301635616) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278484) (lf 711652313672171544) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134702859460773) (lf 846775145363636232) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861204) (lf 81369229328398) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 15972810832) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 1117015862554853472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 135800424103968) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589652128) (lf 8781343814799604269076) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224751841) (lf 1071978764487606352) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (node (lf 125906229436549) (lf 6420223629252828135454) (lf 125906229436549) (lf 125906229436549)) (node (lf 1867988) (lf 738665111048454152) (lf 1867988) (lf 1867988)) (node (lf 9372026984762366017710) (lf 9445624763136495632410) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83417800140907063963435012) (lf 774704907143184412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465417232550) (lf 9150666023434607001652) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832803989) (lf 738667310071709708) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 7305703376888051138596) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539944263818) (lf 1144000076923781148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564823) (lf 846775145632071692) (lf 1564823) (lf 1564823)) (node (lf 53332690034775) (lf 87967909806094) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023726687) (lf 8191246178216592326704) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 855771900802187414) (lf 7822131139562495524888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557073053) (lf 14765416540) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547813) (lf 122055723565076) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 8781713150650979549278) (lf 3227913) (lf 3227913)))) (node (node (node (lf 684626317392527492) (lf 3277151) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486285992611741450374) (lf 7084360464600666636328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 860231) (lf 74773770665992) (lf 860231) (lf 860231)) (node (lf 70926084186217) (lf 9445795899922336022554) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822122132367603810436) (lf 774711504212951080) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333661736) (lf 9372081002112122585152) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272537) (lf 792710507210866700) (lf 6510272537) (lf 6510272537)) (node (lf 136905708437688) (lf 8707863092075386617892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129505521685) (lf 1080958478233501740) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 5369126926) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 96764002959374) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099733975230) (lf 1071953475720249392) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756950164884652056) (lf 8265105198911463276568) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 1062952878165819452) (lf 4228341807) (lf 4228341807)) (node (lf 66527500754985) (lf 8191246162823429537812) (lf 66527500754985) (lf 66527500754985)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773784) (lf 6641611578635998052380) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 999920075568562268) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314408036) (lf 90170288537626) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 774704907278172292) (lf 3219847) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416805) (lf 9297996777246626889772) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 7305577262904345001996) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 846764697855688736) (lf 2056437) (lf 2056437))) (node (node (lf 1677893641) (lf 1080981567642140758) (lf 1677893641) (lf 1677893641)) (node (lf 1532083) (lf 9372063014101892137072) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 8707854071681992327180) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 140750105870396) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914654638229) (lf 1008908580776837178) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026781) (lf 98416626303002) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838161) (lf 1071978764487606286) (lf 8657838161) (lf 8657838161)) (node (lf 70926621089889) (lf 9445732873716808532038) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 8855401011470265925660) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197728417) (lf 81372987424776) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856929839) (lf 792718202181648410) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 105562781081664) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 9298276000423524368428) (lf 130303739076749) (lf 130303739076749)) (node (lf 102157552558725185994768402) (lf 6493974566855176880140) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131093) (lf 9445732852826087604256) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 963853892805378072) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 999897532694511624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492374438441811996) (lf 10334978062) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 1135039057157390448) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 891811143516471332) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 720657311219318804) (lf 15369789603) (lf 15369789603)) (node (lf 141303956119745) (lf 140746079141968) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 13355901063) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 8855211861385427648542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15302557828) (lf 120955406614536) (lf 15302557828) (lf 15302557828)) (node (lf 9372022478413690945710) (lf 1062934181703188506) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371656237060) (lf 1008892087766876188) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130854635823270) (lf 8855446063959214129210) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 8781496945983028166692) (lf 974951) (lf 974951))) (node (node (lf 18143888236565) (lf 963857191340261406) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023575) (lf 135799081926668) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 1062939679260966926) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 990888681219424304) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581552459926) (lf 9150296712871999160344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 15972810803) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214755541699262988326) (lf 140747421515796) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244301) (lf 1153052355081388136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309946753156) (lf 3178861) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 57727112224777) (lf 8855401018067335692328) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047094281) (lf 1071931485487693832) (lf 7047094281) (lf 7047094281)) (node (lf 70926084186161) (lf 8781388857392947822624) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230220957885309060) (lf 1080956277062393896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 8855446079352376918102) (lf 132503030833321) (lf 132503030833321)) (node (lf 794709) (lf 8117414146134136815628) (lf 794709) (lf 794709)) (node (lf 8389615675) (lf 103365904662576) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 864786795630952494) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 122057803939854) (lf 12416524441) (lf 12416524441)) (node (lf 6510338141) (lf 103361072824334) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841401) (lf 891816087292264508) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357631633) (lf 9150593950447406153752) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341855) (lf 135802974240838) (lf 8523341855) (lf 8523341855)) (node (lf 7047258153) (lf 990873288056635412) (lf 7047258153) (lf 7047258153)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p28310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37323d9c1e1010e078c05c88ae8deb12541c481e10f661134203835906ae3c3c38c8087026e22dc0ae83c50aa2136405c86f511921dfc46648b78f660e240f0844d080e0d5c09b8359116d23a6043909b017222c245bcf0f116e23a43bf903311c922de00c88ab81da11623d9c3891e1e0df41bd81e10df235d404380b9119222bc3bf88cd0ad21ca627e88c28df31be472143898d8a0784043838921610f160448087215a32b40bd8e4087131efc3e087b30efa1be40f08089010e02e472188cd118e23248528d750dba0ffc37e86bd0b4e1d7c45388ab1152228c450883d078a06dc20088b1117a0eb40a0c31902820e221e2c3990e521c9c30e88b707ae0f1445888bd02ca0c641c446f98d8a0784044808703b215ac37c80b9118622fc20287bf03ae232408384fd115d1be60f090af0ada1b147879091122e1dfc37c8912a16302e445f46f98dc21be2857c08921430d2c1a381d6a123022484846c583c2021c8508f0f0f0a1b142b680b911991b163628e42a1431df436290a103c2022404380b91c8615b40ec8555119a1b7437e90af07ea1d7c45788a703de0dac45488b1108a06dc1cc8428a15f233437e86dd011207840ec8555010e041c0eb834707de102c09b88bd21561d7c18c83a1116222ac451883d071242b60b0816519e542ae044810703ae0fbc0ec8555119a424c36e86fd0ebe2114853c8a9114d1b16850841703c2022404381bd07e6429c3be80b9210241cc0db81b30732034407580ed117623041b186c5065a42a682e8428a14f42840f085b6a143078404390a1214e169c05c8f0f21021e143cb88cd11921b8c81050a7a142428e6ba8e4383c2021c8514d758112429472181bf1ae9429604481c1038e3502851c0b9116542860f08089010e15b40ec85a701723c3c3c288cca13f076c48946f38dc20e04379509d8a3607240a2509b834e06b404380b9117e22bc1bd820f06ae113210ac21508954266108844aa12f03040a250958ad211aa849c089020e03ac0eb88bb0816101445e824b117d4246202844d0696075a847c845049542360a2908b9fe61f6a844c111210f1304276440f881e0b5c1ad81d6a10b21cc44e8856a107078404480270032007c24881ed03b215bc20981d7204a23140f988ae83db22cc0f688c4a10322cc0f488ae905f226c417483b915220ea83fc08703c202e283ec26b05ae0d1c147507b8a8e41ce4589073116541e645f88c90f16233283bc26f0bd920b6416832ca0db1b843794fc18d1219fc3398fc0a0d71b848014933925624cc3c68924a00b1b84802502b8d621d2a44cc899205524be836879f0f1224ba44cd06b113120ce0c18cb48fa31f44419432d862e0cb283ac6e30e0a1dca839c1e5117d416e2a3821520b541c618e83d506e21b4c19e505b8112021c82d489591522252488d0710f2e1e4c4885071925a1e8448a456d811215b40ec506f997a338c0b28caa9133245c3d189289093212444d8898a0db24843c3892886830c741a0506b8f121e2c487440181120c7c20050698e0a1d226d7c31d06e20cf244bc1611b5d20b6416889683b7076c4938797121d076e3ca87a3122907660ec835703b5419e0fb90658fba418e44f880e9bdf36bc0b78dee911b399468e81611d711006200838e90fb223443e50618dc21b341bb86f28ffb20b43fe505f8b7617b282ec847105b228c41648358e221dda3e9c7d3106a0d0a82dc3db036d416638286baa0af1b5c19f47ff822a0d823e7c7cf0ffd27ae18f89eaa0ab0c7c37187110d75414e18e833a867f0c7419f4ec59d8a3c2c1558cda9fd30ab477f4a798dfe0e1e18c838693d71c447f449e78f3a24c216dc7050ee90b6616c835505b514064f5850113cd1fe644487f894ef148c0aa4751839e07340ac831f07221a9c1b04339863a0ce23a6c7510d3e1d32505ca0b14ee0e9453c49f38dce042c26084ea93e327cc4f883b1139d414637086c9204d413e367874f209b1abc2ec504b863e0e3a822c6e120894126368874ea03f1b8480f444f8dca09c42e085ea827b1a7c35884dc826b04f41a581348897113c1a3844aa08f1ce43e6854b208b0e0436586f6a0872ba458687a1162141065768b1d0f0a2c7a81fc1a109ae153281ec1a5008e026281dc0870086026204dc087057e011404d503986f20a5481bc355089140d602181ab013140ce1be86f8a063011c22d502d8dc240b2817c087008e026a816c3810df140ae49989250f22244a14bc29706ae1de2814c2b101350a5e37184eb0d621dca148c29106920a5a813c3810ded409608381050ae6408e24a802aa0430e0c37c501f87061bda80ec2730b7617aa80dc6c90de1406601b829d011e405e17990158fba227c4115013810e026a808c53b201f1f84436c88910d9403609580f4903f21e440f500b8a4a1aea804c2d10149401e29484989fdb00dc7f6808f8102023a802c38120071b1c37a40a581060292800c37f051d213644e884c9fff19a43104ffd850e01e27fdc05701493fe63ed8ff7913a1f9a7fac12906c13fce44e88009fe3200c44f87e89fdf220c43c87e29fdb08dc40dc7df1126206a7f5c6e504de0d827f4c40d072d0946120825100553f9e1bf810b09da3f8409c84af1fcb0174236420f86f6083c09b4fe384de17aa7f0c10b09d5092e1b1839b085108f611e824b0055) (q (ReplayFast.packedGroup 6 0x17143bb4e9d8cf63ef2660ce15198232bc0b28cfe9c2b38540b0817b1c95385674e816f1c2942de1528cdc8fbb227c3ee50b5854a3c6a859c5030a7942c6387838ea1571c943114e1985922aea65ac40521560772654cca902f2058c0be8cb4995338640c2817119513866662816d1c3142b64d789a70f1226aa1c9c31f072542ae1a58446a14b107417a4829908620a2851c4c10d75427e0218191018a03f284dc02304b928d627e8a34a12f058c6594915922a126c2538d64a127058c0ba8db28fb322243ec50918a72423e4888858a11311ec7bf48819102227c42c47f5913e1fd2843c357088d420e26a84cf1c85420626b9072a0ff013422d507b8fc2244c0fe50738096117a82ec4cf1fd5416e3739088a04b047406c50038a1a07d23fbc8930fed0e4618f83909003200444e880c871314741c448179086205a7f5ce4309313e7637390869c87185430986ba9b9b10740fc4d838342135c2a94d75894212746c149e7926a3e442548f8a926b127c24e8f9c9263022424c4929810e40f2464c5ab119124963b88576923b1d9c32d491b8e160e4248ac9151e41121e2438483212d246613e85c9046d210644488408fcb210c3f249178b52147481f49158942358a489c8891025244644f8868921b05c42c9853a89db1b9c27648f38a3a1d9c47948f58a3a23ce2d3857691e305f429d48ef8112031453b48ed805e023a474c485117515ee37386e30af5234637386e30ae11ade1a886b70bd5233e0d38222919b05843d980c12119201e444880691971a3c32d48c98ece15da461c04100f5230639787370d7522fe16b865e917b09f480c48bb9106023a45cc53d115f1714265845c91530abc18648a78e4a0ab40c286231fde024244cc70310dd10d621a844306c1225619183210055220e7f78622906b164c2d08eb6904f21e441347e78fae1f9c2c385931f8d1f9e3eb8fb10afe3ee23ebc5890b3e16547d447d59fd60d84236846f04d21244257802b098e13aa3dbc04b09ae11623d9c081006a05cc04647ab80f201dc1bf81368eef010422d4729806a024c7f786208e0721e44414651809a11722bcc37f027515d62bc848d0ae91936328864d09311be608684ea8def1b8c2068834871f1b8c3bb433b863e0f2419e833b071e012412186f5818a00aa075c31d01d60dd419e41eb81120c7c0f546c5834e067c26e46bf9222244c498879b125515b626986ba8a0b1b8437b440f8fce22743ea43efa13e076c4f38924878b0d2c1a381de871316a42a741f18b8a117a0f6c7e5108621820f5c40b071d079e44987d683c7120478441b383d641fc46581e3036607841ed81ed0895078e0f1907f036607841c481e703db07c40d981e10f5a07b43d9438983e207ac24a86f511cd07c683f81eb1196078c83f81b303c21eec0f3d0911165078e83f81b303d6078400c80251aea0e240f881e703c60f1446588c5115e169c2a1837b089611341ea835701fa04da1c4cd7520fe06cc0f5838903c207b446583db0f5a112a1c4d07f036607ac82d88ca83e341fc45841ed892a12442bb83890ae106ce0f581e1092a022424881ed03660764857840f0ae21b9c0f88915124e24d43c88f0f0f8e1bdc36584ff12390f3e44a88a683e7227c44041f183da07840d990af081e15b4044849503b212442b8811103ae102c1f78555079e14140f8850b122507c60d98495011207840ec81ed0922103c2b88111215e07c40f986bf0a16234235fc1370a16239407684ff12351416487890d124a24a438186db0a2214143af88cf1232229c09b80f11152423c48543cf83da07840d990af081e15b47878491079e125c3da865b0d7e1be446288cd117219042d08f668d7f078404380b9118d15b63be906b1131103e0f08087017207ac465840f036602240f081d90ad642bc0f6856d1e1e1edc4648729115d15b63be906b20f1103e0f688cd03660784044810703ae102c45e87030dba07ac46583ef06b207642aa90af026e103c787875f0b4e229c1e288a911622114849440f8efa0f4c83c43cf8112103a0d9c1ed03d606cc1e7856d0d8a24522b6cf0f03d6078424a84910ada35d42bd86bf0df2233235fc1e10f161be4373908111920f4c465456d83c223d4479878b11e21b841e9856c879f06cc78781ed092a12442bb8d7511de23b43c888f4836707b424a8491036615dc3d941b383c2021c85887ab0efa07ac0f08089010e02e43d98e4320e6232c2d383f3036606dc1e787b701a203b40758399117a232446088bb06da1afc12588b7a0ba0cb23d5c1e10adb021c05c908083db07ac0f0808703da15b405c88cb0f561b120f6d07f03d91be604380b88d8b078404380b920f616da1e9c38320050e2604484050222075a0f6d083117d07ae1c481e1010e02e446281ed07a607ac45743d38f661be40f6838903c21b141e947b383c202240ec90a283d7021c0f080b9011207ac721840503ae044427b88c28d8b0dec36280ed026d1be604381e101720e2438c849511621bd62a783c48d8b009c00c801f0922042c81243d38712021c0f080b9118a1c6424a854b118214cc2d08f5e83db0e2404381e10172231445f879d210607b40f981f1215e22bc4588107215604da1c4c1e1010e1b1485886f907121b140f086f50f6616dc225808711d202e445883d3035a151445d88c101aa) (ReplayFast.packedGroup 6 0x420407b80fd0dae04bc82951a3822213ba7ffc6091ffd44167f99104a3431b3c2ec519f86ea0cf28cec4c709d944ce2c29132a33706548ccc0c502b1465e24c81590e260e42264c0c709c61322123c247005520fe0e0851b11351a6e41f869aa32b070428d8144a3270134296852b21da117a8c8c2b304b5463e8ac8498a31b14640df8145231720040fb511f8a3206fc88f8144a31302fc06c51878046097a812c4cd204946160e3858b230745dc8c0c1f722ff244c3f6517d807e01dc03d8287017145ee0308360a2ef12ac8bb4487837e121c0515179818203628bbc1c7014545d602b84a7037e05848b9c0a31ff2023226cc73f09b215428b8c60d200f0224803516f895e1262439c55102b2102c4395151a2a21aea8b6c5d5210145ae2c18536a2d300ec0558098a2cf0afc022809ea2cb183486751638ff21f82402c7f71009458614e808ea2bf0724448515d89560724053423f8112031407a823f0055224e07a86d901ed1f563ea8892a2b716b42a751598c22455e30786baa2ab1b6482951538dae0d02207d0ff081e01a28a6c4ab2299454606384c881ff00a412e40f981fe006c07c514f8a561aea88ec167223945360e480a2a29721d42b151498fba024a893c041224d451e44f8074a28b1ce431951438baa1dda3eac68d09621834058805d0082449c22c807908d604c409489f30faa1dc416a865a912702c402e8041224e1ddc22c80790256172c14285eb112545063f487dd012102be05782b9205d44fe02685d508bd44f689a82c28ef71f343e587050ef544ee20687110ef521f62dd85ea868721f41a15135809a44d289cc4c109d544de306868d0c6943fe25690fea26b175422d41498a320522899c5170a713fd60988ff4a227145c88951318fca0232449c89308dd44be2e886390da2117a896c6d10e9544ae02180fca25301141588096a24f017403b51258ece15c2891c0c102d60512890cff70145447e40387ed014544760608144a2371c643125119903208da88bc71d0cfe189a88ac02100ed444e2bf8538a00f12cc803511188b2443e36a85d8a21b0174015510b8e3a19fc311510981ee1b5c12a837520a5441e08b80d8a20b219c29c5103a18601d2880c047013143fe0289008a1fb05bc04850fb8312435a41ec42b107a211a87cc65f0aea176c26f8328a1ef089c01550f5888a1a3c18950f3830200d404950f18c4643be244853a9fcf06247f350ed8b9e175c35d50eb8a522222874c7670f91439e094889ea1cb133429c50e3913e01f2199c04906654386020805d00f1436e7f9851921b6051286fc837115943767f985190292436e00a8838a1b314640608148a1af03140aa50b7805e023284ec51b1121423602880a2825b0a944764125824a04b41b05077896211aa814c05101493f9e06280f693cf147c29085cf0d7524d6047800101492496388840d0721246e1688ffa91e707243b088cd801a028a464c60905a21922451c5a90a3a12cc2bb489f850a0a2c1b0489d80a21f6c7fb80a48ea302243a8489b810a2332394c0810e51224e2608fe6912300d4846488f854642da444c4b31191221e25989248ec3021484e42978dc60a5a377c0872051177e36f85de8bc31b7c2f046db8db61bba3afc6dd0ebd1d7636e87608eb71b743ad44658dba1d72194c45108c9050e0428142829302140a44147810a051a0a2c0850289029e04180a6862f0c5c194432b862e0caa050c083014102a604180a88147020c051424b87e2092a046c081011902460408090812702040494873863e246a429c9e7093624d2425c4b311e520fe425883e9087226c4294837913620da3f8c8430fe1214644f88509033227c40c483d914620f2404c8a3101112fe44484be90cb224c4324839913a20e2431c89d110d215644e88728d37224434d4853911e1a6a25fc863097d122e42a848a90a3214c245483990a2122a1a1c839068520de41b83429ff7129c0418ffa87a71b841e9505f8dca41da37cc4c70df10b6e37182daa0671b9482f4a77811229da810c6e12041406e370901aa04f1b84819501d8dc2409a7f1c6e52039055e044815682a702240a94159811205620adc08902b51dce3718772872f0c7c1cb4395863e0e523bdc6e30ef51dd6371877482ab02240aa409d810e027204fc087013d025e04380968de31b8437847798dc61de2067c323019d0cf618e833c8bdb1b942f645e98dca17a27f0c6e51fc517ae37285ea84570c841154099810e026235bc6e71fc113a637384e889d71b9c27544ef8dce13ba356c6ad0d6d40d6043903490ef222443b508d8102059c060908d0125435605890d380ba3ff601f8ffc86670d84096833301e9434602684d50bae117a867c4b1093142ee29090baa19b1bb44de50cb85160a140e790c9839a0d82863c0b100ba4316095803d00ed222e246854c90f321e444550c182564302861c05921853b1e0558ec6a187016c1b050c1a18203da81ec087015e40f2860c02100e93b1e04381a50076026203fc2ab1d8d01f603e801700fd42fe3678748a17b1c9429d42638242165c0fe425b84c6007412d50bb8a3e1aea4f3c9e7094612947db50979132189270bc6810d0e3e82409c81302f2425a409ccc302da385a401c89f10051f663ec8812a0c7418c0b8817d1c2d418e75581631cb121a68318868a173))) (q (q (ReplayFast.packedGroup 6 0x4b7636692dca5b74b6c0a2483780a6015441b41ff83fe084c2bb52dd86ee1412420c8410fc14b6e24180a2a5b31a4439d8636a5af102482552d5a2c6024a969c161037e234a968c7450c6d1e9e3d3906aa02b0bd480a8092a59f06640ec52cd85ee405404852cb8d96407a964c27305b94b1e3b581d50aed4b161ab84ea9fe34084816807c8fe31fc42b140a983921d847f880a8a587161c25e52c1814e478c17a52bf82f6024295ec03f065e0a2412c436985e60da417a52bb8536429295cc1af254d4ade0cc809ea56b0a840c28090a2c300dc8b047438e861aea959c191207549f614d927ca56343fc16892afa3c60bca953c045254d4ab6721920ea557166c25e52a9808a0aec8094263883a05f413152a78576027a19cc37506714a9608e81f68c931924052509ba11e14ea0e1c0530386028a00bc017213519263f788790c914a8e011844f08d921ee2dd85e88fe321ec3f880a2828f14640df8146a5430b4480b8090a53f1fa43ee87f2919f10ec467529d89c228a20e6c199013102860df81f9101e20344018ff7014e0284241800d0289032606481cd02a94a6e1b98338a533068c04b529782fa373294ac33504b14a4e0cf843f07d94a46141822704b14a3e061812701f54a360b781448ba7403c04845cd8ba6173435d528b86621fca944c581250f127425e45df887e10ec34b45b984ca16e42ef528587b21d32941c49f0cce12f2940c09b0426459a93fc8ad0ebd0cde12e825b04520cdc35d527d883a0bda93dc51902ca051293cc17d0b0a145c85e527782f2024a93ac8810c41471628b88551fee16148bb81c7009e4712939c2a5011d49862139260a4e3172c2e890bb0a9549be24282ab0c4149b608587aaa26314ec8988870a4d71b4426e522b886e0c3a8f5c51d0b4e47aa8bdd22b01211d6e37e875a80bf017c8bd51ff833247fa934c3270536284a933c17f02e63a82932c16d11e5498e023845ea4c3168c0fe49cb864e272a92fc46b095e16d292ed18700e9496e020845ea4b30a9c04952578a861b443a3525588261de2928c1af013d476627691d909d503be07780e300551946876865095370ed41dd83a91591285650a839f14260e6c50b439f942a0e7c1d28a9495270ab49284a15942a2a4c1d88a9a9e170a847f48f0aa4930c7c18e9248a4a7069c1f45251854e3b4a54fd251154e2a641cd8a9ea4a3494454d83a7152949461d083b31525493e08381de93f703c44fd410982120414015524d8342135c02580fca2570c74191912aa497069c39e8552a493069c21f873d07cd23ce7f98ff7095623ca8aec47b1eb1452613e832704752a1e8ae8a870fd200148a45247821a00aa8ddc5e308e127fe249848d0dca1b8c32f49fb8db20cfa4fbc9ff237627dc28589faa37714442868b0093ff13d427c84fb13fd334e25080a68153015c25380a895170a9414f82a319a5229636091ba8fa31f4445248a1907622822f9c5f30c02180c545524588ee11ec5fd524389261234920c6e50dc6195291fc16d012148f602480f498df11dc23d848118dd2c5617a91e31ff52a1e8ae8a859fe21d822ffca850bfe180c2fd8a868bff2a1454685ff16292a1630086050bfa2a120f8c703099607c291dc4cd245948e6304849f107148de34084bca46b186441c512180a244843ed41f183e21882465c767119548ce15286690c4548c6060922d0a1a0362917c8cd028948b60c087f32457403c29c52298a2e1274428522782c20a9404852218fba3fdc910808c84d701dc03c826b200146d601d91b4813b06bc15a809c9107220c049431188760c42912c18f14ed15ce29481d10ae5488e7fa9146a24714648915113899a444a198c1ed097904be097833101e9451e0589146a443000405147f3806a060404644878236057c06080d90fe63fdc7f98486813300ec04c521fa11e12f290ec7790ee60d1c34f906ca43714a40ab47098e0e1c2424c521987fa119290bc0170046098222ed051208a117280ec7cb0f921b1c80e51e9806e17248f4521587ea10aa909c3f3085548463068636a41f1474906c4b30931482e01b82ab011d4826000808ca40f17247f652058562027a901c6070e3218da377c0450ddd102e20590d690e721cc0aa5201831e47fe291854ca3fb169c89251fb808606ac04f456d89b615b28fcc02f23ef05ec04651f58a460562892c4b3224947ce0c481d121ad455e31d86350e0e455a8f8c54b0c1f184430784d5099e1aea8f7c445062947b63f88860a3d71ce42a551918baa46428f4c6211fde023a8f3c035011d479617980a723c73fdc41051e18b7e16ec015846f08da12bc37c51df904e0bda8eec5a70a9d476e25789f2a3b312bc23651d79fee47228eac02100f5474e29481dca25302b489451d184aa03e28e7c60d0cb544260239108a39b149c29291aca397149c24c51c980ae129c0515109818a427c884809ea34f04848d351c78b7609c4122822aa38b158c26f846aa38712c47f551c185a2029a804c4ad201146fe0cc8098a37b1c742ce853ea3770d9c36d51b98a9e153436887070d7546de06091948817102c0ac51b5815a0ae480951b3898213728d8c1c70b0a460a8d7c52d0a5646b62e585d10d7546ae89991770fe221c2243c051090d452e401914aa35306fc84651a780a246122e0c2710b8208aa8d2c03d09ae) (ReplayFast.packedGroup 6 0xf405890c0a7df058473353ed818a06260c480f49c3b3aec0b78e1c87970f2c07e4a838e8a18e253dca8115061e3c53d53eb880e196a12bc2571e254f9e16993e6a76b0c8c9da50d78326435a18ac43d06294fa618e832104b14f9e16a836081ff0abc0cd80ff14ed4196832808ca7cb10f418750ad8ea642b43c58791136d4f8e0c2816d1cb14f861558ed4915310ec454538d8e3a4e32202c4050fc5467e36b919ea7bf21b429e4ffd80ba11ba5a1c0b11ff92d065a18b4106c111c602f84e708e1199630486650c3d4f763718656a7b735140b38d36a7370cd49cd53d98052007407e53d7891214da9cdd39b25294f4e332860927a543060d090c0a7ab47cc72c53d38e3e05fc441538d8cca4e329e8c17f01254f0e21d93c2a79f1b8437187caa79b088c0838220a7971c649e4c7530f914f1e30486670c454f1630486670c41440e7fa9102a7870abc18a53c18dba1b7c32253678a46066c2a7528f866a4d9a093c4e90d461304093928f033e414a9dfc16103ed4c0e2c29302a77b063c9b153bb887e063410f53b983021c74441509d9c063ecc84e8e5c9d3b19a474e53b7845200aa9dac31d01f54ece1978360a763148c0ad519582c2465291ad2350a75405e80b9272a753127c9d44ee7853a3b9a707ce0f02ce39c27ebc49d1fad4ebe34493ad8d0e3f72769c29d1da54a660229298a75716a428e8886a753182432348999132189a94cc2bb25314e9e37386e30ae94e9615187250c4d4e8e39281710a754e863d682da80eb00fc0988074a73f1c949b9539d89821adc07a539b805248f29ccc609094a20e29b5c11d26d520964898824a72f101c3bc53958bce11c29c9c2a31d054e461ef80f8a71f08a42e151dd8a3a47729c6c6090c454e2e151872521e305f487853898eda1c5a8ccc19123314e1e28b930e880b1c0c31343d7880a0f5c2235385863a0c8412f53838b363da29c0c00524f54dfe0d782c4812f06a404b4127807a049c06180f6a6fb0a24141836082b3064c0ac50a5854642929bdc6790cce3dda9bcc6790cfa3de29bbc6750d0e3f6a9bac1631b9942ae15190aaa6df14649b7537383fa21a429f5369a6d2189a9b8c01301b94dbe0b28538a6db06642918550a6d705d40fe45638382146c2b1536985ee07cc411442f885e23043e25367818a064c91e536583324d8e2918156a68314a49a051b9a37212629b0c405088d49d693a9286a337148c8cd535f8b3a385621081f884af05e40bf8dbc848f095c12340ff803603fa44bc17902e6225a654c08b195238529aec51902de14ea9adc43b07d94d662498636a6af0adc3a2863a9d7f16042cc8ebea6ab3ae40c08dbea6a71b942385351856e4b429a7c17b22654d3631984930a954d2e191831f02b13f1e2c785a51f8d4b5696a80dc80eb0a2403a5349818a064c024833501f9453e296914ea50f163c9435347892618e29a2c85925114d0e198808ca68303140ad533f8dae414a99ec3e5031a0e5a99dc5b50a9d4ce6373811106c14cde3a281a707114bc608381368c7f121431f50e38162438a8a4c0392291478635491e0a23f059488f423f809208fa8c6c1652319437604290dca1b7021486d508ba0ea4bc249ac4a112692a6e0b7908a873f2a6c1cf515f8a36457a8f4c2ab23d144268849262919319a446448a78102229a0a3c165028d4b1e2d592c6a4ef00bc93b44878062121a91fc2ad247d3c2e1cc8f0a9fd30a947f4412f807a04ba03fc2ad00fd12fe22984bea51f00f494752ed86ce4bb2948c03f25211bf61fa86fc8b7317c42dc51bb896246ea925c5ad249543ae0e890eaa1b305ac86c52eb87aa4baa99ac04708b127ee1ba89fa8df31b9c37c46c98d921bca999c48f0c6d271e3ab89af938a26bc3cb89c6a66302c421d8314a65f148c867532d8a46063c2a75085840e489216ec40305b9190e3a293168c8319042b2463f8a2e160431f8643251242142b2532380924c8a18dc03d018a43140958189016201ec07a8373047e0a3a18cc03d02563f9a0a4c31b06320522995c1cf08620882994c5bb1fc14c9e28e85a90a994a560249294a64b166425e5323866a43dc092923c90231fdc4085321815a1bba98fc0ad205d4c762cd8538a637011c04f48ef832a23ba98cc52123594c5e291819b0aa1439e0c6838b039e054a871d0e300ee439c03c50e380b601647fa90e2a62b0744294818d02a94c4e28b922ca623003440787f501b14c3e2c584e10946158a986c38320d94c2e95581ed257d4c262d092a4a60f168425e530580a245da981c5170a7546de0af91b6a6030afc31c517982be45e297fc6cb0de13fae24486208a83133c2a08feaa3e714a48f952fd8956471297dc04108b11fc60e384ab0b0a145c3f852f98956028a97bc043013d4bd626084e8a3070a74049465d838e460a32bc65d091e195a87bc06121ed4bce0858136a5e31de437b840707d133066548cc091431c9c4508386907720ec41552ef8112412c1ca83470d3e1412976c6c106554bae1b892e98da6414a973c7b906fa41aa972c2ab1d954b8e0d38932a5c31b1c37852d781124b5a3afc67919ed104620887788dfb1e1437e875ea28f074c0ea9146a243128489090b6a51b05940504649895a192240dc81b0471422e28c928d21160242499c73d0a9d24be4978932a5bf0dcc36b824f067d)) (q (ReplayFast.packedGroup 6 0x18640519177037a06d45cf805d09151ae618f832317462f946144619809e504c0448b9089170224a0941b5972e2f946014097891606d404b86190d72054c59546b98d722caa30cc48b036a025c30c81530d73064435286b909ba4cd2403c03927d11866043803b221a5172245c1b5012e51245c841b5812e128418f8b4d168e02240a9815d036a466c5e38b49101a4c220dac08916da2d840da8ff70942215c955867916d106d62508b24812f12840df9245012e2d840b285191802513204bc34f06a604fc0eb81bf0942020c5c6809702be03040da859b0a32447c93d8011100e3fcc42e848b10ce186495548b5807644320dac15f01a206fc09f8487167a02b44a2942d0369025e5c68087037e128435986a506420c7c18e832317ee02b401d88b512ba256c015804f01461fa47fb885718122e2404b874f12ca2fc2604c9110942020c2cd81650a324aac42886198c3214ea5fbcc0917122fdc5944c09837e1284021847d167a166c0b285191802203443381f70a72045c26593b497ef12840df908d1fee215c3f4891100a2020c2cd81650a32447c955853b002a18644284b8d837e308c6048b8d17ee02b423e8b4497ef010c35986a5063e0c744ae895b012e2fdc3a78965874e2592604c08709420304243911f168a015c01d910d181149161a78353027e075c9228b7e890f50ac2435245868a0d4c18e8323248a4c0c9a080ad1706010ca285341a06a2e0a981c1bf063a4c0c4ad86ef177a0c9c5e65303815a510a922c1af23a70ad498d4c2189ae44aa60fc85725052dfe1a7835306a20d145a84b65a89e2cd41a8834f068a0d4ca2a8b6516fe2d425e3cff716492dfea2c8b7f02c206fc5e38c210532307c0484c21837e058440e8bbd006e023460fc7e112264c249224bc782c206fc8908b3096ff51642508bc716fd30067fb8ff311992f1e0008005005a00dc88f8bc70566515a5bfc4a102c202343ed8ff71fe6233423d8c2096cb515459a944f18024d048e98b4716ca2e425bec4cb25f52d963d987dd10b21f844368173037a034418f832302a6056c0dd8529056e2d945be8b7f26064d2c9444b658a2a05cc25081c7183e166ca13934b0a752d1e0de831f06462d1c5a681c702b614a45b251d39802474c5a38b4d16c212840448b2502ee517a9a5c7190cc24d62592d08d01462c940279412a3a730040b9945a82a70d3c1a9831f0646054c8e9934aa6832cd4a27945518020c7c1918b9f01124f14291815d02b606f49a08b4728b71ecca2d87e0a6830d3c1a8834506a64d045a8545f8fda516e4899308a68312843d991210fb63fdc051804f28262cc2906c60d2419300660092458f6e2e0a600d4591706510c6008b4d0112511c9228b68980330049a051d7a3ae1f6a9a0d41301122e7e23d8b9e9803128402e8c0128b61f6c7fb934128bb11cc5cb4c0188e630029a0c05d009e0c7c0519177037a4d049228c26a8b705ec95f808d053200dc40e8473177d516623d8b80a8af0c8418e85d504c1515659a91b528870d441a7834506a611f423d8b40967f45dc0519443167d2e7618f8323173a2f9460f545388fe2eeaa28c1ab2881513e23d8bba903b0a1c40e544d8b36203443381f70a0e14e2595c47d1655512e025802aa21b0c84191910ca89306649e2544786420c8c01e910ca25706ac895544586c6092e1cd88b70495510e0de8be58a52056a5d6c19b27892cd65d681b317ca11f459a4be5a82601742398be4932b267c4ca839b134d510609d80f4a87f0b0404f543d8182447a9e2c52326953fbe155920b1fde4f12a1dc0092471002e00580112471446e2e2911b0a9550e640681f682b303141c68158a83705f4a0d543788f63472a1ad1390aa150ce2408d14a86329dc0cd8f12a85f3ec42c28fb8a85b0ad4817447988f2310aa15c4cb266950a62308c6ea84f166c94553198a3e4c62a12d0bb0b4e152c3e484cf0eca1aeaa11c6910b6d50860628158a83f1c74332433993920ce4509541d8306506e392853e96031bb42708b00a1bf4564541441b8836437aa0cc47b180d452e23d8fa2a23b146c8a5911ca82f11dc7de5415830243cc5a9cb530fc1504e0208894a8233e6c23d8f8a9d4f11ec753540f88f6394a92cc03724b1503602090e2a81711cc7dd54098dda2c22a03c473280b11dc68a5403a1b6219aa00c4731a114ffe23b8d04a7fb132c92d47298b921ca29fdc03902ea0c9c06b53f989c22bfa9fbc10b09dd4fd63ee8859260d4fa61938238903705fc193881b0125444e44093c4812f0ad404b4b5390da444a5a8cb5316a20d8240ec03f27d11fe63fc881c998f166c2c08cc6a7df34040b18cc89c97059c725536782f64fba933d3f503024fda815c6a3205537be22285ad044536d66f7816d030a36d27e3c74526cd1ca615586090cc61ca23a1c7350e853e0e2cd8fc68b3b16747d44a1d87662872549c331011d01fe03f8a928c5318a42a544d1878a0872063c4d1018e03da5d3cba702f62f1a1eec3dd01f52a4e5498f1a9be3499c6e081791be123360df88cd24f53a867508179030a3aea750cea102f63e0a9abc1a708760adc3a283ed26ae4b7c99842df86920b7a9fbc17f1f054fd66f881851c1945460b788f285bf0d1c16f47518ea2055226cc4d90aa21cc48a853f3838235129f8c4930aa1367e24f8d9ea183) (ReplayFast.packedGroup 6 0x2bcc8208b2117512bce3c3878f0f022bca591c79b16452c863d0878b16412ea63c3877f15dd2c863cb8b20974f4abc0524ba38b164a925cfc17723612d4e3f9818116a52e769a7817b235621c400087e523ed05662968158972f1ddc02e91e114e5136685d84d89003070430c8801236d2e4e08e8b9182e6419c3d94195808203140ca84d7234a0f2e1e59316971f066415c931a971b1ce48ad485d838e160428b853910ce21c44368ff7102e217405381f905d64a220c5c18b22d12e2e2e292629713498c98d86310aa12e069ac854e96e301742dd846c96db01043bb84590daa16f42ec448f8c22123c02e92fb127213042354b658a5202248b74b61858249425a6c8031fee23325a4cff720112d1e2578b4580ba11b499480789683209c17a4b3f835240ea59ec6090cd242aa59bc1d124492cd62cf84bc965b407c3e34b2b8b5643a2594c087266a2c9e841920e964b166c34092ab10b224440f9938a94e71ddc88792fa946346b43194a278cea127c25e4a25832e4a9a50ac1bf2391282e04887e30fc21c0c4368625a1de18921e5c1ad018a0f2c8cd49a589ae43024cec03d21c5049e09384ee93271b2c8d9496b869217aa1cfca15073e25ac512839d144d25ae1d783a314611e964b587a515ca1e3c588496f854e3bfa3d2c78d0f4a2bd24b5c7a10f3e1e1c574496580920cd4130495d99fe32740b58cae927b42b44dd4939a35a1dda49ac51d224a416c42548eb91d64d5466448eb91d634740b98e0a91d705dc0bd8ca4916700fc8c3807a833b06748b448ad82de0232450c16d112b0a8404944c7898e04340674045808a48123a7c05125f117c6365906c828b200c0a24189807a0c74191812b03110fde01e900c869f1834907432188f62f620adc29928ae01b65e5829d1779019e2c09312805b01b41a8834f068a0d4c5a89459005a019c5ee868109422ea49fa802d1752019c5ee82a5011e489c000800902b62e42118c85910ae1f747fb8934812f20bc456406780da00b4170831d06421d3c44a893900ce025c3f1882701720fdc179898912de25ec31682bd0d5a26144c382310be22f221fbcbe105a22dc218fc51d0931025e475874f0642513c01682e101224584459815d02c22eb404b82bd171d019e016806d0c2e1d3c1cc88951272019c3be873b0d160b8418f831d017226844cb8989137e0fdc37f86c31141019e3a7802d05c20d3c1a2831f063a113449e874507ce05745f1832111d602443ee88590fc2244c3f188271272513c036802d05c2169421384bd05ee07f42508279022e019c05c807d164d24f623d944f127222cc3ee8859127a12845c0493d897a4aac2d28c24927300b43438bd880e301c4037802a916723ac3a78321116600b2475c06d16fd22ce170809122c205745d382bd012d225601682e106a20d3c16b481d8d0e22f23a7c02d00da0b8489e802d00da0c84a2782e1069e0d142238bcd083a02e44b8432180da00b41908b7f05422f32190c06d06a20d3c1a2835316a200b414e8bbd0267013415e945681ab17541614097869e0d1418f831d07c60fac39d844c80db00b41708351068a0c8418e8097008e035409992a9057609640368294826723ac099461982be4c22099cbbd01aa18640998ba88c33011c1a28353063a0c8c0d49440826700b41708133051b02ec880413386a60d14099802d06a20b841468619012a2cc413d81211271186601682e1205e02ec06a931b0352065c0239251012e013c09f8ba917062f5c5c88bcf16e2030424d911e81ab035444a80d5166e11fc5fa40d5916600b430c82e1069e0d1422380470d661a941a9831d083a23ac4b2902f2202264c4ae8299058a1d3c2a48c2108be2694099824d127a207406a8b2905022e2a4b2c8eb005a0b8405d495d863e0c744adc993133a0e9c4d648eb827e2f3c23a8bd8916b478c85248b3857e00b430c82e1069e0d142238351177a2f3414d841d051e2f6413e881c912b04fc5f7847517e9207618f831d14e6282c04a896a8d730ecc1d08aca857f011c15f94568c33514c596813f176611d45dd41b5891214f2016cb35289e2d940168b70827f021c45a4097810e011c44a402d8942025c01681bf02c2448409f8619036a1ecc0468b29000200143db911f1679186614c881d177a0aac5ee448b90b2488442b413f812e00b40b08091036a12840df87db1fee028c027834f06a604fc0eb80910fc2244c2d081f7022e0104a0988c300ee0bf447541b5805a06fc04b81610fb612847fb80a3009e1f844899121069e0d4c09f81d701160c8419180b5116600ac984804b165100b6239802c82b71284041831f0646054c0ae80910fb61f843ee8ff710da21640519177037a122c0ad895d173900b60168b2b005a025c2508083063e054c0ae81b50fb61f843ee8ff7122621b442c86190d72256c0088965037a2c9459e919b26122ca2592c4a106a20d3c1a28353255619e45a04965863e0c8c245815b167a257628a859b246a4aaa4adc31f06462cfa35cc31f064601448909177037a11fc0ad8529184d18665a28051224245dc0de86b8836b05743d990b701222ca45a28193055a2cda016c097036a1f6c30c808902a605740468091005a00dc14c910d103a2efa30ccba324162e3c40e82af05322e4c0bc809089170c7c19193b0836b3fdc250831f0646)))) (q (q (q (ReplayFast.packedGroup 6 0x21fe1528fff10fe22147fb87e5201200049394b4780822d1a8d9c29f1dfd46967258cbc9d83424491b4145828a1fa2758ceb11cf311ec7604b01854a3a3414e91351cf1179e3378281256111b62c48b00844b08947f6406180c2179c23647018fc61c0c38051a3821204da8cec43d0f89466e306868d26a1150626a8540a32f198c8f449659272134c97d4639a27e175426d84d312ca456411486390e661aea8c7c60d0b6216dc48ec4b30d1624728c6c1e52425462e1be906ca163101c85851878d860ecc19546cd8d964c32134c04104d2230a2b8c5270ae10dde3668377067d044e0899246a30b13048ec414f898a039c0a780cea2f3442483a8636a2cf459c2ea913f0c1e15249804b8b89962e2a8b7d02f26fe44025c0c2c1035e1d145c0516381ee03ec19a81b6a2b7128424f8c96975311145954b498182463257bc21115dd2276376867709c22c0a431caf317522bda41bc89d11d91c0685c8ffe8abb0b442568ba687eb0f84111400b893e182443f8863278222144148ff705a2232480480a705ea0da41fa800b0aba20dc380927e87ef015c5a4431d863a0c8c1fb4b6988f62da2860c32117a5268e85c86209337266c1cd89a29103220491b4e95858a2ee60d191008fa7167c78743fb87f6040c3e94a118ba2430203cc05b00f118063008a110c06293a300c6050c02283a226ce9517723a4a142c355050a1132837c529284128f651e906ea27b013422c4a3d82f605bc7094533947a29142998a509d8b0a9478246ab8d561372113c03f044d333e762829f199d38769b38e1c949b00d45264e4b9d1a0aac73c4017850e005a29ac535158d386e0df848a9947148c28f80ce993300ec9284bc997923b12113c283044d22364468c99196e05ec70d4c999932223200bc03f002e01e264cc16502de33225f9cc3319ee09fc6684a4d83021fcc8b180de82830fe40a047bb8f76112a506ca0d14992ee62c285811d2120d62c3883497633bfc0c28171195903861ba80e11761257603084b12729089e113825c906720cc4ae8db50302392a4aec83312b90f065dc83c1075a2a725dccabb07522b82409c8131e252c667fe846b0962113a544ca8927de32da544ca891c9a05e470d4a8982da058474f45f98dc21b8c3e145f38bf217cc2fa8605151128362fa8605141917e62f98b190bf22a32526ca110bf22932419cbb9106632640b88ca2906705a44194bb982fe36d25d8c33d0d46033a5a7c2ad0e4a282a136c26d169e2d8c0be8b5884db09b45f98179177109b60bd8185176109a61368268a20b27cc22c47618a321d842c09104a27306fc4799438968f2d1c85b51258c2a1262320c1c70a2e12842cd87e910b221d4053864125554486438881703ed42ce28c90b326b944762ca871d26b918a6307862924c544560e3918526222e8a613c4ab184d3026378901b0d8e18ca00ac4a1037e447c05180150fd23fdc42b8c08a227071c5ec484984922122134c26900554426386877284c3127c33692aa847743b432886bb0db2098211ac03300d1001e11d8007046943e673681c71a95413634f904ca1df16fc115456b8ad6468a874c37d0a09189648881f30c49439680e8312a1b7071c0df8e6a84970db4360824a88cf1be40158467022613ba452c1a9114943068e6918ea083074c0ea937ca02312ac0bd8c26a01b102c8064f79818a439c8084c1f809646b422d4ac9a472307a54cc1c922392a561938f1e9203171447ed113250523e60e38ba291ef04748bc48b788f63de2452c2c125ed0efe4f986f9076b094478543b187620ed41e083bb159d0ed61d88aa7077e2a521d8c3b507720ec454c484986e64ba2416c31d06e60d82214c363116e48521dec78f16250eae1de83ab15910bb6360882d11490b96214884911490b8e47b82e311f20b9447e42e385da0b8c48448f7920e23dc1748900959b0e741db83af15992c86579904116422bc203fc07f19b904ee1a4835b027542de02e8041224e01e44f993291ff92e5e0208b96a15b45dc8f692869e170104636c05d00f507060e08c5584f60a0476841c198da09f462a415f8382057a600cf0b18012bce3a98af292df0a744b7508d8d023a72841c68126ed41ce340937a87af1a049bc420184020f5a82dc089265d3afe2cd8ebea08f064488448c9895a2322205c0c50815132629284c895f307549d5411182222be2086c10d23392ed60168bb4982b0c8460a503b896643e2808c19f2645403604491969dcf4f3c8234337a70a0cda769c7e90fba4582705c59722f534765a2877699ff164c8724c29810e01041588b96984f47143f887db2411309636a84dc91df24942ba42078a46012c26b88ef207e081c7f340118956020c7fb8839002245da0afd1b70b1e057c08d918a9847199c9d44c2188a24e62601c16f095a06fc86d87db23ee0004002911e919712cc46541f1a2f607c43f14c019fd23c6a5a6c859169a215a5fbc6b50bb12fd614f823697e3057429f4427884e3c7a5f7c60924652f963378be385a222f25f0c6b50d4213725eed01b25fe41ca5ecc4ad238118ae31591a095f315ac89c49f593ea144457c4bcf854a3b9a5e6c01b22292f261528ed2978f04ac0cf821c977b060480890f2977700dc0474bb38036008403c401d8046007403c4bad83021ca25d4cb2120822c8e5908b2295e7) (ReplayFast.packedGroup 6 0x5dc81249358b4e24d25a6c2ad27a52ad60be935e943b0a6c8a44a178392384a201c40327d522fe1a490368f4f0d8c8c3477586620242388c51918410b961b182e48b7b1b941ac835d0dc622fa206c59b16991016398863687bb1a1c33a8fde8763004c0078ff31fee2ad2129c5272249090e1218253005507a608181e902450ce602085250eee309422c42db82560b6c2d48e4c86470f7478f83b1142e287419c42db864604ac0948131008216f425784b30eee1164726810d0b8a13542628ec7019e063c0e893bd07124e9c2ba871120aa1c643d3840d0eea43b48d685bb21c60b6c9d0877d23d2088403985f31da239942028f6316cf11cc7ac44059d8e0a6c2028b671a2a324c694800b1a4d10167358bbb211a1012735d40b1f41399678d8eff1a0235fc43f8f868b7b0c8c012812b025201043bb84591c9a1354262851d0932033c46885bd031e46e2726c0410eee116436a8e0f898a13726f7c17f24b13736044852322c933fe28c816b19fd2b060c681d124352af68bf8dcc956b06fc96d433d86920cf494848b78d0622da559cabd15822ad43c38ab29a9b3c7c1508f0e95831e343cf8ac0957b2ae455e87891561351e906845a889f113c43e825e85f70c0417d807c8bdb017413a85ec999f19a4152855d05a2000480b4aad83e624442cc871d27ae442a287c0ed041d002e334800b278d140628085030a1e2ab23d4c34706920d141a6834b24450b6e3d482da993b3b441598fba98970d2443e48498a92412209cc37f021201c409c444787be2122124c24925350f461bc82fb088d0dc61b883d1088d1b26364863a989314742a746df893a4b0a00cc025003203d22f8c54f0279099e36f826687f70df42f8426784ce0fea5e4c6e504e60d825d2d0a126c1195632a82730cb52e862ea8634973305dc0be8c9c969b12845a684bc972b10740bc92cc965b2a945e48ce8954b2f2466743dd954a0f72440c5991102445a44cc51902e20aa444c853a95271cec19a82bd2525279e15e863a938f420481f90d113cd26be15e90de8c730af431c49a389422a4a49ec49d0b1a1a2425e430d96122c2c3cb8ae282cf48cc0b3830d1267312c23d8c488d2716b4499430d861a059c71743c5843e0f14282455388ee3942218ce5107a711dc72e430d82ce05cc70989a301620f4c893843106190f4e0bf81671c56154c0bf816702e6384c73289a317420f4c058843b061a1b8c5d2859f127a1a462a192fa886311cc5cc430d934605cc0b38e13218250340bf816702e6384c7328e2b061a128424e89c715f2351a186c17302ce384c4d1815d01a205fc73290c10d2200d42a98ba1061a11ec707430d861a023c3ee8859086219f433c8e74886312f42cf8e3a861b10c405882990556387c14393c3061a0b54349455382ba05fc0b381731c2639944d190c1172a26bc05885ad0442154c6f784d50712493c2098b2c935f0574068817f02ce05cc7098e651346430434880b1135e0e242398e5700ba434c893924725f61ddc094943509aa42dc8dd85d8935f05740bf816702e6384c73289a3218203443488b95006a35344d74b95887610c45ca940c9a9b059c0b98e13134602c47f849af935e02c42cf8e4d0b523532726c9b9136e1e5c4d34d4d8b3e02c437b8d4d1c9a21643ee808f0532494c7154d4d8cc21a0c35f8d4c9c9b12f4250847b1a9126be0589079135e35362398e5321a62e5a4e3c4a1093e3532348c0b11c9a1d1499b935708760adc56183ed24a61a4489d92dd246a39ac73989c71ce948d605889af174a11d491a49af8dda26bc4e18785135548d63ea8e569c9b2e543ea8e4d08ea3922541c33122c1268e91a8a831cca05cc0b38e13006a05fc0ae89a30b5a49fca0792a508ea3932952c49b1cca05cc0b38e130b5a00d406891e908ea383c735858703d949fe923854f17431cf45d05247a5f6133c26a877700ba010424684950a4211a488691e10d75268e34c89a29a9712742c681ec9347491c6a58681054a49cc93f87e3090a1c0c4d15247808249ec250924724fe39c473b86870dda167c584527f8d020a9493981ed0fc61c0c3bb85c50c4e1c641c4847b0b0e39aa93dd01b25fe117a923c4a10afa491c0f6d27303da48da923c47b1ce1491621f8b2a9507059c0bf8a83174311ec7264a8382ba059c0b98e131cca00d491a933706422a0c14c808f0fba21643bb85cb0ba238cc24e847b174242ec2c38b8d097a1a2473a4a838e8a49149a38a830c762e343068696a48b491404787dd10b2491c23d8ba0a48f4cdc3a283212442153c2a8857d0c1e4b4433084bd094212746a352458baa0a7470f523582ce11ec7224e6582ce0604732818102ce11ec72c523382ce489e2408e34a37342ec8dc44698dce1b942345221a6324d1a90ac71917dd41769398ff920112b0e3469210957f178c9c74aa9a1764172553c34b068e0772552caa9154e1dfc5524aa98f161e1455f43dd95862aa43cb8ac081ef0f7407b43cb8096135c1e5520da39a48321b3c1a9254d0bb61b382ec8c3f122430f516b8a2e1c748b552138da60cf2904c04303224acc8f180baa40b065c8e95203883e0a6c17a4397872e0f9a8f4c51d25c521464888851240614ea8f1c2b9013d471623d8ed0a38314a40aa40eb810e2e5a00bc287002e007403e82590dae03aa8cbc609232d)) (q (ReplayFast.packedGroup 6 0x420426b81a1134a093c07c41d38516093c8aa845e81970b5402080ca822b172c16982d50d1a1834259900b2482009400f93e7235a3fd40e984e50229032e9f391ad2186032c01553618a4a117c93586329bdf3cbca0a8f3094af0d0436c85d124b528761938def08e2295c3ef47f980720c9c50e87f901b9154697a84e90a3e1542922c68b0e7649129afc38d07c9136648b84d8865313841944e158b2238529abc037006a37229aac17119654a76277929ca69f244c5d1534b88e638ba50bc1c7142d4d160b3816d1b6542ce01a93d089b3010409581a1018e135c84084e909b121060b790b287870c9c049884107852e165c38b850d754d068f98e3e910f0754443500b84a6402a99dc8ad23ee384a997c4771ec54c96a148f3288f311cc23c532388ee380a98cc4771f654c4e23984771e65382e0bd8e0aa6230a747654bf397e609f461746f581121bd2986c089235e12620e0c1c11dfd4c069808c772602319c13e8c56a6070a6c765530198aa3d8c13f8ed897e731545f952f9855a3c527bdcf7b1ee94bde33c86671c214ba661f87f318bd485e04480c5218201341578335252a4edc2e7921681ff175407f48a9850e22a294dc6bd0fc221b4156929a835b135c0d6529b8b364a6a971c335033e48f296dc49310994b660c28efe915302c44544e0d82f605cc70641ad855e06b294ac1590ada4d22831c1590ad9279e0959062847704ac94740ff8e8a279a014c523009a0abc0cd80ff14ee055c2e78029019a0e3411d41ada52a06b419a93d8a3771a2c8dd49218b3e2482967c51927454b36267913ea39718448e552c38e7216b422287c90ed25032428c29910a123be99b818f11dd47c639c85ad26b217e48f88636a563133c8d687630f861f24221c4430a0947be80e91ee9f8f16b47e344d98ba2172c26c52af8ede195a954d2210aa105160a291c88fff3fd43ff52a5825e430a188c2b706214a6e0bd8725283647a450552938f6e384293fcda70ce23692928c5230d252a160608a84a0c7418c42581a1018e074c276524f88fa30ca921d22926890e1e1d08386a437166c0bd9342836b1c940da88a6a07713844d9491d8fba47da43ac6892649213e306891c8b330a7401b86890b32268a194c84f10ea0ca2426c0571fee2134052903b23912ab62cc923710b2220455691e98b8a4ff2194c3290ac2176c8f448ef966e16a40e8921b021a23ba85bc5c5216d426e28b858121364a224ccc6ed133148d60d192a69ef719e43368f7a9d2b02ac74a46d78dae498a74ace95205d48ce055809a950b015c542522d856a06a498d52238b3619e430f490d8a321c9448650ab8e4a4f5c85542538966094a30fc61f23fb2e2ca0d461f8e4a187c47851ed86be0d640eb857aa3d31d4c32b51d5900232928ddc60d228902660568098920324043bb46db8532494436d51b98b4223f28d9c41d26d5109e2138f0f08423bfa8c3c7851381329e8c38ca6a333045c46150f18e4a166c9558859122207cc8785187817e00e45dd5167820e4c6a0aac03905360552403c013100d425e3928047266a116c26585c5212e506a8a4d205032e0a32478c72511e140360c880c520194506265936e82ab05d40aa51258966490c46848b592360b4445a401b8036475288fc327099a047406d48f7807223da213c41d084d402e259924120161262623c17d02ca311a888c32711b1442e33e859f13451cce3468732862b0abc18a50bd855e4f92399c2b70e66484281dc1bd059e40ea75ecebf1d792a16542914c90e706640668872a16f181c31050a397c2117a75cc47b1d71001e2e4827d000d3a9e2e4833a90d711cc753480590d61fdc06d4143900a050a843c6e527b941e615a9250a0c714748fe503fa3f6135c0d591d1210136be0c290bc800f189c00383b305ed02d605a894684bb097412d82290db21aea531c0c52895298636c8373067d2966137903294af1fdc9b842f1a2221dda175c1c9095605bc8b942e98db236ba173c2e714b229841748a6685cf0b9c52b82eb14b50b9e17382f114c53166044852d2385226636a90a286771c9444c41dd8b6226d20aac32726e2201a087d28b090648b2083c0c5008646640aa840b03ba2a9c083810f11260cec07a40df9f1215fc7c540db81be001406d4bc380ae129c88f800522e909d68f69112849f0dcc127933e84e309c413a802a8bff17fc81985f2907731fc13e8c588fe305848a08a1484ef016c13b46c387661b0a37ec43f0f991b6e15491b28d7b05e4156809086db1af41b643cf89c21f421b6c36d0db60f3c37e47d180ae1fc2224c34b210d0cb61a6835908910506196883b02811c9e1908bc28d871b0c3d387d10e4d40de8318f12a02f065ca1f4e75a59e16c2735c19303b120f6106807a87e30fc47b1908d1f750fc684190731ee90e1e1f8883d070d206e37086e30f891bfe78182d11ac90a561a5835b0529118e2318f8c870f1bfc1f883a1070d11c601c881a86a70d4c23843b182c20ec2349c1a70d252e660bd8b9897531a3c5d44db5856e4b6258cc5a723d10afe15f9166850b0d2414243b780ba2c621d5c3b707552c8e3c78b22969b00d45a6410582ce36d2070c10501c101862588060880f101c9d04e65810e2cb2726c51f2675206e153881a985300d49dc4471869611c2612c2b918512c8e3308b229777) (ReplayFast.packedGroup 6 0x9b43b78bb506e637341cf873310250e7e00c826d1cf62ed43b783731b9a1edc92387331b7a295c0d8916522223c4a1b9c76f073e04fc1b9439f8a7209b43b784b10c1a0e7c7688c1118263eac68a873325f6231478984cb1cba0a9c28c8e0a873f2034136839f17a61cca1cfc76f25f6017483b84c1096211a40308777003233040db81d3259627cc1cf80b909750e7e34690c10c02284403988b083a709b4789876f096211a402e90770eee172c97d80410032449c78580b903a60bf418290c115860e7c3858898901b1dbc258860d01120174a0988d3093114e600c826d1d5639ec5da8bb70ede12c402e860d25f61ddc1b988c50996172c83b8cc30e6640dc70988991e26496428c87e110da14e429e85950e3215fc75a8ead109e1d9c129852725ae1c5a261c80f101a200c7fb922e84db09b4190876f06e7021c01d8373096211a46a343738c1a021c86791b500ba4bec261837320ed234e3bb8469235d09b6469876f04da37341908019133211ec6ab8d490f6e225c69c88011b39234e136832112de266446988978ede12c46e680190a3a47b41a792fb0eee1edc39984d5099e172c44b81b10d762a5445848d3933225bc3b7826d1b9a0c8400c81d908f6436c469400d801a45ca469c76f1b9a00643db8733248e225c0d888d322c926663b7826d1b9a0c8400c8999069e11ec76887b70e66295c0d88ca5151244446804a9581721cc43b6868d15860be48e7499992de1dbc1368dcd08f6348c65b87b723a925be00c893d88f63a2a46fc47b1925119e01e86f484db0c8439984670ede006413683210b42237a481c03d1205237e258805d0c1a010497d877716ca172c83b8469198206dc44c8d471162237c05c85b7231e1cac17c8ac288cf0c8423387338ede12c402e801925f61ddc2e5907700c211a444c87330172449c25dd00121c1119e23380191d7200643b791c5120a00dc19084b10c1a010497d8b65099611a46a38ca91c2606dc99d851911621f8405c886d0d1a14e42be84ba920b11ec66449038b821bd2233c26d0ede0c84258805d25f61ddc2e5907700c211a426088990e660c42136c3210ede12c400c860d08ce330413688c488cf1dbc00c85b10962017402092fb1fca41dc03085c108ce27cc2608f0b0976449c184831089770c84258860d248223140db88e10976237a462d30d0eed22de0ba8ba2914704745a448338076405a3b7d3130ec33c84345d313003d197e8d98dd083ff3b4423d8ee0803f11ec7934019803e3b1c8da81ff027e0062272c4a11a5d07fe9898f21003e3b1c0ce81ff010e18342598339093107fe989801f03163b1c0ce803b22d2057422c84cb08f636147cb8f9b1ca607fc6fc44b99f6639740e4909c896f1a1c45b41eb92de3b5c1508edc80ef11ec6c2401f803e01dc02e84b125f63f94923907700c211a46e684cf22ca12dc188933703d6430449c41eb8e62183416192110c9e1c5c0f5904b11464b1225bd0c10fa901de00f931300ee3c84a0c87690642010425c84b7266e471401b84e508f63e6c6c28f590b0e0a7434489a2896f010419084b909b21da452b91c512de197c1a785a905862414481859f096d197e01b896f011e1f7442c865f08f63e6c49e8f588cbf3c3c7cf8d8b1f4a353434385871345139623d8fa4897346ec34585ad0e721744958845880ef007c02093130c1a1a3405890c126a2139452b80771dc23e345ff8f131bea4b0c1938f9324f6266225bca951bf901dea0c92fb099e1ddc3468041235a438c1aa82d50ede40cc32b401f80ee007c02e92fb0eee41dc03085d10982137400c812b068a0a3c785437380c20c464f98f0b051e0d2c275428b8b02145c848928883ff03043b040198eee4bec02e90770b9612c4234889909820184020813d02564314785828f06960dcc2758d47239a1db40ff8018803f007c082d3131e41007e9898f23262601dc14591c5283201043b4845909961ddc2e583210c1a351c00f8311020a491441984a1097212dc0878d34862312cc020812b0ada01ec3b68a59062104168b8915d053a0c8408281b91a8e0b0c46b4311a0fa197a145d31300ee231408a931300820a2c8e293130642010401b8b5b0622023c3ed877708b217442e584d30d76056423d8f9b1ca645446c24311a6260c425add15d08b2458426587e10fba21b442c87a90b02145c94485390d0e06147bf48c596b62f045f38b75180a301c01b829d0b021a1c4d14833806e0c4404787dd10b23c0443a8f2c8517116414584cb00ce1ea623d8f9a86230a747804115a626337a065d12721c201848004077a626430403b8f21096211a43ea4077a1821a34989860d21ca49043ea90ef21821a34306931321ca4904065807722e21a3430680b10082231400f87a910660adc3998311225e045489b4833837220cc45848c58c1a490424c920d26c1032e860868d0c1a4c4c87292410faa032c03b8c36819702c4860860d1b6a032c2d787e71189439625890e521df11ec7cb50e589622f448728077825602c434680410eee116487180770b9615b416a85ed255d43962588491019630de3b491c521120a2c85c8037030a133450e428b88f637e2065c0b10d1a0adc3998311266244dc169828b21de032a3b4c47b1a1110ce16a8769086643925f9cbf3186d402e99e935a934b47cc6a244e58256))) (q (q (ReplayFast.packedGroup 6 0xb7c0af877d00320adc8bc858d086e16d42a5443785be057c3be8019056e45e42d9858d136a0adc558877d0abe10dc1828a810f0a26ac1ea8ad3232208bc76a4785a31641ac2e8863a8abf1634586877d15c62b3c4b787850e822d6c802906120da2a045698383045e27f473f8ef506e707bc84d42df8032225c3be82b722f216342af85af08761df416f896e82bf1df400c86710d060dcc0af8ec3185a29bc51992931ce620fc694415f86e61a0c33880190f1a48148da922d1d8639cc63f815f1c211e361b9877d0b66006415b91790b1a1e3420b879b0f1e2a5a3c6c3730efa16cc00c82b722f22a7434186711d861df46948fcb02f62d4c7088bdd03261e3254ec3730efa16cc00c877d056e45e42398a9d0d0619c4190877d111a409c6168fa30f1a11f41ed8c7f091e18da54ec77d056e45e42c6896f11322b9c3a086f086e719c400c81e1112e00643418ec30efa006415b917906e61e6c3c785af087616343be8a9792de0b7c58943738efa16342d7843b0efa006415b917912de226457382dfa0d60b7c1b94a6fa1820adc537454b856e1d149ac877d0a9626ac1fd8ace94df1d14321819b25a218ec72686d522b126a64e181d914dd1b260e3930522fe3852208c77d13522c3420b907508220c34364830e94ab071c6b2470fa2121dcc3878498932326447514a338b6a2e02213c44b084e2b8a50dc0b9136927d616c898893532c349cb8ae292630b6451148978efa1d149a881a7056e10ec9ad910920c2218a189c0b106262702390c72115e91bce83a8b0c862702c43be93970ee641d4208869f0f421bcc18947078bea2ae2358c291260225b2342c0190f42218c35f80b70ef244243b98355068e18cc358870f10fa0a3c24c84b51e161adc7fe461192621a1444b8f628abf0adc21d863b22f218dc2e888630c2241b4830834713510ea689f8ba10e0e44b21d2cb0d14d2157c57f43a38746286c54b83a515390e8e1d183bb07522b2a1d1ca33074628b23d2c50713e91e465228adf074a2b4a3c4c7a512de1e243d18791163d1e264b787a515e21e2457648978ce63ef23cfc18d02ad1e3644b879f0f1a295235ccfaf0b063eda1d6c6b9075926864d089bf074e265a342c66b0d0a3d9a498c689096e19c47bb4401a04600ac20087168e2b1c54498904a96b74bfc89f40c381864b8a591c19f02564e6a4e2cb23138a26f43c489c0964726ec4db878713692b968398f7a90e7147c439483b98aa20ea544c16122710ce628e83389217406c57245a58efa169244cc79b121518e63718a88826704cc31c478b8dce22621b6c78b06d907a61b581e886a712bc1a94a9f8c2a2a7a24dc49b1ae9298e0448a6286470fb4191481b90365092024c04922c528f62978a3c954b185c5524b2185422e5200bc03f002d18a6249862884d3016c13442d786ba0d6416b908695eb0614898474b8d421abc3a545478a8e16ca204c6f70812195a579c32117f52ba667e8e4902de3df2570c86b1d492b6e4798e50958705b40bf8db0953333bc96c8f54875b2bbc51c83ad15b5243e108821b0a9d1b0e361890e939b16242cf8f608807100c32a484f89562a622cec84f0b4a2b842ce8eac9387285c9f98d54935b12c402e8a9500c23fd403d438585120cbc21c8131070926ae5848ac316151e864e689ab0f361e844e149ab93561e4c4d64ae5a0c240b412d484f909e50bc75a4ae18b22160c75545a58b4a3afc2c68eb6889b11342c7938295bb26f44e0877f137d2b3e5868b0b0f0a2b8a4d3c9a7136a1e3c4dd49c58f3e1e344e249a98876402a120c4b100ba2a5401f807b20ee0904089937c874326a44d083a1137d2b364d49187137d2b0e3bf8b0c94771adc1db4a3594963c4a4e6c9bf137a1e5c4d4499f933e269c1d089b880bf018402f4927898e00aa473c9cd146a28ea3ccc8e711b20ecc46e430d861a1e6458787a115cd1e663cd87990f262b92485c7810f322ba2361c90b0d86249a54fc52727112a563739352803344d400c499b93d22ae427e8aae9323107c571465b825631b232ac65505ae196a35cc6b915b20e6c570495b92b6266c1d083b31321291e5238f1291a73c7c54a88d31a412a560c2816d1cd12a2636890589497292c68881831941292e0c2817f1bfd291e9f193551a2126663b385ab0f9525be3d2904316121e2c57148d382e232ea44bca470f0e292a1d5c897153e0eac56783a315b9218e579886316422c8c3c98af4912f105c5668a9e80bf4ce402f9076909f3e0c75e47158e2a0e42409cf0f0dda3daa406c47b18d1010e0218191013d1cce1ad84eb12b91a363be85ae80db0a6403692208c1b3d8c2408c66897712ec62e4539890230d21cfd433186900661cf801918ba0e7c25dc4811e650e0623e847b18f90dce1c08372873f11ec23e801918c10dce15b922a869f4c4c637847d18e109b60b78e2e83a7105c9e440198ede0dcc25d81d30ede0dcc6e6826d0032183440941d3873e0dcc136853903a61c9c44b8cd683a71dbc1b980190c1a1dbc1b985391b9a017400c87b7069e41dc0d8834525e6074a1a7c26d1e260dcc1a7839f0ede373400c87b7112e295c0d89111194114e63b78373003214e4306d19b0172032a29cc76f06e6373402e801925f61edc267907703621adc0e9439f8ede0dcc1cf84bb810e491c8b2439f8032) (ReplayFast.packedGroup 6 0xa1633d92bf114e1f84244886d0b2e23c213fc12b25c5046e34680af8efa006405786110236099e3ab82c08237046c05781030b1200647de8f670efa184416f87451e26107c57192e72811046e00c877d015e184414787570fae1042057c77d0032099c83a827f236a02bc02391e302ba046c2a493348237040c3be80190b3a046c3ab89a9082245243358f131d5e31dc3648d90823700647d78c7b1d66365436480511e2646c4452811b1c0d09fe00c877d04ce41d4081828504fe1d5c2c48019082219ac799427f803234642c487451e261c64860801904fe3acc210817905ba0a6415986311de2420401b83c31c0d0b7600c8c1b0e8a3c4c39f82dd1de20a9c55992e715410b762ea92cd22ad09fe3a28f13003244d413f8ef125ce0a9c4e2830115650a1600c877d050a1d5c16e866b06250b760818f32850b00643be826720ea040c68c8faf0d72145c14280191f5e306c38c877d05ba3acc0bd9131006e00d47788e0702660ea216ec77d003209fc973843b15663c4c1d482a71de109fe00c8fbd0efa1e244d38b5b200a02c47788a7b04fe31ea133d0c102061df400c8267057202bc31b82dd0b2216745db862885bb18ec2e8877d22f20b743c6918b13550b7631d85d10efa45e416e83bd23160fea133c019051e1d5c13382c18b121042133c267051e4304081877d003219ac60982c084cf0a3c3ab877d0032099c189c7e70821099e14787570206006430b866b1f56345428b858305ba0adc64e82671e250b763be91790c760ef458985d10f26462c58842c18526183c97f86370b120c349cb8436852749c49a6428f820608ba142c2b705663c4c7788267806e1c82117c0191e6d07067748d0d15063d720afcee91f020c9c6fd41418eee2d1c97d410383821df4081814102be18c4817931b0426151a0afc04708be150c2d7414182061df42da810300321df40e09075052605043ab89c10432281418985ae8283040c0e081410d221a320a0c141020600643be81c10526057c346873f0a861bc489f90cd05223ddc41d896c8283040c0e081410d221df42d7810284231c2c0ab414182be02da081c0190efa070483a829302be163420889b50eae040c0a08211008e16343a282c1287e2ac41ed855e82830064055913505222a0441d8f7718d609fc76d41038032163414984110eae26d43be81c120ea057c08180bd02820846213844b13223a620a0c77d0e8a1d04378878907b60f541ec8a4515a62ac489a8141045e2a041bc8285051d050673f8ef502f63362081c0190b1a0a4c2088757136a1df40e0907502061cfc89a86f116121e243cd82110412085c9758a45074a29a44fe8ad30df207240699225249a36da081c0190b1a057c14981c10efa41d423989b508221d543ab814103c21d6436e874b06e6019489a8bdf25c22c243c482110412085c45f82dd25d6291453489fd0bd62b1456980d302060dbc58382670ff6048a1b9c77d25c22c243c48209042e22fc81c8a6913fa17ac540810306de2c1c2fb82650bc230ac1a141418efa1d04378839916121e241ed83d5078e082410b8a4515a62b7c53489fd01a60d943608140838300642c682930a121d5c208815f0efa0dcc1dd85b50efa00640e0883f0b5d0706940877d060a1de489d9109272e45e41aa83470c661a7c04a854b051e02ac1d681c114fa2a343cb8a8e87771df42da877d00321a3441f83ba8a130a4c2c6877d00320ba428485b48d3f1df43d0921d1599142600c858d02be0a4c1b982e90efa142402392810d1a24a40d28ec724f6086c14883050ef244ec88487730f6e0d54319869f068221f41d685f31f0d142600c858d02be0a4c174877d0a120eee1829109272e18cc2ea868486e70a4c2c6877d00320dcc1dd85b505bf1df458584110f1a1dfc16f8b08877703fc149858d0efa006417481a70a120c143bc913b22124e5c1a3863307ce1edc82b4373852616343be80190b5e0ba2182c86304362b72174c77d161610443c6877f204e2c22149c15f0efa0064308415f852616343be80190de6057c3ab85b50821057e379829302be1df400c878120ea16d42c689b506e60eec584878906020c145588a8105d24bac569822f0d8f1bb476842e98baa44fc8b682e904b50eee39f877d0de10dce2c689b50e320c843be83730f120c041828ab107522a049758ad3045e3b7c77a83bb21350dce3a5902b0e321b8483086c720d64b9c35d8ad307062b8c38589fd15be0e6c75183731f091e0600c82930de616343be85b50efa10443c6875313560df43c787848de7006433886831e990fee3c08787161d0b7e1fd918b0ba24d32149c2df0eae057c2c682928a97175499f45098efa4bfc80d845688231df4586939720ea152a149c6710efa0064208829320ea270410c8a050d1a0c4e39f85430de22bec2848b1e85270064338841106261df43ea883f0de61de489d9109272e1dcc8bc8355068e18cc3d0869f056621f4149905304260eb42f98f18907f487497f8c091382084c9f847d580321a3420846f39382086c43144118efa1044379878e8f1b1df43c6479b8dda369216fc47b05bd1e3e3be89b506021e36567854ba43a0c3221bc3bd060226ec3c089b8877b22641de8ae685bf11cc1908019185a3e8c3ea847d18fd057e2c6877d00320adc0af82df086e1d5c2da8410886f)) (q (ReplayFast.packedGroup 6 0x92604392f509de498c122811281bf3c4c138829524c604f482482490d8213847c68f8901be3a9c72842959e26171482782490d8213847c480df06763942124cf13160a1c947d58eeb1bfe09f41938a7f04922b42139c041266a2f841784271a5ea13a4011926284d7174c6d7406f84a209342c6890680b716b439e86fc80b32aac4f484f3155d008e3518bf680371ddc1fd812d00de0dc402085d700364fdc095901f25f6008c26e84c500b2345468285f30bfe138448f827080b30a9433540238bae407c2e78041099e008c2f98fbf1f1a16b42708b030a162bfa011c12b0dca01e4819820d042e0864102835104e601cc35d90bb05ce17c40e4872d0e164ef4731401b8bae173c2e2804100f6006c14a802300b601642dc826b00e61b8496e901b0a0a09641a2834707160ccc3ac438ba1761a4c1644333853201041c592e306664fb4789815d01221f8c3ed870311e64e9472c438b853219aa1b8c04106e24fdc3bb845d049a29642c6837d956e2ae455785f508c50dc6020877708ba093452c85b902720dc41528707156d0dc63148d0480df1ddc2a383fb14e61ad435085bb09d201bc1b8901f0be616447c6437180de1d6453986b509d216ec35085c5008204b41fd807b003609ac039804f25ba406c282837d068e0dc43db85ad0a8e4d5c93987e30fb61c0c7fb8627229a1c64996855309710dc635086b5209a010497d8be127da03d436288491e260b341c983aa84d717cc09cc6291f1901ce3648d9080df29cc2dd85bf209a151c0ee8b6d008204b41c587b706e204a40378073200204e413583551946126425a865707520e3a1c5ca73008204b41b8812b17c211621b8c04108ba29cc35a84e90a8e17820e7c1cf07161e7a14ac5ed20be230a0eec2c7120d04b609681af8cf63cca096c1af025a3abc2408c50825b04b40d781dd052a40d409a86e912850a560d780ba83bb0fec0d780bb0d6106be096808707f606bc33d908d1f7e077402e877725f641dc1df80ea83f727cc1da41dd8cf63e3427084a31d5e162c6c881c70fa24cd48e48fab09961fac3f684d710ca244c43b8e03261e159c8d985150ea63c4c39e81fa835f04b41fd81af03de03ac14a81dd1d090a563bb805d008e021c3db86b90af20914126802b1e161be48d18ffd20ee312a0eec5b10b160a540ee8f2e83df4bec3bb902f21c21dcc5a341af825a011c1fd933525ea07bc880902f0d6226cc2a48545035e46fc4da8f130ab615644b189c113d6104c4d08371074107be0f78eaf057711dc57041ef808e4cd497a85830d7215e404a84d709aa40c42e2869f057607bc95c824d1e2610740ba860121d228e20f7d031008e1ae42bc809509aa4bd42ec85bb0f0217cc965850500362a9c1be8a77138628244ee81ef14cd1e06818807320a217dc08e874b89f22802364c4771b01160e2d885830b162bfc36483cf1e411ac62d88781136915e695b89c303b2297a15dc4771be90a5655882a31e26295451281d914d1077615d80951e2605f4522412d87f61d2c05e812d1a2a30d433d828112da0a546618c350af204844a1412d817a04b435881dd09ae04d44a186e918a2047c6de412d8cf63abc63b812d0fb63fdc9828d908d6302f489e86b083bb1e040ee474b8e960fec3c387851a2a330c688867b0b0a16c450d47858e961e1c1fd82a50f0a19ec7578fab16fa1bca3c3c77725f602e41e18b468f0b0fec2d88a1b0f03162c2bf8eaa8ee70934065474b8e961d5663793251f191d2e1fd874b25f61d543acd3ff1a291d5626b82a50eaa19ec7578e0323ce05cc3f089131746071c6c84755a5ea0a9426b84cb0eaa11dc5708df50b16479c01a8173023a1f6c3ef87e11fe61fdc48991b701b22e8c8d98e51017e06f4a1847559d5e3e34701858b09c205cc57f8545147d1a7e7578f8d0d3e36423a5c3fb0b6202e43a0857f136a19ec7578f8d079e36423a0cfab08ee3e222c1cfab0cf6160a39fcb531c0501e68198a5900f11c860ba89ca83bb02f40ee46f38a2e382a374c121023a310a2cec59d136907ee2c58ba3023a05740fd85130a9e105c37487c50b691b7655392f08d9313846c046c189c23b8235cc29905463264789469f80ae071c8bb87e90fda07cc43b8feb261d160e2d885828d2305fc50e468d80263fb2335cdef1ba518ce82887768c5313842fbc9f90a222c0a2f0c2c7133516e697a84588b2313841638aae8abf157c4d9458d854a33822c1ceab1f12162c9fc455f89f226f22a5c9fb14c201ea2a3c29f054a335a284c47b1ee110de1638a748843390c55f4411849a1dda1ffc1bf26e90fee798847b1e890f6e876805d0daa41dc62c83d980ba27cc26383b487ab11ec7e843c7817205021e1c04100ba449c3db83bda4da41da1ddc2a504fa481a1d6c4730f510ea62d6869315160b3455883a909fe2aaa1d4c5ad0d260b345458ab10a1a13d44f489f3155d0e962c98a8286f34aec41291b286e7201c9fd436f85a2308a1b4c0bb06250d0e34083138b6220d44da42658b6220d450d4053854a19a430482d1095a21fc66790091192246c5ec83690c8e09942dc805307fe0d0a16fc2d915890b7696784ff0a790b0639e90d1009a10fc349924b0b5a148428f90bb0f9a43b411492dd208a097a159d3a5115e06d2147c185054602443f187e10e0621b49d291e90369) (ReplayFast.packedGroup 6 0x12ec2a9c47b1ed5146e23b8f528a2b33c47f48eff1ebe145c2bf812689eb35dc1f98e44898b3bfc7af8cf11d22145c7f48585024d12ee7f485170b02049a232c7252135118e55880951369110e4918ac8886f0a948f3442b807e0b5c209d37d1359100e27b8a3e87e749943ed923e87d3161c4ba42758b1e09d21edc2c713d60fa21e5d34f0fd9058e255851b02c6130c9ba43bf9c063e345428e5c876b2ac428684f509fe27a455789f3155509d613a8a268767000480443a988e60e8623d8fa0848b021c02392fb04e207bc055877700ba4c6c122824d058200ac78586f92346312c7fe40e780ba039c07683b4871f4c6c8e892628703142c558436b88f63f721b4c5810b1e3aea1a7d3291fc9006e3e5877b0826087a005c01b00160b121a1c47b1a4d0b1623d8f4a84cb017483b86f904fe33a479f928b1bb505a6000800f1dba24647bf40fd8f6e03f2005c00b0d16006a003c2a3000d016634e86aa8017002c02c83fb003605a497d84cf0f6e011c0f780ab010e44345cb92b9093a161c91b8861102e215c7fb87770b8a099416082c5222623f41518d60858b3c748d98ddc85834bec3bb82d707b509963bb85c525f62eac9c983db11fa3a3a0b4c00b00b2006c1fd80eb03de12740b4923710b207cc48887770b8a021c02392fb04e21b54055910d0d02173c2d884dd06ce0994213820505820a8c59288fd1e810b0623d8f1884cb3a1c1c78e8282d307bc05588348017006c005834e81fb197c788400380060024921400b80b2002c0b480fd017645ba0c3c3b9076628b207ec05902d2002c00d83fb0522069498d8299125214bc0458681093a0b141cc8587246e217c413818701fa31942d68a80830f078462a8a81141e0bdc10c820b13c6296c1b5918d108e202408f818682d3006c340836900160a4402c801b0d020fec07e8587150216bc14880fd0d02161c54081e1093a48dc4b6885910ae084c10c820b04364c6c4f18a5b14fa0b141b583f3073210ac42290a710aa1a042c38a8111f623fc24e83810a2e48a491c860b08ca158454884fd0f5e2a3207ecc5518c209f4629400b80b2011c00d868107f6127400580bb22020d0c81a91bf026a07644a18963142e161c36f89b510ae151442a89b109e635442b18d3e80170164043801b07f648d416081a501fa434498d82990b0e1a04132847d18ca2cbc61f8c3916622ccc2d68a4502d231142919201265a133c38c91c30016318a1c9c72d21d90b0602c801b07f6161c24e923710b207cc4889235058209921c7c38f27490b06340838105820e3e5c590aa85831a041c093a504cb316c23f8f1880b3006c1c783710582016400d8681017209941e183c6871f0164160801b0d020fec24e82a508e60e3c1c9886b0b1e4a1c9858a8303da21647718005006a200c8ca8dc7032a38821c9c01b0d020a941c781dd172e0b021c7c01b08e6016434083fb093a0e3c435858f250e07b442c8001000a00d43ee8803215a465435e82651a6a350c1e58d7a871f0a9400d805905821a0405c90e1082225da1c5c27d0b922fd202cc3fb00360164160437188e61da21a8ce65172d0d2e4fe85111611016602c823f88f6339a02cc681093a11cc11f80590b0e031e5418ec880b312742c3923710b207b401a8681054a1f74048815d00820d441a5812b2102135c06380f909d2095402c43518b0e11cc79182a5093a48dc42c87dd012207b401a834b025611cc95a816f1c5a4a3c788434b88e63742199c4430f8508fe152868101be0a94340849d0b0e07b401a823f0f6e377c0d7c5ad035d08fe24e923710b207b401a82a50fba02440ae88571fee000402e8041066604ac785823f0676359c8a68e3086770a9424e923710b21f74048815d03da00240408517256a05bc5648e2b1c720cd40969076866711ec6ec41af8082116426787770b9e43443db805d035e0b2419e8907221a081443e8ffd0df21adc1da42c180360ccc00d82c10d0202f418983fb08fa12742c381ed006a1edc61f42e78b0e2a0a160c01b058211f423d8c808583006c1fd82e706761a0414882c108fa30bc14f8436867711f4340849d0b0e2a0c62942e780360d3c00d868107f60b9c2d681af0b0e223c1648ab085cf006c1fd82e70afa0ccc24e923710b21f7415288ed18be127491b88590fba0a9404888ed256a05bc6228c5b01122ccc5988f7925d10b9e00d82e707f50cce673847f18610b9e34083810b0202dc4da42c198aa2fca0e9c71903a50a560c8914f22cd09c602e84c509820edc015426b8b5a069c21f805b24964b2c111401b80363cd2124cf8f042311dc7dd40fd834a4c6c494804d2102135c81f912b04aa03f410c89c70042222c54a420585ae1aec2588e430ec61c2420187c8835f492421f81a38b5a4f3c160412d8df24e7407e401b897606bc00d4127830a09aa037c4ef0696049a00dc12d0036068c03780cf815607ba037c77700ba01042e785d704921edc92392fb099e01bc7fe907708d61b9435693290bd62d1c24886bb1e160d6c87b8219041a081406782110be101be02e86f913e601bc78542498bae173c02e804104923ff483b846b265217ac2488f0b25f643dc0958e0e8493017402086f900de441478541a381d6151c06fc1dd172d006e020812d07f6006c8b4819d031602ac76381a3205e037c124903b1e41))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6605380190256062400d84c5040b0064239820506320c444298df71f363e54343859325150c662398019025606243d4420588e608141888dd116a63c8a102c49d003204ac0c48587040a1a1c5419135052711cc76441c1897a21643ee847318163e640e092b502663e02102c4731e4d006e053801b0f6e08146f18f0f17962fa401a85ad0e72016c8f88293265a3c4c14c84cb0c1e38fc0b391450182175476c832725a90816053801b0f6e08147dc8c0d181e3ecc70085ad0e72016c149932d1e26132c30781671cb6451406085c50baa1fe47764205814e006c10287b7003212a418c87772286050492385c526ae0e4c33783d31b2e3bcc168829d04fa2e9c179800f2232208a1e9d2470b5a1ce45c6890f041a3b9c78543939f7e3b446c885ad0e722e3414e82d1265a05745438e5c8633006c18c80a7040a1edc23b8af31bea36047c982d10b5a1ce48f8932d0532059c5438e508633029c6088fbf182616b439c805b23e20356149860f01aa4512102c7b700323f0c7de8c1b1832381c2d6873900b60a4c9968f130996183c0b38e61228a03042e285d50ff23bc200dc0a700363d8c10282958622146a102c0191ec604ac0c4851a8037029c00d8311040a029c00d83110e821cfc23b82948623010497d877700ba174426e84c104e21244235429596a637d2127c87b214617a200dc0a7003204ac0c4801b040b4c647c5406f806e460a00dc0a7045e00640958189040a1d0400c812b0312006c0374189a5f61ddc785914300ba134c2e58fe108de476409cc35b062101be28b806f027219bc6c88f8d1cba015c0e4816f05d600140a241399e4215fc2708aff07a605bc51f82131365006e095804100324fb496e8139224e1ddc78591430036093a09cc31909a6136c0c4857f0a2e006425a806f027219bc6099159261a18d414c8294827304ac02093ed25ba44d409c80730bee0b4445e86c080df4bd489f806e852b0c6426584db09a645ec8ac81851e261cec0ac8a3084d312846cf42458b8a1a42102cfbf00323f0c3378d97226a0b4445e8ef28403475c04841e3810e0a52053c0a70016070e7b2814d88f63dd205bc4731eb5029e05b804703c6002c86083fb014e05342c381c31aa6080405d91bf206a35044008d3084032dcc2398d6f008e021c97d87770f6e491c26784d50b8a34c48e188011af2350447e8299256d070e0a68047218208040e381c3017646fc81a81d9026a24dc09084f48387071c2c384c503de4bec3db81c3033202542a2854903b22974534861d14d908062c390c109f22ebc4358047010e4bec3bb9247099e13542e291c31d324a0c47e885705324c6c95b815d11e6384a0a6ce911ae2162c9978f530402319c05d8121029a4402100c58b1ae243043db8de3023a05340e1c2450a2905360ae8199227238fa053c00b0726154c0058393014e11ec6bb40a783c616c41fd800b016e0e4c2b3844d038e029c05d9101205e25840ec8aa704024524959814d1dfe2654909899e814f0e4c0f185b107f6145c005844d0106110c78780b7098a4bec3bb86d5008e021c02e91e10b624304138820508f63dda02ac4ab0b0a145c93c805510ce18240084055838e145c93c817d10ce21c47fb88550022205c8bb81c3014e159430581f900aa48641fe841a83c7002c05b8f03017a078c13443138d6e25740924269819e203205ec4c51e0502de00583930ac609a41fd8393001602dc05e84f9062611f42c38c3b038e1edc5c98c408627156418944f988fa313205bc3fb001602dc1c9826909f1159e23d8e968887199c22144f98082161c05c85670f0e438418985b108ba19e483989b71ed635dc74b84b109f240422b3c4730b0e21ac6b781c70ace1edc5c98de08acf35bc0e38f550b62145c91d817b12c23784735894e87d305ec2c7849d26164d0c84d861b000509a6134839300160fa2134c3fb072602dc0058f0f04d2158e23d8cf6878b248c5648cfa84d309a402dd24b00b61b2c21f873d034e16b499692cb078909a686082690ac635cc6f280350b0e3dac33c8ec51345158e2ad867916a637a22adc581093a4a2c23d8de884d304ac0cf8269025a3c2a00dc12b033e10fc00d820b00ba119c86b85c1091a3f92096c05d0082145419a8283025a41dc237887d0eed09a62398f5517ce35bc2c0812f1c7a05bc8a887db10ae219c04892890c3a4d72097c19f0256022411d80c500de439c0978269218643243ff447f85561a3454d439380163c0a0d7c48d0d2502de0058f0f07f611fc1c980b7035e0fa227ac11d18810fa623d84f4835f1e1c26240b7835e11fc1c9924f016e0fa22acc67909eb11f463443e99fd216b416483e8835f0e4c23f90c119b63fa477f81af09890b5e372846e835f4bec26a84cf0eee14540d785cf0cf241cc16b86bb18b213d228ac77700822e5c178849116e11316239915c872711fc77f8cf11fd20e4c74884c518ce49dc3ed8ff7260a35c2262c78709774cbc7a943938c1a33c47f48eff0b5a2fa486087b725f61ddc6f18d710996133c2e2803522be1a4471f8ed907264cb223fc47f098a12ec65f8eff19e605f477f87250ebe426a25dceff09763a4c35e87dd10b24a1c33c8f6a88ff145424e8eff0ab233cc67b85170e4a160433c84bd213621645d881831222326c29b84cb063211fc61945599dfe) (ReplayFast.packedGroup 6 0x183c68a91450b8a17543fc8cd681bb006c02f80130032501468284af08060c4202fc013003603740ae805f266e14747898b8d0231017e06e801300360e1c7d8818102de017a1c3c28902ba16ac39d843f0f921f343b2876b06ca0e5a0e5ceeb02de388a06ec0130032006c1c380dd1b2e3f0c1688fbf08ee19bc7c984af1fca1ddc0e5831986aa21f206ed3371e2616a428e801923d61ce45c685f9265a068418c8431097e00d445080c1006a132c3ed87df1fee1fdc06e832709ea006460c8ef10c1e17548a243879e720fe4009801b03c216ac39d843f0f9a13dc1b2831125ba10c400c80410622093c3a080190a6636546c08d371b221fcc33785dd0fb62bac56a8b1b1fe60d8c1c390d88a67006428d84a5253e12fa28dd4171f2113de00d83f900261cec2d5843f0f921dac3b287cd23e6067c1cbd2dd072d0fe6789801307f20c44150822f097e42cc3ed8ff709eb129403944bfa64637d21fcc01b0026006409584bf095e0fe225fcf13045e0a846b284a981221f6c7fb84a592363c8224bcbe31dc111d625684a51b01117e0c0816f2682378a009c0131e05114688d845e880704ac1fccfe51e160eee994877686cb16ac1b242dd8e4a114428c883910ce0b721dcc5ab02da01840958ff50672221a009c01319c10d9698a81d105b64eea144ca4723e628d20e5c05d00823f943bb92c9168a4ca441e8a2282db1d9c02e85ab1e1641dc030901d09ce10d208cc16d02fe017e73191f31c11014e095819f00f6273c8168511149d004e79c8f3500be006c0298013023236346ca8b190395074e21f91f3066a0e5a0e5cf130a36125a08cc01b00be014c00984af0b5604640e981cb199e09e414481671ba60cae01e865a851313d423a87e3086d074e21f8013054a16ac04887e30e0621e41dd81cb96323eba08cc2a51e2604640b6817f039619a430482d1095a12a4052800124e622ec3f183b91681072e73091f31c0d04660298013054a16ac04887e30e06209c43c81190cd20b445f788c903a60bd208cc0910fbe1fdc2578faf023239843db8e07006a03047f2877725f64ca426591071e15046625781d1031e4d8c49288f4802712bc0098d95051215e4789843f0cd22ddc5bc82a50b5615540f080910fc61f6c3ef87e10e063fcc3fb8bef1ffe1c64391871b0f921f342998d450a32100c69b8035099a030489190d92476037406c83f906ca13dc08c81cb097e202c41788430b8e0caa201c12b033e087c4e78a450ade100a299c52f23e606342b989930a65004e009818102de11d4717401385123c4c21f84af054a16ac04887e30e0621e427a801307772fbc9e588c880270a9404887df0fee0a24789843f0b56398428c80131c0e00d4266923080270a94095819f043e06f454d80bf00263ef497183bb1de113d643c852903a215dc3a988c91e6d0a2625782a5030a1c9404887e30fc21c0c4368b3d0512398428c853d09961334703812b1fca496c9948f0a85130a940c280910fc61c0c59e87e110da47cc70384cd211a06d2029c28900a63c4c27a8b191b1913d621f85ab16323ebc27a8f8880a7014c2c1851b82da05fc28d42218b56074459b818f265a043411087ad0ae9160e6ca8497854a1c04048405380a605b424b891727a9125e0bf8e071bea12a448d4053854a02443ed8ff700a611be48d941680a71f6c7fb87e310f2209c02942898512125c2378579830205bc28dc9a51a6d125e21f85ab08de06040b784751cc213d47284475a3e6374a237c5ab08ea3a742374475854a024421f84751e6d11be0c682d91e6e1bfc51140539f222fe45fe805285133c4c0c282a508de024202fc01b0b5612cc892851b092e30547d6884b15f215e40208fe500be26b42f1828905e115e642581bd1b263e3c49a85792392492c70287e91e26160c01a87dd1129125e28d801b0b2201743b384b300823f9483b85e31e5e2be43bb865508b2125c30a94130f1516462c8843f16561cf479745918b0615946b245839e2643ac9a28a470af300f44f34565854a0804790451b80361d9c2d5851b0aca10fc4cc8b2b203a1cdc2bc45658aca3cd22bcd01f1e1515967898725054214bc00d90eb148e02443f0886d1c5e146416e451b9e6a43ac152851b087e2cac38c8d650ab2394428c816f01221f8443688410a7a132c2668df50256067c9c889c88ab30a94875826d0401146e790852f21d6291c1528d6504031d9c2d584a7040202440de87db25b6222227cc66f07e113d616886090cd2015c48d86490fd21d4c0f992150f9112a6168866905421fa43f781f3104e2fbc1dc82f488df11bc79b44758fc621e438187db01022fbc38c87c90ea623246c087111a8911be3ed8ff70fc61c0c59e8d9312363e3a0c4c1bd0401006e00d80cf0311106e6f484751bc106263458188872711cc78842e788e63caa0c4c01b01ab033c082401b814e006400d80d50312050402d831107a6081623d8d2a8313006c1b880d58036029c00c8d1b0eb2050402d83d30621016e09581888037029c00d8321040a0b9c78785ad0e72016c8f885f901a90c661e9814085cf006418c914302820f4c1ee82e71b423f547ec8be31df50b9e1ee847b093a0b9c768431988e6006442987a90f6e11ec2398df91f4a3e8c01a85ad0e72161c33a9343265a059a102c01b014e081418c83110989)) (q (ReplayFast.packedGroup 6 0xe241e983c525ea13ac785811304f208921e9c04124f50f162fb84fb0e950e062a3867f1e260b341c0841f0e3e2aec9738aa2877f0efc13743819e260b3438f8abb1572150c1c043bf8f6e374a137cf2f04de00342a38ce1077719fc1a290f309961f8c92d87030b8a445a137c547001a09bc09583ba84df151c006826f07773724650859507750ee6785819f139e14443198a4e84df003433f85470a5e0ee43be871d00820684670852f0b2a0eec71181cb04dd0eee38e867f006e458445d87e30fc21224381886d0a6e47a488b43b98efa3c4c38f8387859a0e1a1d2c9bf0e3e3df21cbcab90afa1e8c3ca8ab31546101c55d43878e9a2aea1b5c21b15dd0d160c0871d21e630a43f0848927bd0cf60b7826f8ba644720d0c19f23e603140ac87e70b5e224c3a38b0a82bf0efc7d9401b94a2084c585401395ee2942006c013001a033c00d84731e5902de2c984cd0341006e00d800d0026033c0b5401b803616ac00680ab205e0a648b48ec70026057c05b80191e0a3c24137866d1e1902de006815f0026033c76380b708e63d5205bc00d0026057c06780b7001a004c0af80cf067a19e45b3433d801a02ac00d80130b5640bc14c916904df164c231415f8036004c00680ab1772033c0ce8473067a006491982d904de295c4c4899705a2057a19ec4730b5602ac817829922d23b1c70b84630657164c87742ef8d0e1a047e442db8cea1a1c6d2400d8026006c006801905b63c3c177847b1b4d0bbe1ee847306420bbc1688f2d00ba12bc7f28777152a47347f1848f12121262177c47b1fbd0b6e009801b001a006417782db09890bbe177877685b7004c006801905b6006a0e0cd891f3212842c981c085b7010489a845b05de0b6c1b842ef895e05047f283d326520cac18842db88e609bc147d14b238a01dc5f18f26848b132c122407b85a219d48b090190fb609e47fb807b009e4022137c6750d0e3e8a006c00d002603ee23d8f08801b03ec009801b001a30541d4836b095e01747f28339152a0ee496392c9254635ac84185ab00820b6c102c47b1fb5003600980fb003600341b88205095e0ce47f285ab258e09bc964828f05de323c58c877725f61b542dd887d221e0b2419e42ef895e3f9496484af00ba1a0402092a3052a0b6e1688909158a00ac28682db13dd0a5623d8d28851f237c340826f0b56164c562847b05a234a2137c05d095e2a545b483b883431464760400d8036004c07d800d02db11ec6b4416b88e601da087c4cd0b26043a006c00d08f63d3a006c2a50d0200342578fe50bb605ac01a843713461f8c43c816d06de11ec7a6416d80ba12bc54a83b9068a1a94a09850b0a0a24aa0b5c16b1bba42e443f416b80ba12bc54a8b830771003625082a508e61a046e88035086e268c3ef87f7067213fc286847b001a1ddc2e2887f1f45003601a90eb1112059c0de800d01b103ee009801b025603ec7878bcb122e05ac5f5847302da3d520b5c013003603ec787816b025616ac21f819f043e0a3c262416b81f62f2c787801b0256004c0b58bed08e63d6c0b6c4af1fca3c2c0b683ba82d703ec00d80131e1e47cc5d885ab179604ac239816b16aa32246568cef02da020c28c85930ebe0f120b5c4731dfe1c945e58fe901221f8c3f0870310da4f1c0b5805d095e2a540b6890d1c8d05ae4868e3c81f7004c00d80fb122e05ac7a1847323e606846968e771f4e05bc9d6805d007a014a0d0c19f063a47cc095829500ba12bc7f28f0b152a11ac13784e7066633b4340819f23e604ac15282ef0342353a177c2a50d02067c18e91f302561284177821f0afa48dc42c87dd21fa38ea199c439085a0d82177c4a1037a410400283a51c4d0a5634084731a1e395c15281a082d705ac239812b0b56067c21f821f122e0a3c791416b825616ac0cf843f043e06f48f9816b051e11cc6858e551b0e05bc2508593000a29141778a3682d704ac2d5819f087e087c0de91f302d60a3e02e84af1e1611ac2b7901c82d711cc66f868108e60a94147816b1a850a3e23984a11c5a00160b78a9b000a00320d0c51902de164c4e7850722f505ae0b78593148903ee00d91f30256004c0b58f1f08e6245c3a688d3051e06848938d0f01f63e9a147c47b1f9906861b586810e4a29441098593161505ae0b5801b034204ac78584af1fca0eec02e84af152a245c0958bd702d9068600d801308e605ac48b8f2282d7004c00d816b182a04ac1d4805d095e3f947858a9507720eea0b5c01308e6006c2d591f302d6068467e8b57191632bc5ac83b90106146468185930885068634085ab23e604ac0d08f0b0b2618cc1a541a18d0211cc65889150b26487c967416b80261a0400d89170b5647cc095803d023205ac785845d0b260d2a0b5c68108e62ba472489150b261464760850713f90466340828e81f71c941518681007a4ad40c288a712ee26fc3f0848910da14f42658bcd00fa111c07d40d58b262862009c0d50025037623592a3124d017e72f816b1c09004e00d801300be3c3c5e58be90b5603748f5873909aa133c30791450b9646b440d8765066503767b18295003204ac9978f53095e3f943bb8f0b0b963f8202fc0130036017c68d80dd02ba0e1c28e8b8c81bb006c02f8d1b0b562d7c5ae801301ba4cdc28e91eb0e723c4c5c684cb265a06846598ca10182) (ReplayFast.packedGroup 6 0x34e082800d00821df493d80f880a70414006867f0026029402980d300ba1ddc97d85cf099e04b42a181dd1242504a0eec7350e861e2c3728ffc825b4bec26787770f6e491c0d380410efa49ec4968389121e443416088630dee422c12a83e681a711cc33f80410efa49ec09685a90b3e034c584412d88e619fc24d859f246e216466f81f30fba0a9421b86270b8a42046e84053801a19fc00980410efa029493d90d100a6491c3db877725f6173c26782250e92150c35386b30e161c143c4892f117e08248e18709277a17ac25783d91ff9014e082800d0cfe004c020877d014a49ec868891500a61d2435386b30e160dc42cf80410efa49ec33f805308e648dc42c87dd03e619fc3be82a5086e189c2e2925b2102150c6f6841f0259014e2398b1d03ba107c2cf805283bb1bb47bf4105801a01043be927b03ba003433f801300821df4052927b020a1c6438f8f1303d3069c1c4811303d2086c18286f724a60f9c12a877683d31df42a7830d216226aa089c7190efa15f43ca879d0f06153c57690b1163d0416006867f002601043be80a524f6434408287b70eee4bec2e285cf099e07a42c68627110a1f940898735170a479c5ae8b5f0e8507a63bb85c5248e19fc3be8f130546107c9b482791e16083410c82170a9e41a43c4412d95c6271c83890990f21014e1b58b0a80270294020800d0efa004c0f4867d00a60404096871d102626f2096c00d0efa014c0f4867d137e04b402e90c5066104b6006877d008202940298101002607a4061c67d08e626f43768f5880a7004c00681e900a61c742a9405383d211cc009800d0efa1f4c33e80a5008204b4262805d0ac61df43e9867d08f63dac087805302de37a411d8e4480a71df406180530dda37a2096c00d0efa1d34585801b04322a6402e8f0b0c6604b20f4c0131e05030e00d92e11612084c5274013814a0104006877d0cfe004c06187190e3a07a4080820b00ba167c09689b4841711cc79141e98e3a1c643be867f08e63c8c02e859f03d2048e810812283d304b41a58217061904b63be85af060a12bc84a41238c663c2a061c00d0efa030c096805d218a0cc4091412d801a1df402080a50186040400980f98cfe11cc4de80d38dda3c9a061c329073200343be80a5002619fc116806503d2034c970859f018604ac10c8217041625bc92d87050bae1d1a061c05d1e1609e41418331066a030c0cf812d01f20c7425786d1152a1d1c9be833320821c2c382841507c60b3c14c82f31046209c0f9885f0c46121491b4331a5f6082e368813d0e8d034e33f859f01a507a6345801281a71df4585801b0b5e082c10d821914e22bbc50184250662418456c80d3062e1ff40f44331963a0c142b484fd16090ca6006867f0efa1d34112c88f1c31004e006877d00263fc40eec67f03ba26f2091c67f137d04068109061205a406c92e4013801a1df40528013044a163433f92e103ba2ae41e683e1149e0404091812b04322c242ca8dff0fce34445608166824710447854101801a1df40528013044a077433f92e10b1a2ae49428aed084a0f8452783df15ae0e6411681e100ca3cbc08082190b2a2c22080ca0101a60c5c41887cf02461e941e281011f39089600680a502261c7479741138cfe01043be811300ba077458e902108ba230a0eec6ed1e65044e0208113163a4084830845d203622ca089c1131e65004e33f877d0e9a3c4c38f841f15de004c10d82890fce2c2a0d0c2a512ed044e2fa85fd0c0a2c6c58b8a59151d029674a80a481bf19f423983a4814b044c66d80df001a029408987b7034235646e28035154a442a0d0c7770b8a19f490587e30fba1c0c42c926f1669037e00680a502261df43e980df19e632242508cd10cfa12f442c81f3154a1c7433e86270b9233da06fc0a5022600343be87d3238a19f41558037134635cc38e80370556482c4748330814b044c0068ed919e20aac05281a101bd0296089800d014a068633b8f62814b044c6788ed9241602940898ed919e200dc3bb85c50f6e378c020845909961a4478981a71ea60aac006877d0fc61f6c381885524de189c310871909120e241e985511ec2273427085610efe2c0a052c1131ea633c476c8f5f001a165438e82ab24161f8c3ed87e10fba1c0c7fb886d271a44747b38e3f1ae2129c02b80a5059e06847b0845f23e614fc2668de28343145c1944113801a044c1a8867f01bd044e0d0837102250686089800d0cfe0a940ee837d03422e5c2cf847317822efc15280410f6e1ddc22c8dc70b8a00d447e8d4b1dd22c9c77241a1801a044c1be8ecd067a0034089867f054a0df4020877d0e3a08945568387025606842508d3d02de0ee219ec00d022619fc152837d08e601043be8ee3021e1c746e383870256068419e8e2086fb42e48b087e30e0619fc937859f150509be23d8d98844b0a941dd84e51559044e006867f0a8e07740898b970eb1044e020826f08b200343be81130d9a19fc2a383bf0702069c3bb85c5006a49cc3f187030c4e1c641c489f30abe086411292470a9d0896020826f08b2044c0068381008211640d3800d0cfe151c3bb85c5077e00d493987e30e06189c38c838913e61df436682f10b760b1c1be411384de003402084590cfe151c1c0877d1d96069c0208459099e1ddc2e281dd22c21f8c38186270e32))) (q (q (ReplayFast.packedGroup 6 0x3fdc3bb9135254240242e291c5001e09f42388df8814b003405b869500e603fc052812d80ee11cc03940a588e642242398661025a02ac0c59233205e295c316862f05b20294931897b131a04f41d3839512f904b61b88473054204647cc810f1bf5046623982d104620cac51340ff80e6003405b86950cc204ac0ce816b06e211cc02081c100f644d48e24073801a02dc34a801b1e2603fc76387390b5a4cb46c184bf00e61d6479082a1006a059c04987db1fee11ba07fc0731e26003405b86950cc203fc3ac80ab03160674919902f14ae18b43179263027a0e5479093031e6e256c1688417162903fe3a08f130542061404887db1fee129479b40b781fe046405b81239d8e0dc205bc019122a03fc08c847306e245a40c5819d02ba0e8423d84731bf2394c05b8f96823303fc08c8ec70eb1046600c82491e2604640948f2102463592094c15d22d2292a091c00d01fe3c4c08c8915003611dc7d58d150316057c72e85ab0ece048a08cc0ff0231048e28c872501060b74303884d10ce14f427f853a8233067467040ff801a006400d80ff024611cc08c87b7211211cc330812902fe3742094c473008202443ee885908b224d423d86df1f3504662398f1108e60e8423981191e45048e006801b02461edc00c82491e26006407f812902fe374a094cd6501221f6c2d6856502521c6499684b908ee2b6c7c541298fc61c0c33090b90c4d048e79780191e2603fc045800d003619840c280910fc221b409181b5114e1c942658489024e140c2bf8129099a380469b82011be904a600c800d003604ac16485010f6a27b2091c0190491046e0c282b28227046495a87dd10b24a247a34105893a09a2081c7390b5a430415e93370bbe1a4c929913b0a42147c9a387c70dc2173207fc2a1216903e602e84b1152a00fc20940df8b1a3cd2069cd651e663b2c5f18f3680fb01f45d99084815f223c6008ce880eb006437f8f3680371a6400c86968027151c14e8eee801b00343be80130032006c02e80af17960104067814122864bec3bb85d10b96037c923927b099e034c03a84af266e2a54161848f080a1aea069c5cb0ba200643be861117962fa47b186bb0dda1cc449580d3095e2842057c01b00ba004c00c80cf22864bec3bb85cb015e0c8406f84cf01f212bc99b8a951fca28441618fe31fc20b8a07cc00d0efa006c00980df02464bec2679247015e0c848a180190282033c06987450e62150c83a8939065a1e2206fc01b00261ddc00c8311018704ac02d8f0b095e0d3a057c01b00261ddc00c800d0efa184497d91430282033c0619247024602bc99b85a91e260b0c9818397156102be00c877d0c22034c3a285430c623c4c05783b50542344a069c77d121e1a12061c7770b96450c00c80c3095e0c447f2812b1fc23c2a061c0f90236363a03ac1030a11006e03a801b22ba11cc03ac4bb003701d40b5801a80eb004c89a8013003200343be8611003611cc061804100ea49ec8a582d102260dc4250847322960b4406f407580ea034c1b882d1103a0a4a069c4731f2e34242cc8ed080eb11cc03a8d0c803735940098019001a1df4308801b1d8e034c07f822f22da3c4c16884bf083e1d64150803502fe4052069c01300360104006877d24f63b1c00c86110a360b440898f1301a6041441083f71a09044e00c877d0c224cdc3a281a705b212d45638685131224243878113043626aa082c00d002600643be86110036146c1688ec70542034c411882110323fdc48d900917f62ffc7c68ee1001e000426c827d04660c9c25f401b802644d40098019001a1df4308810501560b6400d410599c208bc07c8105025204b424b8f8c825b246c3f487dd26ae45840468eeb03023722094c475010647cc0cf8741086205bc28c84a511c6165425488510fd104161688f1305120a84069882310421f747fb83b3012503e600c811b1dda344c7d98be31f6d037e0f582311669034e20f920305ea0a8466b40c381560b644c48d63014b0b4479540759dd216647cc401b9e6e0b4433989888027004c162801a80a711ec6d1401b9e6a004e020800d0efa029400980ab019e040400d80c31e05006e052801301563b1c006877d246a1d340208101019e45a433f801b137e1c7406f401b8cfe1df4789871f083e2c7457786ed042a3eac2ca8b0a80270294020800d0efa004c868927b00a62f2c03a92470eee4bec2e784cf1e0619f4069801b034e07742a7890f04320c147859055049a494a00dcbcb01a63bfc38f801a81a74bec3bb805d224e43845a3828320ee1b9c4f98af91fe9006e97d84cf0eee173c3db80410efa49ec868801b0e92150c2a486390e161e2410b90711e1609341d1401ba5f6133c3bb85cf248e01043be927b21a22c74487886315de0b2482a87a30782006a03ac07500a6131203ac4bb00a7004c052800d0cfe014c38c871f00ea034c02e912721c21ddc97d8129049a2d1c0d0907713e62be41c4842b034e2d5a069c0d300eb014c38c8013008200343be80a524f6434403a92470eee4bec48785cf099e218c35f86e3221a470c35d870d093212bc3bc829706aa17ac7fe4075820a0034029871f0e3219fc00980410efa029493d81e90725014e006867f0026029402980f900ba449c870877725f601d40948283049a2d1c0d0907713e62be45a840f980a6) (ReplayFast.packedGroup 6 0x9400d8073018602a406740c3a18206bc92586930926148426785bd018502a600280730032003400d80250026430433080c700ba41dc06986f904fe02a406a83d5093a161c13240d581aa3cec24e858703da00d46ea40d581aa043c6eb40d5854a12742c09289251621643ee90fd1b5902a602e90770df201040af80a8818f1a2c0024073804a004c006801b003201cc28a80c7019f13140024073887e01ca063c00508e60064012800d0036004c33080c70b5643ac87780cf02d612842c9806c819f11cc5e7819f058e38b40b780d4818f126c1d6858708e6031a036c47315064a2c6e34005800a00940098ce0800b0014781405fa48e1a4a002c00d00be1a5489a800d0036009402f86950e76001406793371f8e1a4c2d68d83248e12fc7c88bff1b023e2c218816700da0b4454340cf801a017c34a80050cc202dc7c88f8d092e360202fc005001a006c012805f0d26491c790405f80be0014006801b2182033c79080d3825a03e2067c0050032009402f8f2100ba41dc00980df0df209fc33540a9a1ce26b2039c1a70e7a16b49968d8300e501d67f285e314e5017e00c80050a2a3c82002c005004a004ca0240059e06017c012800d000a1a5403a9337263101d66b2800d000a1a54230801b004a19840698a930a661d0202fd32f001a006c01280050d2a017c230866101a62a4c03a8431097e059c06080a91ac9001602f8025001a006c21f80132182006400281a70e7a06bc92586930b5a135c26784930a4216f403980c3a1da41fa039c3db058e1f1c1bb83ec80bf003400d80252182494402f80730d2a00149974073847649440c6843f0e7644fc2ea82bd00b2089c9a383ed039e03249d9405fa65e0094006801b24a2198400280d2802702ac5dc400580320094006801b087e430400280c3002601cc79885ab0ece017c6c98d8d16f64f6c6a28d37054a146487984cd11221f840de886d111215d429e85270a4a194438c89930f8d017e00c805f054a084202fc05f01fd004e00c808b00263cc406780ffa1d636346ff81670401033e00c808b0026359402fd0eb003208042ac805e8187001400c808b01be1554335400588c20094006801b087e04ac0cf800500e63cc42d587670966087c0de81d5018609fc086857103a61ed44fb40c38032022c00980c3019e364c6c68d5b1a8a172413e847e819f006404580130402472476981ca8187364425380c280e70d947984005804a067c09580d10032022c230800d003610fc3be839903c2128c03980cf0f621ef407f827f066a043406f8f2f000a138413688e71482290c51486eb085103fe251808b002611dc002cd911f5639740e48004819f01cc012819f001a006c251812b0032022c21f821f037a037c23b80c39b223eac0028e5c80e7009486084770aaa1184609812e80b711cc6834025804a3bfc02d80ff00b600340398695016f0c44057c0c30eed01ce006801b00b6033c01290c10cc2006403980b70a2a03e408980af19b5044e02e90770df212c454a806102be3c2c870813113e608348c98750816f0184067805d1dfe4304330831b0a2a04b40578cf319f233d45d88464815f3bfc0578d731eda39041f98f68815f30045d880910fba21649448f0680e7006402d80cf004a3bfc020800d0cc23d7c7b28cf10e4a3fa40c280731bc600d485988830fc61f84244870310da22e43134073804a3bfc02d80cf19e200647b28d71001a018400d805d21820c6c71f83f303023d8202dc025098a12ec012c07300ba009402d8073004a02bc05b80cf001a43043308019003604a40c5851501f2044a0c5cd7d1916043c69941298252060609685148253033c089847b1afd044e643811304dd009602e800d248e1ddc01292fb0252006c2678b4722862e342e5820d11863f847f28ffd230a12bc09c40af80e60174057805b80b604a634a800c823701747fe918525f502be05b8073019e003486086610032006c057811b025211ec68041299e2a043c6e7411b9e360184067805d00820c6c28a812d19ba3c5c78a8587067502be06781290a2a02bc07c811b047d057e02e90770df20224128877682371284020811b07aa499c2c387748237046c79d8dd50b0e00d44d14129819e0174030831b0a2a04b411f811302523cfa096c05d0256230c2588a9520ee01842d5904109ce222421a84950eee4bec073821e82533cec1f98e30816f01cc78980ff016d046e0c282a101221f8c3f0870310da046a07fc05d001a491c3db877725f613542678025168e006c34a85ad22861ce45c6862d0b96295c487820d0756230c82a86330f8d009697d84cf09aa491c02e8041001a4304258801b1fca2a542d6864b0bc6193c8e186bb004a009c396871708024bbc3e340b780e6017405b801900b70c443bb812b00b6172c46184af1fc23f9205bc00d0d2a3c4c03980cf00ba010400690c10cc20184258907700362a5407f8129016e345c7d68e0516a63ed427390eb06724b1c07c81b9135a20b416692691ddd02de05b8ce081f3017483b84b109ce0ce496380f8816f0a8c09480b681ff01cc79a805d019e018418d8a47001a3c4c3308ce1054602de02080910fc61f84381886d02363cba052c8a70912049a039c00d0cc202dc34a8073014a3b1c00d85ad0e724cb46c1812d08e642241b8847305422b0c04887db2296)) (q (ReplayFast.packedGroup 6 0x2a4004814f001201cc08686670c1201740c59283251621643ee8e831d1236e400180c2801301cc086866700ba062c0bd83e90b36509c0048f170a3238cc90b8dd68153043403f8149197a331c94180a910ad020603f80f10296185c72580808297199c1f4813d05563b3a0a4c0ad20622d1c99a40f180fe052430b810d029603c40a7c5811d11052e14c931f2349052603f81050cce4aac42b859b021a03c414c931f015333940088c8680ff01fc10b8149015201fc086805d095e11ac27380ef01c6185c020917d029602e474c8b450f5605ec34a925b01da2b944a8414b80fe052c23d8ec28297021414c80a900fe0abc086813d0cf24a6c7c3414980fe3a3c054807f27c24afc3ed87df1fee3fcc3fb813d0cf2052473982011b4905260bd810d095e3f942e0805d08ce052401b80351b95052608684af1fca170402e8041011200ac05f8467204a4bda09ed2bf0fba21642cd84bd090612140f840a980fe0434077821301520434077807f199a038c67d915b010a0a641578d03027a43c2054c10d199a325c8ad805d095e3f940208cd90b8202a409ec6791a5102a608684bd081a216465c87f50112119c653802a80ff02a403f80e31e0a04f414c82ab010a3b3209ec21501e323f42e280df8eee0432054c07f021a03bc671407f815201fc10d861701020a640428e4a8103020410a928310b2215c3ee81f30122023c9e38531287502a6333807f0436127c086805d095e3f940bd859b284e486c9858009006e0a6428c80850b82387c2338dc280ff086c08680ef0c2e089414c8085234a086c112829900fe0216086805d095e11ac2738fe5005a03bc020828722fa02142dd92a30bd609641a4813701e24bea042c05d095e11ac271818b0082496c12e825b01e204f203fc2250532127c3048667021a12bc7f285db01de084c941885f10f219143a9864707fa218440b885903e6017423584e30c2e01042e08085011214a423380df005633b42db941f0aee17140de814b02a2496c55a926b0a960fac03f40858c12127c333928310be21e49e088591006244451e8cab010a052496780a881bf04342578fe50b820894077821b00ba11ac27184e700820224233802b01be496c99485bb118625ac8d140df8532185c08684cb24d6152c06f807f087a053a112c10d01de084c480414f87ca053c1f6421b821a12bc077804101723472071c61705c21a04071822505c2086c07181050d02185c81886950b8a029c3be85a50b6648dc42c81f30cca1c64174421b81c61a0417086170436089605c801b8d2a006c3be80a68437038c08282e10c2e40c499a85c509961a5405385a51e82220438e88750532216498d891117e108664f988c28427164c10940e3821a03bc34080e30906121424f8ceb1d1e3d0415285a103e1085e23d8fca83e3043402092bf02f607c2071c10d01de12bc7f285db0d02038c1528ce3197a33ac955885f10f20dbc64340e3821a03bc02e84af08d6139c34082e10c2e010407142158b26168474340e38172449c8708b450f561a5492d80e3118e25dc11e82c68427168466240ef80ba12bc23584e31fca021c81893350daa4ca426e88c301da03bc8e3931a8423012c455420da366371a105c985131617bc4c34209a3f64adc263420785c21984344800a8403128446640df8b36037a093c127188e313a0f5cf3f00323d020f4c1a7264d07760df861883a70ab485940e584a6035407241cb8682135436b41c9837e46048d44111a66a06649b28c4923ba47d4088802124bd07065938458834710ec34781a2836b0c9c4f241af893e3f5a0d0c2b70e8a069c954418b8dce0b5a0c0cda90cda368a0b8cefd0cda3b420b5d27f0cda1a0c6d5415f992619b464b412f840e190c1c684d5099e0cfc1a691ad21bd04b61b48fc48253198433880a681d343b419b40e58ca243b426d84210ad9038609480e501c203a41c741298486091c98d80f324c5049e0be81711c250466330867d014d00467fb8010821b11f408640ff8fba200c9c091f68023071c07f8010822711a490b410d88f63182004c0810cce127c56480092685040e45888e511ae236446d83010496237207fc63f19a503e61c887130e29037e941908f2835035626984c881a7376471a8bdb242d033e68092171949029615680a4818f0ab409340c3a42e4cea05bc177100a506a057c529201902a63048519093e4a0c564885910ae1154229891121ba14ec53c87230e361a6a03dc2a921e1004628b801080e7182433388a68037006c2d9859c80db19a459e82d1110a20a4852405f9fca0174481400d82fa1614006402585420a8c68b40138cd222d2006c1c7157a444a002c00d000a0094009823e801b0014012800d0036198403986950e7601b403d93371f8e16b46c1805f083600d40b3885308e63d5c2c3934280f7003403d806d00e61a540028661062211cc7aa810f1bc101ee00680730d2a02bc067806d801a006c01280730d2a0014330847300da040c02f828e80db00340398695016e001400680730d2a01ec89a84730cc201dc250806d2296164c08c829d1dc501b6239806d15063b8a03dc00508e6003403986950036009400980410cc204ac5498077038201ec8e24073800a003400d80252182198403980c30152031c02e907701a61be413f85530ab6043c6f340c7801a) (ReplayFast.packedGroup 6 0x45f403f8073233e096414c8081237237c404887dd10b24c1c3368f4a8103168447e834280e70abc039407fa546476c1db407380e6124425789f3076e4af48d1407380ba11ac95192bd25e5013e34082a50279010e086800510d633bc67e8b251a15006e056942c8007000c34540119e222894716400983ee013c8cc400380fe006c743807f0036000c0f580110036002479d82751acd002600485530037006c03f8e8f0036002403f80430cea19b474b4043821a006c042814100fe002405c87770102010c0ae931b0c5a18c416c8e8100e614d4562407385a23542021c01b021a01fc97d801109960a2c744401b803604343bb85d10b96171497d84cb2286050403f8009002200b402e818b008202e4043807304e21aec02180a901be059404a40df8cc2037c76d8f731af23ddc89991ab096e180c43780010e56207c999800f053208da06fc10505b61a1c42e8fd281530414086859b005a010425e885910be2444413936f012a0a2c7b98ef91fa639bc13e901724fa3c5a04ac15d02ee05f4a1f8e4f03c637ca021c009008619d43368f088087166c08692fb09960044082807f001212f442c891126de1ddc0208141017201cc04085c522860254316931b02ba0a2c05480431c6502a67838e33202e375c42c88190fea3c5c0aa8ece812b0b64562809502ba05f4a1f8eff05a2358204ac53f148a1c6404a93328103004403f85b0803701fc0018f510022002409482d9002201fc00181af0b360024086801b097a02e442c8087266a1a5448884cb014e4dbc3be85b3084e2b14039848d010205740bb931b0152041c0ec90f914d102a669d82d11bd502061458a45032e39b2039d335206201747f2846b26520862033c519037e130c94b4011821a01fc07783c7001301fc0088e8700120044039810500fe000c01680671ace07ac79d81c701024a1c3368f3c8103043402e818b091605cc0bc81611baa3c5406f8e3080cf0024008810d00e6041403f800300ba062c7e28fcf025a366c0e38fc90cda12f42458ea11c3a383490b8089172d0026004801180e601fc04080111d1e043497d84cb1ada2e747a44011810201cc03f8011015203c408692fb099600b402e818b1d12019c145816f030a384c7418db901bf05644b240a98022021603f80031d190046040810d00e6041403f802d00ba062c008848f25f6450c2658085015219b40b58ed11b3a36d437982a71afd02a60bd921b051600dc6ae4085821a4bec2658b9d010a19b47a24085821a4bec2658b9d2286486c01b8ece80230204039807f000635ac0bd859b021a04140a4805d010a45f408b80a90cda3f4400881c7287102a6955885700223d1a042c0850cda05c47e88037123a1902042d2ab2436215c01b80111ded02060868149052a04340a4807f197a01cc086814900fe000c016805d0316020497d84cb0eee172c0428c9102be0a2c0bb816502fa320c64290631915021608687770b964bec265802d00ba062c188856d08f6348c28b864112224c740be888d02b23402040cd25192a004442b82611a4d01ce040807f1d1e01fc0408073021a0174257846b09c6139c7f2802d031602142478311183e23143bb91cb265221f446183550422075c23d8da525a639ca042c07f00060814040c07f01023a1c0408009021a0174257846b09c6139c7f2807f000600b40c58f3f091e0c4460f88c50eee472c994887d11860d5410881d704de4b4c7184081821a01fc00180a9228639e403f810d0152021414c80030292020415791431d4202443ee885904c23d2a040c10d228612bc0168213199602043368d268153127c03f80a901be038c078c66d1d15038e086805d095e11ac2718fe500fe000c016818b2546038c24792fb02820c4460f88c50eee034435791cb1c264ca40b788c313f603b496588d911c22354472830b0c56508c0ed86050f320bb2071c10d1cfa164c08780371b824d0c2338e1c81bf02a424f810d00ba12bc23584e309ce3f94170807f000600b40c5817b0b36038c33086710cda037c99488c3022e4a8c768887d1fc600dc1a4835523ee04dc3ed87e101a2119c7fb8ff3122607f420b830f053203c497d8a11056e27ec07692cb01f2040a078c181119a39c2071c59b02f6043402e84af08d6138c2738fe500fe000c016818b097a4c2c90d8861053200dc40b8777265216ec461811703fa105c951887d1fc60d2418781370c56119c07192fb183e2844a1189fb25961bec1f786c281c7357c2068e24815304340a4807f01522412061c349234502a603f810d0292084c2578003005a02043368ce68103127c086805d031612f442c891119d2123c97d88c509964dbc655407f821a01740c58041000a430405890e3218a43841ab8355023621f47f08be124b5000e03f810501c6185c0018119089a12f442c891103e6006c05c8695014e02043be8f6f1ed235cc74985b30eae071c53492551619020630b8695014e4cd4265808122d63dca040c61720621a542e2941f014d000e0018f41000604340a4807f00ba062c040917d022e1ddc2e28ce31d0e199c3048f3b0b1e4a1c93a885925f21f746b387b31512375490b8e3081030204001810d0eee17147f78ecc8103000c004c10d0292338a001c07f00063a3c0398f4900123d32039c10d029233aa004c67907d1000e03f81050102)))) (q (q (q (ReplayFast.packedGroup 6 0x39442c87dd0122330407084670a5214ac51d40e5821a001491b856681c305742058cc081a70434004800510d601ec04580b900060f0c743407b80f614bc0868009000a21ac013800309623f942f1805d031641dc01680410152021c81893350bae09c43c580cf89ba094c62c80e70df227cc070923c815304340048005120901ee0868009000a21ac013805d000641dc03d86f9015202e4043903103f64cd2054c3c303de331203dc10d00120014435802700ba062c016800300521edc6628077810e0392014c10d00ba000c83b84e309ce009c0c58009000a00b402087ab067202e404390310bae470a013c003021a12c47f285e3003229ca010c0b108762f1c0cf812b03aa00848a340098006006400482c4803f0abc0134009801205b200ac68f08762ea44cc80150e6e407a004c10d0d1601740019077019e0a1c785810b09be006406d818b096201ec1578029094211ec00f90c100823a2c0bd859b0012309c0698e351e8a0344a1384e3026e19f4074832f06f63d3c397935e805311ec03d810d2182000c03b80cf050e0abc0148f0b004e3cf2014c0cf00ee11cc23d886b1f2e0434143801f08e611ec03d90c1035a301c6fc85a1023a2e440de81bf0052394a03bc47308f601ec08690c10006006406d80a900ee3b4206dc4b11fca178c06d4077803e482c3ee8859055600dc08680b1000611cc23d807b21823e5c03b8f9b22161b7c7d2866104d503b60df93be804f017483b810b09623f942f1818b0f6e434497d81371552009c95e40a98162010414388a901520b541698101070a2f44881407b88f6007c08680030d1600642588fe50bc6036c03d8f19021a4a6c74540db80ba2d0c539407b88f6000c345810d00ba007c04590c1003201ec067917d01023cf2067c10d0006006428a868a8103017483b810b09623f942f1818b0f6e491c3bb90d125f604dc3c58aa913e60d1c85786150eda03e42bb85430e2d01ee02e8b430a29016621990e2803f000c00c810d00f6006c00f8342802b043c21d8ba90b560fd2004c4a1021a14640b28015037e130c004401f821a01ec00d801f2182000c02c821301da0a1c079847b16d6500402e84b120ee3c2c7f2810b0bc6033c3308081217a10f416a865317920e0c8ce87cb1182138c2d840cf821a0a1c03d801b28023c2c08b805d000641dc26f8c93094233245b5801f07320b8420684bd196e216442d8861242e033c48887f510ca205c47584cd261207f428991bd01b6071417240f3821a01ec00d801f286d0166086807b0036007c86080030032010405880ed050e0abc45480a912162c8c16a82d3070a440c34e86a716c601645a58b6b16de1d1c266871d0dda2bf2076c10d0006006403a810d00f6006c1b8402180424a9203dc10d00f64c8411f407b803e01ec08680ad205e30941c9810d015a40bc04c8003003240c499a8273209a413c07692b301e60bec1ca895a80f7000c00c8343021a007c0918003003201d403d4129899a0c9c08e80b680f721ac02d812908e632346848cd5094219e403d412988e633f2091c00300320434058812321a601d62588074824704341b8801f033a000c05886ef003209ca088c0b1050e1a3c87584450b5643d4892843305a626747fa81b90445043e34784450ece16ac8f740818cf219f4695401f821a4304001804101024344143801f00ba1edc92392fb0eee12c4785907708d22d0c26785cf0f1627cc97991c318b21db41a383752142009c2bb82590a860abc07c8a9e81e30a1c02080b11152068c16a82d324f60e1488140a98d1e0c52040c0030032043428a801e80ef069c21d84b30a3a2be40f485a90712135426788cf11a24f343a192ad02623fd444f802727ce179413b401f821a000c00c808110d611cc1b880ad206a0734794801f0cf23c9a00fc0770b42128425e8861102e38b40ee8dd0800703c408781110006043400f8005005a010402e87b7248e4bec3bb8b47025a062c267824d265202e487692b71ffa021c05483d8803f007c078c0f10221007e091801f08e604340018129050e452c096c7b725f61ddc78585cf00fd04a600f810d0a2a452a091c10d0162043c8698111803e0b9a087c10d003e1454173401f88e6007a042c2b70e8a4cdc21d81a724a60fb4097808506be0d341ac869d03be2f1c19f4085856e1d1421d9253034e0fb409784d9034213540424105a5be298492d4103a2a60d0426a925a80e7327c8d98cfc803f01cc00f80f186420434001804100ba1edc92392fb0eee05048a1818b0c1e133c2e589390e62025400280b901c702a403f80c39e164ca47fe8139023502563bb85cb02824bec058807f1e160c2417e863680ff010403f809525e6042c1a485eb0235025602e8ffd08d621f424880c280e701cc04a801e81bf1b6c76b82a31db902560868005005a000c020805d0f6e491c97d8777031613542678b47012a43b434a80b9257202a4053877d08961bc42da8789052e1de418c8ffc8153021c257870901ba12643898110812b145408640858876069c9ad838913f6134419f408182460432039c01f021a000c020805d0f6e4bec3bb81490b8a2d1c05880810a2a0a1c8be807f00e6467c12c82991d1a18243338621110a1f9448291e708f636fa040c10d00064bec3bb8b470162171402e81490f6e127c0208515050e) (ReplayFast.packedGroup 6 0xc6d941d7800638ba0eac0031cbd06e60018e60835f000c71141ad8006396a0d3c0031cb106960018e628347000c72841a1800638fa0cbc0031ec5061e0018c76830b000c7d9418180063aba0bcc0031f7d05c60018c1282db000c781416b80063cca0b4c0031e71058e0018d6482bf000c79b415580063e420a8c0031be9053e0018f8c829b000c682414b80063e2209ec0031ea504e60018bfe826f000c7c94131800631ca097c00318cd04ae0018b3a8247000c776411980063b62086c0031de5042e0018c568203000c73d40fd80063b2a07dc0031dd503e60018dc881e7000c66b40e980062f12073c0031a2903960018b5e81c3000c6c840df8006360206bc0031879034e0018d708063016c018805280d3017401d80870eee04b42e7824d04a23f841048ffc80631edc001863d00f63b1c0d2903d01a63d8c7018d91182631dc16890ff023e00c402887e90fde1fac0f9882703ce01a462a931b057e4a9c81882990d2a3eec1f88f130b8a095417a81870c4d034e76380cf8902009e0018c5c801f1574179800f004e208a054c0030ea901ee0018d15022a028c03d80b10a71028e00180050a7101ee0018d150a7218f40a04073895e0c7a02dc0031e5d014e0018e84809f000c1cf404380061d0201ec11701d900b60fa881101ad009e40c838a802f02b489482b1002d008608e837280131334a0e4007a18200f4010400380060024003801900a50026086868b000600240028007005a009c03b80b90786010c02d8073009e09ba039c10d0012001449e405b800e04340048005000600b4345802700ee237a021c00901f500a65b6920e800f0434021805d03160024002802d004e000c83b807722fa042c05c90e126fa045c1e1802900e6016c2588fe50bc6001c00c85a10c6601ec330820705de4ebc2718771014610bc78d40a382f6107483d92b480f7043402180410012001402e8003005a009c03b80b920ee45f408587ab00e61684870827900520f0c02d84b11fca178c0c580070942006425e8b211e364a5470e8e1b1c6d01de2588fe50bc6017483b8041010e40c499a878b04e2094c4f992c5048100a602d8043004e043402e818b0006001c0048005005a006403d82070d0e00a403b8d2680f701ec0398003008604342588fe50bc6009c02e818b20ee00240028007094200b400c80412556103442b92fd0146021c81893350bae1e2c138825318b239b2051c003000e00641a1407b80e6168402d8003008604342588fe50bc6009c02e818b20ee00240028007005a0064020807b010e40c499a80d30bae1e2c1388f1b1552094c62c8fc51cce285c0b1407b8086001c0868009000a000c00c80b90786347a039c007021a00240028003003239e202dc0030012001c00c814c8087001c00180190751001e0868009000a001c04580b90d16438413c807b094216840218681054a07b491b800110b2217c42b87dd104e3fdc04882f703ca028a021c10d00120014003808b01721a2c89390e106fe01740019077021604dc31983c3005a062c030836109623f942f1802700f60064021929500b601cc330811907ae138c3b8842e80e701ec004840d1c51016e0048552808700242a98009021a013c94d8efe800f000c003810d09623f942f1802700ba062c83b807b0012001401680410086034c05c917d0786042c3d5929519c6016c340840d1955016e3af840d1959010e0018007021a12c47f285e3004e01740c590770012001401680410086021c81893350bae09c43c58aa9019d010e03d8007021a000c2508009000a02e41e1943700862c9466e40438012158a003c07b08e6128400485a1000e0e64021837106ce4ae4262923710b224440088f2319fe3742021c07b0b4211cc2508009000600641b88043023212f442c885710323fdc2628ec91e4a45dc007800107163c9a021c07b0b4211cc2508003021a010c02d8681246e103442c81f31d920a7c7168777216e401a02dc47300124572021c47300e63c8a003c07b0b4211cc2508009000e010c02d923722b9016e03d85a108e60024001801910b224440f980a90232016c30f8f1080b700240548861102e01ec239805b1e4601ec2d08861102e038202dcf550f6e016a054c861102e21640f9891100f611cc2508f1101be2c9405440df80f611cc06f8f2300f61684070c47301f9037e001808708e604340048005005a2f9c7aa8b2721a21edc9568de110e6077471e4007808601ec0038473094200247808b251e2102a60048f5924463bfa003c4731e460434020807b0b4211cc25080090006006406f87b700e6046400384bc80e711cc0868009000a00b40018bd11651001e430881710ae3fdc42c881900b601cc8d980071bf101ce78b816922ed001e430881710be209c42c881903e6001c106405b9dfe3d5c6f081c7116d010e03d85a108e6128400480030032010c02d8cef246e1edc430881700e501ee03d810d001200144358027000612c47f285e300ba062c83b84a1005a010406980b922fa0f0c08587ab252a384c0548e870b2605bc07288590fba02445808e8081530434004800510d601ec05480d3804e043402e800320ee021c1b38a2520624cd401483d880f70434004800510d601740c5802d004e000c83b807b011645f408580b921c24df47f484a100820f0c3d580d30b26)) (q (ReplayFast.packedGroup 6 0x4a411241ed804a034c62f91b504e5078609881490085060e0028026815718f413340858cc23f04005401781c6009c0f08085030602ac94c80170009060e0f08085000a46d40ce8ec704e5041e0c88106827f060c88f4077827e01da005c2e10015074e1ab83528363135455441078112041a084c2031ce9018e084806281bb03846ec4085810a00c406e9135000a009c256816d05a220dc15282248357120411940dda6260374018419583ba485c0eb417f8466050e240823081bb037409bc0e3004d037e10984810261037605890d30ec10216018808501ce501c0a690d504f1033e7a284771e49028e2408f3c80f7182416e403180a603f403d8031000a05b48b087db1fee43fc013403180621dbc0b58481218e009a018c0530062001406780dc810b028c07340318062037c042816b090209fc08fc311004d040623b814a810b040408f808501c712040b540858c7a04dc0718231030e2eb40424137a626053c0a88bad044d047e10a9197042504067688481021618f423b81ff01c702c40a040df81ce120412480b10c7a501c0a0814c80631edc01840dd9da208fc630811f00663c22018c16b0062033a042d197043500c601880051d1618f405c847702822b82018c0e30062430431e8085218203740c090c101ba145415d40dd8a46073c06f403181c603742978031020214bc018805302060104291863d0162063c0648b8d028249ec1268137029e08fc0bf832711de4a740c24137840a063c2918b8d019205fc1938a2f0dda23bc09b929d0411040601b8143020236fc74f8777048a4bea080c1430a2a040428a81ab0e5205fc23b8e9a828714540818523010602c40c780c9049a050c119814f047e2d340e9817f064e05e43ed85ad04423084515818509de155c514414381c205fc0a140e381ba14bc01880e3218218f40ca80858e8a021411b809505760602042c0b1028202120d5c4771d5106560b5851501c214540b381438e5203e623b822681c70374297803101c606c407c410188ee36ea07cd0c10c7a08dc126827503da06041538729064e3ac4081827f14261ddc318809481c702c431e81410edd038623b815081bb037408040df80820bc435490e281bb02c4768863d0282072a06bc2ad0125030e0cc824d01861c82069c03100d20092019c03300a209ec20740c386821b4c36c936c8137048408e81f080ff04bc0d0848703d501ce0e381ac80d301cc03f81e1008a18f407080d30cde01a4134809a80d3038431e806908ee037a03fc0452642035a022c07f018607840c380dd2202011405d40dd833206ac14740c380fe078431e80c305c20b44337809b8176026c16c86951311030e03f81e10c7a030c09780bb024240d416c8269026a24ea061c0450356066403f828a818307c44998207023a162c89c407f83c218f4034807f01824ae40b8824d029e0afc009823281834c84784407f8c7a0784034827e80e7058c0a1802d83c200b4148863d04de02ec16c826912d100b602380f916c20934039863d00fe065c168841d0f6e295c11f811d007205d4193802d03be066416c8a1e805b06fc060802c80ff011c04381e10c7a01fca2481950332148c5c484cf04fe01743bb818b12724784071407f808e021c0f0863d04fa01743bb92fb04e21edc8f080dd00fe12bc061427d808e2d8412684ad02320b44337827d053611dc8f28283837e068a08cc477027903e6039851502d611dc074c13d001e089a039ced10506011c5b08087023203a439381cb049a1edc24780f900e605d409181c70796444a141ced10a2a072e23b81fe82870a0c0a191b501ad050e8da81e1057247ec09a8047171e41e414481cb049a4c6c0ae8143036b12041474143926607c40df811d00720c9c06081b5005a4fec1ce814285070a0c0b140d781c2120406b428385061edc0239079049a072c1458199237e4adc181830102d608940f081350cc627c40908026851f08fc24381de85170814013848703ad06d608e81b4851303e40d7848702150a0e31e81490edd09fe23b8760804b009467142778902339a007c27d0cde0a7c00780010ab9003e13e82d10cde0a7c0074025804a00c2107c1e1049a10740ba894912fe1124107402581ce078431e827f009e09dc07381e10c7a0a1c096802484ef039c0f0863d04ee09fe05c8477029a050413c427781ce09dc13c4095891e1edc04a42778082039c5bf80e50c7a09dc23b87b708b20534267860f012a1cc449c42798902092213bc0e70a2a009623b814c8007000c012427580064d12137c003260109b6001935684d7000c988426980061bfa132c00321250986001903684af000c12b425d80064b9212dc003167109660018fbc84ab000c5cd42518006305a126c0031e25092e0018d168493000c61a42478006330a121c003196509060018ce0847f000c701423d8006307211dc003181d08de0018bb68467000c7dd4231800631e2117c0031ddd089e0018f8e844b000c79a422380063ed210dc0031c0908660018f66842f000c7af421580063eb2109c0031f5508360018fa88413000c7dc4207800631d2102c0031ba508060018e0083f7000c70341f3800637fa0f8c003188507be0018b8683db000c6de41eb8006378a0f4c00318f5079e0018fae83cb000c7b041e380063a420efc0031cb907760018bd483b7) (ReplayFast.packedGroup 6 0x1842f1822b005602fc5dd8204806f07ec951811d099a4624015400f84da47dc3ed8855001e0fea00bc0170449009608b8f0a802f04dc00b816d006e009401e87611786075a01ec597050e3c2c08b81d7007306fc07f880f01d900de01282870b2e05ec0b58039006e093201cd21703261b943708a0c806f05ec05285fb169d00c60df800b0b2e2f0c07f8155101e00f47854017826e005c012c7b700b5005e0bd801704ba024200bc01b01a21f8c3ed87e1103e244c12e802500ea03f400b81af178607fa00bc17b0b2e1724505871d0e46005c016c477034500963b781ed00bd006e005815e802f05ec7f98037037e051c1d881f9288a08e2009c04d090202a483f845902e212c42e781b08023002c2408258801b0974476400b80160522000c4cd02ee04745cf800100dd002e00680250116006c00b863d0016021416880450106037489a802d008604742cb8b4905a2004423b891b1da2077c3f488330fea04fa008c14f03fe068c337837910660932005c00b001a00940188093007203740088069008500462568597099a0284008805708ee50f411981df002628941264011895a089c304806d00f60042050c01b01d1024e168801b002e18f4022c0bb014100c60128031003604bc0cb8119007318f4075804501dd002e00680250116002c0498083226a037408e8025003600b4021859702ee133401c805708ee19740c24085804a022c018801b025e065c08c808381660c42005c01b002e18f404182d1010a1a54005877d0b4616d416f4039829605440ff80392821024e01280310036005c05d81350136081c880858b038e250408489368107006c00b863d0386079434a8197014e198c3be85b5015500e60bb803900df047488a40258036005c31e80b901060b440f180d30082050403780250086037401a811d02e60b6449d8949041e066c0c087e90fba024c0ad826b0baa434496681dd135d01be0f1801b002e02e431e808305a2034c0a080410a5e165c037824f0baa0b644c185b70b621554073873b057a263431d87b10f7a1f044c7820b13160db44bf40e78a5e2e640dd894881a702e431e80a1826a026c0e4400f838e4e1a006c00f032a039c04580b300b62294126817d083a0b442cb80a1001a14bc07d863d02d611dc09380ef01a6068a093c0d3035903ee45280310036005c904821b1266049c2cb80a081cf0654007863d0036005c05c803101ce009407d8141026611dc3db814a82671edc10940fb826245b4840810b04de061c148829d0cde25b4316896681cf006c00b80b905a200c431e8027028201bc2ea913f09a60b6407381330dca1b84105817081cf14bc2cb89830b6e093420e817d12fe252422487bf0a1e13b44c5893b09fa2602037c0fb029e039c768891b02f63fe403740fb88ee072c5f2814c801f078c0ca82d10062006c00b84ad0c7a003c1b3824d083a03ec10d87b7042a078400982a32582052c0e380ef0419086e05d9035026103ee1b3824d05a2006c31e859702fa08840c8869503c224c2007c1e301160654059821b01f608540078212843700c400d8017043603ac074c16b08ee03a40e5422185a21074036928d03a9086e11880bb00da2cfc12641e3832a006c00b80b905a218f434a89f503c318f427c41d382ca05ec121418192360a0c5ec411f8b6207644b08073837e01ca069c01b002e18f40c882d904d209fc51080ef0b61020e018801b002e18f409780b9028202f2019c0bb206a085a018c03100ca006c00b80bb0066091c0f1902f0532179c0c04033824200c40198083016714bc06940338902006c89a819700663b42041c4810242019400d8017017600c4256863d0d2a0fc4073808312864acc09a4031805e022c028801b002e02cc01881e320ba44d475840b3823e0484032801b002e022c059863d0f6e04d40ca82d103930b6449d4195803605b208fc01b002e12b408f81e305a22c0441b411f8902084c00d84ad23f21f6c7fb82692051046e0b987b3038e4d3c3f0401b81c6006a04ac7b71bb1020e090821303be165c041401b812a009c00d91430449006e08f8287007e006c0a4863d0c12300c0b581dd0cc6229c12682af032a081408e84cd16a629341fd832508ee4a44227876103a6046a08fc16b00b60a1c00b863d025a09fa04ac09502d503f60a787f103bd02560e4809504fe047c01392fb00ba1ddc26585cb01fa298c2e0822b06b6046a07ec01b029203f401b805b03ae165c456900f26dd047e3db8095839209fc08f863d004e430497d805d0eee133c0c591ad0e6202520e4c1c90036052410d863d03c21edc02e81ed2546298c1128609232e03ec60181ae8437006c0e5919701f1072600d81e10a2a0722101cfe12652428a0f6c491172d072600d814901c205cc23b81c883c308c48cb810a839307fc0a88729044d006e071801a827f04fc1264149802e014a05bc2050e4a165c09084cd016e4dcc1d790968253120411f40638112018c37a408382ca072203dc165037e500c9b7401b8252006c013852f002e12b4041863d048246d4056922d02924acc12682610ec211dc119807b03bd04a631e802501a6078200dc01b004e4c84120401b83da009c297801b236a0c4408a401b8082005c12080ad0036404c126829900a6165c11081290406086a110c22f0407182484b41298b2e))) (q (q (ReplayFast.packedGroup 6 0xce00f8009003a00cc043803f00b6165c0d4804b013e075c0df81650a321d8450a8145007a1fa405f81171222450407b4033803e007400082e10172016c2cb80330496075401c8bc3022e449c11340338002007c00e82e10172002402d80330196165c17082c7154a075c4ba81bf12b215ac4b982410a32165c01c84f31c1500ce17080b90b2e047c0e9800b006600a402182410fe2075a021c597029a068c0df85190072008654d80211c1500de2aa894b129e16dc3be876712ae00dc4a6842308320c5c04b875c806f1df43e087bf12a2254c33d82ec806712cc7f2805d21c2449c06a86e50bc618cc2358211066a08b42aa83991162252c4a78953288e16dc2b492ed0efa23044ab882b12aa429c3ad401f8012012c00e800105c20224019803f0322027c023824d208e00dc20e85b1003e041c2969049008605f451b8a49196a1c9450381c70445011e00480330322054c044803f003a016c0238191254e0564025809f2566031483790070792184c84f80f50ada01ac1ae822b14c5011e3b083cf07f500ce0008033007700ec2cb8225049a000c20e82e101721c9402382e10591011e4b889750f7625e201dc01d00b500ce00082e101720024062801d0326054c02d85970076092c128817b0066253c065822f0b62089c14e8189238100ee0008009003a0b8405c819302a6016c01d82e1058e2a944a3804582f6090201dc1dd00670314044804b252a0cd494785cf045201c412f403185c209341308ba5083a253200ec7b70011004612581d5004a08c2004c205044a04dc00e811d0002004402d859702ee13345a48009049a075c512827280230b8405c80110edd00a61528240803f162c2cb820c803b04dc1128001003e00743b7401f85c202e400f80410786116449a8241023a05cc21b87e1122649840b4401f85c202e408e80410786116497a801f07f6071c270895f0dba24fa00fc14d0236504200ec087007d002620e939e80030024000800b0431000600080090062007400f807f03320a3200fc52f006500760188009036600fc05e4009803600043db800100120114056809d049a00ec80981cd01324c840438c25020600a40ec8073040a047400f8047266a1a3c2a28549259610cc3e683d1088200748d1404780e607642da927b02d2168c5328a6b064e1b1a00fc09d049a01344e8804924c64134011839509d2274c023801f07361ee44ea40498d1e15142a484332096011a014d321010e00a2023c9d113c20e9c4e94045801204d48608001008e41e412680450092099402a91a7018101561038201090e06b2026c5b513b6162c2d182088093011c83c824d0136021c95b91bf05620be418190870092015402684b120b6184c0d8926323424db202ac1c70b16026c01e817508f101360a880c303fd012610080c30245011600090c10a3a12cc02291ed165101160438253008e41e495b91bf05f20c0c8438b2724c647fc9b685a7217d007e4ef89d709e22762004c04521820004004801f0a2900260048114808b00240274001800205b201fc077172d00060008031015a40bc612876e807b46048e4403180120902008c04100ba0ef4893400182fe00440008009004e028c13b8047007a0574018403d807a06d49029007049a181c05b403d8b2e0484916824d006e489c0df9121259d00de25980ae8003002401b803d0262092412d812b038e00040f8922d049a05f493c805510d2385201ec0a3234e05740be824d23a6090201bc185006b12041034031813e05f415a824c8023002c00881e88057172423f402582c20484017906501d9008608b80bf0996012200bd067012100260048224801f03e41194009801e005c09b90c10116002c0108009004a086405c81eb042e06841e1803522ea04f2012c025040a00d401e8760804b0a1c005804500b6007e1438f0b003e0202004c22d0b2e00240f581db050e2f0c01c802502a100860078017026e4304045800b004200ac10c80b9042e0f0c05e402b801600c40b987b30fc2244c47c802b008600dc01f876108ee02240b881c1030900ae143808900ba062c022805b21a2148c0154045825a079a018c089001607cc0f781fb21a2148c11f80e100570174258846b25f613048e14021801e08b400b8205001305ec2cb811d0f66133452687e1122621b40fe81f7001246f429f83630f4e0714854400f82da04dc020801704da003c0108515006200ac01ed175269500ae0b987b30fc2244c47c87df0fee1f8c381811d03fe068c0a59411055606fc47b80ed0a3a226c265857d09121142010c137002e003c010802b178600b601681de804307b47f280750a5e01041018020806305448ba81da8057165c0a888a30345008600580310371003e00b826d026e4304044800f0a2a006c010825d011e1f6c3ef8ff700861fdc291819b0ec247240de8a77017e0334102811d02e60364265925b262e15348d086cf0e7a1aa495685b48043145400d808904da093412b82ad01ae1f8c3ed87df103e3fdc3fb802b00ae45dc0218b6d007a483c0918021030900f60f9920f040100ae0ff814f02a200862e48020801f04dc00b826d001605ec8fb87db0fc23fdc436802b006e1d847fd800f059e11dc5b6823f119613348de8178806f002c12c847702a900ae13691f70fbe1fdc0bd8089008207b402e8fe5006e) (ReplayFast.packedGroup 5 0x31408990e704ba003441b87db059e3fdc3a781bd21f6087c29589ff0625004e34784b1000615fc28b8011002e031c1268b53095600048608129009603140ac90e70226097400688370fb60b3c7fb90870e9e06f487d84930a56196439985e30025005e3b78001004e00260588008802715b40928fe68007000c06f8213000202c400481008007004400b800309020252001c02f003a019486080a9000612040b84003896200040018001031e148c04480650962433c2a0861327e2004c8d08456803b059c04684810fb6061447981de802f005c01380010162002400e87b701b9007600080b10012430400e83fb003e093401080f1004a162408680230349009600090c1003e0934078802509c2213c9a5402583fe068c011c2ab22bd007e156915f005900760208001016200248608523031e0324277801d2656007c11d90e2803f00040c780b12656010493d801f02e204e4236823c803f000402090c121c5007600080b10012033c00080b10012007c00e802182e211dc09c401d8a4602243268001031e0344020927b0162430400e877708b201f48269257020a0c1c86582ff043a097408b8322803f000405880090a46063c06484ef008249ec00f81710272227411e401f8002063c29180b100120104860877700fa438c03c90cb0812055a00ec00101620a1c03e4017804e00042d6868f088a4f3c860804101620162008c011009d000e04492010006184c0d84011800202c40048114801719dc1a240018002014a004c4b100ba434c893846b0eee008c35b40038112148c24c40018036006400d800900020b8400e80030176002c1268011256640bc1308299002e165c00f880f044a244439291fd0c49007e2cb826307fe24ca00bc41d042a04c40d38121037e07d410988150cf60a048ef4011800200ec005c00105c2000c05d8009167e000c00e80df0b2e002c0088001003a000c06f800b002e074c2cb82e1003e06fc01080250216061c137802a804309240798051024209ec0fb87d90469005e005801d0006037c0e985970006007400480010052007c0df85190482008400b401fa44e24ca005c0010012007400180df0b2e002c018801f044900c60008009003a000c06f82e1008a064c1638b2d0169007e0c9815302b20e6417080bb00960344116833526924a3c26d84d30276007c0bd80e521da4a5472182290b86178c031401f929e00dc2d84003803a000400f8033049a09840018087007e00c42cb824d010e00fc1308761094e019c0eb4031883a069c0a581bf142a1fb4489900326e9000e130824d00020b8405c81b7000600c44a281bf034e0754121828503bd)) (q (ReplayFast.packedGroup 3 0x402d8009000e067c34e86a70dc2095411e874702de1c743768a52802702c4860829904ba242c0ee828711520e1416982d5220500460008003001e47cc008824d02d60ab4004c05b02d2002410240118a5212cc0e8857b008243040e790e2801f02c4860810f002a0444165400d801602a40008003096614742d488d121822be4a06400b8002060c00080db004d0026266800a8007002400181aa8013000c0008231000a002400740038006000400281368007000c06781850002002401a4003802e019405480030afe145c0088017018e0934028802f05d62d4c9138001031a10ec255852f218212c400985af040a) (ReplayFast.packedGroup 2 0xb1801b0032038c013800300023b1c002819d264209ca001c003000208cc00380050285001e00182330002120411880db01f1000e07180010306002c0068241015205ac00180410002003c0088007049a016c0b486770b2a0292003c001002600240b8821302f2077c003871d0b2a14645de823e8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28310 : (runProg 6 (evenMask 217) (s28310,get4 s28310 0) p28310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h71 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z806,Z5051,Z806,Z806⟩,⟨(R u91 Z1580 91),Z6578,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2664 36),(R Z7267 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1008,Z5399,Z1008,Z1008⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6880 u116 116),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2875,(R (R Z7411 u21 21) u85 85),Z2875,Z2875⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨Z1241,Z5820,Z1241,Z1241⟩,⟨(R u44 Z2235 44),(R Z6988 u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3117 57),(R (R Z7569 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z689,(R Z4818 u8 8),Z689,Z689⟩,⟨(R u91 Z1429 91),(R (R Z6154 u71 71) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R (R Z7137 u71 71) u104 104),Z2437,Z2437⟩,⟨Z3266,Z7703,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z827,Z5108,Z827,Z827⟩,⟨Z1622,(R Z6658 u116 116),Z1622,Z1622⟩,⟨(R Z2776 u38 38),Z7311,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1109,Z5457,Z1109,Z1109⟩,⟨(R u37 Z1962 37),(R Z6909 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2932 121),Z7441,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4658,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5871,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),Z7026,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z710,(R Z4845 u8 8),Z710,Z710⟩,⟨Z1504,(R Z6280 u116 116),Z1504,Z1504⟩,⟨(R u44 Z2453 44),(R Z7166 u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3282,(R Z7791 u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3602,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z913,Z5169,Z913,Z913⟩,⟨Z1650,Z6752,Z1650,Z1650⟩,⟨Z2815,Z7337,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z411 1),(R Z4014 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1141,Z5507,Z1141,Z1141⟩,⟨(R u121 Z2093 121),Z6935,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R Z7483 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,(R Z4744 u8 8),Z621,Z621⟩,⟨Z1358,(R Z6014 u116 116),Z1358,Z1358⟩,⟨Z2356,(R Z7056 u71 71),Z2356,Z2356⟩,⟨Z3202,(R (R Z7621 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z728,(R Z4900 u8 8),Z728,Z728⟩,⟨Z1520,Z6368,Z1520,Z1520⟩,⟨(R u121 Z2529 121),Z7199,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3310,(R Z7815 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,Z5224,Z934,Z934⟩,⟨Z1765,(R (R (R Z6814 u21 21) u85 85) u116 116),Z1765,Z1765⟩,⟨Z2859,(R Z7375 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z488,Z4174,Z488,Z488⟩,⟨Z1201,Z5703,Z1201,Z1201⟩,⟨(R u44 Z2175 44),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7531 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z673,(R Z4777 u8 8),Z673,Z673⟩,⟨(R u91 Z1393 91),Z6078,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,(R (R (R Z7096 u21 21) u71 71) u85 85),Z2403,Z2403⟩,⟨Z3236,(R Z7662 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z777,Z4935,Z777,Z777⟩,⟨Z1546,(R (R Z6442 u21 21) u85 85),Z1546,Z1546⟩,⟨Z2619,Z7229,Z2619,Z2619⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5069,Z811,Z811⟩,⟨(R u91 Z1590 91),Z6590,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2703 37),(R Z7271 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1029,Z5408,Z1029,Z1029⟩,⟨(R u37 Z1885 37),(R Z6889 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2879,(R (R Z7418 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z546 91),Z4406,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1246,Z5847,Z1246,Z1246⟩,⟨(R u44 Z2239 44),(R Z7005 u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3137 121),(R (R (R Z7574 u21 21) u85 85) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z698,(R Z4822 u8 8),Z698,Z698⟩,⟨Z1470,Z6210,Z1470,Z1470⟩,⟨(R u44 Z2441 44),(R Z7143 u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3270,(R Z7770 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),Z5119,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,Z6678,Z1628,Z1628⟩,⟨Z2784,(R (R Z7320 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨Z326,Z3881,Z326,Z326⟩,⟨Z1113,Z5463,Z1113,Z1113⟩,⟨(R u37 Z1972 37),Z6917,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2936 121),Z7458,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z596,Z4670,Z596,Z596⟩,⟨Z1328,Z5962,Z1328,Z1328⟩,⟨(R u101 Z2317 101),(R Z7032 u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,(R (R Z7602 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z714,(R Z4855 u8 8),Z714,Z714⟩,⟨Z1508,(R (R Z6298 u21 21) u85 85),Z1508,Z1508⟩,⟨Z2465,(R Z7170 u71 71),Z2465,Z2465⟩,⟨Z3292,(R Z7803 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z5176,Z920,Z920⟩,⟨Z1654,(R Z6771 u104 104),Z1654,Z1654⟩,⟨Z2830,Z7344,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z443 65),(R Z4038 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1145 u85 85),Z5587,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2112 u97 97),(R Z6942 u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2974 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z643,(R Z4754 u8 8),Z643,Z643⟩,⟨(R u91 Z1380 91),Z6034,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,(R (R Z7064 u71 71) u116 116),Z2374,Z2374⟩,⟨Z3206,(R (R Z7625 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z739,Z4906,Z739,Z739⟩,⟨Z1531,(R Z6386 u116 116),Z1531,Z1531⟩,⟨Z2554,(R Z7207 u104 104),Z2554,Z2554⟩,⟨Z3314,(R Z7837 u116 116),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3743,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),Z5294,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6825 u116 116),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2863,Z7387,Z2863,Z2863⟩⟩,⟨⟨Z495,Z4186,Z495,Z495⟩,⟨Z1208,Z5737,Z1208,Z1208⟩,⟨(R Z2217 u108 108),(R (R Z6968 u21 21) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3052,Z7537,Z3052,Z3052⟩⟩,⟨⟨Z677,(R Z4785 u8 8),Z677,Z677⟩,⟨(R u27 Z1399 27),(R Z6086 u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,(R (R (R (R Z7103 u21 21) u71 71) u85 85) u116 116),Z2414,Z2414⟩,⟨Z3246,Z7673,Z3246,Z3246⟩⟩,⟨⟨Z783,Z4962,Z783,Z783⟩,⟨Z1550,(R Z6464 u104 104),Z1550,Z1550⟩,⟨(R Z2641 u116 116),(R Z7234 u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3471,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z817,Z5085,Z817,Z817⟩,⟨(R u91 Z1597 91),(R (R Z6614 u104 104) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),(R Z7288 u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3841,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1038 u116 116),Z5414,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1897 101),(R Z6896 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2900,(R Z7426 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z557 91),Z4538,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1251,Z5851,Z1251,Z1251⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7010 u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z3144 121),(R (R Z7579 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z702,(R Z4826 u8 8),Z702,Z702⟩,⟨(R Z1495 u85 85),(R (R Z6242 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2445,(R (R (R Z7148 u71 71) u104 104) u116 116),Z2445,Z2445⟩,⟨Z3274,(R Z7774 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,Z5127,Z898,Z898⟩,⟨Z1640,(R (R Z6718 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2797,(R (R Z7326 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z396,(R Z3978 u8 8),Z396,Z396⟩,⟨Z1133,Z5490,Z1133,Z1133⟩,⟨(R u101 Z1996 101),Z6923,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2940 121),(R Z7465 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z608,Z4722,Z608,Z608⟩,⟨Z1345,(R (R Z5978 u21 21) u85 85),Z1345,Z1345⟩,⟨Z2339,(R Z7041 u71 71),Z2339,Z2339⟩,⟨Z3192,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z718,(R Z4872 u8 8),Z718,Z718⟩,⟨Z1512,Z6308,Z1512,Z1512⟩,⟨(R (R Z2483 u104 104) u108 108),Z7179,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3298,(R Z7807 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z5188,Z925,Z925⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6785 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2840,(R Z7362 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z459,Z4110,Z459,Z459⟩,⟨Z1158,Z5628,Z1158,Z1158⟩,⟨Z2150,Z6947,Z2150,Z2150⟩,⟨(R u121 Z2978 121),(R (R (R Z7497 u21 21) u85 85) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z656,(R Z4764 u8 8),Z656,Z656⟩,⟨(R u91 Z1384 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),(R (R (R Z7069 u21 21) u71 71) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3210,(R (R Z7630 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z754,Z4924,Z754,Z754⟩,⟨Z1537,(R (R Z6416 u21 21) u85 85),Z1537,Z1537⟩,⟨(R u98 Z2584 98),(R (R Z7218 u21 21) u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3339,(R Z7843 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z181,Z3749,Z181,Z181⟩,⟨(R u91 Z977 91),Z5308,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1817 u97 97),(R Z6852 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2867,(R Z7392 u116 116),Z2867,Z2867⟩⟩,⟨⟨Z501,Z4242,Z501,Z501⟩,⟨Z1219,Z5749,Z1219,Z1219⟩,⟨(R u44 Z2226 44),(R Z6974 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7544 u104 104),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z681,(R Z4802 u8 8),Z681,Z681⟩,⟨(R u91 Z1421 91),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2429,(R (R Z7110 u71 71) u104 104),Z2429,Z2429⟩,⟨Z3257,(R Z7678 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z793,Z4987,Z793,Z793⟩,⟨(R u27 Z1554 27),Z6510,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2651,Z7245,Z2651,Z2651⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z821,Z5095,Z821,Z821⟩,⟨Z1614,(R Z6622 u104 104),Z1614,Z1614⟩,⟨Z2755,Z7301,Z2755,Z2755⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1095,Z5441,Z1095,Z1095⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6901,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7432,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u44 Z569 44),Z4594,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5863,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R Z7014 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3158,(R (R (R Z7584 u21 21) u85 85) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z706,(R Z4835 u8 8),Z706,Z706⟩,⟨Z1500,Z6260,Z1500,Z1500⟩,⟨Z2449,(R (R Z7159 u71 71) u116 116),Z2449,Z2449⟩,⟨Z3278,Z7785,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5144,Z908,Z908⟩,⟨Z1644,(R (R (R Z6735 u21 21) u71 71) u85 85),Z1644,Z1644⟩,⟨(R Z2804 u102 102),(R (R Z7330 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z3994 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1137,Z5503,Z1137,Z1137⟩,⟨(R u36 Z2017 36),Z6930,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u121 Z2944 121),(R Z7475 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4735 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1354,(R Z5997 u104 104),Z1354,Z1354⟩,⟨(R Z2351 u38 38),(R (R Z7049 u71 71) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z722,(R Z4887 u8 8),Z722,Z722⟩,⟨Z1516,Z6328,Z1516,Z1516⟩,⟨(R u57 Z2490 57),(R (R Z7189 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R Z7811 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,Z5197,Z930,Z930⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6804,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2855,(R Z7371 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,⟨(R (R Z1197 u71 71) u85 85),Z5648,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2162,Z6957,Z2162,Z2162⟩,⟨(R u121 Z2982 121),(R Z7504 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z669,(R Z4769 u8 8),Z669,Z669⟩,⟨(R u91 Z1389 91),Z6060,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,(R Z7083 u71 71),Z2388,Z2388⟩,⟨Z3221,(R Z7656 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R Z772 u71 71),Z4929,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1541,(R (R (R Z6434 u21 21) u85 85) u116 116),Z1541,Z1541⟩,⟨(R Z2589 u116 116),(R (R (R Z7223 u21 21) u85 85) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3355,Z7848,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3756,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z989,Z5352,Z989,Z989⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6860 u104 104),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2871,(R (R Z7398 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨Z508,Z4258,Z508,Z508⟩,⟨Z1230,Z5811,Z1230,Z1230⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6979,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7559,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z685,(R Z4811 u8 8),Z685,Z685⟩,⟨(R u91 Z1425 91),(R (R Z6139 u71 71) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2433,(R Z7116 u71 71),Z2433,Z2433⟩,⟨Z3262,(R Z7684 u116 116),Z3262,Z3262⟩⟩,⟨⟨(R Z801 u8 8),Z5032,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6569 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u36 Z2657 36),(R Z7261 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z807,Z5052,Z807,Z807⟩,⟨(R u91 Z1584 91),Z6582,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2666 36),(R (R Z7268 u104 104) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3816,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1018,Z5402,Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R Z6884 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2876,(R (R Z7412 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R u27 Z518 27),Z4318,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1243,Z5832,Z1243,Z1243⟩,⟨(R u44 Z2236 44),Z6990,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3118 57),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z690,(R Z4819 u8 8),Z690,Z690⟩,⟨(R u91 Z1430 91),(R (R Z6182 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R Z7140 u71 71),Z2438,Z2438⟩,⟨Z3267,Z7720,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z829,Z5111,Z829,Z829⟩,⟨Z1623,Z6662,Z1623,Z1623⟩,⟨(R Z2777 u38 38),(R Z7312 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1110,Z5460,Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z6911,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2933 121),Z7442,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z586,Z4659,Z586,Z586⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5872,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R Z7027 u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3175,(R (R Z7599 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z711,(R Z4847 u8 8),Z711,Z711⟩,⟨Z1505,Z6282,Z1505,Z1505⟩,⟨(R u44 Z2454 44),(R (R Z7167 u71 71) u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3283,(R Z7792 u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z914,Z5171,Z914,Z914⟩,⟨Z1651,(R Z6756 u104 104),Z1651,Z1651⟩,⟨Z2821,Z7338,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),(R Z4018 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1142 u85 85),Z5508,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2096 121),(R Z6938 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),(R Z7484 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,(R Z4747 u8 8),Z639,Z639⟩,⟨(R u27 Z1377 27),(R Z6016 u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,(R Z7059 u71 71),Z2367,Z2367⟩,⟨Z3203,(R (R Z7622 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z729,(R Z4901 u8 8),Z729,Z729⟩,⟨Z1526,(R Z6370 u104 104),Z1526,Z1526⟩,⟨(R Z2537 u97 97),(R (R Z7202 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3311,(R Z7817 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3703,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z935,Z5231,Z935,Z935⟩,⟨(R u36 Z1773 36),(R (R Z6816 u21 21) u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2860,(R Z7376 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z489,Z4175,Z489,Z489⟩,⟨Z1202,Z5734,Z1202,Z1202⟩,⟨Z2207,(R (R Z6965 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7533,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z674,(R Z4780 u8 8),Z674,Z674⟩,⟨(R u27 Z1395 27),Z6080,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,(R (R (R Z7098 u21 21) u71 71) u85 85),Z2404,Z2404⟩,⟨Z3239,(R (R Z7663 u104 104) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z778,Z4948,Z778,Z778⟩,⟨Z1547,(R (R Z6446 u21 21) u85 85),Z1547,Z1547⟩,⟨Z2632,(R Z7230 u104 104),Z2632,Z2632⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z812,Z5077,Z812,Z812⟩,⟨(R u91 Z1591 91),Z6596,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2708 37),(R Z7279 u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1032,Z5409,Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6890 u71 71),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2887,(R (R (R Z7419 u21 21) u85 85) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z548 91),Z4442,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1247,Z5848,Z1247,Z1247⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7006,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z3138 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z699,(R Z4823 u8 8),Z699,Z699⟩,⟨Z1476,(R Z6218 u116 116),Z1476,Z1476⟩,⟨(R u44 Z2442 44),(R Z7144 u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3271,(R Z7771 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3563,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z878 u85 85),Z5120,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1629,(R Z6693 u116 116),Z1629,Z1629⟩,⟨Z2790,(R (R Z7321 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z390,Z3882,Z390,Z390⟩,⟨Z1114,Z5477,Z1114,Z1114⟩,⟨(R u37 Z1973 37),(R (R Z6919 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2937 121),(R Z7462 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z602,Z4710,Z602,Z602⟩,⟨Z1329,Z5966,Z1329,Z1329⟩,⟨(R u101 Z2320 101),(R Z7033 u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3186,(R (R Z7603 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z715,(R Z4856 u8 8),Z715,Z715⟩,⟨Z1509,(R (R Z6300 u21 21) u85 85),Z1509,Z1509⟩,⟨Z2471,(R Z7172 u71 71),Z2471,Z2471⟩,⟨Z3293,(R (R Z7804 u104 104) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3620,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z921,Z5177,Z921,Z921⟩,⟨Z1656,(R Z6775 u116 116),Z1656,Z1656⟩,⟨Z2833,Z7347,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z447 65),(R Z4042 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1146 u85 85),Z5594,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2117,Z6943,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,(R Z4755 u8 8),Z645,Z645⟩,⟨(R u91 Z1381 91),Z6036,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2376 u102 102),(R Z7065 u71 71),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3207,(R (R (R Z7627 u21 21) u85 85) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z749,Z4908,Z749,Z749⟩,⟨Z1533,(R (R Z6402 u21 21) u85 85),Z1533,Z1533⟩,⟨(R u98 Z2573 98),Z7213,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3315,(R Z7838 u116 116),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z172,Z3745,Z172,Z172⟩,⟨(R u91 Z967 91),Z5295,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6827,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2864,(R Z7388 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z497,Z4194,Z497,Z497⟩,⟨Z1210,Z5743,Z1210,Z1210⟩,⟨(R Z2219 u108 108),(R (R Z6969 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u44 Z3066 44),(R Z7540 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z678,(R Z4788 u8 8),Z678,Z678⟩,⟨(R u27 Z1400 27),(R Z6088 u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,(R (R (R Z7104 u21 21) u71 71) u85 85),Z2415,Z2415⟩,⟨Z3247,(R Z7674 u116 116),Z3247,Z3247⟩⟩,⟨⟨Z784,Z4963,Z784,Z784⟩,⟨Z1551,Z6472,Z1551,Z1551⟩,⟨(R Z2642 u116 116),Z7235,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z818,Z5089,Z818,Z818⟩,⟨(R u91 Z1598 91),(R (R Z6616 u104 104) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),(R (R Z7294 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1039 u116 116),Z5431,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1901 101),(R (R Z6897 u71 71) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7428,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4542,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1252,Z5852,Z1252,Z1252⟩,⟨(R u44 Z2246 44),(R Z7011 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3149 121),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z703,(R Z4827 u8 8),Z703,Z703⟩,⟨Z1496,Z6250,Z1496,Z1496⟩,⟨(R u44 Z2446 44),(R (R Z7149 u71 71) u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3275,(R Z7775 u104 104),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z5134,Z904,Z904⟩,⟨Z1641,Z6719,Z1641,Z1641⟩,⟨(R Z2800 u102 102),(R (R Z7327 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z400 u71 71),(R Z3982 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1134,Z5491,Z1134,Z1134⟩,⟨(R u101 Z1998 101),(R Z6924 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),(R Z7466 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z612,Z4726,Z612,Z612⟩,⟨Z1347,(R (R Z5980 u21 21) u85 85),Z1347,Z1347⟩,⟨Z2341,(R Z7042 u71 71),Z2341,Z2341⟩,⟨Z3193,(R (R (R (R Z7608 u21 21) u85 85) u104 104) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z719,(R Z4879 u8 8),Z719,Z719⟩,⟨Z1513,Z6314,Z1513,Z1513⟩,⟨(R Z2485 u104 104),(R Z7180 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3300,(R (R Z7808 u104 104) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z5190,Z926,Z926⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6793 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2850,(R Z7366 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z471,Z4122,Z471,Z471⟩,⟨Z1181,Z5634,Z1181,Z1181⟩,⟨(R u98 Z2152 98),Z6948,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2979 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z665,(R Z4765 u8 8),Z665,Z665⟩,⟨(R u91 Z1385 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2381 u102 102),(R Z7070 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3211,(R Z7652 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z757,Z4925,Z757,Z757⟩,⟨Z1538,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1538,Z1538⟩,⟨Z2585,(R (R (R Z7219 u21 21) u85 85) u104 104),Z2585,Z2585⟩,⟨Z3341,(R Z7844 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z184,Z3750,Z184,Z184⟩,⟨(R u91 Z980 91),Z5316,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6857 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2868,(R Z7393 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z504,Z4246,Z504,Z504⟩,⟨(R Z1224 u8 8),Z5750,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2227 44),Z6976,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3100 u116 116),(R Z7545 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z682,(R Z4805 u8 8),Z682,Z682⟩,⟨(R u91 Z1422 91),(R Z6124 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,(R Z7112 u71 71),Z2430,Z2430⟩,⟨Z3258,Z7680,Z3258,Z3258⟩⟩,⟨⟨Z796,Z5008,Z796,Z796⟩,⟨(R u27 Z1559 27),Z6512,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u36 Z2653 36),Z7246,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,Z5098,Z823,Z823⟩,⟨Z1618,(R Z6624 u104 104),Z1618,Z1618⟩,⟨Z2762,(R Z7303 u116 116),Z2762,Z2762⟩⟩,⟨⟨(R Z296 u102 102),Z3861,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1106,Z5443,Z1106,Z1106⟩,⟨(R u37 Z1959 37),Z6905,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2929 57),Z7435,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z576,Z4610,Z576,Z576⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5864,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7015 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3166,(R (R Z7585 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z707,(R Z4836 u8 8),Z707,Z707⟩,⟨Z1501,(R Z6264 u104 104),Z1501,Z1501⟩,⟨Z2450,(R Z7160 u71 71),Z2450,Z2450⟩,⟨Z3279,(R Z7787 u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5145,Z909,Z909⟩,⟨Z1646,(R Z6736 u71 71),Z1646,Z1646⟩,⟨(R Z2805 u102 102),(R (R Z7331 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z3998 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1138,Z5504,Z1138,Z1138⟩,⟨(R u36 Z2028 36),Z6931,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2945 121),Z7476,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4737 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1355,(R Z5999 u104 104),Z1355,Z1355⟩,⟨(R Z2353 u38 38),(R Z7050 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,(R (R Z7618 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z723,(R Z4888 u8 8),Z723,Z723⟩,⟨Z1517,(R Z6334 u116 116),Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z7193,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3306,(R (R Z7812 u104 104) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,Z5204,Z931,Z931⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6807 u21 21) u85 85),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2856,(R Z7372 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z482,Z4142,Z482,Z482⟩,⟨(R (R Z1198 u71 71) u85 85),Z5659,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u98 Z2163 98),(R (R Z6959 u21 21) u85 85),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7510,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z670,(R Z4771 u8 8),Z670,Z670⟩,⟨(R u91 Z1390 91),Z6068,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,(R (R Z7087 u71 71) u104 104),Z2389,Z2389⟩,⟨Z3232,Z7657,Z3232,Z3232⟩⟩,⟨⟨(R Z774 u71 71),Z4930,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1542,(R (R (R Z6436 u21 21) u85 85) u116 116),Z1542,Z1542⟩,⟨Z2594,(R (R Z7224 u21 21) u85 85),Z2594,Z2594⟩,⟨Z3372,(R Z7849 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3757,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1001,Z5366,Z1001,Z1001⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6861 u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2872,(R Z7403 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z509,Z4297,Z509,Z509⟩,⟨Z1238,Z5813,Z1238,Z1238⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6980,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z3105,Z7560,Z3105,Z3105⟩⟩,⟨⟨Z686,(R Z4813 u8 8),Z686,Z686⟩,⟨(R u91 Z1426 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2434,(R Z7119 u71 71),Z2434,Z2434⟩,⟨Z3263,Z7685,Z3263,Z3263⟩⟩,⟨⟨(R Z802 u8 8),Z5033,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),(R Z6570 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u36 Z2659 36),Z7263,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z5053,Z808,Z808⟩,⟨(R u91 Z1585 91),Z6584,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u36 Z2667 36),(R Z7269 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3817,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1021,Z5404,Z1021,Z1021⟩,⟨(R u37 Z1880 37),(R Z6885 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2877,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u91 Z541 91),Z4342,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1244,Z5833,Z1244,Z1244⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z7001 u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z3132 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z691,(R Z4820 u8 8),Z691,Z691⟩,⟨Z1446,(R Z6202 u104 104),Z1446,Z1446⟩,⟨Z2439,(R (R Z7141 u71 71) u116 116),Z2439,Z2439⟩,⟨Z3268,Z7721,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z830,Z5115,Z830,Z830⟩,⟨Z1624,Z6670,Z1624,Z1624⟩,⟨(R Z2778 u38 38),Z7317,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1111,Z5461,Z1111,Z1111⟩,⟨(R u37 Z1970 37),(R Z6913 u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2934 121),(R Z7453 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z592,Z4662,Z592,Z592⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R u101 Z2313 101),Z7028,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R (R Z7600 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z712,(R Z4850 u8 8),Z712,Z712⟩,⟨Z1506,Z6292,Z1506,Z1506⟩,⟨Z2455,(R (R Z7168 u71 71) u116 116),Z2455,Z2455⟩,⟨Z3284,(R Z7793 u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z916,Z5174,Z916,Z916⟩,⟨Z1652,(R (R Z6766 u21 21) u85 85),Z1652,Z1652⟩,⟨Z2827,(R Z7339 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z437 65),(R Z4022 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1143 u85 85),Z5568,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2100 121),Z6940,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z640,(R Z4751 u8 8),Z640,Z640⟩,⟨(R u91 Z1378 91),Z6018,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,(R (R Z7060 u71 71) u104 104),Z2368,Z2368⟩,⟨Z3204,(R (R (R Z7623 u21 21) u85 85) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z732,(R Z4902 u8 8),Z732,Z732⟩,⟨Z1528,(R Z6372 u104 104),Z1528,Z1528⟩,⟨Z2541,Z7203,Z2541,Z2541⟩,⟨Z3312,Z7834,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z141,Z3727,Z141,Z141⟩,⟨(R u27 Z945 27),Z5240,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,(R (R Z6817 u21 21) u85 85),Z1791,Z1791⟩,⟨Z2861,(R Z7384 u116 116),Z2861,Z2861⟩⟩,⟨⟨Z491,Z4178,Z491,Z491⟩,⟨Z1205,Z5735,Z1205,Z1205⟩,⟨Z2209,(R (R Z6966 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7534,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z675,(R Z4782 u8 8),Z675,Z675⟩,⟨(R u27 Z1397 27),Z6082,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2406,(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),Z2406,Z2406⟩,⟨Z3240,(R Z7664 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z780,Z4953,Z780,Z780⟩,⟨Z1548,Z6458,Z1548,Z1548⟩,⟨Z2633,Z7232,Z2633,Z2633⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z5083,Z814,Z814⟩,⟨(R u91 Z1592 91),(R Z6610 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2729 101),Z7280,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3830,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1036,Z5412,Z1036,Z1036⟩,⟨(R u101 Z1895 101),(R Z6892 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2889,(R (R Z7420 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),Z4486,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1248,Z5849,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7007,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z3142 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z700,(R Z4824 u8 8),Z700,Z700⟩,⟨Z1483,Z6222,Z1483,Z1483⟩,⟨Z2443,(R (R Z7146 u71 71) u104 104),Z2443,Z2443⟩,⟨Z3272,(R (R Z7772 u104 104) u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z883,Z5123,Z883,Z883⟩,⟨Z1635,(R Z6696 u116 116),Z1635,Z1635⟩,⟨Z2792,(R (R Z7323 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨Z391,Z3883,Z391,Z391⟩,⟨Z1115,Z5478,Z1115,Z1115⟩,⟨(R u37 Z1974 37),Z6920,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2938 121),(R Z7463 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z603,Z4714,Z603,Z603⟩,⟨Z1330,Z5970,Z1330,Z1330⟩,⟨(R u101 Z2322 101),Z7035,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3187,(R (R Z7604 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z716,(R Z4857 u8 8),Z716,Z716⟩,⟨Z1510,Z6302,Z1510,Z1510⟩,⟨Z2477,(R (R Z7175 u21 21) u85 85),Z2477,Z2477⟩,⟨Z3294,(R Z7805 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3642,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z922,Z5184,Z922,Z922⟩,⟨Z1657,Z6781,Z1657,Z1657⟩,⟨Z2834,(R Z7349 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z450 65),(R Z4046 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z5596,Z1147,Z1147⟩,⟨(R u44 Z2130 44),Z6944,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2976 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,(R Z4757 u8 8),Z647,Z647⟩,⟨(R u91 Z1382 91),Z6038,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2377 u102 102),(R Z7066 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3208,(R (R (R Z7628 u21 21) u85 85) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z751,Z4910,Z751,Z751⟩,⟨Z1535,(R (R Z6406 u21 21) u85 85),Z1535,Z1535⟩,⟨Z2574,(R (R Z7215 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3316,(R Z7839 u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z173,Z3746,Z173,Z173⟩,⟨(R u91 Z970 91),Z5296,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6835 u116 116),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2865,Z7389,Z2865,Z2865⟩⟩,⟨⟨Z498,Z4210,Z498,Z498⟩,⟨Z1214,Z5747,Z1214,Z1214⟩,⟨(R Z2220 u108 108),(R (R Z6970 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u44 Z3069 44),(R Z7541 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z679,(R Z4795 u8 8),Z679,Z679⟩,⟨(R u27 Z1401 27),Z6090,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R (R (R Z7105 u21 21) u71 71) u85 85),Z2418,Z2418⟩,⟨Z3251,Z7675,Z3251,Z3251⟩⟩,⟨⟨Z787,Z4964,Z787,Z787⟩,⟨Z1552,Z6484,Z1552,Z1552⟩,⟨(R Z2644 u116 116),Z7239,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3473,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z819,Z5090,Z819,Z819⟩,⟨Z1603,(R Z6618 u104 104),Z1603,Z1603⟩,⟨(R u101 Z2740 101),Z7296,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R Z1040 u116 116),Z5432,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1902 101),(R Z6898 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7429,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z560,Z4546,Z560,Z560⟩,⟨Z1253,Z5857,Z1253,Z1253⟩,⟨Z2276,(R (R Z7012 u104 104) u116 116),Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R (R Z7582 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z704,(R Z4831 u8 8),Z704,Z704⟩,⟨(R Z1498 u85 85),Z6252,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2447 44),(R (R Z7150 u71 71) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3276,Z7782,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z905,Z5140,Z905,Z905⟩,⟨Z1642,(R Z6723 u104 104),Z1642,Z1642⟩,⟨(R Z2802 u102 102),(R (R (R Z7328 u21 21) u85 85) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z3983 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1135,Z5493,Z1135,Z1135⟩,⟨(R (R Z2009 u71 71) u104 104),Z6926,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2942 121),(R Z7467 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4730,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1350,Z5982,Z1350,Z1350⟩,⟨Z2345,(R Z7044 u71 71),Z2345,Z2345⟩,⟨Z3194,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z720,(R Z4885 u8 8),Z720,Z720⟩,⟨Z1514,(R Z6318 u104 104),Z1514,Z1514⟩,⟨(R (R Z2486 u104 104) u108 108),Z7182,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3301,(R Z7809 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,Z5191,Z927,Z927⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6795,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2853,Z7367,Z2853,Z2853⟩⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,⟨Z1183,Z5643,Z1183,Z1183⟩,⟨(R u98 Z2160 98),Z6950,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2980 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z666,(R Z4766 u8 8),Z666,Z666⟩,⟨(R u91 Z1387 91),Z6056,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,(R (R Z7074 u71 71) u104 104),Z2382,Z2382⟩,⟨Z3214,Z7654,Z3214,Z3214⟩⟩,⟨⟨Z760,Z4926,Z760,Z760⟩,⟨Z1539,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1539,Z1539⟩,⟨(R u98 Z2586 98),(R (R Z7221 u21 21) u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3351,(R Z7845 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z188,Z3752,Z188,Z188⟩,⟨(R u91 Z982 91),Z5323,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1824 36),(R Z6858 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2869,(R Z7394 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z506,Z4250,Z506,Z506⟩,⟨(R Z1225 u8 8),Z5751,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6977,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R Z3101 u108 108),Z7555,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z683,(R Z4806 u8 8),Z683,Z683⟩,⟨(R u91 Z1423 91),(R Z6136 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2431,(R Z7113 u71 71),Z2431,Z2431⟩,⟨Z3259,(R Z7682 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R Z798 u8 8),Z5025,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),(R Z6518 u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u36 Z2655 36),(R Z7257 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z824,Z5100,Z824,Z824⟩,⟨Z1620,(R Z6628 u104 104),Z1620,Z1620⟩,⟨Z2768,Z7304,Z2768,Z2768⟩⟩,⟨⟨(R Z297 u102 102),Z3866,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1107,Z5450,Z1107,Z1107⟩,⟨(R u37 Z1960 37),Z6906,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2930 121),Z7438,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4614,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5869,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R Z7023 u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3172,(R (R Z7586 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z708,(R Z4838 u8 8),Z708,Z708⟩,⟨Z1502,Z6270,Z1502,Z1502⟩,⟨Z2451,(R (R Z7163 u71 71) u116 116),Z2451,Z2451⟩,⟨Z3280,Z7789,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z5161,Z910,Z910⟩,⟨Z1647,(R (R Z6740 u71 71) u104 104),Z1647,Z1647⟩,⟨Z2806,Z7334,Z2806,Z2806⟩⟩,⟨⟨(R Z405 u104 104),(R Z4002 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1139,Z5505,Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6933 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),Z7478,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4740 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1356,Z6006,Z1356,Z1356⟩,⟨(R Z2354 u38 38),(R Z7054 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,(R (R (R Z7619 u21 21) u85 85) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z724,(R Z4898 u8 8),Z724,Z724⟩,⟨Z1518,(R (R Z6350 u21 21) u85 85),Z1518,Z1518⟩,⟨(R u121 Z2519 121),(R Z7194 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3307,(R (R Z7813 u104 104) u116 116),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z5215,Z932,Z932⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R (R Z6810 u21 21) u85 85) u104 104),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2857,(R (R Z7373 u104 104) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,⟨(R Z1199 u71 71),Z5661,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2166 u108 108),(R (R Z6960 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7513,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z671,(R Z4772 u8 8),Z671,Z671⟩,⟨(R u91 Z1391 91),(R Z6070 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2398,(R Z7090 u71 71),Z2398,Z2398⟩,⟨Z3233,Z7658,Z3233,Z3233⟩⟩,⟨⟨(R Z775 u71 71),Z4933,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1543,(R (R Z6438 u21 21) u85 85),Z1543,Z1543⟩,⟨Z2600,(R (R Z7225 u21 21) u85 85),Z2600,Z2600⟩,⟨Z3373,(R Z7850 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3789,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1002,Z5369,Z1002,Z1002⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6870 u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2873,Z7408,Z2873,Z2873⟩⟩,⟨⟨Z510,Z4298,Z510,Z510⟩,⟨Z1239,Z5814,Z1239,Z1239⟩,⟨(R u44 Z2233 44),Z6983,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3106 57),Z7564,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,(R Z4814 u8 8),Z687,Z687⟩,⟨(R u91 Z1427 91),(R Z6146 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,(R Z7122 u71 71),Z2435,Z2435⟩,⟨Z3264,Z7699,Z3264,Z3264⟩⟩,⟨⟨(R Z803 u8 8),Z5038,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),(R Z6571 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u36 Z2661 36),Z7264,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z810,Z5066,Z810,Z810⟩,⟨(R u91 Z1586 91),(R Z6588 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2700,(R Z7270 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3818,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1027,Z5405,Z1027,Z1027⟩,⟨(R u37 Z1881 37),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2878,(R (R Z7417 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z544 91),Z4354,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,Z5843,Z1245,Z1245⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7003,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z3136 121),(R (R Z7573 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z697,(R Z4821 u8 8),Z697,Z697⟩,⟨(R Z1469 u21 21),(R Z6204 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2440 44),(R Z7142 u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3269,(R Z7728 u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z859 65),Z5116,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R Z6674 u116 116),Z1626,Z1626⟩,⟨(R Z2779 u38 38),Z7319,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3880,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1112,Z5462,Z1112,Z1112⟩,⟨(R u37 Z1971 37),Z6915,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2935 121),(R Z7457 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z593,Z4666,Z593,Z593⟩,⟨Z1324,(R Z5958 u71 71),Z1324,Z1324⟩,⟨(R u101 Z2316 101),(R Z7031 u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3180,(R (R (R Z7601 u21 21) u85 85) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z713,(R Z4852 u8 8),Z713,Z713⟩,⟨Z1507,Z6294,Z1507,Z1507⟩,⟨Z2464,(R (R Z7169 u71 71) u116 116),Z2464,Z2464⟩,⟨Z3291,Z7795,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3615,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z918,Z5175,Z918,Z918⟩,⟨Z1653,Z6768,Z1653,Z1653⟩,⟨Z2829,Z7341,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z441 65),(R Z4034 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1144 u85 85),Z5582,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),Z6941,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z642,(R Z4753 u8 8),Z642,Z642⟩,⟨(R u91 Z1379 91),(R Z6030 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,(R Z7063 u71 71),Z2371,Z2371⟩,⟨Z3205,(R (R Z7624 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z733,(R Z4903 u8 8),Z733,Z733⟩,⟨Z1530,Z6378,Z1530,Z1530⟩,⟨Z2548,Z7206,Z2548,Z2548⟩,⟨Z3313,Z7836,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3742,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z954 27),Z5264,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R Z6821 u104 104),Z1811,Z1811⟩,⟨Z2862,Z7385,Z2862,Z2862⟩⟩,⟨⟨Z492,Z4182,Z492,Z492⟩,⟨Z1206,Z5736,Z1206,Z1206⟩,⟨Z2214,(R (R (R Z6967 u21 21) u85 85) u116 116),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7536,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z676,(R Z4784 u8 8),Z676,Z676⟩,⟨(R u27 Z1398 27),(R Z6085 u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,(R (R (R Z7101 u21 21) u71 71) u85 85),Z2407,Z2407⟩,⟨Z3245,(R Z7665 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z781,Z4957,Z781,Z781⟩,⟨Z1549,Z6460,Z1549,Z1549⟩,⟨Z2639,Z7233,Z2639,Z2639⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3470,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z815,Z5084,Z815,Z815⟩,⟨(R u91 Z1596 91),(R Z6612 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),(R Z7287 u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3837,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1037 u116 116),Z5413,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1896 101),(R Z6895 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2894,(R (R Z7421 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z555 91),Z4526,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1249,Z5850,Z1249,Z1249⟩,⟨(R u44 Z2242 44),Z7008,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3143 121),(R (R Z7577 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z701,(R Z4825 u8 8),Z701,Z701⟩,⟨(R Z1494 u85 85),Z6238,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2444,(R (R Z7147 u71 71) u104 104),Z2444,Z2444⟩,⟨Z3273,(R Z7773 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z5124,Z894,Z894⟩,⟨Z1636,Z6717,Z1636,Z1636⟩,⟨Z2794,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z393,(R Z3974 u8 8),Z393,Z393⟩,⟨Z1132,Z5484,Z1132,Z1132⟩,⟨(R u101 Z1995 101),Z6921,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2939 121),(R (R Z7464 u104 104) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z605,Z4718,Z605,Z605⟩,⟨Z1344,(R (R Z5977 u21 21) u85 85),Z1344,Z1344⟩,⟨Z2329,(R Z7039 u71 71),Z2329,Z2329⟩,⟨Z3188,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z717,(R Z4858 u8 8),Z717,Z717⟩,⟨Z1511,Z6304,Z1511,Z1511⟩,⟨(R (R Z2482 u104 104) u108 108),Z7177,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3296,(R Z7806 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z924,Z5187,Z924,Z924⟩,⟨Z1658,Z6782,Z1658,Z1658⟩,⟨Z2837,Z7351,Z2837,Z2837⟩⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,⟨Z1148,Z5606,Z1148,Z1148⟩,⟨(R u98 Z2148 98),(R (R Z6946 u21 21) u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2977 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z650,(R Z4761 u8 8),Z650,Z650⟩,⟨(R u91 Z1383 91),Z6044,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2379 u102 102),(R Z7067 u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3209,(R (R (R Z7629 u21 21) u85 85) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z753,Z4917,Z753,Z753⟩,⟨Z1536,(R (R Z6414 u21 21) u85 85),Z1536,Z1536⟩,⟨(R u98 Z2577 98),(R (R Z7216 u21 21) u85 85),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3337,Z7840,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z175,Z3747,Z175,Z175⟩,⟨(R u91 Z971 91),Z5297,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6848 u104 104),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2866,Z7390,Z2866,Z2866⟩⟩,⟨⟨Z500,Z4226,Z500,Z500⟩,⟨Z1216,Z5748,Z1216,Z1216⟩,⟨(R Z2221 u108 108),Z6973,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3074,(R Z7543 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z680,(R Z4799 u8 8),Z680,Z680⟩,⟨(R u27 Z1404 27),Z6100,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,(R Z7109 u71 71),Z2427,Z2427⟩,⟨Z3252,Z7676,Z3252,Z3252⟩⟩,⟨⟨Z789,Z4975,Z789,Z789⟩,⟨Z1553,Z6498,Z1553,Z1553⟩,⟨Z2649,Z7242,Z2649,Z2649⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,Z5091,Z820,Z820⟩,⟨Z1606,(R Z6620 u104 104),Z1606,Z1606⟩,⟨Z2753,(R Z7299 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨(R Z1041 u116 116),Z5439,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1903 101),(R Z6899 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7430 u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5858,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R Z7013 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3155,(R (R Z7583 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z705,(R Z4834 u8 8),Z705,Z705⟩,⟨(R Z1499 u85 85),Z6258,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2448 44),(R (R Z7151 u71 71) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3277,(R Z7783 u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z5141,Z906,Z906⟩,⟨Z1643,(R Z6727 u116 116),Z1643,Z1643⟩,⟨(R Z2803 u102 102),(R (R Z7329 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z3990 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1136,Z5499,Z1136,Z1136⟩,⟨(R u36 Z2016 36),(R Z6928 u116 116),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u121 Z2943 121),Z7474,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4734 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1351,Z5986,Z1351,Z1351⟩,⟨(R Z2350 u38 38),(R (R Z7045 u71 71) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3197,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z721,(R Z4886 u8 8),Z721,Z721⟩,⟨Z1515,(R Z6320 u104 104),Z1515,Z1515⟩,⟨(R (R Z2487 u104 104) u108 108),Z7186,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3302,(R Z7810 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z929,Z5194,Z929,Z929⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6798 u104 104),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2854,Z7369,Z2854,Z2854⟩⟩,⟨⟨Z480,Z4130,Z480,Z480⟩,⟨(R (R Z1195 u71 71) u85 85),Z5647,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u98 Z2161 98),(R Z6951 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2981 121),Z7503,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z668,(R Z4767 u8 8),Z668,Z668⟩,⟨(R u91 Z1388 91),Z6058,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2383,(R (R Z7078 u71 71) u116 116),Z2383,Z2383⟩,⟨Z3219,Z7655,Z3219,Z3219⟩⟩,⟨⟨(R Z771 u71 71),Z4928,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1540,(R (R Z6426 u21 21) u85 85),Z1540,Z1540⟩,⟨(R u98 Z2587 98),(R (R Z7222 u21 21) u85 85),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3353,Z7846,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3754,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z985,Z5341,Z985,Z985⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6859 u104 104) u116 116),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2870,Z7396,Z2870,Z2870⟩⟩,⟨⟨Z507,Z4254,Z507,Z507⟩,⟨(R Z1227 u8 8),Z5752,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2230 44),(R Z6978 u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7558,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z684,(R Z4809 u8 8),Z684,Z684⟩,⟨(R u91 Z1424 91),(R (R Z6137 u71 71) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2432,(R (R Z7114 u71 71) u116 116),Z2432,Z2432⟩,⟨Z3260,(R Z7683 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z799 u8 8),Z5029,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),Z6522,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2656,Z7260,Z2656,Z2656⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z826,Z5102,Z826,Z826⟩,⟨Z1621,Z6654,Z1621,Z1621⟩,⟨(R Z2774 u38 38),(R (R Z7307 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3868,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u37 Z1961 37),Z6908,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2931 121),(R Z7440 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z580 44),Z4634,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5870,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),Z7024,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,(R (R Z7587 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z709,(R Z4842 u8 8),Z709,Z709⟩,⟨Z1503,(R Z6278 u116 116),Z1503,Z1503⟩,⟨(R u44 Z2452 44),(R Z7165 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3281,Z7790,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z5168,Z911,Z911⟩,⟨Z1648,(R (R Z6751 u21 21) u85 85),Z1648,Z1648⟩,⟨Z2810,(R Z7335 u104 104),Z2810,Z2810⟩⟩,⟨⟨Z406,(R Z4006 u8 8),Z406,Z406⟩,⟨Z1140,Z5506,Z1140,Z1140⟩,⟨Z2086,Z6934,Z2086,Z2086⟩,⟨(R u57 Z2949 57),Z7482,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,(R Z4743 u8 8),Z618,Z618⟩,⟨Z1357,Z6010,Z1357,Z1357⟩,⟨(R Z2355 u38 38),(R (R (R Z7055 u21 21) u71 71) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,(R (R Z7620 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z726,(R Z4899 u8 8),Z726,Z726⟩,⟨Z1519,Z6366,Z1519,Z1519⟩,⟨(R u121 Z2523 121),(R Z7198 u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3309,(R (R Z7814 u104 104) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z933,Z5218,Z933,Z933⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6812 u21 21) u85 85),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2858,(R Z7374 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z485,Z4162,Z485,Z485⟩,⟨(R (R Z1200 u71 71) u85 85),Z5689,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2170,(R (R Z6962 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7520,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z672,(R Z4776 u8 8),Z672,Z672⟩,⟨(R u91 Z1392 91),(R Z6072 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R Z7092 u71 71),Z2401,Z2401⟩,⟨Z3234,(R Z7661 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R Z776 u71 71),Z4934,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1544,(R (R Z6441 u21 21) u85 85),Z1544,Z1544⟩,⟨Z2618,(R (R Z7226 u21 21) u85 85),Z2618,Z2618⟩,⟨Z3375,(R Z7851 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3810,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1005,Z5393,Z1005,Z1005⟩,⟨(R u36 Z1837 36),(R Z6879 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2874,Z7409,Z2874,Z2874⟩⟩,⟨⟨Z511,Z4299,Z511,Z511⟩,⟨Z1240,Z5819,Z1240,Z1240⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6986,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z3112 57),(R (R Z7567 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,(R Z4815 u8 8),Z688,Z688⟩,⟨(R u91 Z1428 91),(R Z6150 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2436 44),(R (R Z7124 u71 71) u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3265,(R Z7701 u116 116),Z3265,Z3265⟩⟩,⟨⟨Z805,Z5039,Z805,Z805⟩,⟨(R u27 Z1572 27),(R Z6572 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2663 36),(R Z7266 u104 104),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28310 ok28310)
