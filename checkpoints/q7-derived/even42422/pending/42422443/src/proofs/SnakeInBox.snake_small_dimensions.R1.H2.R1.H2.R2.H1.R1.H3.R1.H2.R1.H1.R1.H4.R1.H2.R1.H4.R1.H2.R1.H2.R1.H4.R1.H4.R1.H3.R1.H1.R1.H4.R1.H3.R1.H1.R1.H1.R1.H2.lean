import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130853897093200) (lf 57349) (lf 57349)) (lf 12550774947) (lf 6376087635) (lf 3211535)) (node (node (lf 5436219405) (lf 107762877497376) (lf 5436219405) (lf 5436219405)) (lf 1466515) (lf 59930162520101) (lf 3178845)) (node (node (lf 102265185861787) (lf 127558247841886) (lf 102265185861787) (lf 102265185861787)) (lf 12953575599) (lf 1639378441399468076) (lf 8486276978811053899804)) (node (node (lf 123705863954589) (lf 8117459193125526880288) (lf 123705863954589) (lf 123705863954589)) (lf 12175328519692063621130) (lf 17114833147) (lf 9298185950421209350228))) (node (node (node (lf 1335431) (lf 129751768203276) (lf 1335431) (lf 1335431)) (lf 59927477723149) (lf 12839492374438441811996) (lf 3277083)) (node (node (lf 83417800140907063963435012) (lf 127554355527716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 2023609) (lf 134706081079461) (lf 3424613)) (node (node (lf 51129505521677) (lf 738667310071709708) (lf 51129505521677) (lf 51129505521677)) (lf 96716463925156082222497824) (lf 139654017630382) (lf 123155906297886)) (node (node (lf 1859747) (lf 999889283538616356) (lf 1859747) (lf 1859747)) (lf 6375989263) (lf 1153060609606910172) (lf 9396215820))) (node (node (node (lf 4764917767) (lf 130851414065166) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 139652943757470) (lf 3326269)) (node (node (lf 5838725143) (lf 655420) (lf 5838725143) (lf 5838725143)) (lf 12953526425) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 990878240020267148) (lf 882783597659455502) (lf 990878240020267148) (lf 990878240020267148)) (lf 55531042054213) (lf 8389566565) (lf 125355869110316)) (node (node (lf 6641602578041397330052) (lf 999907975236206652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12544308438262509879316) (lf 9445881518900173848766) (lf 16577495108))) (node (node (node (lf 3154370575) (lf 87971265249306) (lf 3154370575) (lf 3154370575)) (lf 1450033) (lf 123710025212065) (lf 3342663)) (node (node (lf 10268893333) (lf 122059079008326) (lf 10268893333) (lf 10268893333)) (lf 33539064504365) (lf 1117020816129425576) (lf 3277185)) (node (node (lf 122606352326799) (lf 738675006653104154) (lf 122606352326799) (lf 122606352326799)) (lf 126458200121478) (lf 2023639) (lf 125356808634426)) (node (node (lf 1384489) (lf 8781650087062056714310) (lf 1384489) (lf 1384489)) (lf 14967038151) (lf 1157564759124213952) (lf 98415820800014)))) (node (node (node (node (lf 548869) (lf 81373255860236) (lf 548869) (lf 548869)) (lf 12483657890) (lf 53332555817045) (lf 3195157)) (node (node (lf 1812111379) (lf 122056528871456) (lf 1812111379) (lf 1812111379)) (lf 134702591025317) (lf 57731139018789) (lf 3293533)) (node (node (lf 33537319477275) (lf 129757942218856) (lf 33537319477275) (lf 33537319477275)) (lf 12819325087) (lf 1957999) (lf 9150449837458353291292)) (node (node (lf 1008894837821505688) (lf 1062937480238071840) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1941725) (lf 68727732019261) (lf 136354475212896))) (node (node (node (lf 2483134469) (lf 84671925010446) (lf 2483134469) (lf 2483134469)) (lf 11611185293) (lf 69825498701915) (lf 3309861)) (node (node (lf 83418980840616371656237060) (lf 11811651632) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1564823) (lf 9003074083391570215076) (lf 3195245)) (node (node (lf 51131384569877) (lf 8781541968785162420236) (lf 51131384569877) (lf 51131384569877)) (lf 141300197744801) (lf 2007267) (lf 8412616109902717845544)) (node (node (lf 55528894308389) (lf 7305793455477668479024) (lf 55528894308389) (lf 55528894308389)) (lf 1513262256791076936) (lf 70927023726687) (lf 12013748250))) (node (node (node (lf 13355901063) (lf 90169885884436) (lf 13355901063) (lf 13355901063)) (lf 131403519221927) (lf 53332690051105) (lf 3473729)) (node (node (lf 10671546515) (lf 15972810812) (lf 10671546515) (lf 10671546515)) (lf 16711622809) (lf 9076870067985174806694) (lf 3252619)) (node (node (lf 52229017165851) (lf 8707754993589701623822) (lf 52229017165851) (lf 52229017165851)) (lf 11953940565910645915652) (lf 16712114357) (lf 9372080991117006307372)) (node (node (lf 8412526040113556504708) (lf 990899676335702084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16443482325) (lf 70927023841345) (lf 1466448))) (node (node (node (lf 10604372102) (lf 107762474844186) (lf 10604372102) (lf 10604372102)) (lf 106114751783085) (lf 17248821469) (lf 3260747)) (node (node (lf 12416393365) (lf 140750776959046) (lf 12416393365) (lf 12416393365)) (lf 68723839311925) (lf 7449976939) (lf 11543273516)) (node (node (lf 105014032031887) (lf 882790194729222170) (lf 105014032031887) (lf 105014032031887)) (lf 57729796874311) (lf 13872496543863466164280) (lf 125357211287616)) (node (node (lf 128104447402149) (lf 1071977664975962192) (lf 128104447402149) (lf 128104447402149)) (lf 15101255881) (lf 3227907) (lf 135800021450778)))) (node (node (node (node (lf 286731) (lf 96766418878476) (lf 286731) (lf 286731)) (lf 26941055082509) (lf 68725987057749) (lf 3375385)) (node (node (lf 10134659219) (lf 140748226822176) (lf 10134659219) (lf 10134659219)) (lf 1098979476296319124) (lf 107598678076773038304280612) (lf 3277151)) (node (node (lf 51129237069845) (lf 140753461313646) (lf 51129237069845) (lf 51129237069845)) (lf 17114325151) (lf 13503516619794991923246) (lf 123155772080156)) (node (node (lf 1008911880453062808) (lf 9445723845626832846880) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 5436465223) (lf 70926889361469) (lf 136354743648356))) (node (node (node (lf 4630814725) (lf 9529950222) (lf 4630814725) (lf 4630814725)) (lf 130304007577765) (lf 105784551419033653416149022) (lf 3457327)) (node (node (lf 6641530511650192507012) (lf 120958090969136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120705081) (lf 61029808365639) (lf 3342701)) (node (node (lf 121506840682651) (lf 1044912086343876620) (lf 121506840682651) (lf 121506840682651)) (lf 141300197630113) (lf 2056419) (lf 7084360466799689891884)) (node (node (lf 88255274414894044026257412) (lf 990888681219424304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 117661972979858) (lf 141304358887647) (lf 12013830180))) (node (node (node (lf 122891) (lf 108861583835156) (lf 122891) (lf 122891)) (lf 11745419407) (lf 70925010313297) (lf 3227973)) (node (node (lf 14429642887) (lf 120959433146436) (lf 14429642887) (lf 14429642887)) (lf 94905178124558541550665754) (lf 66527500755017) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 693635711844433940) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 98531217821735768226848834) (lf 16443547861) (lf 7084387492795500675124)) (node (node (lf 6912598055) (lf 990900775847329862) (lf 6912598055) (lf 6912598055)) (lf 16443416725) (lf 14167680482238421467232) (lf 16577708126))) (node (node (node (lf 2214715405) (lf 122056126218266) (lf 2214715405) (lf 2214715405)) (lf 105564995961004) (lf 1153045214564941984) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 15838576720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 95509714830349899919687724) (lf 68726792478821) (lf 8264916047727113371672)) (node (node (lf 122608365592719) (lf 1062934181703188506) (lf 122608365592719) (lf 122608365592719)) (lf 15638012103) (lf 141303956185273) (lf 123158724870216)) (node (node (lf 128105521160357) (lf 1153049056546455632) (lf 128105521160357) (lf 128105521160357)) (lf 1117015867253227672) (lf 3383707) (lf 107764152664132)))) (node (node (node (node (lf 1106053) (lf 9395896332) (lf 1106053) (lf 1106053)) (lf 59926672416781) (lf 12839366271999406669852) (lf 3522841)) (node (node (lf 14161240211) (lf 108862657576996) (lf 14161240211) (lf 14161240211)) (lf 93696104730989123072213014) (lf 130307766132901) (lf 3375457)) (node (node (lf 18143888187405) (lf 720652911562194956) (lf 18143888187405) (lf 18143888187405)) (lf 70922862567457) (lf 17047609574) (lf 138548935098396)) (node (node (lf 11208532131) (lf 891802890870947876) (lf 11208532131) (lf 11208532131)) (lf 6375989319) (lf 141304224768237) (lf 139654620758136))) (node (node (node (lf 13221666949) (lf 120955809267726) (lf 13221666949) (lf 13221666949)) (lf 61026184060967) (lf 139653010940118) (lf 3440955)) (node (node (lf 7822230220957683957892) (lf 130853695766576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622761) (lf 131407277777063) (lf 3285391)) (node (node (lf 88521223348365) (lf 7231862345302922264590) (lf 88521223348365) (lf 88521223348365)) (lf 565315) (lf 1859763) (lf 9297996777246626889772)) (node (node (lf 125905692598437) (lf 8191345257408394657840) (lf 125905692598437) (lf 125905692598437)) (lf 46734814781461) (lf 140203773386943) (lf 11812134960))) (node (node (node (lf 9887652997285959254020) (lf 127553281785876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 16040452239) (lf 12987084341976450695200) (lf 3162439)) (node (node (lf 10330428900450345598996) (lf 130855037943876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1126004372998078618) (lf 136904835916005) (lf 3416479)) (node (node (lf 122606352326811) (lf 990873288056635412) (lf 122606352326811) (lf 122606352326811)) (lf 126458200129735) (lf 974935) (lf 125356405981236)) (node (node (lf 15503515811) (lf 8707854103567829532742) (lf 15503515811) (lf 15503515811)) (lf 12618104422856248672278) (lf 141304358969537) (lf 16577822828))) (node (node (node (lf 5436088335) (lf 140747824168986) (lf 5436088335) (lf 5436088335)) (lf 417811) (lf 15504007331) (lf 3342675)) (node (node (lf 102815008792731) (lf 127558113624156) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 1639378441399517284) (lf 136349643374616)) (node (node (lf 8191210140077751713934) (lf 792721500716531744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 745551) (lf 2056315) (lf 126457259802696)) (node (lf 1044936279962468516) (lf 6376104027) (lf 3260685) (lf 1112510067527876678))))) (node (node (node (node (node (lf 90117) (lf 135805658841168) (lf 90117) (lf 90117)) (lf 102266259734690) (lf 8255168603) (lf 3260687)) (node (node (lf 5436219425) (lf 108862389141536) (lf 5436219425) (lf 5436219425)) (lf 1482805) (lf 55531981545509) (lf 3195229)) (node (node (lf 102265051635858) (lf 129757271130206) (lf 102265051635858) (lf 102265051635858)) (lf 12953575583) (lf 139104127590573) (lf 9371720694350722990108)) (node (node (lf 123708011454623) (lf 8707755003485306273824) (lf 123708011454623) (lf 123708011454623)) (lf 1810629) (lf 16980598971) (lf 123159664394326))) (node (node (node (lf 1335443) (lf 130851279847436) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 16980353237) (lf 3326235)) (node (node (lf 83418980732527781374738436) (lf 129753378816036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564851) (lf 130307497435301) (lf 3457381)) (node (node (lf 51131384602653) (lf 891789696731414540) (lf 51131384602653) (lf 51131384602653)) (lf 96718788228421268019740704) (lf 111830139851395718072385586) (lf 138549069316126)) (node (node (lf 1351717) (lf 1044925280483409956) (lf 1351717) (lf 1351717)) (lf 7449731087) (lf 1139548161054703836) (lf 16577036300))) (node (node (node (lf 10134610055) (lf 140747018862606) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 1843297) (lf 3350935)) (node (node (lf 5838659591) (lf 14764703804) (lf 5838659591) (lf 5838659591)) (lf 16711688377) (lf 9076870068535266394278) (lf 3424627)) (node (node (lf 990879889489035404) (lf 8560172033800502018062) (lf 990879889489035404) (lf 990879889489035404)) (lf 11953940565910847266882) (lf 8389566517) (lf 136350985551916)) (node (node (lf 8412526040113757855906) (lf 1062958370958917692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832804051) (lf 9408965512754617893054) (lf 13289021510))) (node (node (node (lf 81605370723245044522893318) (lf 90170288537626) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 26941189365801) (lf 17248821471) (lf 3162443)) (node (node (lf 10805780631) (lf 127556637229126) (lf 10805780631) (lf 10805780631)) (lf 68723570860085) (lf 1049465172316979368) (lf 3309953)) (node (node (lf 122608365609119) (lf 7231916395095520575514) (lf 122608365609119) (lf 122608365609119)) (lf 1646665) (lf 2039929) (lf 8412616123096857378880)) (node (node (lf 57727649128485) (lf 8781713137456840015942) (lf 57727649128485) (lf 57727649128485)) (lf 14967038103) (lf 1157564758855778496) (lf 1153057303823384590)))) (node (node (node (node (lf 90119) (lf 84671790792716) (lf 90119) (lf 90119)) (lf 12483674274) (lf 68725718605909) (lf 3227925)) (node (node (lf 5570207763) (lf 127554087092256) (lf 5570207763) (lf 5570207763)) (lf 134702322458773) (lf 64328745918533) (lf 3342685)) (node (node (lf 51129505521691) (lf 140753058660456) (lf 51129505521691) (lf 51129505521691)) (lf 17114325179) (lf 69826438324327) (lf 9298023790048298139676)) (node (node (lf 8265006124671624773784) (lf 1071944679627030560) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1810573) (lf 68727731888189) (lf 138553498501216))) (node (node (node (lf 4630618117) (lf 87970459942926) (lf 4630618117) (lf 4630618117)) (lf 15906218149) (lf 53332690001951) (lf 3408169)) (node (node (lf 86321931657363) (lf 107763951239216) (lf 86321931657363) (lf 86321931657363)) (lf 9076653869361316282518) (lf 9003074085041038983332) (lf 3244397)) (node (node (lf 51131384569869) (lf 9445624755439914237964) (lf 51131384569869) (lf 51131384569869)) (lf 106115288670369) (lf 2007251) (lf 109962437656616)) (node (node (lf 88253503491431971867082756) (lf 882802289357127728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6107603027) (lf 141304358985967) (lf 16577151002))) (node (node (node (lf 13356032135) (lf 96766955749396) (lf 13356032135) (lf 13356032135)) (lf 105015240155279) (lf 70925010329681) (lf 3547567)) (node (node (lf 14429642899) (lf 17180917820) (lf 14429642899) (lf 14429642899)) (lf 9150449853405299277976) (lf 1908841) (lf 3375481)) (node (node (lf 52229017165847) (lf 1152999578523009038) (lf 52229017165847) (lf 52229017165847)) (lf 15369576645) (lf 16980549861) (lf 8412616113201252728878)) (node (node (lf 8412526040113757855876) (lf 999906875724660804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14832803989) (lf 70927023808609) (lf 974928))) (node (node (node (lf 11678113926) (lf 108861986488346) (lf 11678113926) (lf 11678113926)) (lf 106114751783081) (lf 15101304993) (lf 3293515)) (node (node (lf 12416458905) (lf 14764703824) (lf 12416458905) (lf 12416458905)) (lf 68723839311917) (lf 7449960547) (lf 1135001672419401772)) (node (node (lf 122606218076303) (lf 891797393983979546) (lf 122606218076303) (lf 122606218076303)) (lf 57729796874309) (lf 13872528070710259417144) (lf 136352327729216)) (node (node (lf 128104984289447) (lf 1153042459476590672) (lf 128104984289447) (lf 128104984289447)) (lf 16711868617) (lf 3318163) (lf 98417028759584)))) (node (node (node (node (lf 286739) (lf 9395732492) (lf 286739) (lf 286739)) (lf 59926672416805) (lf 53332555767837) (lf 3408153)) (node (node (lf 10403094675) (lf 96768029491236) (lf 10403094675) (lf 10403094675)) (lf 1098977826827436180) (lf 128108474425541) (lf 3293535)) (node (node (lf 33537051025421) (lf 7305550241306580729868) (lf 33537051025421) (lf 33537051025421)) (lf 1581121) (lf 13503584176538449985582) (lf 9298167905236374257692)) (node (node (lf 1335331) (lf 9445732852826087604256) (lf 1335331) (lf 1335331)) (lf 6376005711) (lf 68727329366077) (lf 138553766936676))) (node (node (node (lf 10000375941) (lf 107761669537806) (lf 10000375941) (lf 10000375941)) (lf 130303739076749) (lf 105785658228184424664121374) (lf 3309873)) (node (node (lf 7822122132367603810436) (lf 122057602613296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825541145) (lf 131407277777123) (lf 3162479)) (node (node (lf 86322065875085) (lf 1062926485121794060) (lf 86322065875085) (lf 86322065875085)) (lf 1153027620231119024) (lf 2056403) (lf 8412526040109193527340)) (node (node (lf 88255274414894044227608580) (lf 999895880608383024) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1744981) (lf 141304358887615) (lf 16577232932))) (node (node (node (lf 221195) (lf 9932767252) (lf 221195) (lf 221195)) (lf 16040452263) (lf 53332555735073) (lf 3260741)) (node (node (lf 7895918115861830975622) (lf 122058944790596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11585104751532957909018) (lf 66527500738633) (lf 3539321)) (node (node (lf 88521357615255) (lf 738671708118220820) (lf 88521357615255) (lf 88521357615255)) (lf 98530627489893313900199942) (lf 16443547829) (lf 9297996781644673400884)) (node (node (lf 11745435815) (lf 999907975236288582) (lf 11745435815) (lf 11745435815)) (lf 9003002017000365523092) (lf 14167680482238421270592) (lf 15838576691))) (node (node (node (lf 3288457229) (lf 127553684439066) (lf 3288457229) (lf 3288457229)) (lf 105564995961000) (lf 7181475939) (lf 3244369)) (node (node (lf 85232590957989897477251082) (lf 15972810832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 95509714830349899919622172) (lf 59930565189677) (lf 94568200896536)) (node (node (lf 7010483411371519295630) (lf 1071941381092147226) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 15638012101) (lf 17249018041) (lf 8486529204579442917448)) (node (node (lf 128105521225897) (lf 1153052355081388112) (lf 128105521225897) (lf 128105521225897)) (lf 1117010369560772760) (lf 3178765) (lf 108863664291910)))) (node (node (node (node (lf 1204357) (lf 120955675049996) (lf 1204357) (lf 1204357)) (lf 33538124849165) (lf 105181121531399715726983196) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 11006509092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564857) (lf 134705812644037) (lf 3440993)) (node (node (lf 33537319477269) (lf 8707583855704349605900) (lf 33537319477269) (lf 33537319477269)) (lf 70922862534705) (lf 16040902830) (lf 139648446742556)) (node (node (lf 1351843) (lf 882795692287361060) (lf 1351843) (lf 1351843)) (lf 7449731143) (lf 139104664527069) (lf 139654889193596))) (node (node (node (lf 13221798021) (lf 122055320911886) (lf 13221798021) (lf 13221798021)) (lf 61026184060943) (lf 123160269340830) (lf 3178813)) (node (node (lf 7822230220957885309060) (lf 140749300564016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416622745) (lf 128108608413863) (lf 3309935)) (node (node (lf 121506840682645) (lf 8560027918612425900046) (lf 121506840682645) (lf 121506840682645)) (lf 581699) (lf 1728691) (lf 9298023798844391161900)) (node (node (lf 125906229469349) (lf 8781650074967428808752) (lf 125906229469349) (lf 125906229469349)) (lf 64327672045637) (lf 9445881521099734106334) (lf 16577331248))) (node (node (node (lf 94568470126724) (lf 129752305074196) (lf 94568470126724) (lf 94568470126724)) (lf 131403384938639) (lf 12987084341976450596896) (lf 3211591)) (node (node (lf 1261038684137005078) (lf 140750642741316) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 35738222026805) (lf 128108608659625) (lf 3383707)) (node (node (lf 88521357582479) (lf 999880487445594132) (lf 88521357582479) (lf 88521357582479)) (lf 117661167575174) (lf 2040055) (lf 139650057355316)) (node (node (lf 11745419399) (lf 8781641079862801956934) (lf 11745419399) (lf 11745419399)) (lf 12618104419007622332438) (lf 141304224751809) (lf 15973376110))) (node (node (node (lf 5436219407) (lf 90170691190816) (lf 5436219407) (lf 5436219407)) (lf 1482931) (lf 126459139874978) (lf 3375445)) (node (node (lf 102815008776339) (lf 129757136912476) (lf 102815008776339) (lf 102815008776339)) (lf 4362592303) (lf 1639370194860933164) (lf 8412471988117571960860)) (node (node (lf 1318945) (lf 891800691847692320) (lf 1318945) (lf 1318945)) (lf 876623) (lf 8389615723) (lf 136352864600136)) (node (lf 1044936280432255142) (lf 6241869907) (lf 3293453) (lf 1062958375723958342))))) (node (node (node (node (node (lf 155653) (lf 140754065293392) (lf 155653) (lf 155653)) (lf 11678351522) (lf 6376087579) (lf 3326223)) (node (node (lf 1204243) (lf 10738073632) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 59930430971973) (lf 3244381)) (node (node (lf 102265185853586) (lf 130856782774366) (lf 102265185853586) (lf 102265185853586)) (lf 17114341567) (lf 15906676909) (lf 7084360458003596869660)) (node (node (lf 123708011454621) (lf 990879885126402080) (lf 123708011454621) (lf 123708011454621)) (lf 1941701) (lf 17114816699) (lf 125359358771296))) (node (node (node (lf 89070240841860) (lf 140746884644876) (lf 89070240841860) (lf 89070240841860)) (lf 11879686285) (lf 1135030266232471708) (lf 3522847)) (node (node (lf 83418980840616371656237074) (lf 130852890460196) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1466519) (lf 9003074085041039229124) (lf 3309929)) (node (node (lf 33537050976269) (lf 8191246158425383026700) (lf 33537050976269) (lf 33537050976269)) (lf 106115691323553) (lf 2023669) (lf 8412490009113151242280)) (node (node (lf 55528894275619) (lf 1071946878650286116) (lf 55528894275619) (lf 55528894275619)) (lf 6510223439) (lf 1153060609204256988) (lf 12013649934))) (node (node (node (lf 11208351879) (lf 84672327663636) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 53332690051153) (lf 3375425)) (node (node (lf 10671562903) (lf 14898937916) (lf 10671562903) (lf 10671562903)) (lf 12416524441) (lf 9076843046387410583718) (lf 3473779)) (node (node (lf 1302559) (lf 8707745986390446866446) (lf 1302559) (lf 1302559)) (lf 11953868501719538221060) (lf 16980582645) (lf 138550008840236)) (node (node (lf 8412490009117514285188) (lf 1071965570347876412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295916741) (lf 2105473) (lf 16577511494))) (node (node (node (lf 96217938911367) (lf 96767358402586) (lf 96217938911367) (lf 96217938911367)) (lf 3288719405) (lf 15101321377) (lf 3195211)) (node (node (lf 101715631349909) (lf 129755660517446) (lf 101715631349909) (lf 101715631349909)) (lf 68723570860077) (lf 1117020816129196200) (lf 1134993975838007326)) (node (node (lf 87421577519247) (lf 792718202181648410) (lf 87421577519247) (lf 87421577519247)) (lf 44535120453701) (lf 13872528070710259515496) (lf 123158187999296)) (node (node (lf 10920940896786848227366) (lf 9445795924111591833670) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14430036119) (lf 1157563659344150720) (lf 98416223453204)))) (node (node (node (node (lf 155655) (lf 87970325725196) (lf 155655) (lf 155655)) (lf 1417261) (lf 51133398294557) (lf 3277077)) (node (node (lf 1812127763) (lf 129753110380576) (lf 1812127763) (lf 1812127763)) (lf 828761849185206420) (lf 64328745918501) (lf 3162463)) (node (node (lf 15944730714125) (lf 130857722298476) (lf 15944730714125) (lf 15944730714125)) (lf 12819226783) (lf 61030076833839) (lf 9371810766343270563868)) (node (node (lf 1008911880453079196) (lf 1153009474127659040) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1941645) (lf 70926889492573) (lf 139653010145376))) (node (node (node (lf 2483200005) (lf 90169483231246) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 69825498701855) (lf 3457321)) (node (node (lf 86321931657349) (lf 108863462883376) (lf 86321931657349) (lf 86321931657349)) (lf 4362543157) (lf 1892455) (lf 3260781)) (node (node (lf 88521223397525) (lf 990868890010124300) (lf 88521223397525) (lf 88521223397525)) (lf 141300197695665) (lf 2007219) (lf 125355600674856)) (node (node (lf 88255274414894044227608610) (lf 8781532981377116962864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 102157552558725185994768402) (lf 141304358985951) (lf 12013797408))) (node (node (node (lf 891803995751956615) (lf 9932603412) (lf 891803995751956615) (lf 891803995751956615)) (lf 131404458762415) (lf 53332689952801) (lf 3178821)) (node (node (lf 10671546503) (lf 108864805060676) (lf 10671546503) (lf 10671546503)) (lf 1531963) (lf 66527500755045) (lf 3424633)) (node (node (lf 52229017165839) (lf 8781650056275731136526) (lf 52229017165839) (lf 52229017165839)) (lf 1026937276696404100) (lf 16980549845) (lf 123156980039726)) (node (node (lf 3154452519) (lf 1044942872669454404) (lf 3154452519) (lf 3154452519)) (lf 16443416773) (lf 70927023808577) (lf 2023504))) (node (node (node (lf 11678236815) (lf 10335420442) (lf 11678236815) (lf 11678236815)) (lf 864788446912544936) (lf 141302345474209) (lf 3342667)) (node (node (lf 1269787) (lf 14898937936) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 8255299691) (lf 8264843990133075312664)) (node (node (lf 122608365592731) (lf 8191246166121964421146) (lf 122608365592731) (lf 122608365592731)) (lf 13490512069) (lf 16712114409) (lf 138551351017536)) (node (node (lf 101716705222821) (lf 1071978764487606352) (lf 101716705222821) (lf 101716705222821)) (lf 1117015867253227720) (lf 3416479) (lf 98417297195044)))) (node (node (node (node (lf 548883) (lf 107761535320076) (lf 548883) (lf 548883)) (lf 33538393350157) (lf 68725987057693) (lf 3473689)) (node (node (lf 14161191059) (lf 11006345252) (lf 14161191059) (lf 14161191059)) (lf 516153) (lf 128108474425509) (lf 3318163)) (node (node (lf 51129237069837) (lf 666609716033650700) (lf 51129237069837) (lf 51129237069837)) (lf 35738221944865) (lf 13503584176538181550126) (lf 9298185919634883772444)) (node (node (lf 2617548835) (lf 792723699739787300) (lf 2617548835) (lf 2617548835)) (lf 7449747535) (lf 68727329235005) (lf 136354877866086))) (node (node (node (lf 11074117765) (lf 108861181181966) (lf 11074117765) (lf 11074117765)) (lf 1062946280693858444) (lf 105785658228184424395685918) (lf 3408183)) (node (node (lf 7822230220957885309074) (lf 127555160834096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8120639513) (lf 128108608643271) (lf 3211631)) (node (node (lf 121506572230805) (lf 1152998479011381260) (lf 121506572230805) (lf 121506572230805)) (lf 1153027620231053472) (lf 2056371) (lf 9297969755648862617644)) (node (node (lf 125905424130211) (lf 1062946276331094064) (lf 125905424130211) (lf 125905424130211)) (lf 51132995625029) (lf 141304358756543) (lf 11811577904))) (node (node (node (lf 1155085) (lf 120956211920916) (lf 1155085) (lf 1155085)) (lf 12819226767) (lf 70925010313249) (lf 3293509)) (node (node (lf 1253401) (lf 127556503011396) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 13282196222757368004680) (lf 3187075)) (node (node (lf 88521357615247) (lf 792714903646765076) (lf 88521357615247) (lf 88521357615247)) (lf 98531217785703672605851654) (lf 16443416757) (lf 9298023803242437673012)) (node (node (lf 15503532199) (lf 1071965570347958342) (lf 15503532199) (lf 15503532199)) (lf 1761367) (lf 141304359002361) (lf 15839158380))) (node (node (node (lf 5435940877) (lf 129752707727386) (lf 5435940877) (lf 5435940877)) (lf 105564995944616) (lf 106993846205060452603936802) (lf 3260753)) (node (node (lf 85232590957988797898440714) (lf 17180917840) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 95509714816837451367415836) (lf 68726792478765) (lf 9297933715856727310360)) (node (node (lf 8191210140627843104918) (lf 1153006175592775706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127556839325892) (lf 16712016057) (lf 125357748158536)) (node (node (lf 828759099802173604) (lf 9445732885811436437596) (lf 828759099802173604) (lf 828759099802173604)) (lf 1117015867253129368) (lf 3195149) (lf 135802974240838)))) (node (node (node (node (lf 1335429) (lf 122055186694156) (lf 1335429) (lf 1335429)) (lf 59927477723173) (lf 12839492374438441861148) (lf 3195163)) (node (node (lf 1220629) (lf 120957285662756) (lf 1220629) (lf 1220629)) (lf 1515687) (lf 134705812644005) (lf 3539297)) (node (node (lf 51129505521685) (lf 8781370831999322030092) (lf 51129505521685) (lf 51129505521685)) (lf 70922862534689) (lf 17047609518) (lf 9372080982320913285148)) (node (node (lf 15235063971) (lf 8707755005684329529380) (lf 15235063971) (lf 15235063971)) (lf 5302181903) (lf 1153060609606975724) (lf 9395658764))) (node (node (node (lf 1105927) (lf 127552879132686) (lf 1105927) (lf 1105927)) (lf 91277957943850287122137102) (lf 139653010940062) (lf 3277117)) (node (node (lf 2080579607) (lf 13153894460) (lf 2080579607) (lf 2080579607)) (lf 16711622837) (lf 131407143526599) (lf 3482023)) (node (node (lf 720662262378037388) (lf 8707601871202370748430) (lf 720662262378037388) (lf 720662262378037388)) (lf 811075) (lf 9224480056518695862450) (lf 109962706092076)) (node (node (lf 125905424130181) (lf 108857020432444) (lf 125905424130181) (lf 125905424130181)) (lf 51132995510293) (lf 9445881521099734106302) (lf 1466428))) (node (node (node (lf 1171471) (lf 130851816718356) (lf 1171471) (lf 1171471)) (lf 131404458745999) (lf 15101321437) (lf 3227975)) (node (node (lf 1261038684137005076) (lf 13288210502) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 35738222026797) (lf 136904835899561) (lf 3178881)) (node (node (lf 122606352326807) (lf 1071938082557263892) (lf 122606352326807) (lf 122606352326807)) (lf 126457260597382) (lf 2089207) (lf 9298023806540972556346)) (node (node (lf 15503581351) (lf 9445723866517553774662) (lf 15503581351) (lf 15503581351)) (lf 14967038163) (lf 1157564759124410592) (lf 98415686582284))) (node (node (node (lf 3288604685) (lf 96767761055776) (lf 3288604685) (lf 3288604685)) (lf 1532083) (lf 1876069) (lf 3359063)) (node (node (lf 837756402579759250) (lf 130856648556636) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341791) (lf 1639378441399517228) (lf 6641602571436743295004)) (node (node (lf 4362346527) (lf 882793493264105504) (lf 4362346527) (lf 4362346527)) (lf 647179) (lf 8389615707) (lf 138551887888456)) (node (lf 1044936280432255140) (lf 8255152219) (lf 3326221) (lf 1112518863621029958))))) (node (node (node (node (node (lf 286725) (lf 78074720927756) (lf 286725) (lf 286725)) (lf 12483674284) (lf 1810525) (lf 3522835)) (node (node (lf 1543675923) (lf 120957017227296) (lf 1543675923) (lf 1543675923)) (lf 101716973625493) (lf 59930430971941) (lf 3277149)) (node (node (lf 1286173) (lf 140752387571806) (lf 1286173) (lf 1286173)) (lf 12819325103) (lf 138554371768492) (lf 8264952078723155656732)) (node (node (lf 864779649745649816) (lf 999887084515360800) (lf 864779649745649816) (lf 864779649745649816)) (lf 1613965) (lf 2072701) (lf 126458870415456))) (node (node (node (lf 1409392645) (lf 81373390077966) (lf 1409392645) (lf 1409392645)) (lf 15906250925) (lf 1826911) (lf 3227941)) (node (node (lf 83418980840616371454885892) (lf 140748495257636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1564839) (lf 8707908163813707907236) (lf 3178861)) (node (node (lf 51129237020685) (lf 8707754992490189996044) (lf 51129237020685) (lf 51129237020685)) (lf 141300197744817) (lf 2056437) (lf 94569274638376)) (node (node (lf 55528357437477) (lf 8781695104366632828964) (lf 55528357437477) (lf 55528357437477)) (lf 6510223433) (lf 2089087) (lf 16577052686))) (node (node (node (lf 13355835527) (lf 87970862596116) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 70925010329693) (lf 3440961)) (node (node (lf 14429659287) (lf 15838576700) (lf 14429659287) (lf 14429659287)) (lf 16711622825) (lf 9076870068535266164902) (lf 3539315)) (node (node (lf 18144022454287) (lf 8117459183229922230286) (lf 18144022454287) (lf 18144022454287)) (lf 11953940559313576148996) (lf 16712114405) (lf 139649520484396)) (node (node (lf 8412526037914533249156) (lf 1153030364848504892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295916693) (lf 70927023841401) (lf 655411))) (node (node (node (lf 95668115988614) (lf 10335256602) (lf 95668115988614) (lf 95668115988614)) (lf 11215908654132681343016) (lf 141302345490593) (lf 3244363)) (node (node (lf 10805780629) (lf 130855172161606) (lf 10805780629) (lf 10805780629)) (lf 35738221977645) (lf 1117020815994978472) (lf 810742495423397932)) (node (node (lf 122606218076311) (lf 8191147086930162090010) (lf 122606218076311) (lf 122606218076311)) (lf 57729259987013) (lf 13872528070710259515448) (lf 9298167925027583557696)) (node (node (lf 97318121824421) (lf 999920069864292432) (lf 97318121824421) (lf 97318121824421)) (lf 9076798001593970114710) (lf 3162371) (lf 98416626106394)))) (node (node (node (node (lf 548871) (lf 90169349013516) (lf 548871) (lf 548871)) (lf 33538393350181) (lf 68725718605853) (lf 3326229)) (node (node (lf 82814444134824463330082835) (lf 130852622024736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1098979476296319140) (lf 59930162274341) (lf 3211615)) (node (node (lf 33537051025429) (lf 140753327095916) (lf 33537051025429) (lf 33537051025429)) (lf 17114325167) (lf 13503584176538450182222) (lf 116558702215196)) (node (node (lf 1008911880453079192) (lf 8191345248612301635616) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 129757137633420) (lf 70926889492541) (lf 126459138850916))) (node (node (node (lf 4630683653) (lf 96766553096206) (lf 4630683653) (lf 4630683653)) (lf 97318390243469) (lf 105785658228184424664186958) (lf 3359023)) (node (node (lf 117110136316053) (lf 11811815472) (lf 117110136316053) (lf 117110136316053)) (lf 4362543145) (lf 61029942616135) (lf 3309933)) (node (node (lf 88521223397517) (lf 999876089399083020) (lf 88521223397517) (lf 88521223397517)) (lf 141300197695649) (lf 2056439) (lf 6862999537914772619308)) (node (node (lf 88255274378863047984037892) (lf 891809488611885104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14430150867) (lf 141304358985919) (lf 16577200160))) (node (node (node (lf 106507) (lf 107762072190996) (lf 106507) (lf 106507)) (lf 131403519221903) (lf 70925010329633) (lf 3195205)) (node (node (lf 14429708439) (lf 13153992772) (lf 14429708439) (lf 14429708439)) (lf 11585104751533025091634) (lf 57731273498697) (lf 3449251)) (node (node (lf 52228882915343) (lf 8707908115977032499214) (lf 52228882915343) (lf 52228882915343)) (lf 1630279) (lf 16980549813) (lf 138550143057966)) (node (node (lf 6912548903) (lf 1153029265336959044) (lf 6912548903) (lf 6912548903)) (lf 14295802005) (lf 70926889590849) (lf 14899634270))) (node (node (node (lf 95668115988614) (lf 120956614574106) (lf 95668115988614) (lf 95668115988614)) (lf 97318457409704) (lf 17248821409) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 15570108496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 68723570810925) (lf 1941613) (lf 92369177608216)) (node (node (lf 122606218043535) (lf 990876586591518746) (lf 122606218043535) (lf 122606218043535)) (lf 128106595147973) (lf 17249018089) (lf 139650862661696)) (node (node (lf 128104984289445) (lf 1153043558988234832) (lf 128104984289445) (lf 128104984289445)) (lf 1008923978503880856) (lf 3514795) (lf 135800692539428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 108861046964236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 59927477755949) (lf 12839492374438441861204) (lf 3490073)) (node (node (lf 10403111059) (lf 107763145932836) (lf 10403111059) (lf 10403111059)) (lf 466967) (lf 130307497681061) (lf 3342687)) (node (node (lf 51131384569883) (lf 693631313797922828) (lf 51131384569883) (lf 51131384569883)) (lf 70922862567473) (lf 140203773452463) (lf 136349911810076)) (node (node (lf 6644080675) (lf 882795691481989156) (lf 6644080675) (lf 6644080675)) (lf 5436465167) (lf 68726792364093) (lf 138555109113976))) (node (node (node (lf 11074183301) (lf 9530114062) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 140202833862815) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 129754184122416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953526453) (lf 131407277777095) (lf 3260783)) (node (node (lf 121506572230797) (lf 720654011073822734) (lf 121506572230797) (lf 121506572230797)) (lf 1153027619828400288) (lf 1859795) (lf 7084387488397454164012)) (node (node (lf 99517413531813) (lf 1071953475720052784) (lf 99517413531813) (lf 99517413531813)) (lf 51132995624981) (lf 140204578824415) (lf 12013928496))) (node (node (node (lf 3020136461) (lf 122055723565076) (lf 3020136461) (lf 3020136461)) (lf 16040583343) (lf 70925010214945) (lf 3342661)) (node (node (lf 1261025489527685140) (lf 129755526299716) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845856923) (lf 13282128667113555558440) (lf 3219847)) (node (node (lf 105014166282395) (lf 882786896194338836) (lf 105014166282395) (lf 105014166282395)) (lf 98531217821735768159698950) (lf 991351) (lf 8412616116499787612212)) (node (node (lf 11745419427) (lf 8191345269503022563398) (lf 11745419427) (lf 11745419427)) (lf 52232641470535) (lf 141304359002305) (lf 15838666860))) (node (node (node (lf 3288604687) (lf 130852219371546) (lf 3288604687) (lf 3288604687)) (lf 483379) (lf 15504023779) (lf 3293521)) (node (node (lf 85232590957989897410068490) (lf 122060555403356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 95509714830349899516968988) (lf 68726792429613) (lf 123155503644696)) (node (node (lf 8191210140627843072142) (lf 738678305187987488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 647235) (lf 9445854497302812360888) (lf 9150611991234194735176)) (node (lf 1044931881915957412) (lf 1117015867118911640) (lf 3244301) (lf 990900781685899334)))) (node (node (node (node (lf 1204359) (lf 127552744914956) (lf 1204359) (lf 1204359)) (lf 59926403915789) (lf 12839492372788973043740) (lf 3244315)) (node (node (lf 46732801187861) (lf 122056797306916) (lf 46732801187861) (lf 46732801187861)) (lf 1515671) (lf 128108474179749) (lf 3342691)) (node (node (lf 33537319477261) (lf 738667308729532428) (lf 33537319477261) (lf 33537319477261)) (lf 70922862469153) (lf 139654017630382) (lf 8412490003615593103390)) (node (node (lf 1368227) (lf 990882084149657636) (lf 1368227) (lf 1368227)) (lf 7449862223) (lf 1153060609606975708) (lf 12013633548))) (node (node (node (lf 4764852231) (lf 129751902421006) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 1144037465621446814) (lf 3309885)) (node (node (lf 5838659603) (lf 13288128572) (lf 5838659603) (lf 5838659603)) (lf 12953526441) (lf 131407143297191) (lf 3359091)) (node (node (lf 990879889489084556) (lf 891790796243042318) (lf 990879889489084556) (lf 990879889489084556)) (lf 1613893) (lf 8121131093) (lf 123156845821996)) (node (node (lf 125906229502117) (lf 990900775847247932) (lf 125906229502117) (lf 125906229502117)) (lf 64327135043605) (lf 9445881521099733975230) (lf 13154803780))) (node (node (node (lf 2080497671) (lf 140747421515796) (lf 2080497671) (lf 2080497671)) (lf 8781505959783715618958) (lf 141302345490653) (lf 3293511)) (node (node (lf 88520954929301) (lf 120959567364166) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311931) (lf 1117020816129425608) (lf 3211649)) (node (node (lf 105014166282383) (lf 720660608143589402) (lf 105014166282383) (lf 105014166282383)) (lf 1035945575462789254) (lf 2023655) (lf 123157785346106)) (node (node (lf 8486285992611741450374) (lf 8707863110767084290118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430134471) (lf 9482770506747171569856) (lf 1153057303689166860))) (node (node (node (lf 5436088333) (lf 10737909792) (lf 5436088333) (lf 5436088333)) (lf 1466531) (lf 59930162520133) (lf 3408215)) (node (node (lf 86871888846994) (lf 140752253354076) (lf 86871888846994) (lf 86871888846994)) (lf 12953575611) (lf 13429788191944845590572) (lf 8264916049926136627228)) (node (node (lf 6510092321) (lf 891800692518862880) (lf 6510092321) (lf 6510092321)) (lf 876635) (lf 8389615675) (lf 139651399532616)) (node (lf 11745468579) (lf 6241869851) (lf 3162383) (lf 120958292295760))))))
set_option maxRecDepth 524288 in
private def p22174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba4e3c531098a14824e2c4550839270e13e82d88ecf11543b3437d850602da164c2c9073a0e441be8836938304e40738188926f08a4489c19b04110df61be82c907320e44489816111d90b060c6818905820cca489c2c9125224da1d7c3af0a791fee04280d501410df6164839106fa2302360c23504b229f231ec6c10a450df6164891305920e4447887fb05920e741c8837d0c7a20da495c0330266024c05c463d8c7a0e440b5892b0212048c4b7492b842e0e441bd8379126e24ac27e86ad0d721a1c475841d08aa26fe47a89838b62257e12c851c926f0e6c1c888f28c7b0e741c889370c7a20da49bc1070212046c091896f143e256231ec315042e0e6c1c8837b11e624dc27e86ad0d7218f44c14937872224ae2cb88ea8c3700840e2437d842e1fec164839b073a0e441be837b06f2261449b898b0b2e13f435386d50c3624ac0a2816b12be045c54749bd850602e24c1c2f313030b3449f497b820a251e00f8068927f0964493492b85920e441ce89370736262c494c25900d91fee3fd82c89247280431d47fb87160e4444283910ff5244e1c8839911d91fee03e88188ff310641d2c6830ce10b2616489bd072a0e4c4e089c3074a1fe44df858d138e0e5c49f89c5128e1fea3fec16b143d1fe61c587f88ff7020c4bd47f9859226f404089228c131b5c304460b8d92182a3fbc61b0daa1932164c8dd074a0e5c1ca8393122624a44c182c901062602164c92b0b0e05840368069008a010c3fb85970ffa1fec4f182c913c91fde0b087f70ff2276c4ee82c994de097423385b10bbe063c16482aa9307275c2cb89de9303260c2cb8980929315bc2ee49138716244a4a3c16114f524ae2c7859113b124a64a48597128d249e1058925804201ba489c913124a23722b8ca6f055615c42f2492587262492489ca9311ba244c040892692270e5c4948081122524a61d2858f072a0584040892b14f624a24e9c9e113aa0e7c4e949e1872a0e4c4f0445f88be28f421e4a7b88ce29ea553c5b908792a9629485310b452a8e114860c9543066c0e04a9f825e03fa54eca010d4d2a6e223841c9533008410543a5874a237254bc287016d2a56537818e9527220c03e8816951f2a4c0794a8780322a324b6c6b90c7917f632185fc874b0e5c41a83a5028a0e4c1ca8a8f02c205544f089c1150e25b435386d50c362a54492c08112492a561be8379152603cc08b838b13ad2a4e166825904162a46010806a951f020c4414a8d84b201aa4ccc5ab0a391a0e36b8682874b0e5c1ca899907492a2e00c8068933b282c20e445f8b62117c21e49999332252410b893e933308344ce89c3138a084c5448998933b08341078217133a278c544c2590c190e961ca839706f6239427e86ad0d721a1c1d280810106220c41a837900d201b400f8019008a010c40b88e70f8622fc3e2838b04ba237c1558417083a04a41d9810710a203940594a8786f6277c4e0821709f92a162b0855d08812a0e2b0855d0871135e26b83469503093c03546218d72188253fc19b046929f60cd820a94f716c421e4a798ae60fd253bc19b038929d607383cf012600e40594a7389fa29c6357868894df0ca419782aa94db0a0413f802493ff27fc27e4a6b94c601ba534c4b706de0d72533c5730bc918ce34a863294cb058421d4a6382b6057c1554a61804e01644ff84fa8d5f1a543574a5f80760d32518c55d061628c22dfc55d0b7d29762c1859c83f70b1c0fd4a5b81ce064252cc29f053605e2336c66d0701295e327867094ab0c1419946a98dae1aa2168c27705a1294e14f829b02e529462ad82c70aed293e202814f01e1193e36b864e949b19643534a4b81e2292650085f2948f17f43218656948b2054521c0751065290615c81fa8a8b156c163854489bb156c26e8576947f039c05846d1861e146a366c55d0b0216ea2f6c27b056e153c14842cf8bda18dc16746478c8e1b3c36645ef8bde1b42149c27b052528f62c0859c947709ec15b8290947301fc5174a378a9e167a51ac07510a51afe2ad8549057a15da2f8c5f10d7e148a519c477098928c62c285be8a8b15142bb462d8a6a0aaa30ac2b303ca036c31686bd0c2928be03a882a945b157418785bf0b8214d412482aa8c2f22bc4568365115517be2f786169457226c1b28896945309f42ae85850a790a3e13d828e859f09dc1674a2780ea2042512c81900e622ba33ec6db0cf9288e2c085bc944323743ccc07510691e5e40c881506ca205a3b5c46b01ce04ec0c8460d833608120efc19903bd169635c860c851b09ec14645a18b4a149c2d044ab8a9a168a253c55f03b211e42614337894e14a42554335866e0a6c19a45c98ed61e5c2e48798943f024c07f432d865a0c9c15546a587c20d6a26bc65509ae17ae2f586a4943b1aac328c6c90ca1286e15f81fb14330a9c1994a17857e0b140c746318d7a18c20fec1d5098d07de0fb829d03f928560ee84770985284e122851a9423121427d4a0f883a28362fc8a0b8d721a1a504c339091e00c41a34a078caa18a634a8628940b102c27f4a0387b2148c33f86d90d81196636a86588bff1b542ff4a018daa186a4ffc6af0d2a17ea313c6c90c4d02b624384fa815702ac056802493fb0c2c2c282d893f7133c3bd49f983aa130a063c3e7018e0fda4fbc1f303d60aaa2b2c5570ac9) (ReplayFast.packedGroup 6 0x2e6e0b086d69733058421e4b9780ea204a55ac33915692e5604882aa9727288c3034b19963203d25c8c03315c52e3e2c189c2971b084c2748b8716e12e261128b88971705bc0344b89848601ac0108204970f1abc3034b858062123c1a44b838cba198a5c0c3e506b52c361de8b290d0e2c3255ac48515692dfe1f08b7909860d825bec6690d012dee1b886c496f30dc4352430b8b0a0c2c2de4b778612040a594c02f16512dd6505838096e70e7c2884b71891e2db25b7c5fd00b12db627484fa96d70e7c2f44b6985760a425a4cb4900b1096e12d825d05552d9e0cd822b0389276612889d8961b11245864b65826a024c0814b63850606c25b0c40501e12a5e0748a968dc70e6c37149ed82d227b25afc021038d2d7607480e105552d6e01b828e8d9f04d43674b5980960aaa5abc3dd0761292e0cd8a4a88f7068423d4b55860e097a1afc4bb06bd2d4e11f820496a302c42aa80b2969f0f2c05a4b4d85720a3a5a5c39b095e0d425a4ca47068d2d1e05880b30aaa0a3a5a2c089021a159a5a1c1c1038a12841484b4184b2082a59fc47d068d2ce62358b38967b0b5c08140bb87aa0d4a05ac0bb003602d259dc22704092ce602386bd00d6091c531832b166f03ac0c84b3582aa01ba599c6d7049e2aac0af815b14c627dc19582729663096456a4b2f846207bc01b81c5004602ca57dc10d15f52cb61b38b2b89120d1a594c3bd06892c9e15c8290964b15bc23785e4964717942f18b218b02170a58fc30b0b0a170a34ac4770985199624886950cc92c760aa8140963701a402182aa963318841c04b1787fe021407a4b1584862b52589c4050cda188c0784b11878a0f3429e4b0f87fe03d2586c3f908312c1e5838346961719643264b0987ca034a583c64d0cb20d52582c19304112c0e18389c295e72bcc57e4b01806a08bc02d4ae7805e2b9a57fc0e7152711bc5494afd8112044407840cd8556032606480cd00492bee04480f095f300cc02d4af788de062257ac58d0a012bc61128af1003a016a27ac3bd005e187c50086510d020edc278841e89e70ef401784f509e6107c34383b695e71fdc1db4af1844a2aba577c4b706b12bb62c684fc95d70f841ac4ae9859a082200bc205040e064c16680170c3e03d2572c03515c92b9e27d8a1d076d2b96114805a95c7089402d4ae186e20d7236cc24504e506760ce86d895bf11bc1fa4add825a287a56dc19900492b660968a4e95af0ffc0794ac7866209ca53fc127004e0162534c4fd06fe10721ebc12d0d9d0ede1de8348875b0edc1eb808b075906be00981ae94c31aa431a840f09f9293e01b8ac69497088c0e24a238d7614424efca0107fe277c07849fb847e0aaa4f0ca0107fe03d44efc0150bd1274e1ff89c7811203d2371c4af06a91b864fb82728db712dc28d40e5880a1a8a06fc0df01ca0aaa36cc495096611ea36bc24f00d91b56023806e8d9f024c05946c9841629fc10346c789d208ec28946c5896e0d72361c04714d11af6023806889af0ce426b46b98a5e271a359c04f14c1031e2b080c68d47009c525456780a6293a1a2c33906890d2619c834886870ce41a1434786720d1a169c27705a50f662ac83d88aaf155c2b3456b8aae15aa2b4c5570ad10f6e2ac83da86af0cec1ab40f780a603da077c05301dd03d602980f481e7014c079435186760d421aac33b06a91a8626689fa81e3014c078406380a2018a1a9c33b06a5016602780588d3f04b44ef464b93a60e444f0408f8c96023a312c64b0c49186632586188ccf1b3c33346438d9e1a82320c6430c81188e32186228c1f190c30746058c86181231ac6d70c691a5635e86a28c7b1b6431e46378db218da317c6db0c5d1a3634a86e28c7f1a5431f46798d721b8200bc6c9002d1976364865c8bd31b542f445e78daa179a335c6d50d6519a636a868c8a471b1c29146678d86148a332c6c50a4511d634f8474875b19e41d643818cd20e02331c667070118d633283808c0f19ac1c045e98cc60e0214cc6350531023e303808e802f17a400b45e78bce005a26ec55d14450b1e16384dc9467157c5194a158abe28520fec55f03f916ee2ae85ba8b8715742e145bd8aba16f22bbc55b0aed17062ae85c081370a0404d429184f60a42262c55f098913262af84c88983157c26049f98abe27e2261c55f0985131e2af84c687cf15841f34ad584561832569c24315a305540364acf808e090c0354acd8a2610cc565c6b70d231ae43484a4b809e04340448a4b00b10806011820102052b26111860c958f0aac072828701612b160f781c49587054c1554ac188d61dac073832b0312298c022824700d52afe0aa80ff031a007c04b83250656019c12382aa8d771a5435d449b8926126c29e4abd8446090c3064abb8b52144a532c46114c92ae6127851a956f13a42894ab5868e2ace50e84fa956301d44604aaf848a0812556c5970839072e0f882aa8387072c00e81c29557011412d806a9553152c2d149ed82ca0aaa4e9c9d307320e6c4f64a938ade0fda30ec6d70c392a3e1148a88947b139c2728477099127f60aa892893cb05ac4f145f58dae17d21bcc27d13f90dde017837906ee0ef420f83450d0f1a1c35c865293c7251c07f49df82aa287a4eec2cd0415276e2cb84fc93b3095415549d78b66097428e42d984fa0c2416c49d584b2)) (q (ReplayFast.packedGroup 6 0x327612c854c82eb0dac64e40fb8daa080c18480fb02e9327e64f8c03980623ba64fc36b06ca238a64ecc9d010622d264ec88506d6222a64dc8f106d6242264cc24b00da0c0c1384c97838617b413a4c9584f609fc0e44c69828631a409f4c93805604546478c91941a01625c5c0431715323e1ff811508392ebe2af8561008e0d82123c231093207bc5d781c304f6091a646c113024a2112645c059148e0d12644c3ff07f221c2643cb290fee2bf2642c3950722239a483c44508a2241a640c3311195091e640824704962c6c641c32b03e609d2640c06b00da09bc021815f13ed31fe423888718fb2ca45238a7e91232244228888693270d94441416f808605bc1f1809101c2034a2cdc44508a2264a147c425016a166c1474c7b8abe0d8263cc8f717ea237a63bc395075131d620285e898e7090c1034c71850209f408149f5889a115c4fa49e3826205544f14c6f83362c0e1048b03040931b60ab8adb149d31ae0b0806c98d3024c0824c678aa60a3a58dca63163531962b080cf05552ebe2af8bae82cb05944fb4c2184de09c415f81f895770e7c55d4bf788fa161c2834af384422fda4f0c02f15e5277e02989e08957014c4ef40f5821a03d206cc2b501b1108e21184aa965b0e545e044f586fe13d2279c37f09e50eb619d83ac88eb042c610433d80622cb213cc33d08e9023e13c808e876f00bc1db4bef873a2fba562c223158929ee0ac8a7a93a704444e94ab395660d1a2a3c171061e01ba163c547058d318e1b386e284bf0c0412f4c6187f210c262fc24504e11b46368851898bb055c192818c89b711dc26d89f896e3084c5b84b0d872a2cb4402ca5707511f8e08e8b0c8fbf20143ef80750fc5316e1b28a0898b30e7c5c94c5787c20dc45774c55808e2dea629c04716f1314609987fc989f011c14b4c4d86760fe41cc85e898970fe420f4c4987c20fba5b5c3f916d5311e1b486e28d731ae44e14b59888a2ff43408b5881fb024c07e4adb80962b6a622c127024a230a621c3e308752da61228ac8815f15540578b689883033c0bc4c3f856e15fe2a7828e85a315fc1684acb861e170254fc46103150af615e82908c8f0af42a4828e8643191c19046638ca2198a52ac2c30bb229524a3c155128e2a7a217c515159610ba61ec3170b22174a05ec08d017a03c261dc047004930e61f284bf0555307e18b8c1e986f011c35e835b028a0f542184c17808e19dc60b86bb06fe143a61ac3e1087130ce16a8202986300fc3714c2f872a1144616c59117820e9420e4c2b849e1532614c21b00b12e865d083a8984f03540c5461b8032186a612c021094e0d72260c4770981308e06a8443031d30861ff814701e5307e2c882f2983b00340784c1b812e054c07f4c19808e1b12566c06900d6051411b8acc982f19dc33786bb0cd210cc217814507aa01bc1b08237095a145260ac1810d792fde2cb84e913fd2f9e1ca8b2914ae2f025afc079107d244e115891296b7048c2248b5987f22ab256fc02b068929261ea8bf6948301a40c78043008a29ba4a7cbb9031d251632a86af09f1250e24c8506927b055435e493b82c21af214bc36d0d4903760e281c903aa290206bc0dd052e035a1afc04b06bd24e62b78ade8e7b01245ac473b816a024c2a482bd16b602ca063c0c707d91ce6011801d016d06a6023835a834f069c0d482f68e6f00645af473588d60642398c39d17cd1cbe04485668c93192449c893b090a24f2324c6490912123c4a74649928a121c4a140f58112009c07a8a4900b10b8e39f83a70e790b6e171873b0e6a0b6c39c42e38c921cdc17187308c930b7c174872e8c6318c432446a390a61a8c4364c019802233a396c1e30e59304e24984b308f53046242836b068d303e5238058940f0d1c50381b2981b15842ad83f08197032c0124bd197a228965138a2498172f3c2ab818e981320cc03d88aa980f0c34184820a980b00fc1ce806298070d9c46e4c0186d60da44664a2780f6289a4a0c9cb029e25025ffc02f0689247e10c8213042e247a3c9c55f0aba14623b0c04906b91d663c9876105c61d625cac037016a02cc13d8b9497fb13a41ca85e897f711f41a64bf9843213f25fbc14508752fd602386a497e704541ff80f097e30fe41c9863497df00fc1aa4bed941610825f5c5a9086527fe4ff805897d304c407f4be7807e0d4a5f2c15908752f8e4e980a705c6107a5f0c597083d2bf61ff8afc97bf1a1c20f4bdd8c821a2a5edc6230d152f661bc820a97af17cc02c4bd5868a1a1c20c4bd380460822536c1dd0985075e0128a6d03ae0aaa5e8c807105e020441b425d84ba17be0af806c8aaf0bfc4e1454d808e01aa06cc53f01b217bc2ab44ab8a9a12ac1c283d2979f03e416c4bcd8ade11bc1f84a9b87f22a6a562c03b0336127c5624b8386762e0a5e5c44507512f262c18208978f21fc03c8830978b16a43c64bc38622170a5e0c45107512dde2f486a709f9287e5bb8a1e977f05840c74ac182762b0255fc131157d2ef6021832c977704cc50f4bb981d6038c1554bb787022ed65058416976704b40ac8a1e976305540c44b2f89322cba5d7c55b09c12eb60f7823104e92eae0b08068975308dc0364ba782b206325d2c33103212e8e1988274974317a43374b838dc613a45c14b9f875219743394b9d87fe18d2589c0891625) (q (ReplayFast.packedGroup 6 0xf541f0881707222eac6358019004200f4022830f06a60aac5dc865b142e063c32782b7167d02be05782910a9e1092650c445072620125f6c301066503862ad83f4802315fc05a4003802203840018bec96e30d1c534ca1d09fd28ae1d983448d3b13a45b54625862e263217ec47d039105465948653141616943268a01077a044404483ff190e274c0518419083e02f417e858d02a2116c312869c94070b3449b49bf89d20e6c2f4464189d20e6c31a40dd87760ed450140038006195447888af01ba1abc51540dd8006194c50588f1110a2dc4001865511e222bc54789be800722bc478833f1412226c0018ca111e60e7c1cd88ed01ba2372001c8f1110a000c1a28cdb11e613a46598ca911d9000e504889b0672000c32088ed151e23cc1c584e911d611245b586a70d0229a44604641805e214c001889b006a0ce41c58c5111d621b41ff8a8f0452066c47984e90bd2190435381c908fa2db410b88c0996723c419c8cb310da0e2c02988eb07fe230466fc21719bb165c5bb4cdb91e22824650ca8f11352fb607088188ecf0c142e046418506230410b83150b2e048c3204095878e0252070c0111942038466d8bed10fa22e466f88b30ece19c4341838b19ba22c266fccdf19c30e2c4584cdf872a0ce422983a90ce219bc3278ccb16522194628884a97db3274070887d19b622b41c88a8f17da224a66ecb5b11512fb650486510ce60e2c45884530751047659483bd023a2fb43294cdb81c222da5abc4bf06c1025604a8b5699b315bc27047fd828a10ca06ec04707c22de406e836081c3038404187ae81c3020c44680e110f6282465e864d06f613a432c888f04b215340358883007a0d54256851a81c3223419c838b110e2a3c447839509d23364594884701c20ea4222888910fe085c2cb84fd0d4e332c628886081c32ca442384e9006a1eb419c86710cde332c430813301261ff44448bf1000630441a2834711160ecc23e8ccd016607c407089d91545336627483950caa193432886bb0ce60ea422184451112332c430816b00da144e289843c9997014c6654cd7888a222266ac84d10ba2154669c21719a3165c667c4e909f9144e2d382370a25333601a822914ed29a610b8597024629a259fcb3f038d135e2ae855f04b21482131c4af090a13a41a38ab309ae19541318a2299970ffc5fe41df83be0ea2664c4e91979331e32a8cc58d5e1402589c0531625330e222899c9983123c5b14cbf87fe2ff43534cbd8062123c1098ab2997316c465c4cbb80622caa65cc4630bc532de06282aa994b009404889d889831dd425784c10ef12d8e2748ab28ecf0e4c22683a882eb0c3c18085de802300445d787cd01f70d943e2401182ea03ec00886531416195435788af11e22d8c3b38ca5137f1abc44d848f04260e2c4758af5137d32d60b5806c995f0de44af4ca5910a2dc665788ec96c723c43578a8f145723cc274838b118223ac4c1c21713b525ee0b5897a92570d0420f476791362dc44794175903203ee1b281750ece03ea008c0110f921d9e3db833581061eb2008c011194a2064478892b115e0cfc46e888516c628ac5c2848f042632cc4368053071623ac1ff810b11820b2418a8597171a23cc65a898311d6221447a85a1066a1d9a65ac44308c6107447a86890d5e2bd2659c16b177632cc4294b6391e20ce45b1886d00a60e2c47583ff11820b2410b8597151e32b64798b7789d22dda5b1c03502d62eec429838b11d60edc08e847d1182085c18a8597033608a454781c911e60a0c274864185ee13f432086b0925722bc656892b11ba2214476886d07322d8c0a4840511e60e2c475844911822d6c34086690866169c4af492b867e23745158885170a123c1d98cb310a600cc0498133125602cc15d838b11d62304633857f0246165c38a4cb3877a32c61c588ea995b22bc5478cac995f0e2c4758b5b118132b644288ed11e613a4654c38b195223aa655c283014d32a6460821714e52e3619c8b8c994b00441b2817483bf2ff433741cb83d2072a0bac993010622b204dc4b903bd00460ba804701f620645bc88f106c6011c1ae84b506b630640088979136626dc1f283df01362654460821d1949329e35784fe994b13a4539838b1361004600888ec9947014c651401186c6011c1ae84b506b630641f283df013623cc0088b63873e13a419c889b10da2dc426d86a680230e2c0084a7396b6165c5394011873e13a419c889b11d600c45c2848f04262dc41fc83bd07661aac357860710a6189c0088b63125518de31b8298994710145c94c75812604cc05944db80a631d207dc17506c6011c1ae84b5095a0d6c60c8ca109b622dc45c839509d22de41f283df0136224c247854d046e144435a86a909f60874454409b808e08a401a819b01f600944ec81f103820a1c651809a89b70d8c26d80831119136e0238b791832011c1ad835d194a12b41f284e9072a020c65384db10f5329e2748229006a066c07d823713b214440f886b5038a1aa423e84fb042e21fa07dc047045200d40cd80fb00493296041888e994708a401a819b126e07c416b81c5093a14f2650c8110106203226dcb710d4e19ac28882370a9905d61b1833f193e011c1ae81751032037419b81f711de326c457889b090a1cb206ec229006a066c54480dd08ee136c25285530381) (ReplayFast.packedGroup 6 0xe2c43288b5115a22dc4588053008e315449d854d06ba322445c8a17046e12b42748b928bbf27745ed8afc8837106c1b283630672251c1c58a170bbe23843e280470d7a15341ad835d028a08dc1ea84ad129e2604644844508621a3c34986bb152a21dc56cc4e90a212a5634180530c6a13a413188c8930323f443784e919451f1619c87c511bd23861c58947084e24ec63c87c591ce21ac2748ccb117e1a9c4c145df88360d8c50b838b128e0d944868875193623943ea87d911f60ffc023893b0d7a1534570835b120605140af815b046e12b425d83d518ca11142178c610aea169c2d4868f118e243c341811708de29bc2ef841c88370dac1b28a95150e251c1c584dd15b23224470838b15b2251c555825d193a1f143e18bb910d611144c0813900b608345478a8d1132007c45f848f0166165c08b83b3083629c653885009303111442889dd0d02280457e89d3028a2602470c8e118aa240256cc8f918aa237a54acc9b18aa2392215c053080a13a42154a6b82722b92532cb290d0e2772518c1450d79288e034801f01620adc0c349dd87fe0ef408884188faf0f546304521850e02d2270c0030136138429088b7142e22e419c8947071621944588ccb0c9a19bc59483a901ee212c22188b301ce04e40b081888a4322dc1c588b1128e21941ff8a8f04b2224c63588a9141222cc2cb81171986194a270c4e10fae27742908a17872a0e4c642893b12092776472890d12761af41ca8903028a05541c5887511f61014643844501ee216c338866f006604e4327866900b630dc1148371114632ec48447d789c21f5c547825918d6153447088990716282465088de8faf327447244e18722138430985218a42006401a8033175627741c587d701ee19c43278a09165221224eec89f19922412290c339128e0e2c290805b020e04e43e9894f142e1f5c50189dc942f03dc33886a90c9e2ca466a49dd91fa21bc42a84e900a610140448b18929f2314482887111ee085c4a747d3928e05842328bab00421f4a290c339041a08a43eb89dd1412123c65e865509d21abc29088c893bb22944318895129f014c1ff8cdc8faf23f4664889c8fa710f4376c2090b0a2c0a309c259151a01b40108155195e082a2ebc5610aba10fa2a3caab04ba09ec15b8b1a8a6f085c290c5970a0113861c8817b067213843e987d70a4224341c588fb088a0fe407b86710cde1a0c3278b2910b6039c09c894710ea231c26d811709d613b420e84190b2216541da890f0c7a11bc30980d70dd914863ec87d504ba2aac5dc838b11f611142908671075114863278b2910b600cc09c8a8f151a228c00f8031145602ca270c7d50fb2240c0b0838b08ca2eac63588fb09ba24345c5804508be1f643ea818f031229bc09c890f17ce216a26ec25918d5026e001833f01362084270839309ba0d8c19f84e10a42011c1ae84ad0a6e206c411844507f213a42a68c37046e288c3494537808e0d742568339104613a42a689e3046e328c4054521867e1e5a270c3630f2e011c352881c89bb0cfc64e879688bf03ac4ec409b81362042215c66314110a4609d80b284c7165c08b841c8137208404d880f197a13a441181b7951a096401082350409026e410879f0f46000c04d881b036e2024148801f004200f40218045008e205c1c8842b103a03dc338866f0d5219641aa84ad04c609641058521146216cc56c837888570114021800301ce206c3cf88210f460584232818f14de20942d084510b1a1e2a148cbab103a03dc33886a9151a098e41184e91306204a0dbc79f0f462ca432686510cb219cc07b881d02c211945d58b8b127631ac01e8045102e0e441d4835308a20f54412843f14de0c3c4a740f787262f2a04dc8210f3e1e8c001833908d603dc34f813b01ce00dc1e5880b084a204c05980b500a6161c10b801f01220a1c1458263103a0e4c2028b771046026c33883a9089620943b58aab14dd026e3cf87a30d52140424282591512207c0db809a84c7058422f843d0316151c2eb84dc81ef20843cf87a300060ce4404802f052220741c98537003e00f40228047102e270c4058053080a022407b8bb904ba208c2748bfd0c820e04337865b0c420ea41a9842b01e2043c40940f78a6e01140218003101200bc148881d08d61e7c3d180f714c60aac0c7825d06520c14411882508962f1207bc003104220240178291103a14dc00f89c3101610140298047102e0114021839308d60ce407b882304c62ff440f864d09c1270e0aa8be889c315d40f8802f09c1177e2c385de81ef011c40b803d004220741c9846b13c6202c2028089138619343288a010cb219cc1a983a9085603dc12c89dc93870a6c0238043005e20845ff8c11068e0ecc40f847d03e215d430d83f10d820f9c29989c28a6f000c3cf87a300d614dc07580e313b110a621483a88a6f000c035853700d21e7c3d1815b13b114de001846b101220840178291103a2a3441184e900d608dc50b881f07260ce414f829d03e215d45328bff0a6e0ecc1b883f694cb0a7414f879f0f46195432686bb09b62aec405882502aa2a5229bc82100062074546802f142e207c23584e197fe0d1c1d9847d07e20f9c29b84c909c1285e1c9833918221934546882309d2098c26d8817127a202a04dc09b14d50a46235879f0f4605845328c43087a)))) (q (q (ReplayFast.packedGroup 6 0x20a42368c1b18ba27da4c0c571066201d44bac02b105a123c10f8b630db22102494c56f164523860958c0e8fa704ac57947c587c210ea23bc4770a96139a04dc6570bfa026c02c47b98ca228aa3dac49d0a9e070a3a4c56f09cd11de27384e508ee12a2351c48f09fd15c619881ef044609d2062c311018a15c44fb823f04e51a6625b8a128d1f16344e245b58b6a178a331ca5718ed15f612c8caf14f9117e1bc893e882b04340788bd6830f0c4c0838186836f0884460409b82562302001c09b115e026c001804f067206dc03e893b0d7a153447888ed02aa08dc10c886d080a1054274839f01e218d435386b508bd151e23785e08a2729bc59144f38ade11bc2f144db82620402263c3bd07f22f8222fca11008e23bc5708c53095a2dcc4764415808e2a3447941b78136000c015804f0672105410c81b700fa237447984e9012e1a9c2f98bf900b2161c083845f10a6039c26088eb022a2bb443688f502aa2bda260c46b0796109222fca7f021a23ac4f1886c812f0e6c27487c90f9a19ac23f88ed16d603c4475886d08d605544e180970262007c0c4845f00cd11fe0b084650a2631aa22cc13b084906de001805508b206da0c5c0e708d604ec212818b187e02d222cc4590006015419f847f006e2a3400f838f0523039c1e5829088ff116400184150432026c12c8c6b00da23b40a281550d46101443644598006026c03e40e98aea03a4165442b806e2a5a1ccc39909b501f603e8884882b026c478441384f602da205c48f090a268a0ffc4ed080617a20e5c1dd098d026e001833903960d8c1b58365013622b445b88b5008e0d743528c55095a22cc45c84e903fe0fca1bdc39515b1072e001809b085622dc0e5841306f622e4274804700560ce455a88b518a62b8445984ad03ff1af42a68155046e07fc432437b98aa22d4347802b1822194433986570bfa19543578485156a0dec33183a88397026c001842b116e22b426088b5039622e42058413844222a2205c4e9072200ac19c8ab3091611fc2058adf0caa195c32886af0bfa19cc27e8059082a0ea2205c4e907221ee43da817b009e0ecc209805913fe17cc2fa8587137e19c41d5840b0afa0ea445885f108861a6421288a90262163c43280f108b1104e1d9804f09e619c41d484130a8d13ce08386a914c213f4458858708d610920e5c68f04ba1edc3dd8aab16362ee41c8802b09e62b7c50483470766224c23e81ca89e7195c32885fd0ce601641d4810709e6110c0c48191116205841978906839709743dd87b715562c6c14f81cb0aea2ee41c8802b0e9201642f985f50cb219c41d4844307e20f541a98351007a12b45d58cd91166112c45d474989e622c409588a88983026c4568391000610ac45b802b067e132c2428c1106ea195432b86510d5e17f433983a90cc6130445c46638cc61a3e106821f1512224a331c50100b2105620a8547916213ce4f18865022622a2215c09b00060fce03f887c82a30adc155409b8102000a032c57507e9000e04d88af00061a3c4a3809b10da0194001868f01361f141c5815086ef0ffc4f041ff80a6101462c415180a60ce447988eb07fe230410b859716ee0b241cf893b11d90196001868f128e026c4368a870136019400183630d1e23c4555825d128e0cfc1c584d704b22a340368c6b0a9a00840218c03041609f416c82ab177214cc293857507ce0fcc1e9809d00da0e2c2a388ea81e30e7c26d406580ca2a2c07880650f8a000c347809b128e0e2c4b2896f03fe25cc460869312a2039c09c89c11446061c2378bed00d903c602980030d1e019435e87c501360ce41c581ff01e205441ff837711820b2408b8597042e2ddc4d28a090ca6282c20f841d077a110c4e0895c86ef0ce44ca89b7135e28244df864c82a3267c4f48cc9136103c60ff80ed00a6000c34787c5013605ec19c805d118232c41ff81170b2e066c572822902721f4c50b802f02a2321c53280f104122c0c21684f3163e160c3a441ff925201963e280030d1e026c0aa806512ca05541c5896f03fe25cc2748cbd12c223043498a6b12a107fe0aa838b12de1f9c3f4815b02be2aac5dc8a8f12c2282424782130caa1abc57a897504b22a342378a6f004206441058999179d03c619c8b2902520ddc3314065800605840a287c50d1e026c0298065003200d401980f1190e0ffc4aa8a8d167d03c63478065006a014c00181610f8a026c54380f10716279c4cf89e9080a2c62078c33901e101960018161028a1f14347809b06720e2c4708981190e2a5403280f1936626544db839f085501961ff8145190e014c0b08339167e04e402d820d1182045c2cb8b8d00ca07fc012808501e2187c3288a09134226744d24b8d80b608342a6864b19592cfe4ad895312ba2c661cf8b8c952b0ffc0298161067223042cb8a6b142f25544ad895d042e26761cf8b769303014c19c89b113ce27a420284e9073e32f4336899f0c462604535895893030224078810f118123863e280030d1e026c470494f827202c2470ccb1028a321c12c854787fe2aac0ad815f00d61f243e68853003e2ee409c80b30162293c1d9854711362e140c888c10ca6110c08b859713391f1604d88f08d2713a45948a1d13051a3e04d881889c315d4272441b87a20a2c05b409b80060ce404d84e106c60dac1b2841b128e) (q (ReplayFast.packedGroup 6 0x287404f802b0c96229450486570ca217f43398059120a268c4f48801100611ac5608abf12ba04344b944f7813e087c45088a48643287404f802b067214242748a770c960c845b1848f113e122c4d187b3113a1ec4337846b157e03c4431448b933e1fb43f7846b15822afc4a9841512c10c8650e850914ee192c27484cb02f60984015821f0442227c2d488c11346112c33886770c9e1aec34683471576122c27b85d30ba20bec15883210ad129de04f8a61848631aa50ecacf013d285e23e8347143a285a523c58d0056013c19c84e916c6333c24789ff0d4e1abc083811516d619dc44f8b2d13ca2582515c8c5138a215a4f0c24f18d609743c989e10a3926665408021049e135c4cc8b3293c32ccc29a85be934f1ecc3d88b329347112c1d448a1841a2a040108aae8e7729fc52383b68db305643e2451b891e13ea23bc48f090a269a205c48f15cd0d061d085e885230e7c1a0428b8b1a333a04fc29116d2027a067c4b716f613942ba873a813f033c04f88f5019e0a2c2058477005623042c785010d6217f402c81250256146c42988eb06561daa145c0cf013e23d4067828b08ee1b642fd86af11411cee368873c8db30a4406784770056016436c81f30a37146c46046d98db22304195851b824a04ac429801111d50a2e247889a819f146c03a80cf0515146e03a828b06ca0a4427ec69910690a4627e88f3051613f423b8363013e0a4227eca5705160d9428d8477013e00ac03a84e9106a1e9c3d2873b13fe041c41887d3022613f441c89a310511cee4f088428a3728ac4798a2b013e0a2c23b8363052300ac27488c111ea0a442c789c50a3611ac4ff885310da041c07383cb0e75296e32985a5015128ae5158a5780ea2102515c28b013e11dc1b1802b009e0ce42748a4f091e2db435386ab0d622ff432885fd170a016403a83b3020e10340158843106220e42c7851b09fa11ac5158828949f01d44164a2b81ce1cee39d83f691c3058c21d43418b1a13a40278339088e0fe45b58bb70d4e0d0450b4495892a12d423d447791c211da136c1e7047e09b2511c13b0981285e27484f88a3f157428f497580ea23ba450c9750a010ba6247848511410a2e174828b11c30884558428b85d201d41458a17118201d4470876b06560042470c02b113623ac4708a088023039c09d83cb0022130250bc07510a6230403a802b024a01642fb86511412226a34ec3f9118919260498a4e8b3b214c63e88ea85170ba45b4828b005601d4460829191d61f4c479428b85d2027c32482e9013e13bc03a88c10d3a039c01b813b07960a4426080b500460a2c2ce85831423088c104469d805601d434e89c510a5192603a88f485d30ba4324809f05d2210c41687b913c3163c41847b9891e331c50442e988ee0ba404f87b8938b04942c789fe8f7300ac42188310b1e13f45b487b889fb27fc092882685d300dc07382e910622da427e87b989d2210227ec58f0056146c27e87b910512706247858f0a0126de03a889a935f00dc53b49a5824a01623dcc3d70f721aaa4d1cc1b027600dc56e809318d925d62c788c08a37163c08989fe879319c43548cce85d3027c42140c58ab615742f1409f813e03144d28975180613bc19f833100aa23bc44d821f079223cc174838e879313a41e442e986c61f343e4846f0662260412282e90a36147425f85d58b6617545dc83f692eb11bc015840b068e195c2fe889b043e01640838331032225d4475812701ce214a4bac02b08160d1c32b85fd1136087c02c8331118204944d143c9890a11bc0158a110d561ac41e486510bfa25d447549a5818a027c19888ef134a23ac34e81b708de121450883c980561aac35886510bfa0edc02c83c910a526960db846f090a0cc40158b6911e613a450886ab0d6219442fe8975869201641d981070ed610944ba885293471dac42949818bca17842b985b30e7a0d6c61c835c92eb161c27f88c10d6204945b7476981360d1a34ec4e916d223ca2b8c73d0d490f260838a5a818b01d406242e987920f0c28e851b0b5612f429e40c5813e15c417480c50c93087c41642e9813e15c419889a3019e00ac277833f0c920d1c32a86290d5e0cdc416897503c21da428081b305d220c22b8c09f16d2031423bc2211061033e1b5883c818b00ac41e848506d62d8c420409f8ae2027c4c080c5043e226a062c46f019e1a741b188f309d2226c247833109de00ac19f80c5170a0ecc460856f08ee0fdc2f281e101ce161c42984ff050a1aac31381b2818b13a43e487cd0662195432b86af0bfa031427f440f809e195432686570d5e17a42fe84ff081e016234ec0cf066200ac027833911361f343e488f3091e2824274864d0cae2dc434e85fd018b161c02c85e1020e0644062818c8d3b119c23688f311da1a7447549a3841a317a067c33109de0cfc4d183630f9a1f24237856f08ee178c0f585b313ee2ee41fa80cf031d268e44d8a090c9a196434c88dd17de26762568a12933309f41054981906e027e03a809e88ef11bc2b784770bc9027e4c0836506c615c419884ef0056013c19f8339105a20d4247821f08de15bc2f2858708ee078434c884109d213fc4ff86a70d562ff4313865103660d2404f840d104e1dac41c498180ea26042b8802b0f4a1e9c416821f1412195c2fe8059020e20c409581131072) (ReplayFast.packedGroup 6 0x13c19d821f0c8a17cc4df838310a62064442821f0c8a17ec31f85f309d2046402788eb16d60ffc476886d02d623040a18597050a040416682f482cb233c440807f102904fe5c488cf04f20f044788819110a23ac09087c907360d3c28488c1043622842f985f70ca20cf4477824311d21f3c1138021033e06842648165059a206444288eb024221b409f837913be1c042858702878309e41c488f082cb09c413780670606059213cc89b119e1acc4428b8904f10eae2cb88c084f3123c01884e907360cec40c804f043e09e44758121081e01645c285fb0be61abc50289be84f31f1c3e5809d080e230410f804f091e00c4274833b023e01642fd85f30bee17f435789bf0ca213fc5c285890b260eac1e0867b0be212c40cb82788d632dbc35846b3919e221444d8b8910a6123c2748819043e046435949078a9e0a4a322c0270c8923a61138c72914f044c450c02918511a5e3118696900712ac3404429872a17ec2f985f50d7617a433884290a1d2006110821f132d1fd614281b08fe700c466047cf84862cea3e1c65106911da62d4844b08d61e323abc45313e918b622a89e68b3b14bc31643c390fe086c43d410d991a219c086884c87630f0c1d8458183da079c15544f7848230ca147c09102f1076e5948653141616941de8c87011227740a28c230145026e0ed809b12e9076e04d883c83af075c0ed82aa81371ca404d828f09ee0e242ce44f780ea0e2427b428f8e52026c106858100ea0a3c4db821b11811606106828f105a086c418428f83de126464b8942817b2f24581409b813625d405e409b817a027c1478729017a1d5c01587cf11d6026c23e876881371fcc475809b01ce0ecc01587c31442230409580590be6196439883d5179a23d437988ed08ca0fc42b6859f0b0210e23e1c0e706e21fd454988ed0f8623d204dc02b01360d123fac3710fb51f4648388f7089623fa147c0bd051e027e03a809e851f0a3c39447cf80ea02f641e87cf017a20da3e1c8c10de700ac06cc12b19221fba05ec0e702f61d5c39487d1013a00ac41c87c300b217cc2fb85f9140219445058347068a11f43fa883b176620a411383ff0a0e161c64784510de6210c05e856f01b21d0a3fac3f9088a1ca43ab802b08fa1f0c02c85f9141610742c387f3844e141a3f7c59115351f6e2328c488fa30a3c3e7ca39106d0a3e1e5813b01ce11ac3b58b2f06560a3a3e1c12b10611ece1ca894c8eaf1d5c4ba883d0eaf1ca43d9875704361ca44db882d0f6700dc0f7849914951dde2c884208e5307343a587288ee7024c09680b08ec7166429e4757956220c23a5c07511e11ca60e6883e8c930e8c202814f17d505b60b68aa68bc31964256803d06a9092612485e088270a04209464582320162318c55f0ab61392317c27b04fe07022f0c24d055513de41c8c7d104d11de14182f4864727dc137432188fa292a0a8c27b02a10bee10f8abd11350ac6122851c839b07341588097110a0bec190802b1412195c2fe8059023e2302190cac91135073612181cc85f706dc158c07f039a0ac404b888305f60e445b4809710f628243268a810cb200f44ce835485f7025c44781cd00560bec5b1848f157a21ea17dc07f0442025c43f42b1959e073211ec58f06320bda0e6c23d03990ab603a8842847b025c51c41cd812e03ee41b809f80e2221204bc09f01f615340e68c9f013e03ec2a681cd012e07f42b7846f13320cc42f185e50b0231ac5e1806c83fb23d41b288e8839b027c0e68a8100421b5c0aa81f3849e082c4af858505b107363f781f3067e027c07d854d06ea0c8404b805d02f60984277833708ee24443a583310ec60bec0e6872903fa1dcc0e8823d0c5e191419182ad05621d5c3238776839b0bec0e682af047a18c419141f3813e03ec04b832112221f6c198827303d607cc036847f14c50c8627b8321013e2af401582e916c513de04f8abd01f60c8404f84f7066209cc0f981eb18d601b423784e9005603145318535178617842c38b71091e1ec22b4c12b022625ba27bc09700563304453448b89d22ad223fc46f01890c8607d8097041a08846408270852304b432440fb8486027a04bc0fb0522025c04f8acf18050a4604b809f01f60d941b58acf11c503ee04b809f067e28741ba8abd09de0cfc19b82e90ee903c62c78cce812f027c04b80f111e61f243e68b3281e3025c190809f159e0d9447380fb0f862cca04bc7ef09d20c8404f802b009e0ce4401847f09ee23b4148848b091e13ec353866b01e22aec11b854d012e1fd43f9896b1002274227bc7c9049731ac125846502c2175c5d580450ad111fe274809f00560d9423f829109ee1a9c2f98b6d00b2123c08388990f661ec459c889c89ef0d9419c866b01e22aec11b854d01f6237c3e1880110d511fe1ca836509d20d8c04f802b009e0ce427b8c790b1a333c4ff86a70d5619ac5fe8651081a11fc5c2889e89ef13a404f802b08d613dc3e787d1158228aa27bc3651756314c6358b8b008a03ec3e1824b05562ee427b48038642027c10f822111820d9456788988643027c55e8320900311ac55f47ef957a027a2b4cbb9163613de1958bbe86430c842c684f70f72027c19084f7148e269c45244f78642027c0278339043e088427b84e914c2227c5b5866f165a2302190c5c5013e278419084f714ee))) (q (ReplayFast.packedGroup 6 0x1faa474c39f1599005e0298016885f0e7c2174801873e305a3fac39b17051f8e01c80e7079e0f5a3eac0e700660f5a3e1c13917211eb6555825d16351db61978b368e670cec4df45478662151a38bc56f06e61392371c13916010c8e5408043049e326419146bb82722be2359ca8115562ef234ec4e9170e2db218fc31f119519f60cd80bc8cf716342cb88ca83b700bc0ed4665824e283c53f465f82562282317cc0514921cc22f5c6871709173e180830d031d17362e485cf057f173415f45cf8b8e1db215fc5cf0f3509ae13582bf17d915ee015867b00b113c6612820889831dac09d84d5187e130223cc15917d111ce23984f10af619920ecc1d908f213122c9c19b1949162638d87170b961c422b1cbb902c61f12288c0750f4913ee023835c89ab04ec0738b4e891b00cc09c848c87f70fec04083218faa0c843db43fb8faa0fec3cf448d84f60a0451f444186e21102240c27b050200cc4a74441896e13921fec27f050230ea1f6c22904fe09f41044335866a0fb21fdc27f04fa08b410443ed87da1e9403c87ac87db1edc5c487ad00fe1e7a1ecc5390a5a09fc13d822f006a0e1c1e184a503910f0e117803507850f2601687f4878707bc317433d89de14e4296827b03460a1410e848f09521cca190c27f04fa089c1044137826e31c215dc0b3057602e217dc69d11850a2619c8b6a84f311f427c41a593d611244f7411982320004567816580fe205a08cc001159e237204cc3df013103a6144849d038501be1968b2280032e24074800b110a01bc4458369095e2034000887e81e30e2444640018706221c0008385111900061cd82210fa6165c0008ccf149a0d52074c00b110a01bc4068119069e22041ba80e9111a00ac4458369095e21fc58a887b161a0cf424484430caa193432b85eb0cb217f426a8b4b1142158c1ea83ed02560f2c443406f801621fc078888d070a002c43f80f1111a20344428119069e22044c9802b02ca0f0c1c48887025601642fd85f70c7e194456f8347076611f4121822711d21f3c28382cd0046008400e806f0b0e160c17a8bcf13790596005887f0b1203c6005880d110a04641a780e9110225cc24f887b00521f4c22040e993260732055c67d07b1023e01b895c80172e2408c80ab0016023c1b480e900fe207a074c07f0706206c1c289731042127c407859309d2204c3cf87a30246165c074408f86c60e0c01c881911d6023c47784af070a0f3c478834d08fa0bec274804f07360cec27d86a70cd626fc626851107fe23b411b8cb510d9023e13c808f043e069444d408f89d20e0c475812112e611f424f889b005201642fd86af075613fa005c0ab011e03c403f881f095e0e0c40d845318ee19c433b866f0d7619643718b4b00160f5409f839b067613a4665850f17e205920dbc389104103c603f80f0834b083424f81ef135d03c6078813f870a2082078c39b0706206c40983c9043a2b14407408f8156206404788ef070623ac13c81b7009e1acc2748121095e0e6c02c80010dc62e0c32f83f907fe1aec476886d0a2205ac5d4408f903202ac08c80f111d6048409f889b04f200a402787c70f9602741cd833b09d2087c02c85fb0be61abc31f8659137e31341fd83fd07fe23b4436809302d6041446082cd0b2e090c27f82f500de123424081a5007a148c2f3808f06a504fe24f897281e30e0c055c13f015624443f140ab827e02ac078807f102a207c40d845318ee19c4337864f0cb20cf4631880f0002304458a8820827f0d3c190879700fe2af409f432181e201fc05580f102320c8440989750e07208405fc24315221f3a047c0bf011d0c861cd807f03de00dc40d8453162a208427483a90ce21aa44098597064213e2078c819027e1c0c46740ab81560e24078807f104103c61a78abd01e21f0c4cb81cd1001265e40989758f86088410e880e8f8701fc40a87f3101d1c061b281cc81e301fc3cb40ab82320d3c40c813f119e1f0c380802b039a0d8c46083cb09d207bc3e6834f0a12047c11080590bf61abc07888f508d215bc3a48a3d07ee11f4022819909fe161c055842492e700e41e78373069925be2c1859e81d300e412183cf06e60d34035806d08fa0084022804309fe082c35682cd061225b417982f513ee0aac189828301d125ae0f7849f0e9119e633c867492bb07bc5254119971204624a6cbf10ce203da1e4c4530b2e0f241d4491186ca0da446a413f827e226a3f1c34f1806233a1d8ca5b0689026604c83b0815f0aec05747c398061c0e0e68701962a23c2359c4e9095e0e6c19d85fb0be61aec32c89bf16d6144437183ff11da08dc01e886d02d601ba33dc7c30bed198e22986631651046655e81188c8b05ac21d4589962a2232285c383103511061c188868287127c1b984e68233110408c833f028604fe3e6813e82871624285811906ca050c41087f30b270874409414386ca0e24404881b08a61f8c532881d1016050c4f24589901a142e03f811907860d940e6888d071231fa08cc1190883226c43d807f101d103e1b984e282cb20742d3880b02d6110208cc16502320e1420744b1859a23a2207c383081e2084274881b101a0cec0a18813043a29cc2cb881d199e1a9c66589e51015103e1e0802900fe221c3e9887e878301fc446411982ca046413cc38511e10466442881910a6) (q (ReplayFast.packedGroup 6 0x2a0455c85e10be5246e113891a86470d94317899910f610ec19a87af10fe221c388821b075e076c19184891115266621d880c8eeb16c4158462f89a610ee44183870eea10ec50f434397be0d0a21dc8810716221c1b2887f071a22342cb862f108e0ef459481290b2626643268653144221844448659141621ec3988421160224dc1ea844301f210ea317c33b06ca21fc1c6888d044a0144019805b020e04cc510886110f60ffc5b48ac9111e08dc4d1864103be2224300865b088618ba3bac775105528862cb87b9843a1ee250fc77514390f0e1fc83c2943b20ac03d887c943307840034a1188fa283e0f78ccc88330ef420c477597120e1c3ba478f87f2111420e47758eea13bc00188808eeb0e3444641f3849e01b45408021180e082c02189f7056207cc139858502d61acc3ba42c384620b0a2a8c3f9088a2f5228fc55f0a3d145e0958aac82ef0fdc0bb83f4875f1e3c44742b98a2e0bba07ec12d01f9080653784f282ef15441d740a9812600cc07f897502ee080406440a58152001405241bb857206ec6334781804e1e0402c453b843a14ea502cb5f11191b4e472836511e115ae369856a93ff020c44049f58006279a4f4c9e9116d270e4e1887c93df22b41b288ae93d700ac5a449e9891e22aa4f3c8f113cb01ec41f49d19182271645480811025270e03c882e932f000c455453986622c92263c221132d0bae09484c685cb0bac1724305860a14e24c0c03318e918c60628980819f18c40674415804e10524d1c3f916b10ec601783b0932f009c4e2466386d6198a08cc17b023107fe1cf81fe8c830cec3204993829e2182199c15d18850bfe17f83328a9f153c52e47ff8b0628da135c26b15a91fe614e8a188aab15541494565802606aa29fc53f0ac9164e087802f0b25152e2a584a48d73091435c47f182b204023bbc4510eed1fb601f8c628fd70e4c4d147e791fa20e454088b08e8701d441c469597be0eda2e5c7430e8e172c39f44a784ea2f420e3c4a70d2a071a033c24300cd0b1640781cd114509f6162827c8fcb160c2d1430186060c0403645038a062aa20efc39503bd1f8639e836086670adc19945198a32077428e47bd88aa1dda0dcc1b90c1903862b080e08f6f2da459880028d73082c1bc86b88f531ea4436427d83a609f23d4c7a900fe21823d4c7a910de04ac43347b181ce0f3c4f347a98f561ea43c0884500ea02044148ac110c91e0604e810c8eb3121c280471f8ac2157c1ac466d812e231a1afc46b06bd1236114819b091a3332303c6531416195435781290b2e107c1bf84f88bb3067c12882048b2702241ff83bd165219343298a010b4a282c5f140679386055400f80668aef0ce430345638ac60fd22a4cb89178d15062c68a71132d14ee10988a88a7317642de452d80fa2042288c49f06e6297a254c3b30785123659381c888e7150423943d9809612fc1ae43c38ff20ea21a0c3f915ea1634223833d976a1ab2190c5970f710b0e035804304de32642c042bd80a20d02152c0370b250a061618576819b0c34066427d861a32da068c5490579032e06880ca84f704dc13f87be826f04dc190417389d20e8c336413784f6230413d84ef04fe1edc13e81730fda04dc24687e5044a0cf209bc4ef04fa05cc3db8b89026d05ce13f87b70a7214b401a822f0786129464a413784f61fb410e848f04fe14e429684ef09521fac13e87b705460a943f0813702e61f9c0a382250e3d09f613d8511132509ee3db827b17121edc4f2833484f72744277827f0f6e14e429a852d07b212a41c585a304fa09ec3d887bd091e1d6209bc33509de14d4296853b04fa0a0409b81030ffe168c46081330b2e1f941e987808a2309fc3db87f1012e1f721bdc4ad06f509fe3db851104fe09f4121820a93cf0dcc549451193ce14443e449e7870e1e7a3c0c3bd0f01279604b879e93c300fc6234399873217ca4e8c7a500ea1e7a4dfc7b70f9202043cf49bd91622044093884a8eeb0c142df471181f61dd2387c70f0e22104438c49b780062f421f9c08110490b3e1678c9f180101f61f9807d115d03ee51c80fa935f053c2ef4069808a01a2269c80d00fa0fcc4bc44d189a613424d3c03500b5044e437881b0226230a4cfc8b1133b20e403d88ea8f2b045c432886d00f620a20d6c8a9035a23023c8c04b16ad06660cc81c48f1f00044414775900e206403c880c8d4327dc27344d38d42134c3bc44d18eea1e3c268879089a7134c3ca42cf993e235214cc2cf053113d631084f5070126666508b28932f163454d435f87c21a94032c7c502c60d7c39e8bb900c9181e3038ba10bd21abc32684f908220d0a470c245040d076e015812b169106ce08881da835b01ec41840078366001c0d64753961628223a7c5270a6212a2391c74f00c21c8a3a8c3e101ce11941b88b7907ea15d4470873c8db3119436c469795fa1a5c63045cd8b2e1e2a2e4c2b90afd0c3e13d82b905550bbe1878b2085cb0bbc172875085bb0b7417582e70ea50afe2e685c9057e1dba3b6c46f0ed917362d385cc801705ec005426d844609b21ccc33b0731106e01b841a80fb020403e43f381020fca0c5c3cb0315166e229859a93270cd43e443ad87f20eb2363c3a30d8d25d60498a1e87b30e341ec40e983e203a24aec19b1421253e0238ae0922308c44a147eb866a) (ReplayFast.packedGroup 6 0x2022161c71f0e15069616181a51319166e22784471309115e22b859b0896263a163c2c704e91cf64e4844713951b1636288f48e1b0fcc47a470b8e7a2e041554125824a23022cec5190b391c26386870b0b8e1c22362c6c512151cee0158c8a852300dc0498adb052115862b08c7a8db72a5440f4569833608ac0e442e585ca2302092c125125a04a448a4125825604944ac42e58ad2245c49642e192f224c216ec92d14b624ba156c2ad10490b6e16e82db05ca1d54170875c8d8b0dac46d401396d2004a32bca3b04e90b7618982dd05b50b0e3ab82c28b73114c448451f825228ca282c8d510e6164c42c44e3916222a4094884a89c3270c0418a1c87d3011c27d83e906c10936455836b116907660b185b9087d073e094861280270e3400940f988a6335a009c1cf01f2004c46e41cf849a2f440ec80f9039e1f7425fc4b70da21e4c543424d98aa073a0ecc1cf18aa2f4462a826104f612dc3688793070a132c07c851f119e026c1b186c50ec21cf44fb8c830a0a138a0e7c1cf044e091450984bf1841073e64e8bd081f30e2400980f91132203c4d8880f1856293a07cca9717a21e6403a824d152e1e640ec80f9070a20ca07cc02906d603e4328867300fe20ac270883b0fd6073c42144e1805203e432b85fd00fe20ac1f0846517ca20a44538830849b2a5c5e88a970f32076403a879309de0fec41e86db070a12dc126873b06c61b143b0873d13ee138254bcc9d03b12a5604088b48f33206c0ec8c9d0f322f42543cb7b00922a1a548c3ff022e30b23ccc1d909de0fec1c288150f321e4c1b1836b103e1b6c25b86c5049a1d84543c73d13ee15d422047998e22201c3cc8699103d1e6640a8031072e03e43288673178220940e7c331039d0766543879903b2004c471c0811159076627783fb002607644718a2b151701fc07841d99572132c0ec4a878026205a3ccc01306fb1e6440b41b1805215ec0d883b306f928ce1db868708311a561de8694945f08dc1668206839f0914113827083570a1409281aa8027073c009852c83b307643e74a27815620da3bbc21b0eed2896555825d16361ebc58e876c8c270ef40178bd4839f184c0e749eb8f9a1eec04087a29363020444941e383c6207a0e7c1cf0027004c1a78a328eef12244f545e7859a2c142f3474981022052009c38d0026154428fc711049e098413d851f03e5004e1c680128c2b164c4134013870a004a21dc8a1141a1e3a009c6150aa2098413d8a2b0026132c21d873b900e026c41946158aa2098413d8a2b002620da2a8c5510a5b0e34269c07d09a614b404188188aa30e342a889fd17a115964258081101115460e782b384b2257c54683791531073e1c68bd083571594053401380260e34043c05d16d22f42009c38d002601d404383851029021e0e781ab00260d3c03c80f100ea021c407803110260d94404838910360ef459481290ca6282c3bb882514f6154440e41cf950e06ae1c68a270025036e02e8710815722bc03b888480270e34009408b933a26c2009c05d0e22004c1c288ce8027004c40c4087812604b40738227155e320c00e8b4680270e240bd8a25118223ac44d821b0026214c0738a87176604b447686f3146e23d2009c21b005604ac02c85f9141617dc30585f30cb217ec314805d0996026c1b18261007e0e741a783bd050a1cec0538a2f08fa004c043808b0356078430a82b30e92073c06d81fd06ae18444cc80aa841f04a418b859115362f741074a87844e29de4708379056129d6014802712a529ce0cd822b017a141a48bc117122d29c63f78bdd183d264e0a6899281fb055407e4a65812604b45a34a5d8256307a1dcc163154d07d61dc83bf0c7907560ea81f494b7111c49a4979813627320f1c1e3101d00960498024862b0c54460462594b623ba18ac3150c4a25e252dc8af03c6226a43ec87d01e52936426812b10a925ae1b9896a8f531ea408a81129493088410c88a8948f04543d44a3f96d2020c4084a3d962216dc21c426387fe098a347c10b07fe1a3a51cca810dae0084022815502be1ae251bc46f174928ce1138aaf03b2284a2ccc5ad0b32151a494c37307ed240608381170252202c53a88088b6b20f45308900864f0c9c2da452b866211bc49440c78a56031a517c285024a0292515c24f0a3e2cca22fc45f12bd287e5f98145087d266609587ee932304bc580491b8b421c4a446c3e71271220e2288445117629ec459487d859a23823decb891061005e12280168f5f11bc555825d17722902380c45301e118be2c98c810365062e2c988a88023062c52c80108bc32da442045218a422e52262ca7b107510ee1b28832862b0c5445d831911510ebe10e8cd0863f048c3de4315862a0c7a107c20f050a164417b43358246042c433432380a62e7207cc36b165503c6441899900ea20ac0788383064618bc07c8b6910f503e6317888706462a04010824f00da0ebc4468aab066a222c4cc8487180e284c105887f0d721314519812b0b2e03e45528714875f0e1407840ad843e02b219ac7af0c5e0c8c21d833503e61c42191c62f075e10ec38840f181e226644408701010221f2161c59b132103c6078843b1332134c446843b066a1ebc1918711049e0b0a191c3af145d03c60788881087618bc1c883650646246c43d887f110e1c4409583af1142))))) (q (q (q (ReplayFast.packedGroup 6 0xc040ba82b909e509be26981bb07061c344f589bf17a2214c123837305320f1413782a7853e03ac446429993d626fc5e88247152603ac137c7ad10322374475826f11e50a065888a9284ef140c2e6425f94de097a137c3f9009e1ccc2f98a7e84bf16bc2f14247842608644904239877a181c59442338a760c820f6ca8912be09644ea86c10b562cd416c41bb837622ca0e1c37115fd06ee47681bb038507461b880e307ca24e20ddc1bb0006234a0ddc38711da020440e41a591c6205a0c2c25f117105f60148c9082bf295c41140c18182208a07ec38d00af03f447680fd103a01fc02b888901fb0e240af80fd00ae171423885c50026230418c844f030a16a40dd415f81fa015c1c48013131616a42e281a508e2057c18a81ba82bf0e34009898b02be0004567859a82bf03ec48c414b84c2134a07ec38901f905260008acf102d03f607e80570b8a004c238814b0a5a112c2e2814902be0e3441141498896171407881490b520b6c3c6415f8b521e340dd85c1062205f4390414b8896171409285a90f1a06ec2e08b1f0d9a0c443af878b0e420b7c0be887e824b0494447414997122472092c079108103f61c480fc820301fc44040fd8896015c2e2801308e203f42d4878d0376170458f85bb0d9a2b2c15482a705f20c443af85330a621e2c3a6872104ee0b7c08086d501e20f9c264831d029605243c1878705a215640e886368203112c2d4878d06221c8402a8101132601fc415410198d2040207ec0570026030603f888e80af0e2406088ed00ae04944a380c101f9049606088ed0182015c0098125071a2072092c081118a234c09281ed02be02fc4dc41ed817e259a0afc59108a2324c647821b1416227c33a8b2d06d622cc02e82470b69049605f89ba81fb20740408057018202fc45940c18712057c06088c1062e07b411982610b52015c2e280130472251c49682dd07f230f42c886df0d061fbc20b8107024a0ecc07e80e7016a0c2c17f876e847316a411c838d125908e64608447187a1b7c34187ef071a0b920f6c15f018207b446082150de623aa0f6c23302be03042d489c90e7a230461e89990d061b7a0afc0c100ae02fc45740c1846616a402b85c50026112c0f6823904de170458f85bb15960aa417c815f0a6615e436a83e708d60302137c26f0473015c2e28013057e0a02060c5c503761d7c3a687210f060c5c18d8277047215640608298850307b411980570b52112c3c6828101020e3422588130f2e206c61e867901ed0a061cf804707d20b1c03584ad075208dc1b185150d7a0d6c35b814507aa1a4421a426f8ed208ca0f6c38900ae171400982bf03da09bc119805711520a041c6881085b72b2c2a642c7900212b41f442bf8b822b2c2f74281889616a43c688b1133204ac505871b0cea30544f78b2c84df015c05f88aa846708cc0c2426b824e29fc5068418846708cc009838d04bf02044114233802622e40f6c0bf00ad070e03d883a80af0e3402b41bb8f1a1d9c3b2405797a20e3402b4185802623ca02bc38900ad060e58f8acb040d0366014821b01b1015e0c28819030a23b44758185119e1714130827b00ae226c0c188c0830b17143e881bb103620742e2826104f6015c00981c30ece06f42c888230b521e343cd8227030a30fc3a3871b05da1d6a0e1c5c504c209ec02b8013104616a40de8591044e129c1388acb0ede1d1c3cd82e70b921d6a0ddc5c504c209ec02b8075105a20cc41d8839037a060e10d86f280af0e3402b8bd081970f7c1ac405780ae060c1c480ca836b1e8c03a87a6830708c424c81ef175a1ed43cc40cb870a032c02b8183006e18b20c1c2310196015c0c185ed04d6070a0c1c18300ae004c11880cb04e209d42a281e703da244c2c18241036a18b4539859f0036149429482ab177227e40a9875d08ae0dd426882e0836b06ec40a881b103e20240da8822837701d44208839107a209c41981b586d62f9a065c057094225bc489405780ae250c119891117a1015e1c680cb00ae1fe4009825f15a9015e00980570c9608c4283847d09460df40da82ad13e627c44a58935139e12bc01f802b06ce2c1a0dac057019608c4283801309420a043b382310a0e128c1ba84570ef61dfc2e3877c81970e341158bd10196004c1388acb057e060e15688f48197141c25082c717a1015e1c682db002606d40dd80cb0ac20064010826b054214bc00987671686244c2ab8add025a060c3ef85cb0b12015c3d140cb8a0e125c0da801304de286c19280ca84df2f440da832b064a141c24b801304de29b43f083e513f506f64608b97106106ee35f82810a52128428382310ff2286c2618737037906d60dd855b0aba06d20ddc1bb05b708c45e841bb97a2141c2508497002609d40f68a510376032c15482db057e28b413842db91960b6c1838270837b0d841f5835c836b0afc3ef40cb836a07b44fc8581037a032c3f0479984562d9c0e18037147516e620385b88f27085452e476180aa1ea226bcc45149907ce26b81f28ebb0124584448d959e28e206ec55901b900c60188a0686bf0dc41af40cf86e2033a0bcc035091905ce0288172819303240bc475782aa134a1bec37d11b918b648987ff0ad1166e078897e8aa311945cc40138026154222bc385059d0b1e14082c6834b069422b859b0c5a261a3aac02f0056) (q (ReplayFast.packedGroup 6 0xa04249817701c62ee44fb84b90e2d0a0619884f30b5616cc2b7837308de031435084df01c612cc14042db85b60db438f42db86da0f6423283e115d6076425e8bb9147a1f6a081c36d0e3e0b1a080c10102060e3446b410382020b6c16f810301da08941ca84e9117a045c2cb8279112e08741d786a70dd2332a081c22510d222f44c8812f112e0e3402d88d7003600cc2cb83af043a040c42786ad059a04a4142896d05e90b7e5c482de83c7111435e814515fa1a5c31083d50cea078c0d44279844a1b8c0cd8937059a2c0c4ef85270d4e09e40bc42db82022e2446c801311ae0b7c16d886907fe22f42cb8117044a2da44708af1112e0b3409c821d109e0a144e3892305e90b6e0808b8911b20b6c16fc83300f2220216ec3710e3d0b6e0978af0858f12dc3688a8682032054163827b117a225c0808a4285b30dc45bc83e100960b5a080c029020223643e982c9817e235a080ca430592040216bc4650ade24e41938bb885a3089c10342c98f822ccc24642c7902a01d455e8832857f16a447442b98b2e123c5c282a90caa0dfc65342b58b8a0012154cbdf17090a9e22383f90b1a1992065c0cb0e610a8e2438006853311141e141a587260692147c13105ae2f4c59e42778b2e0cf44c14031891e00c2137c39106ca201462d425f928a0eda12dc48509d215da123c4cf0a29080622283f906ca184a0ddc029042201620d2c3970f65030e1b38c6316961cec06180dc819719843028c04800b001445b80cb070e0692065c005132e001406584e11356000c51340cb834a0e1c065419d870622c2065c005034a33840dd8005034a08044578445072622a40658c09128e1af44b18145022e098c34084ab09d2091a065c8a904f6000c06581e91442097c44940cb867222a42228407117611bc1b1836b0f760934417856f00a2032c45c89a30f12067427140cb83a215bc23780cb096e0f6426f8a6f0e9e2aa4318420199c20804457861707f2111412d88a903d2097e535884a840322a44578ce10c2e0fe4222820104b726a419d8c09128e258c02981df048f033c4d642018c2e288444941a5800a22ec0dd89b7034a0e0c45541fb804e26920d2c4d31022069445788a9149222ac45883f90b2e111433287b10ac906964578811072622a45e888b10db60fe4222851702861a041b183690cd230dc0d241dd805e043c0448c110fee159a0a1c5970256071a002c0050716050a0c8c46d0276288c1e580e70ed6176c1f8818906523102045ccc717090016002808b0322235a0cec17b013a039c37b80d7056a18642b5419193ea022e002819111a20644045800513fe067404581bb088a06440a18005181222f44a3886904c61a243578a8f19a623620cec08b032200144ff81bb0116064400281431812236c0ee819c83c70d8c07b41dd928e21a402987bf0f820fe42228393019e236427481dd119a011c2a686bd11d209440ad85a70401077619d81ad99be22f20cec1f7066e225c13788d483230644001899c83230674001808b0376050c222807b09c220c411482170b2e1cfc0c88744833b000c4ce80030116138404581bb088a000c002807b108620b42378213091e1cfc3c2874f04ee06b20c8c46f0b41022e002808b119d033e4a382b28117000c0458003144e000c0c88836819712dc0ce837103a215bc06780cb07b2137c0f8849d04bd06460ee81910376050c1f683a100a2078c47a41e985d61a1c59441e3875623043e6819b045200d41fc8339042e337c4798aa304ae094c49b8bb9059a07a442982eb03c604a4344847d0c7e11dc0e441e9833a11bc09c852107a20f1c51487e5129107760a18191000a08a4477848503ba23020c8c8c10376050c47a80031136165c1fc848f03c6214c019813901ce11bc3b68191031229945a38329051d077610b85970e8207743a241e382521a520eecaa50a95050e0a18005010226dc40a41af890e06ba0a1c005136e233a002c387000a050c0bac0811041050e1c384d30e1a00140dd846f028607740f1837302e9078e0a181f70102205c36d81e3101e0da4137834b0e5507760dd800502860db42378175846a247c171414388de05d40ee849f06e614442b783c50286137c15381e90abe2f444df8b1b14c60ca40f6806c83bb0e0c04088170db6274440d83690b2e24040e3c0f7074a1e3a0bac46f06da05d424f87b10a2215bc0e883cd078a050c26f849503e207a425b825f054614d42e184230bb905d65e8803b06da2ebc02383fd09f6071c0ba83cf14be285403541c789f606a41f283fd175e11bc2a681dd14de07b42b981fb01a2096c0e341ed8bca0ae42f1417586da11bc1e780e707b20fdc4eb85730e1500164788387070605d414c81bb048e230447a8bd1103223ac02381ed000a009c429812b00760db41e780e707ae297c436847d0a6e1a9c5008a3116c107b640c87d303da23ca123c1bb053205d447a88c111d60fe440c804f0592237419d8cdf11e62f44123869f0af9091e3e487cd144905d61c381750c4a07dc12382350e4d0a661c384d284df121c3964175870e09bc0ba425f88de1c7c29e825f0e1509be2698bd1137e1c344f5854d08de07444a786c30ade077412a851282eb134c0ba87b10e1905d61b984d304de127c28883c517a226fc38689eb0ade11bc153814309be07a45318b1b00da) (ReplayFast.packedGroup 6 0x236455e82bf80ea20cc164807f110201d44198a6111a60afc0338868857f225c10f84e900fe220419d84150982213a12ec0ad159e29120f5c44b057d02b600681eb070602b20fdc075107d02b605683870a1209ec40d807500fe20e43f388870dae097455580211456055435c40ad870e206c03a8839015a02fc47d40ad91be206c47e82e711f212bc1b484e900fe221c03a8839009e0cec1218c6b11ee10a44618abd044207ec44e8855015a1f8c3b042e7903623f427488df00fe221c03a883904862b14635889d11ee2b44461886f0732229a0f5c38703d50b8e443807910710b6e11081fa83d700341c181ea85af2a742b3428f900e052441141eb83d62b3c41c41eb80ea206a0f1cbb90e69072622e8c3481d30c4c61340998336088c27b849501320814147823f0a7a03a4155418185c60d7a080c37116f211941f08aeb0096186c26c856281c7056426d400d801a22ac1c3800d01c62f4426984dd001a038c459844517a220440c08865022a0ffc00988b7151a0964010806d1682051416680f3140204020c0cbd113fa134a071c00d11560e1c07141038452224a071c00d11720e54408804f17a2038c45b810310ca0ffc2698181127631ac0b088ad046e190435a8ab70b4e119421e418190222f4445b810310ca22cc45c88b7022a013c0c088ad0676268c4544181888a0ffc274804702e323a42d4800482072f4440888b909a6055435e88ad020622cc5d985651152009c3e9410389d22044027844507f23134080c6810a2e22a2071c00d070a22aa052cc6b12f601a42328551060e2ee4520830a80770e4c0f1402d8246045c430400d8202040c0068b89001a09ec016817701e201fc5408021049e01b45558813007604fc0b5817103e61ae201dc01310422d6c34486af147e07cc17c402d805a003401d8001018100ee016800d014a038c2038761009e0cec0068243157a31ac644803b119222540148181118e2ff410f8bd6830302fc006403b848631ac55e84070ec20cec05f803b0b2e0604452843b1209060602787d3134600a444f403b90ea243448188a3088a228406c85f90bea243c5058671191e00ec2c385391211038e41188131016045c029833b048631ac40e89a30e050296569800c805b003413d8817005a05dc545402d902e239c00688bf157a02fc44c88e500521f4a00ac15505bd00361c3827b001a00540168451088a0ab405280750eea20ea052c775103900b60098509005a01d4414883f07fe038a016c80b002620844038b9704c61a241228b690d5e00b417c4015801a09ec00a871100ea02942288445098a0ab2052c01300ea20fc3888509030220ec5d98a7b104e0ab40de80a506fe131a0c0c01300ea20fc28483f901c706f4052c12b0a2e1a2c2fe85e105cd005640b8711002a114422282ad14f6207200ac807072e0054122802d900e1c440098821172e165c20380e312021684391871903021e2a00ac81f06d22da400983a90ce21aa417c8812801b09ec6428015005a057c1c2871106fa01d419d8829107e332c2f980a5088611441d38445055a20ec006883d0f6225ac413882d043e29fa006c33b07fe013c27483810c42190435a865b095e1fd45a5850f001a0f542d38a1e814b0cec66586810cde01d4388803b191e20f42c3858d0a720ab2016c8230f46201c40b880b00a20ffc38883851042190432d89e1103e00b422883a7088a0ab45f78731103a15bc25683d506e60b5c0f584e4805b0cec665868104c6204a00ac02d0e2200545d981c902bd00ee1b48c76805b00546428823100e205c3888bb302b220241c2882105b6110c22882ad066206340c78b97020e035401688210b2e0e9c274803f00a2207c4f087f50cb610243548609014a0be427c82830076066c11182fc85b7208416d881f08ca00b65d9880902b22b141768b97101e1aac35681290b2e0874142802d0c1625b417a82f7059a0c4c08287fb031d0bb65628b97075e203a00ac71102be0df419d8015009e01d441d87e3104e049c1c2883f134606f200ac15f100e207402887e310120e14410801510250b6e4f08369173d040e0808acf0205050e2d4842e827f207403f888882070e1c09f827b0e220bb40af81bd0206019416d812b00ea20fc41d82210b2e11141fc81430f1e19941b18689104e1abc01c83cf17f6140216dc821103a165c480878f0d121abc5b482f880cb0b6c03242f99042203c40f8597043a1d62176c01302bd04fe1c3813e815b00a410f86b1015904fe13d82ed027e072603a82ff037904fe0e481bd0e220be409f41c9837a0bb40e4807505ff209c01387d3070a20fa0e4c1bd0e220bb4403880900a20e1441082ff002b165c274812913461e3c00480150d121a1450586af0c1619d466783af09f203dc106880f08fa0d8c01d819b14be07241d98caa85ff1b6440e42ed8e220bb40de85970fc60be4027807504421f4c4148ccf001232fa17cc59709d20e5428488071016045c032881d029e200c3c742ed870a0a5a173c8a110590a5e41f807510410a061ea828080cb019414b42e38abe2baa14bc36d052e0f842328aeb0e3e012c26185310f8a10e40b185bd0ae22ee453c42e1848209c2032c36f052e0f84232871f00c90b7e12189250f9d0a061c9844518c105de515848c81c711bc19880c506e615bc27985b30b56))) (q (ReplayFast.packedGroup 6 0x62e0808855005e062c10e889d006a07bc50b8a4a831713a43f98b71142222720abc3e116f20084376843882031aec371820d0fe62272024c24b0092055c1b2836b0b2e089435d815f0202062c0c6887710e61a64435418d877a08941ff82a9083e1a0450089d3059a238449b88a48317216442e8c5710a104061b2836b09d2061c3d5884510e621ac12f848f10c607bc080418789d20ce41ff8ccb0d4e1a0449584f882af02f411286bb020a0e5c0ab8451075219c4341864f04c62ca4422415782ae164c43b877510f1055e42e877510bd02f62748395067e089435d815f1442055c422886317ce08e40cd8879090a02f429c850482bf045c094884482af089435d85970b2609e442441058c2a20a2024c10506d6012423285a1121e11442c8878a820b21d42c987c310b502ee04b87290db21b4a056c66d1025023e04b81fa80eb003400a833f071d015e39488211016165c089805710462da43dc82c480af1ca4403839707fe014c41084e9144215dc12d82c508fa023c05d40498da61f6416c8908802b0e34006804504f6012403a801500260cfc02b8227066211bc062806f84e208fc1208bb900de2b0c0c740758092003413d8045020a29841b286d906f90126006827b008a012405f8013067e015c113846f02be01d40a0405780ae0ab203ac33108fe02b2024c00d04f60114082836b06c60cfc03a87a30f2e207c352801f0032008402482271676320c12081d680eb09ec022824b0e8609ec022824b037a1d84006827b008a0414125836506d6089c23281570282057c15684510b221bfc3898075043619f4416415f86622e8c51b80c504e209f40c6415780ea0df416e883c820b004c0ab810502be06940c5881b1026208c40e844507f2073c404812d07f211140738a37104a2cb42d486710cee19bc341868d0cd21ff40c3418b8e8606f400981a5025601d441d844507f206cc14c81c7039e0ab41d98587104e11bc096870e82bf00540ab410582ae004c5d981590eaa29840af81b5037a062c40d8809165204a41de8be70ca620942d2833108ce063c06a83b101460a14042880f020a08c413a827103a60c1c5dc418b837a2ecc26b809b00ea1ddc416809b0026057c265833f0db20df41ba84af0ef2072c56441578026055c0c587a31036204c4058113103a045c05f81b3104a089c05641b38b22071a056c0e7066211bc13a818f04e2074c52c830d015a14ac0fc418b831602fc3a1418b8316067605f81bc83171d840ab8013017e026c0d280750eee20ec414882d038e11145488587055a244c1bc854682af004c0ab881b1026208c4058113022e0ffc0c58c2f1049062e04a80e708ca1e8c1988599146e063c605816302ba089c1688b03174608fc0d0830f0a7a0f4439c41578ec2055c0ce874282af004c0ab824b02bd055e1ca8075049606f404d88290eee20b4118819b1606166415684511521054e5fb841e8227206c40985931011040e0898115022e204a05dc09b103d022e29d848f01150116022838b008a003405d800309c20744432812f1162062c45983f9116e22a42cb81031096138c1de82a90365040e0e88865001a040c4f7818b116602ec45b88b107f2111400184e1008a1eec13d80e715ba26040a9815707660a4420b85eb11250746454818b1166003405d8003105e053c19f8103049a27bc1b188b1088a0e5c02888b70672045c13189a30d0222e433487d715dd040e05d88b7031622cc006800309c222c4022810301ee2194338812f0c9e28240d9cae51125062e00680bb0006138445b88b1067e0ce413d818b13de09341d38c570db20b7445c88651096332c34089dc8317003405d800309c222c4022810310ca04bc5d98159109603fc594801b0caa194c02d86af14160834458800d10960ef405d800309c222dc45484e30b2e333c21088831171040e00688b10206062c42541039162003405d800309c222dc02280330272016c4548a21020502ee1c6804589a600344db8389002622e4408800d11622f4402288b3088a0fe405d88bb0b5206cc1b189ef09f606a42a684ad07aa08dc21741b39162004c45c8b2d0ce21a0c4cc88a88177004c45c88b1008a2f443dd800d067e09ec05d836313de093427d854d0ade074423784bb14de07b205dc8b1002622e402288b307f211145e88811001a02ec4de86130ac902ee23780e7017621940968bb081770034015811501ee071c33885870bea193c02c8347041a11f4283404597a20e54006881100560cfc49d8bab02c222b430b803d008a22ec5968be70ce219bc425864f0cb20d141a9846501ce0ecc1ea818f07e2295421f404597a22eac022803d001a0cfc49d8617115a2e2c0b087bb04f6119c5378a4101ce159459481b30c9a219432c80bb0c890b9e57f8a6f07a21d8c59240a9806604cc054805a85bb0b743a841878b221fbc0c385d2811b162c275861d0cd218f45b084310cfe02341ed42a5806e2b542b4828705490b7e34c80f0859304bc0ac80ff00362b8a0f3c12f174d06660f38198857f2b3c078419d82c20b7a037c29d053e11bc2b9806e815b00dc073818f03360332006c0ad115600340ce425d8aea24a2056c0ad001a23441c5800d015a234413d881504ba233403f8075110220cc164848d00ea20cc55e88cd057e2362164c075106601fc44087c11666) (q (ReplayFast.packedGroup 6 0x2aac0f9801b980e1ae200ac045000e00441c58acf0e2100460038045002a00445c482e2802300540088007008a003413d8031171200b40098a0500ae114c03c8831104e165c08e836b06ca006c41a405790fe03c442384bf11160dac2428238806300b45c48125071a2814274803100f220c441385970cc6097c41e847d091e283c416403190fe211c2cb825f08fa123c242887b141e222a016c03302662b8a00dc4bf107900560038045002a003200bcb5d03610046003801b008a003400880151712089401882e3071a03e4502806706d60d942a4859704c6061c34081251402238400b80570059019e5c4803107fe014c11283390a92077c5108263024a1a045b488e1140221ec4168057859a11d2016c4fd1079005e16f888a802b1c4419f838f002600540a480c08023001c00d8045001a00445c48017005a0124502803105c604940c385970a9101261128a76805b2e2419c8a050062014c17183ff005a16e40ef81250a922da4510882d00f221ea016cb8900621dd40928463005900c64308079105100b61ca833900a60ffc0ef825b0e02114c080888a8037006c4618887021221ba00dc02d066a21fa00bc38d0023001c022800d00221c44006836b06c6011419f805d002e1e5c40f8c19051d005e022801580fe0afa008c011002a206c4098821101a0434407805702322da44114015839a0f02008c0bf0e21001e00a8011008a019c1c581bd002a00440988c1b008a003419f827b002e0dac1c480070036025c3d187970132207a00dc13118361b4c3ec80991211001e0068045002a004413d801b002e0e24024803107260dac033813101da0cfc19c80750f421e743d1880710421e5c40f880f1012014423582c7043a123c14288230d3a2db420084030d561ab4313865112da0f240038b85032a065c1d983bf03ea1094333862b0b0e18e40f28295055e0b4c17840758712019c047404986d60cfc5b28075012e1e5c024881e80eb1b4c4848049944613541e581c30a9d00c640e80971205005e033813118360e2439487a30062066c11184f7002e0cac5a982aa802f09b400b403180ce1ca441082c5043a28243f9865510461abc12284c110120a1401881e1158e03ba00bc7a303c5004600a838b008a0034008819d0159004600d8015008a003419f833904f6012404b880b103a014c1c9840500220dac3cb881f159e1a644038823029e13a45fe86a700ea203c111801708d60f2c05e4075843a146a008c09710162074202839300a60ce403a8807029e00445b4882309d2077c22588250322005e00b8b131011004604b8807103a202c4078a090c9a280400880170e5e202203ac097157a203c10e87f302ee208a024c015036e00340228015003601d41b2804911ca2b3c0fd4075836e02bc00b8075017602fc12188a310ea240c42d821b080a039407a8145059a249a05dc09b0eee293a057c4c100eb2af41c4872880370054022800d04f6032c03a847900362ecc1c581311836038c530815905aa057c05d8157015e043c086880e815f11842eb82230b022a845258553015e28ec54f415f81c60b5423c802308c205642eb813118362cec11f8bb905560cac54f415781762082065c0150716011413d824b037901d600a838b001a011403a801504f6118404b810f021a203c55e880702ae205c111895d0c1a0de411b8439087a0f540a280ca82af025c087810d101e07241bc895c821f0cfc1b1836b0f2e060440f410d843a1fcc50488230caa1dd435780ef9382209205ec67d08b101d600a838b008a09ec024824b052d01261c48014802f0434405810f10110056022800d002a01d400b88c71186012417d88c5088a02f44338991025e225424787bd00a20ce41128af10d7623244268bfd0c9a0eda05ec7bd135e1f0c4264049802e011403a80490592219a024c04500ea005c4618015118e00341ff87bd0672089435d884d02220ef40248895126e2da416688c9138e188c0b9404987fe0ce41548b850cf619343ba8ccb1191005e03a8015008a00340248017132204bc05e88fb113a0874247822515e2016c47e8019003a1fcc5b6820506c60d9446f86a7046e0d74335837a817b251c0978991017a089457886bb01de11141fc80ff10ba2294247851e81ff0fe42cb833901fe04a41de89a30552014441640ff89d20fe44248827075e0af435340ef920a215c44f84e9043a102a05ec903044a0fe4222812f0d76016c42d801b003204a41008613083203fc47283630d0205141ad86690501005e05e88f710de23ec202839306722e2411288390d76053c42a802f021e07740448b1311f213a447e80170d3200fc46f40bd81de165c19c8b89044a1aec0af80bd06d60d940ab882910e221cc435805113461a6443b415786ca0dac0c3818d10ba216434c8850817b089435d815f017a055c42281e910e1055e2cb818d10ba2da4510884881df240c43a84451712089441f86bb135e216a024c04500ea0b240228075002a003413d804901de0dac1b288df11f21194080c22502ad03be00a827b001a011403a804911f603bc47e877516d223fc44e858f0f7103be00a827b001a011403a804911f621bc08088550112043c0178395031623e42458c11043a1934328889d140219cc49b83a9059a0de422180ef034b051421e418b8316161c2c7853911fd) (ReplayFast.packedGroup 6 0x3dc0e4c047071602040e3c00b021d070e0e1808780aa021a0e1c105001a03dc065838b01022a8c12b82530386049423e8485199a022c0f883710585070e1de83b70c0e043a0dec15b013d06d617481b4836f0ba407281b5890e01a20d9c21f16d2011a0d8c487043a0a1450c41ad8cbe06ae5068516833f02e415d857e833b0e2c04041978442043a0cac687069103ce5008c1d01e506464f38100831b123c5c2821d14d1062e0ad800c82eb086c0ba4187843a0ae20c2c013056906061158c6e82ef067c5a94175804e06aa0b8c4e90442276a0b5cb7d0c9105962f182ef0bc9057e039807881e717fc5008063145e03ca0adc105012e03da0abc22100b1001e00382e482a3001c5134149800e189209fc00714e902ae00380aa8277001c4a04131800e1f1a092c0070f91047600387cc8227001c3f4410f800e2302086c00712650426003845a820b001c4784103800e2622080c007136903fe00389aa81f3001c47640f7800e233a07ac007139103c600389ca81df001c4e740e5800e2732071c00712f9037e0038956819f001c4ad40cb800e214a060c00712a902f600388f28177001c4d940af800e25a2056c00712a1029600389708133001c4b0408f800e21b2046c00712c9022e00388ee8107001c46e4081800e23aa03fc00711e901ee003888480f3001c4574075800e1f2a034c0071335019e00389a080af001c4ca4047800e226a01dc00712ed00c60038952802b001c41b400d800e2062005c21d077a04a415c40078062001c00689ff04c2302400588d90102033c40a400b800e00c40068081102a002c1c588d08017002c0038031001a098400a88cd1812020440a89ff128e21a4029839106760ffc0d64015800e00c40068261181232740038031001a098460480070062015c469800b11b213a400a800d04c213bc02389ff13c621a4202803a80af001c018800d04c2015c6044015800e00c400a800700622344033844511a6114c49d888080cf00c4003800d04c23024018800711a2015c64e800b000e00c446c84e911a60fe4023800d04c213bc0b84057927600c400389ff001900c6003800d01020e1c285838700ae20740188007001a09845e8808301e2002c2778407088a019c411881304b21b2403682cd028a0554405810304c62f6c56b4067870e015c40e8031000e003404180f10016204c2cb8cd30d5a282c480878e80af0e1c2858031000e003404180f104c20e1c5e88c6b102e27ac409825906761e7c0058007001a208c66986a7199601144054031800e00341308031070e2f42018cc9d00620e1c40e86bd000e003413084d302aa202c2028047001613bc41184e9007707ac0024031800e0034041893b070e203200ac00d04c23022005c015000e235c1c3800a802b0e34005c007001a05d41c280070e920032003c031002a002c00382610006019c005800704c2000c270803b0016001c13080031082015c41d883f00d20dac41e82b5108616341b2883516f6006400f80151062085c03a88270252083c5388a03105901d609c80e715ca02cc41683b3011501a6005800704c2000c02b883b107e005407b86710c9e28244168229134e041c0e385971061015e00a800b000e0984001805700cf0e2c41c40578016001c130800300ae20d41b284e1002a20fc01d8841106208cc416846514d6041453d8159025e0ee416040578076002c00382610006210402b84e1002a20fc3d387a5106208cc2cb882d08ca0f8462b86d90f22076441e8829020a037c242811707fe04e41a183b30a41015e1b58c571079012e235813b0ed60f2c07384c1006e02cc0c486cf00460c0c064403b8016001c130800309c2001c03d800b000e0984001801500760e2c4ce403b8016001c130800300ae20ec01d84e9002a0e5422283f90096014c4148831025e2b9413b80ff07661f52025c3390095015e005800704c2000c27080150716001c03d803b0016001c13080031072015c4148bb3104e1b6441a83650d2620c202bc00b000e0984001883900760e5419c805307fe012e66f88308077001c00582610006279200ac00b000e09844db400b8026002c1c6818504c2001a005c389071a004c00a84ef07f60cfc0058007007609840408bd113d61e5c40d8045103a03dc338864f0d3e2ca4404404582aa0292005c0f109a61c4400581648077004c00a8c8509de0fec19f8339000e0984041808109a627143cb87a10f3a206c40585930226014c1ff811701ce00ec40e8445036625340e38299104a13ac2768595076a11bc291861901ae1bda01dc26109a6039c4f58bd108ca05845d58c6b1716063c0348a41003e00642e7815107e602dc22884a8806301ec003402d845a00b200ac38d000e0984269800704c2004c0c28389002900b6010804b04122d541024015800e09841a784ef07f602045e889eb138a153435e893b0f421e7440d8237028a05540ad881d1016322422281030076159400a836306d606a427d86db04a20f541ef84ad096a0b9c21785a907e500560298445072a0ce407b8299038e2e84338866f07760ed404640118456244c56a8b670ad21764183830e800f0114006827b000e004400a838b005a03c403f8711102e0004060824f00da05ac09f844d002620845b4826f101d00b61c580f100fe1c4440b80010182093c0368a810042)))) (q (q (ReplayFast.packedGroup 6 0x1c42032c26104f6017c082804b00a2023c1ff807100f6056c03280830e661a9c0b8810e809703e402e8025019603ec025808107f2039c0398079024a047402f810f02560254047814f012e01fc2378331031e296404d85f3114e011c01b819b044609b406480cd0612080a04dc3a3095613a4082822701e5025e4cc844702d50256040810f0256039c07c85090fc6024c09680f7146e01fc2d486f301b216441068047167a060c20d859f0e3901be242825e804b027c0378025070a03da037c02501ee02d4013805f020a01863e9810e80bf001c05e402582be025c08280b900ba057c02f809b012a2ca432686591862194c5058127077a0cfc0128027023a020c0638bd5083e110c062862f00fe023c36c806e80bf0cfc05982cf0172049c063805f088611bc135841900fe08340308680818f0ffc1fc808f0db203e2062c591021d0186093808b067e0b3c1b180950746009450086690cd6031404786d901f2111c2d48a330866018412340c5824e022458782cd09e1017e0af80b9024e0ef4059833f059e02541d180250672009c02880c5011e02241ff8227018e28040798b0f00be179a063c64d0d02054c1a440c5823a0cfc36c80fd00fe01be198826104f6089c03740b3816602e61c480808167057c08e836304c209ec19f8025013a101c1138177190602cc05c832505c102e623282ab177205741f183f507de063c21f856d07a614cc18240b381fa01fc2378331014315bc0b28270812b0cfc01280bc80ef04ac03b4087823202f2000c0bd0002020a03bc1ab02ad01360828cd3017901261c380f6808324f4047403f86aa0d4402080dc802300dc15280430021001e009800700921d2c0864007807e013401280b300aa031403b810f000e028404380950102165c1108047011622842438cc50bf502561e7846501ce0dcc12e83ef07c60252050c0b3021e088401f8055018a001c026807708ca050405c85fb0be617dc31f8a010c16021c09f8081011e165c02380cb050a022457e82f7014205140744095879e00e4073841308ca303404a897309360ee42db859c80ef03e40438025009a01dc059810f044200fc02a80c5000e01740478bd1008e0204122802901b2228403f85fb0be61ec456386291402022c0f081af0acd021e04380b2818b0e0c0124077816600fc0878221017217cc500808f00ee03e205cc781146901de5a28a34807f0174059805517a202cc009874b00ee01340ac8465087a16dc542802502da2f941ee83d5039229ec36c80b307061f8c040807f019606cc041858d14fe0e7401f85fb0be61abc32c873106ae12b405c808b099e140205cc26104fe27dc24d840e80ef02cc009874b004a01dc1b980b3009a0e0c3f18081019606cc0458a7f16d217ec08780470d5e165c3ac40778166004c3a5802504c209fc059804d07061f8c05c846f0662065c04080cb14fe17e4505807707b203143184077804a01341c180b9016602045b481970fc6032c53f85fb0c52011c009824500ee043c563808b050a078415140c58b0e11bc19880c5010203e406583f9024e107c1d985d5056101de2378331018a098413f838300ed02e60598025009a1f8c05a80f9019606cc153807e816b0e0c04040b3804a02161c3800c80ef0cc4237853909e6304c2b785ab1622031c2d1404d81b601261c380258026012401280550316057a024c09f004b012402e8013004a02e400681910216043c03b838b02722ecc009804d02920cdc0fb8085015e03d40728117036a1bea042c1f70292017417480810f2a1bea026c10b00ee03dc073848105ba0e2c09c8465176601744cf810f011e011c0418117030e0ecc05a864707e20fdc1ea83630ea61cc2012c0490172003407b8077027200cc009805d004a0e2c0858191021e01dc073808100ee03e403c808f008e013408b848f010a0b5c29b404d808e123c03c821301f202cc1d98341030a01fa012c07701ce26041e380330272024c5a887730902004c02e810b14ca191c5a6829f05420a7459e853d0342009402684bd08f6110419b410b94d601da05cc077009202e409c8af08173004c0c5804981ee004c02480aa8163294c06640a981720aec0cf8c670e29012606d80490152036c0a6807b020a01dc5dd8167026625d404980330716098409b810b023a020404183e10f222d74155898101620ecc143810f008e048c0c3410b80ee0e2c040834f0216327c1ba81cd08aa1dc20a6c38b18ae01ec0828081010605341ce803f011e0544340868f039b1dd403f4151828e17fc500806308ea08dc1668225040d05361308137029a01dc1c580811776059c0998a83039a043c091807f08aa163448d414d80ee042e5dd8437056102a600981cf00ba00340a8807700f6041407c8081029a02a4047810f02160fe45ad86811402089443e40a980ba02a20e7c38b001901de00980768393059c62141c78b26043a0e1c00b00cd01de07b810500ee01cc03b81bd837a01e203bc33903860144006808301960e7403b807b071602040e3808f07fe04440e48937059a13d44e941c98392032a0e3c0cb071602040978ae5038d01de0e7807700f1073e065838b01022da40e3c1c7008d07362d8851d0a32092419685731971072e23e825e8387070c02a80f7136e03dc08281c300aa017404b87108387070c00680cb020a) (q (ReplayFast.packedGroup 6 0x280462683310f6211bc246818f017a05142748ad709620412017c007002a0fe403d80010892004c5b48105008e06b4087402d800e005456780048017001c5c48014800b021400280f90016001c004807900aa00541e7811d024a096401681bb008e134c3d6806b003e10aa016c007002a09644b9800900f2004c0828219079e00e42fd85f30bf218fc5008a0b005a29f408782cd16b6165c17a807b05061f8c073808f162e02da016c08b00f2004c082821900aa011c0fb8149090e08d4392400b801201e40028013020a086407c847d0a8201fc00585fb0d5e14dc087400b800e005412c807900aa047409281bb008e134c54481b90f5a039c0df8573065e0b2a004c121148e1f8c03d4005879e00e407c80bd000a0db41c28387069a0414006847d005a0024030400581f202f41cf83f901060cec1c2810509d200b423e838712e60034002808b009e111c2d4858d001500b61cf807907f2021402782190d3900960038015024a020401280bd189e00b4017803100670e140824031800e01e400a8c4f01060e6c19d8031011e014c1ff8cdf021d00c6003801518a21f8c269402f804a02f404080cb070e00341c28105004e0182016c24b00010096003801504b20e1c012800d18d601f2012c007002a093c65a800701020e1c0068015173601ec0908013020a06cc047877516d201fc023817d0d1d003e1c180f6800f0134003819c801717a431a86dd0d6a143c26685d0800f00940068071021e002c01e8007005e017c27483a300a200ec0078597019e00c41fc8032801f003c3e1800a800f003c00587c3021e00bc016805f09d2003c005800700a2165c112838700d2037c10e803d050a04a402b83f916d61a9c31d868109fe0a2c17b841d036e03bc1898443014100be007800b070e1b8c4c8822f006a13bc0cd8b030a4e14c40bc84a503de195c0e0402d801e002c02e8339070e00f40168035045e264408780af0b2e04ec4ae867d0336183418380c90dc900b6007800b0f86003c1c3833900d2043c10e859701be0a1411286eb120e1b9a005c387005a043c005802f00e1015e07881c3019d00be065859700be13a4045806f01ed002e0078225021e01ec0168407070e01c427780cb00ae03dc01783bd0016011c01a819b03de07140e0847d093a034451d806500fe118c2f285e30b5a168a02bc05f0746014402b403b801600ec033405781ee03e401dc3f9067213a4039402d821e0e3402f83a300a200b4091810309d2015c01d805b070e038a02dc597031a10340194057805a041c580800e805b00b403d403386722e1c02d402d8066003c5718133071a04140478147001e017c1d184e90b2e12ac353868116b6098c221803304c209ec02e8225070e05dc016819b126e2b241bc811d01f202c421e402d89d2011c02d80f6801f0174007838d0321003e016805f09d2003c028810f19a61a9c1c380f7051203e2016c0ab005a003e007805f074601441c6810109d2015c09c80aa80af00cc1c68101021e165c1c38ae501fe015c19c89e9031a016c1d986a70bd20ffc206808d012602a2007c0ab021e017c1d1805100ba0e340c884e90b2e022411d8cd30d4e1ab406585ff0cd6282c01e81290d8e03e41fc8b6b083a003c21680628113043c02e838d0322017c27483a300a2030401e80bb07f20e1c07f833900e72dd41754065832a0c7a026c025001900f601680790f8601340038465007a01941c680a480cb0194016813700be01340038465007a02b4087811309d2165c0058099045e00d4199807306560c9415581cb033101ce2328007007a0134032802d026e02b4087800b01320ccc11781130c1a09042c0827480b70874351404d8f86032c1ff805f07460194016813700a20444087859306c6013419583250662016c38f857080b70ef419c81fd0b22107c34085e909d2016a026c06508ca0ef4017810f0b26044404483ff00be0ce4026818f01aa028c30781730f8a016e1c686d2809b0194016813708ca0ef4017810f0b260d8c088808907fe017c1d1833f067205ec2138051028a058c2ef8afd06ee187c3108a010c46182c1c0868102e6028c05384eb083e03542a182850b0e164407081090d36190c24884cb059e1b145338570807b0564097803d0fe20c2c21e402d809a1b640328339000e02f404783a3005a0c8c2748070805b001c05e83a3009a031c092806500a200b406582dd0272022c0198339071a016c082820d090a1a72016c6b5000e098405e823b0746013436c808f00ca01740e3836315d61a942568ad9005a0412026c00700e61aa41c6804d021d01ce0038465010602f411d83a30c021ad46028145071a10f408285a7156d01c61c6810480cb03dc0128084809705dc01081a116fd00f619881e6804b019405c8025146a043c0328071011e0ffc5238125023a017c1d1804b00aa017407d8bd108ca039c1138177007a011c453821b0bf617cc31f80f3028a063c189833106560c9403f82ab0b2202441f180d305e60084574403d80ca015402e8bd1044e05dc07d804b08ca01c41c28ad50302244c33e80f7046e14c42c282cd1222022c0d28071148e023c02f83a30a12012c56b861f0c42197430187ed00c6020c01e8b7e80e3012c02a805d00e10196032838300e606f2032c15f0102012c012805500ba032c03280719766) (ReplayFast.packedGroup 5 0x4740928285047a01fc35986e104e606c40454007800e0052002c007002a001407b800900062e241c740098102001407b8009004e00c4003801501960e34006802b01f22ecc047811507fe014c092824b00f205ec00980bd0672047403a8131021e085402c85fb0be617dc319863f0cb21944016836315be076c23e8011008e1224241808b18a6020c1cd85e909da00bc01f86110d96143406b802500fe0c5c2c881a704cd00962e28024805b001c00a838d001a03e45d9808f022a00ac092824b00f211940b7810f042a01642f9865907fe014c00980bd067204c45fa8083073617a427684eb005a030c045402d800e00541c6800d005601e410a80590bf2282c2fb865101ce04740928035008e00cc03f8a93076600b201ac499002100ce2c88317042206ec2fd85f90c7e282c3c9841f05ee0b341d9828307ee1ce42ba89d9041500c6003800901f200540098125004e04740188045011d00c61c68007001203e401380ed013a00540b08465023a04945c58c6b13b203ac0a08188804f001c00a800901f214b400987cf044e012c0004009800e001407b80150102002405f8027021d00be1da83bb0be1009e19c80cb00f20e34006802b009e004c05e83f900ea04c409582150de6016403f85f30bee17e40ff8b6b0ca2282c27584d302f6039c237802d076a0eec01385f10c221b2c06b86f104560092016c0070056047400a812515be0d2420f836308fa161c00880470912022c2b78b2509be139c19781d4804f001c06580e702f6004c05e84eb00ea04c400a83b3076a0eec20885f10c221b2c06b802515aa08ac489803704aa1bd41eb8b8e804b039c01281f702921bba012c0e700fe132c2b7853f0df100260038081000a03dc009838d0012003400a8025004e0d8c0e38040804f001c040800501ee004c1c68009002a00340128acf00f2109c05e811d024a06a427d83d507ca12b4013807f0a9a11bc12a825113b229bc2b98b22804f0fe4223814304ca09aa012c02500f2043c0418127009e03dc1de8013017a0ce403a8131042a1bcc53f857b18fa01fc2fd85f30bee17e42fe847d06c60b3c1b3856f0c522dac3058a0b075a139c62581e102ea11ca012c007017e0052004c007002a134c5678000800b00cc003802501f2020400280cb070e003401383f9021e01dc223807f089201ec16d85f3024e013c08e8015024a00bc047800902aa020c3d7802c805f001c027801514022bec4e38145059a1af449f8083005b1ccc05e4009800e005435e8acf0ead00160128081000e03e400a8005001600340278009005a020c01787e301ce2af40478047021e229c06c85f300fe))) (q (ReplayFast.packedGroup 3 0x17ec3148007049e086c08e8125070603dc2478a130562117c25c8bd90622008c0c9801d002d0046009800b87160012000c00b000200141c4800700060122007c003001d002e0058001800a05ec0088013001a086c06582850236001c00281a3002a1bf40008705063201fc234817f0e0d0006002817b04d2153400482b300010056065811b0c8e241c1468293056e155414d8527084a1174234807f0b7e0c64384401382f6134a008c13d0013002408f800c8013134c1c4800d0052086c08e8007024a04140438157049e2aac54085fb00da27b400f80190c5218fc0b4800901960f2c09a82ba8013001c5408043049e) (q (ReplayFast.packedGroup 2 0x34000807b0706056a001c38900090006087800901ee00140038001008e000c03c838b0f6e021a001c00702f6002407b826100060e340a5400987060012000c00507120014005817b000200240474001800a0004005800d023e04140038011010e093c076801318562a04555806d0042006a009c02902ae) (ReplayFast.packedGroup 0 0xa0004001800f000d000600280030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22174 : (runProg 6 (evenMask 217) (s22174,get4 s22174 0) p22174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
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
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h85 h94 h102 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6622 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),(R u37 Z2287 37),Z3384⟩,⟨⟨(R u8 Z369 8),(R (R Z6783 u4 4) u68 68),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u121 (R u91 Z1296 91) 121),Z2548,Z3742⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6874 u4 4) u68 68),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u91 Z1584 91),(R (R Z2779 u38 38) u56 56),Z5097⟩,⟨⟨Z807,Z7455,Z807,Z807⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3132 121),Z5805⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z6728 u4 4) u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1115,(R Z2355 u38 38),Z3446⟩,⟨⟨Z480,(R (R Z6802 u4 4) u68 68),Z480,Z480⟩,(R u91 Z1382 91),Z2585,Z3778⟩,⟨⟨Z686,(R Z6951 u104 104),Z686,Z686⟩,Z1627,(R (R Z2858 u103 103) u117 117),(R (R Z5294 u56 56) u120 120)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z7541 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1973 37),(R Z3208 u94 94),(R (R Z5955 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6746 u4 4) u68 68),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1176 85),(R (R Z2434 u103 103) u109 109),Z3604⟩,⟨⟨(R u27 Z531 27),(R (R (R (R Z6831 u4 4) u68 68) u94 94) u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1426 91),Z2641,Z3835⟩,⟨⟨(R Z722 u94 94),(R Z7129 u104 104),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1726,(R u57 Z2951 57),(R (R Z5495 u56 56) u120 120)⟩,⟨⟨Z930,(R Z7700 u94 94),Z930,Z930⟩,(R Z2140 u44 44),Z3262,(R (R Z5992 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z6764 u4 4) u68 68),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1201,Z2465,Z3651⟩,⟨⟨(R u108 Z595 108),(R (R Z6851 u4 4) u68 68),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1505,(R Z2695 u120 120),Z3890⟩,⟨⟨Z759,(R Z7312 u104 104),Z759,Z759⟩,(R (R Z1817 u97 97) u103 103),(R u121 (R u91 Z3041 91) 121),(R (R Z5694 u56 56) u120 120)⟩,⟨⟨Z989,Z7789,Z989,Z989⟩,(R u108 Z2201 108),(R Z3314 u120 120),(R Z6138 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6714 u4 4) u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2330,Z3413⟩,⟨⟨(R u1 Z411 1),(R (R Z6788 u4 4) u68 68),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1348,Z2557,Z3747⟩,⟨⟨Z674,(R (R Z6878 u4 4) u68 68),Z674,Z674⟩,(R u91 Z1591 91),Z2806,Z5145⟩,⟨⟨(R Z825 u72 72),(R Z7465 u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u102 (R u101 Z1939 101) 102),Z3167,(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6732 u4 4) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1127 85),Z2385,Z3495⟩,⟨⟨Z485,(R (R (R Z6818 u4 4) u68 68) u94 94),Z485,Z485⟩,(R u91 Z1388 91),Z2592,Z3811⟩,⟨⟨Z690,Z7007,Z690,Z690⟩,Z1642,(R u121 Z2932 121),Z5376⟩,⟨⟨Z898,Z7643,Z898,Z898⟩,(R (R Z2032 u38 38) u56 56),Z3219,(R (R Z5966 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6750 u4 4) u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1181,Z2439,Z3617⟩,⟨⟨(R u91 Z550 91),(R (R (R Z6837 u4 4) u68 68) u94 94),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1430 91),Z2646,Z3854⟩,⟨⟨Z728,Z7142,Z728,Z728⟩,(R Z1737 u38 38),(R u121 Z2976 121),Z5508⟩,⟨⟨Z934,(R Z7742 u104 104),Z934,Z934⟩,(R u108 Z2155 108),Z3268,(R (R (R Z5998 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z6769 u4 4) u68 68),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,Z1229,(R u108 Z2473 108),Z3666⟩,⟨⟨(R u108 Z607 108),(R (R Z6855 u4 4) u68 68),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1513,(R u37 Z2703 37),(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z764,(R Z7354 u104 104),Z764,Z764⟩,Z1824,(R Z3076 u44 44),(R (R Z5739 u56 56) u120 120)⟩,⟨⟨Z1019,(R Z7806 u104 104),Z1019,Z1019⟩,(R u108 Z2254 108),Z3321,(R Z6264 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6719 u4 4) u68 68),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1107,Z2341,Z3432⟩,⟨⟨(R u65 Z434 65),(R (R Z6792 u4 4) u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1356 u94 94),Z2563,Z3754⟩,⟨⟨Z678,(R (R Z6883 u4 4) u68 68),Z678,Z678⟩,(R u91 Z1598 91),(R Z2829 u56 56),(R (R Z5174 u56 56) u120 120)⟩,⟨⟨(R Z829 u72 72),Z7478,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z1959 37),Z3174,(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z6737 u4 4) u68 68) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1134,Z2404,Z3540⟩,⟨⟨Z506,(R (R Z6823 u4 4) u68 68),Z506,Z506⟩,(R u27 Z1401 27),Z2606,Z3817⟩,⟨⟨Z701,(R Z7012 u104 104),Z701,Z701⟩,Z1652,(R u121 Z2939 121),Z5432⟩,⟨⟨Z908,(R Z7661 u104 104),Z908,Z908⟩,(R (R Z2112 u97 97) u109 109),Z3245,(R (R Z5974 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6755 u4 4) u68 68),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u85 Z1186 85),Z2449,Z3635⟩,⟨⟨(R u91 Z558 91),(R (R Z6842 u4 4) u68 68),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1470,Z2655,Z3863⟩,⟨⟨Z749,(R Z7180 u104 104),Z749,Z749⟩,Z1786,(R u121 Z2980 121),Z5587⟩,⟨⟨(R u27 Z954 27),(R Z7770 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2159 108),(R Z3285 u56 56),(R (R Z6012 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R (R Z6774 u4 4) u68 68),(R u8 Z355 8),(R u8 Z355 8)⟩,(R (R Z1251 u72 72) u120 120),(R Z2485 u104 104),Z3690⟩,⟨⟨Z640,(R (R (R Z6860 u4 4) u68 68) u104 104),Z640,Z640⟩,Z1522,Z2758,Z4959⟩,⟨⟨Z770,(R Z7374 u104 104),Z770,Z770⟩,(R u108 Z1852 108),Z3096,(R (R Z5770 u56 56) u120 120)⟩,⟨⟨Z1030,(R Z7814 u104 104),Z1030,Z1030⟩,(R u108 Z2272 108),Z3341,(R Z6538 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1111,(R Z2351 u38 38),Z3439⟩,⟨⟨(R u65 Z450 65),(R (R Z6797 u4 4) u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1377 27),Z2580,Z3758⟩,⟨⟨Z682,(R Z6938 u104 104),Z682,Z682⟩,Z1622,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R Z5188 u56 56) u120 120)⟩,⟨⟨(R u65 Z859 65),(R Z7513 u94 94),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1969 37),Z3186,(R (R Z5870 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6742 u4 4) u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1155,(R (R Z2429 u103 103) u109 109),Z3593⟩,⟨⟨Z510,(R (R Z6827 u4 4) u68 68),Z510,Z510⟩,(R u91 Z1422 91),Z2627,Z3823⟩,⟨⟨Z708,Z7085,Z708,Z708⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z5452⟩,⟨⟨Z922,Z7673,Z922,Z922⟩,Z2126,Z3257,(R (R Z5983 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6760 u4 4) u68 68),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u85 Z1190 85),(R Z2458 u44 44),Z3642⟩,⟨⟨(R Z588 u44 44),(R (R Z6846 u4 4) u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1496 u94 94),Z2675,Z3875⟩,⟨⟨Z754,(R Z7266 u104 104),Z754,Z754⟩,(R (R Z1812 u97 97) u103 103),(R u57 (R u27 Z3015 27) 57),(R (R Z5639 u56 56) u120 120)⟩,⟨⟨(R u91 Z977 91),Z7784,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2193 u44 44),Z3297,(R (R Z6020 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R (R Z6778 u4 4) u68 68),(R u8 Z362 8),(R u8 Z362 8)⟩,(R u57 (R u27 Z1270 27) 57),(R u121 Z2529 121),Z3706⟩,⟨⟨Z647,(R (R Z6870 u4 4) u68 68),Z647,Z647⟩,Z1553,(R (R Z2774 u38 38) u56 56),(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z776,(R Z7426 u104 104),Z776,Z776⟩,(R u37 Z1879 37),Z3105,(R (R Z5779 u56 56) u120 120)⟩,⟨(R Z1039 u68 68),(R u37 Z2278 37),Z3376,Z6580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6624 u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u85 (R Z1089 u69 69) 85),(R u37 Z2290 37),Z3386⟩,⟨⟨(R u8 Z373 8),(R (R Z6784 u4 4) u68 68),(R u8 Z373 8),(R u8 Z373 8)⟩,Z1307,Z2551,Z3743⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6875 u4 4) u68 68),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u91 Z1585 91),Z2797,Z5101⟩,⟨⟨Z813,Z7458,Z813,Z813⟩,(R u102 (R u101 Z1936 101) 102),(R u121 Z3138 121),(R (R Z5819 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6729 u4 4) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1122 85),(R u102 Z2372 102),Z3449⟩,⟨⟨Z481,(R (R Z6803 u4 4) u68 68),Z481,Z481⟩,(R u91 Z1383 91),Z2586,Z3780⟩,⟨⟨Z687,(R Z6983 u94 94),Z687,Z687⟩,Z1631,(R u57 Z2929 57),(R (R Z5308 u56 56) u120 120)⟩,⟨⟨Z883,(R Z7542 u104 104),Z883,Z883⟩,(R u37 Z1974 37),(R Z3209 u94 94),(R (R Z5956 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6747 u4 4) u68 68),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1177 85),Z2435,Z3613⟩,⟨⟨(R u27 Z532 27),(R (R (R Z6833 u4 4) u68 68) u94 94),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u91 Z1427 91),Z2642,Z3837⟩,⟨⟨(R Z723 u94 94),Z7133,(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z1733 u38 38),(R u57 Z2953 57),(R (R Z5503 u56 56) u120 120)⟩,⟨⟨Z931,(R Z7702 u94 94),Z931,Z931⟩,(R u108 Z2144 108),Z3263,(R (R Z5994 u4 4) u68 68)⟩⟩,⟨⟨⟨Z326,(R (R Z6765 u4 4) u68 68),Z326,Z326⟩,Z1202,(R u108 Z2467 108),Z3661⟩,⟨⟨(R u108 Z598 108),(R (R Z6852 u4 4) u68 68),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1507,(R Z2696 u120 120),Z3891⟩,⟨⟨Z760,Z7333,Z760,Z760⟩,Z1818,Z3052,Z5711⟩,⟨⟨Z1002,Z7794,Z1002,Z1002⟩,(R u108 Z2203 108),(R Z3315 u120 120),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6715 u4 4) u68 68),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2335,Z3415⟩,⟨⟨(R u1 Z415 1),(R (R Z6789 u4 4) u68 68),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1353,Z2558,Z3749⟩,⟨⟨Z675,(R (R Z6880 u4 4) u68 68),Z675,Z675⟩,(R u91 Z1592 91),Z2817,Z5146⟩,⟨⟨Z826,(R Z7466 u104 104),Z826,Z826⟩,(R u102 (R u101 Z1940 101) 102),Z3168,(R (R Z5848 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6733 u4 4) u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1128 85),Z2389,Z3509⟩,⟨⟨Z486,(R (R Z6819 u4 4) u68 68),Z486,Z486⟩,(R u91 Z1393 91),Z2593,Z3813⟩,⟨⟨Z691,Z7008,Z691,Z691⟩,Z1649,(R u121 Z2933 121),(R (R Z5378 u56 56) u120 120)⟩,⟨⟨Z904,(R Z7644 u104 104),Z904,Z904⟩,(R u57 Z2070 57),Z3239,(R (R Z5968 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6752 u4 4) u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2443,Z3620⟩,⟨⟨(R u91 Z554 91),(R (R (R Z6838 u4 4) u68 68) u94 94),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1446,Z2647,Z3858⟩,⟨⟨Z731,(R Z7151 u104 104),Z731,Z731⟩,(R u102 Z1750 102),(R u121 Z2977 121),Z5545⟩,⟨⟨Z935,(R Z7743 u104 104),Z935,Z935⟩,(R u108 Z2156 108),Z3270,(R (R (R Z5999 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z6770 u4 4) u68 68),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,Z1232,(R u108 Z2474 108),Z3668⟩,⟨⟨(R u108 Z610 108),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1515,(R u37 Z2712 37),Z4363⟩,⟨⟨Z765,(R Z7362 u104 104),Z765,Z765⟩,Z1830,(R Z3077 u44 44),(R (R Z5747 u56 56) u120 120)⟩,⟨⟨Z1022,(R Z7807 u104 104),Z1022,Z1022⟩,(R u108 Z2257 108),Z3326,(R Z6318 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z6720 u4 4) u68 68) u94 94),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1108,Z2342,Z3433⟩,⟨⟨(R u65 Z437 65),(R (R Z6794 u4 4) u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1358 u94 94),Z2570,Z3755⟩,⟨⟨Z679,Z6892,Z679,Z679⟩,Z1606,(R Z2830 u56 56),Z5176⟩,⟨⟨Z830,Z7482,Z830,Z830⟩,(R u37 Z1960 37),Z3176,(R (R Z5858 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6738 u4 4) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1140,Z2406,Z3550⟩,⟨⟨Z507,(R (R Z6824 u4 4) u68 68),Z507,Z507⟩,(R u27 Z1402 27),Z2621,Z3818⟩,⟨⟨Z702,(R Z7013 u104 104),Z702,Z702⟩,(R Z1654 u94 94),(R u121 Z2940 121),Z5437⟩,⟨⟨Z909,(R Z7662 u104 104),Z909,Z909⟩,Z2117,Z3246,(R (R Z5976 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u85 Z1187 85),Z2450,Z3637⟩,⟨⟨Z560,(R (R Z6843 u4 4) u68 68),Z560,Z560⟩,(R Z1473 u21 21),Z2661,Z3864⟩,⟨⟨Z751,(R Z7207 u104 104),Z751,Z751⟩,Z1787,(R u121 Z2981 121),Z5596⟩,⟨⟨(R u91 Z967 91),(R Z7771 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2168,(R Z3288 u56 56),(R (R Z6017 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R (R Z6775 u4 4) u68 68),(R u8 Z356 8),(R u8 Z356 8)⟩,(R (R Z1252 u72 72) u120 120),(R u57 Z2493 57),Z3691⟩,⟨⟨Z642,(R (R (R Z6861 u4 4) u68 68) u104 104),Z642,Z642⟩,Z1524,Z2760,(R (R Z4962 u56 56) u120 120)⟩,⟨⟨Z771,(R Z7375 u104 104),Z771,Z771⟩,(R u108 Z1858 108),(R u108 Z3097 108),Z5774⟩,⟨⟨Z1033,(R Z7817 u104 104),Z1033,Z1033⟩,(R u108 Z2273 108),Z3372,(R Z6570 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6725 u4 4) u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1112,Z2352,Z3441⟩,⟨⟨Z455,(R (R (R Z6798 u4 4) u68 68) u104 104),Z455,Z455⟩,(R u91 Z1379 91),Z2581,Z3760⟩,⟨⟨Z683,Z6943,Z683,Z683⟩,Z1624,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R Z5189 u56 56) u120 120)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7523 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1970 37),Z3201,(R (R Z5871 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6743 u4 4) u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1158,(R (R Z2430 u103 103) u109 109),Z3598⟩,⟨⟨Z511,(R (R Z6828 u4 4) u68 68),Z511,Z511⟩,(R u91 Z1423 91),Z2630,Z3824⟩,⟨⟨Z710,Z7091,Z710,Z710⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z5462⟩,⟨⟨Z924,Z7680,Z924,Z924⟩,Z2134,Z3258,(R (R Z5984 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6761 u4 4) u68 68),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1193,(R Z2460 u44 44),Z3644⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z6847 u4 4) u68 68),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,Z1501,Z2677,Z3881⟩,⟨⟨Z755,(R Z7267 u104 104),Z755,Z755⟩,(R (R Z1813 u97 97) u103 103),(R u121 (R u91 Z3029 91) 121),(R (R Z5649 u56 56) u120 120)⟩,⟨⟨(R u91 Z979 91),Z7785,(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2194 u44 44),Z3303,(R (R Z6022 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z6779 u4 4) u68 68),(R u8 Z363 8),(R u8 Z363 8)⟩,(R u121 (R u91 Z1284 91) 121),(R (R Z2537 u97 97) u117 117),Z3707⟩,⟨⟨Z656,(R (R Z6871 u4 4) u68 68),Z656,Z656⟩,(R u27 Z1558 27),(R (R Z2776 u38 38) u56 56),Z5082⟩,⟨⟨Z777,(R Z7435 u94 94),Z777,Z777⟩,(R u37 Z1880 37),(R u57 Z3110 57),(R (R Z5783 u56 56) u120 120)⟩,⟨(R Z1040 u68 68),(R u37 Z2281 37),Z3378,Z6590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6628 u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u37 Z2291 37),Z3390⟩,⟨⟨Z406,(R (R (R Z6785 u4 4) u68 68) u104 104),Z406,Z406⟩,Z1324,Z2553,Z3745⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6876 u4 4) u68 68),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u91 Z1586 91),(R u102 Z2798 102),Z5116⟩,⟨⟨Z819,(R Z7462 u104 104),Z819,Z819⟩,(R u102 (R u101 Z1937 101) 102),(R u121 Z3144 121),(R (R Z5839 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6730 u4 4) u68 68),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u85 Z1124 85),(R Z2378 u109 109),Z3467⟩,⟨⟨Z482,(R (R Z6804 u4 4) u68 68),Z482,Z482⟩,(R u91 Z1385 91),Z2588,Z3799⟩,⟨⟨Z688,Z7004,Z688,Z688⟩,Z1640,(R u121 Z2930 121),Z5321⟩,⟨⟨Z892,(R Z7544 u104 104),Z892,Z892⟩,(R u8 Z2020 8),(R Z3210 u94 94),(R (R Z5958 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6748 u4 4) u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1178 85),Z2437,Z3614⟩,⟨⟨(R u91 Z544 91),(R (R (R Z6834 u4 4) u68 68) u94 94),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1428 91),Z2644,Z3839⟩,⟨⟨Z724,Z7134,Z724,Z724⟩,(R Z1734 u38 38),(R u121 Z2973 121),(R (R Z5504 u56 56) u120 120)⟩,⟨⟨Z932,(R Z7703 u94 94),Z932,Z932⟩,(R u108 Z2145 108),Z3264,(R (R Z5996 u4 4) u68 68)⟩⟩,⟨⟨⟨Z343,(R (R Z6767 u4 4) u68 68),Z343,Z343⟩,(R u8 Z1204 8),(R u108 Z2468 108),Z3663⟩,⟨⟨Z603,(R (R Z6853 u4 4) u68 68),Z603,Z603⟩,Z1509,(R Z2698 u120 120),Z4247⟩,⟨⟨Z761,(R Z7335 u104 104),Z761,Z761⟩,Z1819,(R Z3073 u44 44),(R (R Z5734 u56 56) u120 120)⟩,⟨⟨(R Z1014 u4 4),Z7795,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u108 Z2205 108),(R Z3316 u120 120),(R Z6202 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6716 u4 4) u68 68),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1095,Z2336,Z3417⟩,⟨⟨(R u1 Z417 1),(R (R Z6790 u4 4) u68 68),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1354 u94 94),Z2559,Z3750⟩,⟨⟨Z676,(R (R Z6881 u4 4) u68 68),Z676,Z676⟩,(R u91 Z1596 91),Z2819,Z5147⟩,⟨⟨(R Z827 u72 72),(R Z7467 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u102 (R u101 Z1941 101) 102),Z3172,(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6734 u4 4) u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1131 85),Z2392,Z3512⟩,⟨⟨Z496,(R (R Z6820 u4 4) u68 68),Z496,Z496⟩,(R u27 Z1395 27),Z2594,Z3814⟩,⟨⟨Z698,(R Z7010 u104 104),Z698,Z698⟩,Z1650,(R u121 Z2934 121),(R (R Z5404 u56 56) u120 120)⟩,⟨⟨Z905,Z7650,Z905,Z905⟩,Z2086,Z3240,(R (R Z5970 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z6753 u4 4) u68 68) u94 94),(R Z139 u68 68),(R Z139 u68 68)⟩,Z1183,Z2444,Z3632⟩,⟨⟨(R u91 Z555 91),(R (R Z6839 u4 4) u68 68),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1447,Z2649,Z3860⟩,⟨⟨Z733,Z7165,Z733,Z733⟩,(R Z1762 u97 97),(R u121 Z2978 121),(R (R Z5568 u56 56) u120 120)⟩,⟨⟨(R u27 Z941 27),(R Z7744 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2157 108),Z3271,(R (R (R Z6000 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z6771 u4 4) u68 68) u104 104),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R Z1248 u72 72),Z2477,Z3670⟩,⟨⟨Z618,(R (R (R Z6858 u4 4) u68 68) u104 104),Z618,Z618⟩,Z1517,(R u37 Z2714 37),Z4914⟩,⟨⟨Z766,Z7365,Z766,Z766⟩,(R u108 Z1846 108),(R u108 Z3092 108),(R (R Z5748 u56 56) u120 120)⟩,⟨⟨Z1026,(R Z7810 u104 104),Z1026,Z1026⟩,(R u108 Z2270 108),Z3331,(R Z6370 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6721 u4 4) u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1109,Z2345,Z3436⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6795 u4 4) u68 68) u94 94),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1363 27),Z2571,Z3756⟩,⟨⟨Z680,(R Z6909 u104 104),Z680,Z680⟩,Z1620,(R Z2831 u56 56),Z5181⟩,⟨⟨(R u1 Z833 1),(R Z7504 u104 104),(R u1 Z833 1),(R u1 Z833 1)⟩,(R u37 Z1961 37),Z3177,(R (R Z5863 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6739 u4 4) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1147 u94 94),Z2407,Z3574⟩,⟨⟨Z508,(R (R Z6825 u4 4) u68 68),Z508,Z508⟩,(R u27 Z1404 27),Z2623,Z3820⟩,⟨⟨Z704,(R Z7015 u104 104),Z704,Z704⟩,(R Z1656 u94 94),(R u121 Z2941 121),Z5441⟩,⟨⟨Z913,(R Z7664 u104 104),Z913,Z913⟩,Z2122,Z3247,(R (R Z5981 u4 4) u68 68)⟩⟩,⟨⟨⟨Z247,(R (R Z6758 u4 4) u68 68),Z247,Z247⟩,(R u85 Z1188 85),Z2451,Z3639⟩,⟨⟨Z565,(R (R Z6844 u4 4) u68 68),Z565,Z565⟩,(R u85 Z1487 85),(R Z2668 u56 56),Z3866⟩,⟨⟨Z752,(R Z7230 u104 104),Z752,Z752⟩,Z1788,(R u121 Z2982 121),Z5606⟩,⟨⟨(R u91 Z971 91),(R Z7774 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2170,Z3291,(R (R Z6018 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R (R Z6776 u4 4) u68 68),(R u8 Z357 8),(R u8 Z357 8)⟩,(R (R Z1253 u72 72) u120 120),Z2511,Z3692⟩,⟨⟨Z643,(R (R (R Z6862 u4 4) u68 68) u104 104),Z643,Z643⟩,Z1525,Z2762,Z4964⟩,⟨⟨Z773,(R Z7376 u104 104),Z773,Z773⟩,(R (R Z1867 u68 68) u104 104),(R u108 Z3098 108),(R (R Z5775 u56 56) u120 120)⟩,⟨⟨(R Z1036 u68 68),Z7836,(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u108 Z2274 108),Z3373,(R Z6572 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6726 u4 4) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1113,(R Z2353 u38 38),Z3443⟩,⟨⟨Z459,(R (R Z6800 u4 4) u68 68),Z459,Z459⟩,(R u91 Z1380 91),Z2582,Z3764⟩,⟨⟨Z684,Z6944,Z684,Z684⟩,Z1625,(R (R (R Z2856 u103 103) u117 117) u120 120),Z5192⟩,⟨⟨(R u65 Z866 65),Z7536,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1971 37),(R Z3206 u94 94),(R (R Z5953 u4 4) u68 68)⟩⟩,⟨⟨⟨Z88,(R (R Z6744 u4 4) u68 68),Z88,Z88⟩,Z1173,(R (R Z2432 u103 103) u109 109),Z3602⟩,⟨⟨(R u27 Z518 27),(R (R (R Z6829 u4 4) u68 68) u94 94),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1424 91),Z2632,Z3830⟩,⟨⟨(R Z718 u94 94),Z7092,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2945 121),(R (R Z5469 u56 56) u120 120)⟩,⟨⟨Z925,(R (R Z7697 u94 94) u104 104),Z925,Z925⟩,Z2135,Z3259,(R (R (R Z5986 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨Z300,(R (R Z6762 u4 4) u68 68),Z300,Z300⟩,Z1194,(R u108 Z2462 108),Z3645⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R (R Z6848 u4 4) u68 68) u104 104),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,Z1502,Z2688,Z3887⟩,⟨⟨Z757,(R Z7270 u104 104),Z757,Z757⟩,(R (R Z1814 u97 97) u103 103),(R u121 (R u91 Z3038 91) 121),Z5661⟩,⟨⟨(R u91 Z980 91),Z7786,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2197 108),(R Z3311 u120 120),(R Z6070 u104 104)⟩⟩,⟨⟨⟨(R u8 Z367 8),(R (R Z6781 u4 4) u68 68),(R u8 Z367 8),(R u8 Z367 8)⟩,(R u121 (R u91 Z1293 91) 121),Z2541,Z3716⟩,⟨⟨(R Z665 u69 69),(R (R Z6872 u4 4) u68 68),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1565 27),(R (R Z2777 u38 38) u56 56),Z5089⟩,⟨⟨(R u8 Z785 8),(R Z7445 u104 104),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u37 Z1881 37),(R u57 Z3111 57),(R (R Z5784 u56 56) u120 120)⟩,⟨(R Z1041 u68 68),(R u37 Z2284 37),Z3380,Z6592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6713 u4 4) u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2329,Z3410⟩,⟨⟨(R u1 Z408 1),(R (R Z6787 u4 4) u68 68),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1347,Z2554,Z3746⟩,⟨⟨Z671,(R (R Z6877 u4 4) u68 68),Z671,Z671⟩,(R u91 Z1590 91),(R (R Z2801 u117 117) u120 120),Z5120⟩,⟨⟨(R Z824 u72 72),(R Z7463 u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u102 (R u101 Z1938 101) 102),Z3158,(R (R Z5843 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6731 u4 4) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1125 85),Z2382,Z3491⟩,⟨⟨Z484,(R (R Z6805 u4 4) u68 68),Z484,Z484⟩,(R u91 Z1387 91),Z2590,Z3810⟩,⟨⟨Z689,Z7006,Z689,Z689⟩,Z1641,(R u121 Z2931 121),(R (R Z5323 u56 56) u120 120)⟩,⟨⟨Z896,Z7562,Z896,Z896⟩,(R u8 Z2029 8),Z3211,(R (R Z5960 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6749 u4 4) u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,Z2438,Z3616⟩,⟨⟨(R u91 Z548 91),(R (R (R Z6836 u4 4) u68 68) u94 94),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1429 91),Z2645,Z3841⟩,⟨⟨Z726,Z7139,Z726,Z726⟩,(R Z1735 u38 38),(R u121 Z2974 121),(R (R Z5505 u56 56) u120 120)⟩,⟨⟨Z933,(R Z7704 u94 94),Z933,Z933⟩,(R u108 Z2147 108),Z3265,(R (R (R Z5997 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z6768 u4 4) u68 68) u94 94),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R Z1223 u56 56),Z2471,Z3665⟩,⟨⟨(R u108 Z604 108),(R (R Z6854 u4 4) u68 68),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1511,(R Z2699 u120 120),Z4319⟩,⟨⟨Z763,Z7338,Z763,Z763⟩,Z1821,(R Z3075 u44 44),Z5736⟩,⟨⟨Z1016,(R Z7803 u104 104),Z1016,Z1016⟩,Z2222,Z3317,(R Z6262 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6717 u4 4) u68 68),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1106,Z2339,Z3420⟩,⟨⟨Z429,(R (R Z6791 u4 4) u68 68),Z429,Z429⟩,(R Z1355 u94 94),Z2560,Z3752⟩,⟨⟨Z677,(R (R Z6882 u4 4) u68 68),Z677,Z677⟩,(R u91 Z1597 91),(R Z2827 u56 56),(R (R Z5161 u56 56) u120 120)⟩,⟨⟨(R Z828 u72 72),Z7474,(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R u102 Z1957 102) u104 104),Z3173,(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6736 u4 4) u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1133,Z2403,Z3536⟩,⟨⟨Z501,(R (R (R Z6821 u4 4) u68 68) u104 104),Z501,Z501⟩,(R u27 Z1399 27),Z2600,Z3816⟩,⟨⟨Z699,(R Z7011 u104 104),Z699,Z699⟩,Z1651,(R u121 Z2935 121),Z5431⟩,⟨⟨Z906,(R Z7652 u104 104),Z906,Z906⟩,(R u121 Z2093 121),Z3241,(R (R Z5972 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6754 u4 4) u68 68),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1184,Z2445,Z3633⟩,⟨⟨(R u91 Z557 91),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1469 u21 21),Z2650,Z3861⟩,⟨⟨Z739,Z7167,Z739,Z739⟩,Z1765,(R u121 Z2979 121),(R (R Z5582 u56 56) u120 120)⟩,⟨⟨(R u27 Z945 27),(R Z7747 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2158 108),Z3277,(R (R Z6010 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6773 u4 4) u68 68),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R (R Z1250 u72 72) u120 120),(R u108 Z2480 108),Z3689⟩,⟨⟨Z639,(R (R (R Z6859 u4 4) u68 68) u104 104),Z639,Z639⟩,Z1518,Z2753,(R (R Z4948 u56 56) u120 120)⟩,⟨⟨Z768,(R Z7371 u104 104),Z768,Z768⟩,Z1847,(R u108 Z3095 108),(R (R Z5749 u56 56) u120 120)⟩,⟨⟨Z1028,(R Z7811 u104 104),Z1028,Z1028⟩,(R u108 Z2271 108),Z3337,(R Z6372 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6722 u4 4) u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1110,(R Z2350 u38 38),Z3437⟩,⟨⟨(R u65 Z443 65),(R (R Z6796 u4 4) u68 68),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1365 27),Z2574,Z3757⟩,⟨⟨Z681,(R Z6924 u104 104),Z681,Z681⟩,Z1621,Z2850,(R (R Z5187 u56 56) u120 120)⟩,⟨⟨(R u1 Z840 1),(R Z7512 u94 94),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u37 Z1962 37),Z3178,(R (R Z5869 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1148,Z2418,Z3591⟩,⟨⟨Z509,(R (R Z6826 u4 4) u68 68),Z509,Z509⟩,(R u91 Z1421 91),Z2626,Z3822⟩,⟨⟨Z706,(R Z7074 u104 104),Z706,Z706⟩,(R Z1658 u94 94),(R u121 Z2942 121),Z5443⟩,⟨⟨Z920,(R Z7665 u104 104),Z920,Z920⟩,Z2124,Z3251,(R (R Z5982 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z6759 u4 4) u68 68),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u85 Z1189 85),Z2455,Z3641⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z6845 u4 4) u68 68),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R u85 Z1493 85),(R Z2670 u56 56),Z3868⟩,⟨⟨Z753,(R Z7249 u104 104),Z753,Z753⟩,Z1791,(R u57 (R u27 Z3003 27) 57),Z5611⟩,⟨⟨(R u91 Z973 91),Z7782,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2181,Z3294,(R (R Z6019 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z361 8),(R (R Z6777 u4 4) u68 68),(R u8 Z361 8),(R u8 Z361 8)⟩,(R u57 (R u27 Z1267 27) 57),(R u121 Z2516 121),Z3694⟩,⟨⟨Z644,(R (R Z6869 u4 4) u68 68),Z644,Z644⟩,Z1526,Z2771,(R (R Z5038 u56 56) u120 120)⟩,⟨⟨Z775,(R Z7403 u104 104),Z775,Z775⟩,(R u37 Z1878 37),Z3100,Z5776⟩,⟨(R Z1038 u68 68),(R u108 Z2275 108),Z3375,Z6578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6727 u4 4) u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1114,(R Z2354 u38 38),Z3445⟩,⟨⟨Z478,(R (R Z6801 u4 4) u68 68),Z478,Z478⟩,(R u91 Z1381 91),Z2583,Z3774⟩,⟨⟨Z685,(R Z6948 u94 94),Z685,Z685⟩,Z1626,(R (R Z2857 u103 103) u120 120),Z5216⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7540 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1972 37),(R Z3207 u94 94),(R (R Z5954 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6745 u4 4) u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1175 85),(R Z2433 u103 103),Z3603⟩,⟨⟨(R u27 Z528 27),(R (R (R Z6830 u4 4) u68 68) u94 94),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u91 Z1425 91),Z2639,Z3833⟩,⟨⟨(R Z721 u94 94),(R Z7119 u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,Z1712,(R u57 Z2949 57),(R (R Z5490 u56 56) u120 120)⟩,⟨⟨Z927,(R Z7699 u94 94),Z927,Z927⟩,Z2137,Z3260,(R (R Z5990 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R (R Z6763 u4 4) u68 68),(R u8 Z305 8),(R u8 Z305 8)⟩,Z1199,Z2464,Z3649⟩,⟨⟨Z592,(R (R Z6850 u4 4) u68 68),Z592,Z592⟩,Z1504,(R Z2694 u120 120),Z3888⟩,⟨⟨Z758,(R Z7299 u104 104),Z758,Z758⟩,(R Z1815 u97 97),(R u121 (R u91 Z3040 91) 121),(R (R Z5689 u56 56) u120 120)⟩,⟨⟨Z985,Z7788,Z985,Z985⟩,(R u108 Z2198 108),Z3313,Z6100⟩⟩,⟨⟨⟨(R u8 Z368 8),(R (R (R Z6782 u4 4) u68 68) u94 94),(R u8 Z368 8),(R u8 Z368 8)⟩,(R u121 (R u91 Z1295 91) 121),Z2547,Z3718⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6873 u4 4) u68 68),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u91 Z1580 91),(R Z2778 u38 38),Z5095⟩,⟨⟨(R u8 Z797 8),(R Z7453 u104 104),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u37 Z1885 37),(R u57 Z3112 57),(R (R Z5785 u56 56) u120 120)⟩,⟨(R u85 Z1069 85),(R u37 Z2285 37),Z3382,(R Z6606 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22174 ok22174)
