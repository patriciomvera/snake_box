import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s16893 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1152998479011381260) (lf 155653) (lf 155653)) (lf 3557072917) (lf 7047258185) (lf 8265042150715703230492)) (node (node (lf 83418980840616371454885892) (lf 999883785980477466) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 17114325151) (lf 16712114405) (lf 9372063005305799114848)) (node (lf 990879889489035404) (lf 794705) (lf 3326211) (lf 96766955749396)) (node (lf 1044936279962468516) (lf 12913288357932669026334) (lf 3211609) (lf 13288210502))) (node (node (node (lf 4630618117) (lf 8560081961807954444302) (lf 4630618117) (lf 4630618117)) (lf 1564823) (lf 7315742821) (lf 7084360466799689891884)) (node (node (lf 87971199107220) (lf 9445723845626832846880) (lf 87971199107220) (lf 87971199107220)) (lf 55531042054213) (lf 70926621024345) (lf 2023504)) (node (lf 8191210140627843104910) (lf 52232775721031) (lf 3162395) (lf 10335420442)) (node (lf 3288703013) (lf 70925010313297) (lf 3285391) (lf 15570108504))) (node (node (node (lf 3020136461) (lf 8781370836397368541204) (lf 3020136461) (lf 3020136461)) (lf 1531963) (lf 139654017630382) (lf 9371954890327439704108)) (node (node (lf 18143888236557) (lf 8560181059691454447664) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852103) (lf 139105067180253) (lf 84671790792716)) (node (lf 15235063971) (lf 66526963769417) (lf 3260715) (lf 127554087092256)) (node (lf 7449468967) (lf 1876069) (lf 7822320290746845429784) (lf 140753461313646))) (node (node (node (lf 5436219407) (lf 1062930883168305172) (lf 5436219407) (lf 5436219407)) (lf 8389140533) (lf 8657707057) (lf 9371954901322555981888)) (node (node (lf 51129237020685) (lf 1153030364848586822) (lf 51129237020685) (lf 51129237020685)) (lf 6241787981) (lf 2105473) (lf 87970459942926)) (node (lf 3154452519) (lf 105181121531399715726917660) (lf 3227973) (lf 11811815472)) (node (lf 4362477609) (lf 1892455) (lf 7379472334386467536924) (lf 8781370831999322030092)))) (node (node (node (node (lf 548883) (lf 9445732841830971326476) (lf 548883) (lf 548883)) (lf 1098979476296319124) (lf 7047028777) (lf 6862963501421172195358)) (node (node (lf 7822230220957885309074) (lf 9445777885523826507802) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8657575969) (lf 16980549845) (lf 12013649934)) (node (lf 52229017165839) (lf 117661972979858) (lf 3260685) (lf 9932832788)) (node (lf 1342130966965370924) (lf 1843297) (lf 3277149) (lf 127556637229126))) (node (node (node (lf 10000375941) (lf 891790797451083790) (lf 10000375941) (lf 10000375941)) (lf 1515577) (lf 138554371768492) (lf 9150395803058917769260)) (node (node (lf 10404224882845128286226) (lf 8117360116132747804708) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 97926681115943859833552900) (lf 9445854497302812360888) (lf 15570722920)) (node (lf 35736342749209) (lf 1108007568553951382) (lf 3293467) (lf 127553684439066)) (node (lf 7315234853) (lf 70925010214945) (lf 3252619) (lf 127558113624156))) (node (node (node (lf 11543879812) (lf 792714903646765076) (lf 11543879812) (lf 11543879812)) (lf 137451705688242) (lf 7449976881) (lf 9371810779537410097204)) (node (node (lf 1946378261) (lf 1071953475720052784) (lf 1946378261) (lf 1946378261)) (lf 57730333745221) (lf 1153060609606975708) (lf 9395798028)) (node (lf 88253503491431971867082756) (lf 103972048137830297584173128) (lf 3178813) (lf 96768029491236)) (node (lf 97318524477583) (lf 57731139018789) (lf 9150485864056349065240) (lf 8559928838321111941132))) (node (node (node (lf 5436219425) (lf 6493992588950267789338) (lf 5436219425) (lf 5436219425)) (lf 11658630516849915559964) (lf 2007267) (lf 9298113886230101524552)) (node (node (lf 88521223397517) (lf 129749620555856) (lf 88521223397517) (lf 88521223397517)) (lf 7315497029) (lf 8658034785) (lf 108861181181966)) (node (lf 15503515811) (lf 139103322218653) (lf 3162439) (lf 127555160834096)) (node (lf 864788446912544936) (lf 9076870068535266394310) (lf 7084360458003596869660) (lf 8781442889593360089100)))) (node (node (node (node (lf 1204357) (lf 8559955861018387841038) (lf 1204357) (lf 1204357)) (lf 1564857) (lf 1117020816129425576) (lf 7822320299542938452008)) (node (node (lf 1677910023) (lf 891800692518862880) (lf 1677910023) (lf 1677910023)) (lf 106115288670369) (lf 16443416757) (lf 9933086740)) (node (lf 105014166282395) (lf 48933972254741) (lf 3211535) (lf 129752305074196)) (node (lf 401453) (lf 53332690051105) (lf 3211615) (lf 14764703824))) (node (node (node (lf 1543626759) (lf 1152999578523009038) (lf 1543626759) (lf 1543626759)) (lf 12953526453) (lf 7449960551) (lf 7822320301741961707564)) (node (node (lf 10404369013426501148690) (lf 990882084149657636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12027736542807803314182) (lf 17114833147) (lf 135799081926668)) (node (lf 123708011454617) (lf 66526426882133) (lf 3260709) (lf 90170691190816)) (node (lf 130304007577741) (lf 141302345474209) (lf 3359103) (lf 127558247841886))) (node (node (node (lf 3154370575) (lf 81369229721620) (lf 3154370575) (lf 3154370575)) (lf 4362559517) (lf 8657952817) (lf 9371954894725486215220)) (node (node (lf 6241361947) (lf 1044943972181000260) (lf 6241361947) (lf 6241361947)) (lf 15570903238) (lf 141304358887647) (lf 120955675049996)) (node (lf 125905424130181) (lf 6241869851) (lf 3326269) (lf 11006574628)) (node (lf 131403519221903) (lf 130307497681061) (lf 9150548914451132366872) (lf 8559955859918876213260))) (node (node (node (lf 10403111059) (lf 8117360110635189665818) (lf 10403111059) (lf 10403111059)) (lf 8523358271) (lf 2023603) (lf 8486466154184659615816)) (node (node (lf 121506572230797) (lf 1153042459476590672) (lf 121506572230797) (lf 121506572230797)) (lf 1827015) (lf 141304224751841) (lf 122055320911886)) (node (lf 1384489) (lf 1135030266232471708) (lf 3162443) (lf 13288128580)) (node (lf 105564995944616) (lf 9076870067985174806694) (lf 9297969746852769595420) (lf 891789697402585100)))) (node (node (node (node (lf 89070240841860) (lf 738668409583337486) (lf 89070240841860) (lf 89070240841860)) (lf 1564851) (lf 7449976939) (lf 9150485872852442087464)) (node (node (lf 48930482233365) (lf 1071944679627030560) (lf 48930482233365) (lf 48930482233365)) (lf 1153027620231053472) (lf 2089207) (lf 12013928496)) (node (lf 87421577519247) (lf 120960574963860) (lf 3277077) (lf 90170288537626)) (node (lf 7315234853) (lf 53332689952801) (lf 3178861) (lf 15972810832))) (node (node (node (lf 11208351879) (lf 6493947549655459119124) (lf 11208351879) (lf 11208351879)) (lf 16711688377) (lf 7449927727) (lf 8486403088396713525292)) (node (node (lf 102265051635858) (lf 990888681219326000) (lf 102265051635858) (lf 102265051635858)) (lf 1646665) (lf 8658067565) (lf 127555362160720)) (node (lf 1008911880453062808) (lf 66526426882121) (lf 3457321) (lf 10738073632)) (node (lf 1433647) (lf 140752589668512) (lf 7822194189957278826520) (lf 129757942218856))) (node (node (node (lf 3288457229) (lf 81369766690836) (lf 3288457229) (lf 3288457229)) (lf 8389091381) (lf 8657936465) (lf 7822320312737077985344)) (node (node (lf 2214830093) (lf 129749620490308) (lf 2214830093) (lf 2214830093)) (lf 876611) (lf 9445881521099734106302) (lf 130851279847436)) (node (lf 8412490009117514285188) (lf 1810525) (lf 3522881) (lf 129753378816036)) (node (lf 1450033) (lf 134706081079461) (lf 9150341751067296202780) (lf 9445426597056309575692))) (node (node (node (lf 46732801187861) (lf 84667764604954) (lf 46732801187861) (lf 46732801187861)) (lf 12819325087) (lf 1859763) (lf 9150611991234194735176)) (node (node (lf 121506572181645) (lf 1153049056546455632) (lf 121506572181645) (lf 121506572181645)) (lf 1826959) (lf 1157563659344150720) (lf 140747018862606)) (node (lf 101716705222821) (lf 69825364451415) (lf 3293515) (lf 14898937924)) (node (lf 1532083) (lf 8121032807) (lf 9297996768450533867548) (lf 990868890010124300))))) (node (node (node (node (node (lf 155655) (lf 999876089399148556) (lf 155655) (lf 155655)) (lf 101716973625493) (lf 7047258153) (lf 9150485866255372320796)) (node (node (lf 83418980840616371656237060) (lf 1044919782925271066) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 9371810785588751483038) (lf 16712114389) (lf 9372081019704308629600)) (node (lf 1302559) (lf 14430150867) (lf 3547567) (lf 9932668948)) (node (lf 1044936280432255140) (lf 17114603743) (lf 3277145) (lf 13288276038))) (node (node (node (lf 2483200005) (lf 78070694838286) (lf 2483200005) (lf 2483200005)) (lf 2023615) (lf 110016824868412175078228012) (lf 7379508371979579588652)) (node (node (lf 101165338640532) (lf 9445732852826087604256) (lf 101165338640532) (lf 101165338640532)) (lf 97926681115943860034904130) (lf 141303956283625) (lf 1466456)) (node (lf 8191210140627843072142) (lf 103367511432038939215151126) (lf 3195163) (lf 10335485978)) (node (lf 59926672416805) (lf 53332555735073) (lf 3482023) (lf 15838576728))) (node (node (node (lf 9887797121271134789636) (lf 6493992585651732906004) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 516155) (lf 7449976937) (lf 9371954891426951331886)) (node (node (lf 2214830107) (lf 990888681219424304) (lf 2214830107) (lf 2214830107)) (lf 57729796874311) (lf 141304224719069) (lf 87970325725196)) (node (lf 1351717) (lf 53332287234073) (lf 3309867) (lf 129753110380576)) (node (lf 4228243471) (lf 55531981545509) (lf 7896107267041817853976) (lf 7305550241306580729868))) (node (node (node (lf 3288604685) (lf 1071938082557263892) (lf 3288604685) (lf 3288604685)) (lf 4362444829) (lf 13577299093589848621104) (lf 9372062987713613070400)) (node (node (lf 6241361941) (lf 9445777909713082318918) (lf 6241361941) (lf 6241361941)) (lf 7315529805) (lf 8658083961) (lf 90169483231246)) (node (lf 2751782919) (lf 105181121517887267174711324) (lf 3260741) (lf 11811881008)) (node (lf 97318524526761) (lf 61029942616135) (lf 9297933718055750565916) (lf 738667310071709708)))) (node (node (node (node (lf 548899) (lf 9445804899425009385484) (lf 548899) (lf 548899)) (lf 1098977826827436180) (lf 128108608659625) (lf 7379535385880762466334)) (node (node (lf 7822230218758660702340) (lf 738678305187987488) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 96718788228421268019740704) (lf 16980549813) (lf 16577052686)) (node (lf 52228882915343) (lf 1744981) (lf 3293453) (lf 120956211920916)) (node (lf 1342130966965354530) (lf 53332690051161) (lf 3293533) (lf 129755660517446))) (node (node (node (lf 11074117765) (lf 9445624756539425865742) (lf 11074117765) (lf 11074117765)) (lf 4362543145) (lf 15906668716) (lf 7084387488397454164012)) (node (node (lf 10404368998033204142098) (lf 8781442902787499622436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630279) (lf 1153058410315284664) (lf 16577790056)) (node (lf 4362346527) (lf 1108003719927611542) (lf 3326235) (lf 129752707727386)) (node (lf 59926403915789) (lf 141302345490653) (lf 3449251) (lf 129757136912476))) (node (node (node (lf 11544002701) (lf 8117360107336654782484) (lf 11544002701) (lf 11544002701)) (lf 137451504287898) (lf 8657952873) (lf 7822320306140008218676)) (node (node (lf 51129237069845) (lf 1071953475720118320) (lf 51129237069845) (lf 51129237069845)) (lf 57730333810761) (lf 2089087) (lf 108861046964236)) (node (lf 88255274378863047984037892) (lf 103971162662587912732344344) (lf 3244349) (lf 11006410788)) (node (lf 131403519221927) (lf 59930162274341) (lf 9298059816646293913624) (lf 5903624713299868942348))) (node (node (node (lf 1812111379) (lf 738675006653104154) (lf 1812111379) (lf 1812111379)) (lf 11658900736126495326236) (lf 2007251) (lf 9371900862525073948744)) (node (node (lf 121506840682651) (lf 999920069864292432) (lf 121506840682651) (lf 121506840682651)) (lf 5167947789) (lf 8658034753) (lf 9530114062)) (node (lf 15503581351) (lf 139103053717661) (lf 3211591) (lf 129754184122416)) (node (lf 97318457409704) (lf 9076870068535266394278) (lf 7379508363183486566428) (lf 76971183210508)))) (node (node (node (node (lf 1335429) (lf 8707529813608332689422) (lf 1335429) (lf 1335429)) (lf 1515687) (lf 1049465172316979368) (lf 8265042157312772997160)) (node (node (lf 14429642899) (lf 87966836457504) (lf 14429642899) (lf 14429642899)) (lf 141300197695649) (lf 1040503) (lf 12013748250)) (node (lf 122606352326811) (lf 51132995510293) (lf 3326223) (lf 130851816718356)) (node (lf 7315267629) (lf 53332690018385) (lf 3277151) (lf 14898937936))) (node (node (node (lf 2617368583) (lf 1044913185855569934) (lf 2617368583) (lf 2617368583)) (lf 12416622761) (lf 8523735147) (lf 7896107278036934131756)) (node (node (lf 837756402579759250) (lf 999889283538616356) (lf 837756402579759250) (lf 837756402579759250)) (lf 15503794375) (lf 16980598971) (lf 98416626106394)) (node (lf 1008894837821505688) (lf 53332287348809) (lf 3309861) (lf 96767761055776)) (node (lf 130303739076749) (lf 140752589668572) (lf 3383707) (lf 129757271130206))) (node (node (node (lf 1215997190170861574) (lf 81369766592532) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 8389140539) (lf 7449747505) (lf 7822320309438543102010)) (node (node (lf 18143888187405) (lf 5906235460) (lf 18143888187405) (lf 18143888187405)) (lf 1900745) (lf 141304358756543) (lf 122055186694156)) (node (lf 125906229436549) (lf 6376087579) (lf 3350935) (lf 120957285662756)) (node (lf 1071953480082833550) (lf 134706081112293) (lf 9150593950447406153752) (lf 693631313797922828))) (node (node (node (lf 14161240211) (lf 8191147086930162090010) (lf 14161240211) (lf 14161240211)) (lf 12953575599) (lf 2056419) (lf 9150548940839411433544)) (node (node (lf 88521223348365) (lf 1044957166320730192) (lf 88521223348365) (lf 88521223348365)) (lf 1958087) (lf 141304224751809) (lf 127552879132686)) (node (lf 57727649128485) (lf 138553499295900) (lf 3195211) (lf 655428)) (node (lf 434227) (lf 1908841) (lf 9371756723147742019612) (lf 8560181039900245147660)))) (node (node (node (node (lf 1089541) (lf 7305703364793423233038) (lf 1089541) (lf 1089541)) (lf 1466535) (lf 893035) (lf 9150611973642008690728)) (node (node (lf 10330573028833030774806) (lf 1153009474127659040) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1153027619828400288) (lf 2023655) (lf 1466436)) (node (lf 105014032031887) (lf 134154714497172) (lf 3293461) (lf 96767358402586)) (node (lf 368653) (lf 70925010329633) (lf 3244397) (lf 17180917840))) (node (node (node (lf 13355901063) (lf 693635711844433940) (lf 13355901063) (lf 13355901063)) (lf 12416524441) (lf 8523735087) (lf 9150485875051465343020)) (node (node (lf 102265185853586) (lf 1044931877553078320) (lf 102265185853586) (lf 102265185853586)) (lf 44535120453701) (lf 8658067549) (lf 135805256138832)) (node (lf 1335331) (lf 48934106505241) (lf 3162411) (lf 10738139168)) (node (lf 3288719375) (lf 140752589652128) (lf 7379508360984463310872) (lf 130857453863016))) (node (node (node (lf 5435940877) (lf 990873288056635412) (lf 5435940877) (lf 5435940877)) (lf 3959791645) (lf 7315529777) (lf 8265042170506912530496)) (node (node (lf 51129505521677) (lf 130849266335812) (lf 51129505521677) (lf 51129505521677)) (lf 876635) (lf 9445881521099733975230) (lf 140746884644876)) (node (lf 8412526037914533249156) (lf 68725718605853) (lf 3547567) (lf 130852890460196)) (node (lf 3288719401) (lf 1099008067021611234) (lf 6641602571436743295004) (lf 720652911562194956))) (node (node (node (lf 83417800140907063963435012) (lf 891797393983979546) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 17114325179) (lf 1728691) (lf 9150620998433449492552)) (node (node (lf 990879889489084564) (lf 1071986461069115472) (lf 990879889489084564) (lf 990879889489084564)) (lf 1958031) (lf 3227907) (lf 84672327663636)) (node (lf 128104984289445) (lf 52232909938719) (lf 3342667) (lf 15570108484)) (node (lf 1466531) (lf 7047274569) (lf 9298023790048298139676) (lf 999876089399083020))))) (node (node (node (node (node (lf 286727) (lf 8560280119092047478796) (lf 286727) (lf 286727)) (lf 828761849185206420) (lf 8121032777) (lf 9371846795140289593372)) (node (node (lf 6641530511650192507012) (lf 1062934181703188506) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1581121) (lf 16712114357) (lf 12013633548)) (node (lf 18144022454287) (lf 14295916691) (lf 3178765) (lf 108861583835156)) (node (lf 1342104577880981538) (lf 15101321375) (lf 3178845) (lf 120959567364166))) (node (node (node (lf 4630683653) (lf 1044913185855406094) (lf 4630683653) (lf 4630683653)) (lf 1368215) (lf 139104127590573) (lf 7822230229749414133804)) (node (node (lf 101165808427158) (lf 792723698934480932) (lf 101165808427158) (lf 101165808427158)) (lf 97926090784102505085681668) (lf 141303956185273) (lf 14765416540)) (node (lf 8191210140077751713934) (lf 122609976631495) (lf 3244315) (lf 120956614574106)) (node (lf 3288702989) (lf 70925010313249) (lf 3539313) (lf 15972810840))) (node (node (node (lf 94568470126724) (lf 738671708118220820) (lf 94568470126724) (lf 94568470126724)) (lf 483355) (lf 8657952877) (lf 7084387492795500675124)) (node (node (lf 51129505521691) (lf 999895880608383024) (lf 51129505521691) (lf 51129505521691)) (lf 48933703852101) (lf 141304224653533) (lf 90169349013516)) (node (lf 55528357437477) (lf 66526963769369) (lf 3326251) (lf 130852622024736)) (node (lf 7449600047) (lf 59930430971973) (lf 8265042148516679974936) (lf 639588118269378572))) (node (node (node (lf 5436088333) (lf 1153002877057892372) (lf 5436088333) (lf 5436088333)) (lf 3557138461) (lf 111830139851395718072385586) (lf 8265096218100487585864)) (node (node (lf 6241361933) (lf 120952453791824) (lf 6241361933) (lf 6241361933)) (lf 5436448781) (lf 8658083937) (lf 96766553096206)) (node (lf 11745435815) (lf 105181121531399715324264476) (lf 3293509) (lf 120958090969136)) (node (lf 106114751783081) (lf 131407277777095) (lf 7822203199355556839452) (lf 9445471633052583362572)))) (node (node (node (node (lf 9518817198302440767492) (lf 6493920524759159963662) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 93696104730989123072213014) (lf 136904835899561) (lf 8265006123018195828766)) (node (node (lf 7822230220957683957892) (lf 792721500716531744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115691323553) (lf 16443547861) (lf 9932529684)) (node (lf 88521357615255) (lf 51133264076869) (lf 3326221) (lf 122055723565076)) (node (lf 1417261) (lf 53332690051153) (lf 3342685) (lf 130855172161606))) (node (node (node (lf 11074183301) (lf 78071231807502) (lf 11074183301) (lf 11074183301)) (lf 8120705081) (lf 16913375404) (lf 8264979109117012951084)) (node (node (lf 10404369013426501156891) (lf 90165322743844) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12027736550504451858498) (lf 1121531563521933496) (lf 15839158380)) (node (lf 123705863954585) (lf 1108007568553853078) (lf 3178789) (lf 130852219371546)) (node (lf 97318390243469) (lf 123710025212065) (lf 3187075) (lf 130856648556636))) (node (node (node (lf 94568470126724) (lf 8560081965106489327636) (lf 94568470126724) (lf 94568470126724)) (lf 4362559541) (lf 7449944145) (lf 7896107282434980642868)) (node (node (lf 1946378253) (lf 8707854091473201627184) (lf 1946378253) (lf 1946378253)) (lf 1646790) (lf 70927023726687) (lf 9395896332)) (node (lf 88255274414894044026257412) (lf 6376104027) (lf 3277117) (lf 108862657576996)) (node (lf 105015240155279) (lf 64328208785445) (lf 8265096191712208519192) (lf 666609716033650700))) (node (node (node (lf 10403094675) (lf 792718201376342042) (lf 10403094675) (lf 10403094675)) (lf 11658900732827557789724) (lf 2007219) (lf 8265105225299742343240)) (node (node (lf 86322065875085) (lf 1044956066809086032) (lf 86322065875085) (lf 86322065875085)) (lf 7315628109) (lf 8657838145) (lf 9530179598)) (node (lf 15503515783) (lf 138553499295956) (lf 3227975) (lf 130853695766576)) (node (lf 105564995961004) (lf 9076843046387410583718) (lf 7896017197248293535772) (lf 990868890010025996)))) (node (node (node (node (lf 1204359) (lf 693632413309550606) (lf 1204359) (lf 1204359)) (lf 1515671) (lf 1117020816129196200) (lf 8412616109902717845544)) (node (node (lf 14429642887) (lf 990879885126402080) (lf 14429642887) (lf 14429642887)) (lf 141300197630113) (lf 974935) (lf 12013797408)) (node (lf 88521357582479) (lf 102762974726248130400632852) (lf 3178773) (lf 140747421515796)) (node (lf 368677) (lf 70925010329689) (lf 3318163) (lf 15570108496))) (node (node (node (lf 4764852231) (lf 1062927584633487374) (lf 4764852231) (lf 4764852231)) (lf 16711622837) (lf 7449960495) (lf 8265042159511796252716)) (node (node (lf 86871888846994) (lf 1071946878650286116) (lf 86871888846994) (lf 86871888846994)) (lf 15503909063) (lf 17114816699) (lf 135800021450778)) (node (lf 1008911880453079196) (lf 66526963769431) (lf 3326245) (lf 10737975328)) (node (lf 129754184655012) (lf 123709958095008) (lf 6641530511643681980440) (lf 130856782774366))) (node (node (node (lf 95668115988614) (lf 990873288056537108) (lf 95668115988614) (lf 95668115988614)) (lf 3959857197) (lf 8657936489) (lf 8265042167208377647162)) (node (node (lf 2214830101) (lf 120952453726276) (lf 2214830101) (lf 2214830101)) (lf 745549) (lf 140203773386943) (lf 127552744914956)) (node (lf 6641602578041397330052) (lf 6107586587) (lf 3375425) (lf 122056797306916)) (node (lf 1071961176731410574) (lf 130307766132901) (lf 9371657643955939688476) (lf 693631314334793740))) (node (node (node (lf 46731190542357) (lf 8560081968405024210970) (lf 46731190542357) (lf 46731190542357)) (lf 12953575583) (lf 2056403) (lf 8486511190180933402696)) (node (node (lf 121506840682645) (lf 1153043558988234832) (lf 121506840682645) (lf 121506840682645)) (lf 1630351) (lf 1157564759124213952) (lf 129751902421006)) (node (lf 10920940896786848227366) (lf 138553297895580) (lf 3244363) (lf 720964)) (node (lf 417811) (lf 7047274597) (lf 7084387479601361141788) (lf 9445624755439914237964)))) (node (node (node (node (lf 1409392645) (lf 8117360104038119899150) (lf 1409392645) (lf 1409392645)) (lf 1466519) (lf 909419) (lf 9150620980841263448104)) (node (node (lf 88520954929301) (lf 8191345248612301635616) (lf 88520954929301) (lf 88520954929301)) (lf 565315) (lf 2023639) (lf 13289021510)) (node (lf 122606218076303) (lf 1098999269653364884) (lf 3326229) (lf 10335322138)) (node (lf 892973) (lf 53332555800657) (lf 3309933) (lf 14764703832))) (node (node (node (lf 13356032135) (lf 720657309608706068) (lf 13356032135) (lf 13356032135)) (lf 16711622825) (lf 140203773452463) (lf 9371846803936382615596)) (node (node (lf 1286173) (lf 1071953475719954480) (lf 1286173) (lf 1286173)) (lf 48933166964805) (lf 8389501021) (lf 78074720927756)) (node (lf 303139) (lf 66526426882073) (lf 3195179) (lf 120957017227296)) (node (lf 7449485359) (lf 15504023779) (lf 7379535382582227583000) (lf 140753058660456))) (node (node (node (lf 3288604687) (lf 999880487445594132) (lf 3288604687) (lf 3288604687)) (lf 4362510381) (lf 8657903697) (lf 9150593972437638709312)) (node (node (lf 6241394717) (lf 129749620555844) (lf 6241394717) (lf 6241394717)) (lf 1486246157188956226) (lf 9445881518900173848766) (lf 81373390077966)) (node (lf 8412526040113556504708) (lf 105181121531399715726983244) (lf 3178821) (lf 11811717168)) (node (lf 3288719401) (lf 1099005867797004452) (lf 6862963500321660567580) (lf 8117288045344570212364))) (node (node (node (lf 83418980732527781374738436) (lf 84668301574170) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226783) (lf 9224480056518695862450) (lf 9150593984532266614870)) (node (node (lf 990879889489084556) (lf 9445732885811436437596) (lf 990879889489084556) (lf 990879889489084556)) (lf 130856783495310) (lf 3293443) (lf 87970862596116)) (node (lf 128105521225897) (lf 12913288357932669026390) (lf 3490133) (lf 15838576708)) (node (lf 1466515) (lf 7047274537) (lf 9371810766343270563868) (lf 1044912086343876620))))) (node (node (node (node (node (lf 286739) (lf 8560289126291302236172) (lf 286739) (lf 286739)) (lf 1098979476296319140) (lf 8121032745) (lf 9371909845535072895004)) (node (node (lf 7822122132367603810436) (lf 1071941381092147226) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362477601) (lf 16980549861) (lf 16577036300)) (node (lf 52229017165851) (lf 14430134419) (lf 3244301) (lf 9932767252)) (node (lf 1342130966160048162) (lf 1144037465621446814) (lf 3244381) (lf 122059079008326))) (node (node (node (lf 4630814725) (lf 891790796914212878) (lf 4630814725) (lf 4630814725)) (lf 9076653869361316282518) (lf 16913375460) (lf 8264952087519248678956)) (node (node (lf 101165808427156) (lf 792723699739787300) (lf 101165808427156) (lf 101165808427156)) (lf 97926681079912863791333380) (lf 1153058410315284712) (lf 14899634270)) (node (lf 1318945) (lf 1108007568553951430) (lf 3277083) (lf 122056126218266)) (node (lf 3020201997) (lf 53332287299617) (lf 3506547) (lf 122060555403356))) (node (node (node (lf 10470137988) (lf 792714902841458708) (lf 10470137988) (lf 10470137988)) (lf 104466155454618) (lf 7449976913) (lf 7822257255745224917044)) (node (node (lf 15944730714125) (lf 1044931877553176624) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874309) (lf 139104664527069) (lf 96766418878476)) (node (lf 55528894308389) (lf 66526426767385) (lf 3522871) (lf 140748226822176)) (node (lf 7449468943) (lf 59930430971941) (lf 8412616101106624823320) (lf 639588118806249484))) (node (node (node (lf 5436219405) (lf 8560009910810986151962) (lf 5436219405) (lf 5436219405)) (lf 8389042205) (lf 2056437) (lf 9150539933640156676168)) (node (node (lf 88521223397525) (lf 127550328864848) (lf 88521223397525) (lf 88521223397525)) (lf 6241755205) (lf 8658083905) (lf 9530015758)) (node (lf 15503532199) (lf 139103322218709) (lf 3342661) (lf 122057602613296)) (node (lf 106114751766697) (lf 128108608413863) (lf 6862999529118679597084) (lf 7305703363693911605260)))) (node (node (node (node (lf 1106053) (lf 666610815545278478) (lf 1106053) (lf 1106053)) (lf 1515699) (lf 1117020816129425608) (lf 9371954882630858309662)) (node (node (lf 7822230220957885309060) (lf 87966299488288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 141300197744801) (lf 16443547829) (lf 12013699092)) (node (lf 88521357615247) (lf 51133264076821) (lf 3162383) (lf 127553281785876)) (node (lf 3288703013) (lf 70925010329693) (lf 3162463) (lf 720976))) (node (node (node (lf 1105927) (lf 1044913185855504398) (lf 1105927) (lf 1105927)) (lf 3825541145) (lf 1957999) (lf 9371810775139363586092)) (node (node (lf 10404369013426366930962) (lf 891802891542118436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12027664485213765386246) (lf 1153058410315186360) (lf 15973376110)) (node (lf 123708011454623) (lf 9076798001593970114710) (lf 3227941) (lf 140747824168986)) (node (lf 130304007577765) (lf 141302345490593) (lf 3219847) (lf 140752253354076))) (node (node (node (lf 1171471) (lf 8781442893991406600212) (lf 1171471) (lf 1171471)) (lf 4362559533) (lf 8657952849) (lf 8265042163909842763828)) (node (node (lf 51129237069837) (lf 8781641067768174051376) (lf 51129237069837) (lf 51129237069837)) (lf 15570903238) (lf 115457138711701987074490430) (lf 9395961868)) (node (lf 125906229469349) (lf 6241869907) (lf 3309885) (lf 11006509092)) (node (lf 131404458762415) (lf 130307766132963) (lf 8265105198911463276568) (lf 8117234002149041668108))) (node (node (node (lf 14161191059) (lf 792718202181648410) (lf 14161191059) (lf 14161191059)) (lf 11658900736126092673052) (lf 2056439) (lf 8412679177889687191624)) (node (node (lf 121506572230805) (lf 1071977664975962192) (lf 121506572230805) (lf 121506572230805)) (lf 6241755149) (lf 141304359002305) (lf 120955809267726)) (node (lf 8486285992611741450374) (lf 123160135106716) (lf 3260743) (lf 140749300564016)) (node (lf 105564995961000) (lf 9076870068535266164902) (lf 8412526031313100505116) (lf 1044912086343778316)))) (node (node (node (node (lf 1335443) (lf 720654011073822734) (lf 1335443) (lf 1335443)) (lf 2023609) (lf 1117020815994978472) (lf 8486403086197690269736)) (node (node (lf 1253401) (lf 999887084515360800) (lf 1253401) (lf 1253401)) (lf 1153027620231119008) (lf 2040055) (lf 12013830180)) (node (lf 105014166282383) (lf 134155184283858) (lf 3227925) (lf 87971265249306)) (node (lf 3020201997) (lf 70925010329681) (lf 3514795) (lf 15838576720))) (node (node (node (lf 4764917767) (lf 9445777878926756741134) (lf 4764917767) (lf 4764917767)) (lf 12953526441) (lf 8523735143) (lf 8412616112101741101100)) (node (node (lf 102265185861787) (lf 96762392510512) (lf 102265185861787) (lf 102265185861787)) (lf 1035945575462789254) (lf 2072701) (lf 108863664291910)) (node (lf 1008911880453079192) (lf 53332287348761) (lf 3424553) (lf 108862389141536)) (node (lf 129753983254668) (lf 1153045214564941984) (lf 7379400274593406222360) (lf 140752387571806))) (node (node (node (lf 2214715405) (lf 891794095449096212) (lf 2214715405) (lf 2214715405)) (lf 3959857181) (lf 7315726417) (lf 9371846811632964010042)) (node (node (lf 51129505521685) (lf 127550328799300) (lf 51129505521685) (lf 51129505521685)) (lf 745539) (lf 9445881521099734106334) (lf 129751768203276)) (node (lf 8412526040113757855906) (lf 8255135771) (lf 3440961) (lf 127554355527716)) (node (lf 1071961176664227982) (lf 134705812644005) (lf 7379454319987958022172) (lf 8559982881516640485388))) (node (node (node (lf 46732801155093) (lf 8781442897289941483546) (lf 46732801155093) (lf 46732801155093)) (lf 17114341567) (lf 1859795) (lf 9150593976835685220424)) (node (node (lf 121506840682637) (lf 1062977062656868432) (lf 121506840682637) (lf 121506840682637)) (lf 1958111) (lf 1157564758855778496) (lf 130851414065166)) (node (lf 128104984289447) (lf 53332690001951) (lf 3260747) (lf 14764703812)) (node (lf 1482931) (lf 57731273498665) (lf 7379535384781250838556) (lf 76971720179724)))) (node (node (node (node (lf 2483134469) (lf 8191147080333092323342) (lf 2483134469) (lf 2483134469)) (lf 1564839) (lf 1941613) (lf 6862999537914772619308)) (node (node (lf 101715631349909) (lf 8781641058972081029152) (lf 101715631349909) (lf 101715631349909)) (lf 581699) (lf 2039929) (lf 1466448)) (node (lf 8191075032088930599054) (lf 134155184283796) (lf 3473689) (lf 108861986488346)) (node (lf 7315234829) (lf 53332555800609) (lf 3342701) (lf 14898937944))) (node (node (node (lf 1155085) (lf 8117288049742616723476) (lf 1155085) (lf 1155085)) (lf 16711622809) (lf 17114718383) (lf 9298113870836938735660)) (node (node (lf 18143888236565) (lf 891809488611885104) (lf 18143888236565) (lf 18143888236565)) (lf 57729259987013) (lf 141304224768237) (lf 81373255860236)) (node (lf 11208532131) (lf 66526963769429) (lf 3244331) (lf 122056528871456)) (node (lf 61026184060943) (lf 15504007331) (lf 7379562404179991855128) (lf 130857722298476))) (node (node (node (lf 5436088335) (lf 1044916484390387732) (lf 5436088335) (lf 5436088335)) (lf 4362510365) (lf 7047094321) (lf 9298167925027583557696)) (node (node (lf 1946329101) (lf 1062958370958999622) (lf 1946329101) (lf 1946329101)) (lf 5436448837) (lf 9408965512754617893054) (lf 84671925010446)) (node (lf 8412526040113757855876) (lf 105180088500219139439820828) (lf 3195205) (lf 108863462883376)) (node (lf 4362477615) (lf 1099008066820260004) (lf 7084324429206577840156) (lf 8560009903114404757516))) (node (node (node (lf 83418980840616371656237074) (lf 990876586591518746) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 17114325167) (lf 16980582645) (lf 9371981940512506298464)) (node (lf 990878240020267148) (lf 663625) (lf 3318163) (lf 90169885884436)) (node (lf 1044931881915957412) (lf 12913153249393756520478) (lf 3539287) (lf 15972810820)) (node (lf 31339638464533) (lf 8121032805) (lf 7822320292945868685340) (lf 1071933684510752780))))))
set_option maxRecDepth 524288 in
private def p16893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167a0a5c13d0295270608e893a937f25ec057490d921a052a4dec17103d50aa601383cb055126ee20d8500937300a40768046936f106c2b949b58836061a4d9c0f1008d26c61738313130616242be49a380d600944d189990a2a0b5429080aa896b0ba4152435780d60d5a13dc4b504f613624d7c28503dd26b613c80b8930700944c149ab836201224a1c91105b9160e18689428697245c2c1431f854a0c7c1a549a986a614024ccc3111346247c15249779332010a2bec39112ed1196077806d01710d5e083835301550d5620e8186823702e408d84b2862b0d541ab83150afa11922bfc27b096a0922106c20d0afd268e18889a2934f00f411349a580d601f24d1c09900f926860d9802b00990f9e0d8804a856f0f9c15b499f832e010a2adc4850ab5133e08584ce933b0ec41b9499b884a07c24ccc92d054d265e03580c7126526560aa815907b208222b6c56d0b0d264e19082ae9323065c4a8c41d027a25422adc2350955023e2ad82088113023c0088088931f06bc0bd802d02b2005c043498d835e10aa4c1c2e71305262e18882a493130afc4c24987898a109a4c2c3c9054d260e18982a4930309ec25a84de92ff0ef41f5497d86060ca24bdc29305b925e61e0842a92ef0d341af495d869a25724bac5690ab925ce146813f03ad25c61ea842a86ff0dfc2c9856e89131224264496f805606b4022496d80d6032c055496b822202e412484b308ea25a6233831b06e9259e07b804a92cb00a40224963891a0c724b0c13d030d257e2ae83510a0125761c5835e805f04dc04b807c801b15ec2a2800d030e00bc0dc805492b70d344acc955030d255e2c2835e92ab15142bd495381ce24ea4a8c1c7030d24c61a880ac922b0a540f747f181c2007402145af86260aa22d6c34d0a0116a61a885a780d602ba2d0c09d013e089a1bdc37b0a01165e20d81bb031116560c681f08b1f0014029458385d62452267c01d12610a9614e82a485530a7415442a3853a0a8a153c29d054d0c8e24a83228927124c26742ad853e0ab2158c29f05610abe14f82ae8aa7039c3f844b383f212ca006c553001915462a985508a8b154c2a245358aa614d2295c5530a5514762a9851c8a27154c28945738b5e15ca2bec5970af9153e2ca854e8af316842c144fb8b5213ea2b6c5a90ad914062d685008aef16b42c744658b4e119216ec57705b915d62ba82dc8ae715cc16e45718af20b72280c57105b90036280800c89fb13f400644fb89f6003249ac0e9008d24961838934920312644924539893614e2240c4970901060e24d818289af126426b424b83f2092a26fc49909bd136624c84d8895b125c25644a9892e12a2253c497094d137624c84dc841307dc10443ed89360fb2293c49b12010fc624d83f087d3126c1f443eb89360faa1f7c49b07dd0c9e24e8326865f12741974329893a0ca2196c49d065911c623885268b2716842c94931818e01ac4988042929f043c05a8135002a01c4146829100aa0724113455b805a05620afc28d039e07ba0abc4bd06c1004e0af801302ad151e27f8528841b08342ad85468a4716bc291494d882e10541de83f08947128c27c4413859a104a2c4c5890b42158a3f8c10f127514ee3f8853a847f125c11f424983f20922195c49d0655252e25e8790929302bc003818a928f091439049458186035441d4943873e0d7a28bc5a90a2d1fc62d6855c851f0a3c11384a509f101663f88059104d12ce259824892830e3c1b0493f922e16620dac02b036915362d0854c8a1b154c286493d81ba0d8249dc06d016924e607b80468a4f086c23c83ea85271684293428f851e0a4c11349378022013208ac115022e089a2cec5950b3924d6049832889b7126426d4909842a084409245b3875a0dca2bdc57b05b912ae24b84aa8b63125c48445558aaa16cc2d8493386a6042c0554931815624be2908504925b14342a985669183016c37348bb918e230415d88ba8a3f125c11e851e8b57126425884d68b4707dc118848b0411082e0fb820a8ab307dc118820882430194496411f823e088409045038a0615622abc497090a08d42544539877a0fb229bc5570b5614da28fc47f095108be3a280650db1026e1178175013614e42d1851e925b016c370492b8396089a103c1f7040d24a602d86c6924f1b3402c8760924b12c426c49238f02248602d86e883ab1b3436482bb0d95074e0e9821f03a905be09f816e923f158c28cc5a10a312466088810d017207e4124846f044d08160fb8204877f07e4259824a848f07e4123429b892e2462053c49b02d20efc1f540a1814e085405042998536084414c491d898a13e41b6823d090612b22cdc0f30b0300a40234561836600ac024455f8b3612be2d4856088d700a407c8046863f157c2d785808477125c11e84ae846f08dc11d813686330c64235831e923706b4024418382ce0fba0bfc17f0426060a11fc23f095d246611f84ac8903120425349178b5a14ea48ac29d0a0a1574152830b008602f41ba49138a1224462d085888a870a7417483cb004e0a9a27fc4ff0a85243e013829d054e0534486c5650a671654299453d8b5e14f2485c41d037a061a484c47f095515a62d68568920f14ec2d68504920b0f8c31c450f8b5a143a290c5ad0a41240e283852f8b5214ba480c16b07e123fe0be8177044d) (ReplayFast.packedGroup 6 0x1b3a2bac5750a85298e08789ee94bb02f452e4a6186a20b7252dc207011129365268a5a8abf0ba4153855f08450d7625e835c94bf10642d64a5d896e0dc24d2c3111349296e3cb876105f628ea51ac41b1469295e290862089bb09dc26e45518aa209ba526ca4d14ae0bec52cc4470ed90c7e190831e8c03037430049f393e6158a52bca4d0ed529560838a5386a60e02528c1030701022e185808a949b01a45264a4f871a1cfa526c45b0e85292e00b808c8347068c45a4a47827a291a18fc099063d292603580bf11b902ae00085210155291e1e58326863f0094188831e948b009c4c24a43837228fa520c005132528fe20d819912c1068e2a180270796068c2b24a3d86a2077606882dc8347068c20d81dc86c70a841b14a3b88921e620eec4ff0a66052c0ee8960947317443c045358a6a108a51bc5170a9528d625e89c892af24341a6839101ae0c4c4ab4a3381e20dd2518c30d055128be0c880c3048a19142a38a08945b16742114a2b86a625ec1ab4a2981860b722bec0d7062615f23c4c789144f1e5415f87808f130b1c15d8788944b1c1c188878e9443004c2d181f081fb04044ea80fc819f0bac01080cf1442288e489804294430d440678360943f043c05b483f81ca037c41f4a1d819a037c37d4969821e154c07580b5016e00540398117049212cc4b44a1b81be0c44496c043125a0a92500c2eb004203341228a010085045e0e6811700a928661a8834d0e4d0a46148817d03e1285e4c1892d0fe11d1e3a2844f0e8d285615d873691470e341d088a294270f2449dc13d064d0d5609e8354823701b408d893a94231e3c1648794941f1e4c3cc8a0d869a10742804a0b86a20d344404a0986a6041c0564a0783fa07e405c48fd87320ea447e4a0581ca010a4ebc48d0635275603680ba9333119c23983dc8c2b0c4430a4327804e0c9a46ec0251331096e0c888dc84a3096c12844cf86a6133a261c0c70985268e05f89a283e700940f9498985d227524aec2e712b918861a886208013002c0044679858619e22e8c2bd13ad0fee1fd85d092e3009c4c44925835e25c22cbc1930b2d16be01285ae85530ba415447f185de1fc22d4c0cb0b51127624e8924940710740c5408f811e004a500c50b083a18aa4ffc0eb06e527f62cc842293f70c3415e85de82230444146813483eb0eb41b741f383ea07cc189808093f303bc49d49b181ae26c24fbc1b900a5275618882a893a70d442c1c2e70b0526fe297853e92bb0c344ae49bd869a0d821abc0bf06ad01e603c85ba934f03b44e049a5817e2692497c483094d24a60dc89bc921b0a7c2d64327921a0a9a181c303064d240e17882f707d11556122841d137d055e1c689f70b0a055a249c5550925081e2458206852f13cc11c85b0831311fc2534185922e14840c4818505b6001c05742759206053211ac275052d082611a8208890b08d42428206924f04f44874575895e15d2485c05b0dd90a6e241829a91bb0d4412286210a8e191233ec13d1215191620e89d28ae70b842b94129815204a413443bd873a0c3c33242d9877a0fa216bc4ff1321002616b800905b2188412286378a5218ae27f818a8c43091406880ae80e301c408680b48c3f0f641e8847c8c3b017c37a461b87aa06cc21542dd8836067412282dd0ae20a4c27f80af0c2f001c11540ab86a20314055460b81ba0e440abc34d05da055a2efc2eb00420a922eec58906b90c961ea8428856f0c9403983088547161c25782a2807b00f415b403b8076269a2edc5db0f2e0b143be45db91d2051c46e45b5840216d20a3c2c50f4505160a2814704dd174e05c8263816a09e4124408b805a022c00b815a84bf01ac499425b84c6099412d864484af097c12885db049a177a128c25f04a2095c31045d18c3a18641fc86168b9f06bc21645c98c6e0ffc31d45c38216091430544c380d60074057892f0085097e2ee861f04be18aa251c30105fe18d21a3c4c309450d1635482c70d350d0630d87728127024c00c433d93aa0cee33d892686731b9c19bc0610eb90cd619a87fd05be1fba19ac2eb05ca235a199c33306720cdc2e283350b910cde19e83370ced0ce6199866d0b860d14339433386660ce42e783410ba10ce61a383430cf90cce19983390676174a33dc0611251185601289da8803100430a461d880e0ff433d43fb87f61014204861c810b00b4042467985821e8230dc2c305961e0a200c4050812100430d46158c2a100c20386788c2b18641ff861493ef10642804573869a15ca4fac035056127ce488836493e303c402383730022253e05c894f016927be07580b493db0c84157c035055d27ae2d4808104b20d8a4f4c4bd06c525b61a8896c93cf0c3c4ae49e58b120d8a2a8c5510b19278e295858c93c3141402149df854a16241af49dd8426028a4b5c96b0169276e16f82a48457106c0c54175845605d24ecc34d1391275e15d878e87d705ac1f54537844a0fb20bac1750a6e0a2a4eac6bd0dca019c37549d3837a06224e8c0f706dd273e25884da92830d344a042818502137a099c0e90265246e015891a935b26b449d494f84f212ca07cc0eb129d013601480f90099273612480ba939703dc1f34133822604ca4e4c2dd12220d724e3c0e7022624ea4c7c3d5131d27160bd81af03e1270e262899c8b3f0a540f845358a6a)) (q (ReplayFast.packedGroup 6 0x29fc35a409d85d600840dc86b303920a7408a809d14fe22043c1887e813b0a5401082eb053a0ec409a8a5901ea12dc355809d131629fc43e4217842e1292354c02f037200ec01082eb053a1aa417c844711ea1e0c4b488f08f07283407289e0818f0084175829d0f6e1c5450b80c70f5e298c39746b394fe1aca355c55d0ace29e442e46a980420bac53f872e81f30ec407c44a5894a0b344a6453b8372067c29d84470e9d14ee2a1853b06a916b63d887290b3b0d4c06682dc8b330b1c16287a08b2b0bd4017455b8796157a27bc2f3093112e63cc82c50f4912662e88a39058a1e0a1b8c2c50f3d00ee01782fb088a11643cc402f807600bc1b88934805f0dc43cc8371005e11143cd44558ac61464041443d8886111447c43e5858a242a1e2c3c500b629f447343c580b6217a1b1c70f142e1ea21adc95f13050b2635586a9044d09ae02d8794807700bc135805b0f3600ec135805b08aa1e52135c26b007600bc4188455105d09ae017803b08ae116441b416f8f4a29f4389415b8e0e285c3c8409d90760334021850b0a9e29fc12281b9135e09aa045c91913f1021602d874e8077067c017803b010a016c3cd874f0796008420d84b90abd021601d802f00420d8c40c83cb0a86159429984ff007e20645408819083e290c0db81ea807700ec042805b06b5021601d802f00420bac1b1880f105900ee04e802f06e202143c7841b0f36027c016817b004200ec3c084b913f6157c3c883c101ea056c20b408585920dc404e817b005e00843cd84b9010a0f8420d855f0782105c2ad816f1246022c4ba89f485930dc4375415b8ab612ac0ad84831495027601782cd06e20d6c164879b00771a8434f803b01390d6e01082eb144a10f438342c9859a1e6c25c808502df0f9404ec4450f310216016817b00420bac042403b813a027c0bd815f07ca0d6c2d0803b02dd021620d855f078210442ad808b02b6159c00b850d059202121b8c05b005e0d8e22c86f8859302f4021414b892e126427b413981be217a017c14b005e1e5409c82c90f1d04e6017814b0f2a04e40cf83c5035700841758a05054d04e60cf8795078a008417582a70ace143414a80430f2202f41d88139151206ac1b8435b82be24aa14dc371027206ae14d84f88297016c01784570de50446186831310b100be01781110356067c0a582eb053a1d3c1ad83b106c61e3c3c8855d14610d6e0a587990e9e1654154874f02961e6420c835b0f220f2c01082eb061616742cc850508462974021459d8e9e245c4c8435b87960084175829d06b62a1c154435b8aca15742b3859d0a021434211835b0085165616b856486c70ebc1d887990f26297c3c8428f93221e620a5c19f126a00843a783cb0a86159429984ff083625840a581b902e224520d5c6eb0223016c1b1805b022205c401782eb0dc606ac5234111805e0a5402d86e30a8615940f784ff148500be0cf828f005e05ec2ca805b126a0084175879907620a540e3811103dd16563758363858a1bb2150c2a1105a0af441342a1858a0aec414402f82f60a542ca828f06c6286c0bd829503de06e402d841b00420bac14e879114fe12f407287210086142c28285070b3a13fc5078517084626d41d789c702260a84003802f0e0d0d8e1b1802105d60a7420d805b0f220394021850505ee16b43c943638dde106c147802105d612f407280430a16142417b859d12221bc4211834d06c50a3e0bd82950b2a0a3a21eca7b09690a3e21e8a85051e0ec40bd829500420bac0f781b900b6044653f872101d601c409c811103ae084c545846501452a2e259857f09e90a3e0bd83b1052a008417581ef02be06e40e5805b0d421a7c20d8a7f051e1c82542c17b052a165421e805b0f222a14543c30d0f1d2a1601082eb150d27ee01082eb140a27ea21ec17b052a165421e8a1b950a1baa407ca1b101d2a2625b841b0abd2a1622386f6887b2a140bd829503de057c0e581b90762008417586890d16106c53f86df051f03ac0388227051e129425b843d0782157a542c17b052a16545424a87896a28162b3850d14092a1601082eb0dde03940218507095e12d418686ec95070f2c2a185650a6613fc52181ef150305c40a543d787ae122c009443d887a13da53fc245019a06144f04a5980420db41b9830b017a24b22efc71306261eb20d1c1a30ed60bec52c408b85d6008415385df0782022a52cca7f0346296253fc1a30ec129f61758021143504ee09d8a008347068c3cb82fb034628ea063c0c71352278253dc56714f3143453bc0df008526f61c889bc94eb09042324a6d848a061218ac3510629217642e89a9107529a607580b693d30c4c1a689e8943f03ac50f406380c61ce2526c0650e650c9e1e483268347019c53481a3149a176c3cc84490ec129360d18a69126b0bcc51c41a3834629a45268a750e4215d65368934834729a453a8a7900560be453b82fb0aea11240d14a7994d2293453a8a7712720ba414e8a3d0f2129de5348796931700944c54a7594d21b322bac2e9053a23144538575119129ce122864494e3001c4ac443d887a10424b6ca6b13c625b22bac353083215d2537c9830b1229aa536c011021e03a405a4a6b86a20c4c065835e94d30bec5348a5908b629a617d87bf08a61daa533c1bd083a04f44ac493b8792063c49d4a65858a) (ReplayFast.packedGroup 6 0xa4383811d0f220b9c094c95705f21e4a08ec0bd01e21c8408dc19501a70804035824508fa14fc2a085170526153409484aa814b1dcc0698145014903f608e80fd1381029636687390f22036c17585090a16141427f81a705d60a7c2178a0f093e11f43908241014903be23280ef0482046c1a5847c828b034c3b987390d9a0bac06c81a70a12142c27f849f088611f2069c7730b321c1c36682eb0e72034c01381a70a12142c29984ff0a9e04f41aa8275037208040a481710f2e07bc1428145096e0e922ddc13d0a6613fc0a4892906a916c614f85a1096e10b22ccc5990e9d16b6122847c8b331dcc1e580270b32106415584990b5a11ac0d4894b0abd16b61558499010e1b322ccc5990e71167625e83648b3316642ce878f0e0e0aac16682e90b2a028404c802513160c4452485630b82146418c86cd01aa16dc04180f1040221aa2cec8d30b2a0284155859c8b4328342c289bc8b3b22b442882cd013208042dd820b040a08c4233848b042216fc12485cb04a616f22ccc595010e1dca2cac5950ba21dd22cac2bd0ee515e607087f11226279a2a3c35105da28a229dc0cd0a13007c4cf44cb8a8e169a106c2010ca107fe0ff820c896b10c4156440388060522255c02301aa080403d447d827a280a1e2c3530192091409e841d032a18dc2d343a5884e0f04159427581be080413a804286df01ac2aa43318a4616441c042b384020532147c2df05ce1fe2141c0c30fbd09ae100890e840f0bac1d58206844f08044934207898a2962101c3a311f907d61d288ea83cf036406f86fc815b11dc1ee40a9815202b4003817785b6062a028c0511261022e0f381770116066c1e241e782ee20cc0bb808b013e20420bec1af02f9078e001899282ef022c0bb81e30e0e29f43c741e380b61b7453e86ec82ef05dc045818d03c605f411341e3831a080c0bec17b07aa288419240f9842603e20bbc08b02ee021c0be819b00b629f4474417d810e016c4304177810e204c0438835013f066c53e408b813e09ac045412d93221cb207cc21103ad027e04f819b09561e4454382eb00420cc204fc08b013e016c07c409f8336067c04582eb0042027c1e083d5054e15942ae856709fe15a4286805b0e9e0acc3c789c70f2627b449182f3051d027e0cd819f01160bac01083e109560acc28384af054a0c2c04f817b02ee05f410381e303ce1a7c350802105d60acc28384af054a0c2c0fa85050aee03d41b7837507120efc23e85a1025a0a0c3c987210996042c529420787c203d4214836f077e11f4103813104ad0ace175802100860334390409f813e104420b82b3059912ae02d808a893f04f4500408b81161bca0fac0f503e9022e04586ec88fb263c52d441585d600840728a23081f12ec4a04349820e2052045c47d033e066c370808b05d60084377830d06632814152408b8dd603d417580210d161a2404582a50aba158c2b385690af214340218331059a248c06686df138e11944fc80710de209e41c9832111fe0d2420a82ac87c311944fc82790966109a198c0cd0dbe271c23282f30dee260422786f9052a13141d884f4811703d417580210616127c166892301160f04153856706de0dd428683ad084a010c37880cd06421b7c31980710659022e18580f505d6008404f8417081e05dc0be83e101161b7c06680430c06141419885690559127e07a836f07621be422782f30ded022e07a806d0115030622786f6813f03d44e1849f013e030224fc98f090a022220ac3e1093e1052252c2a712ea27b210bc4bb06c9067e0438217033d120e0cb873088fb0194375443d897e11f21b1c05b0e71089e0cb8084842f016c3cb4203832e1b8a0cfc0870de905be0e5816e82ab07dc0fd815482df073c113415b820a05ba060c5b10956120c1ba40a5823a2752043c02f00420bac1b18739033e12941b1815b010e0bd43c0802f0e72067c20d843d0f260084175829d01b2010c28289a9121a1c844fc8790810f0d8c0178739033e008417584a502060d8c0178739033e03043a7843d0f26056c01082eb005a0364021850b0a0a141c28484ff0a4212bc4888217096a182c390830b0f2201b40778119010e023410180a4894b1c1c06980430a0e12bc51284b4888729d439040c180420bac2a185650ace13fc28680430182036c06987210f221c1c2328241027a08aa21ec2f902b50d8e032815b05f600bc2238744842f03340b7c2450456001c054415b82de056a0dbc05b0df105be017812082b700bc08ac6eb01f3015c39c40c780b61b8a01dc599142100be017803b013b0bd424c403b805e0bec04e8799013a00ec22b87ba8077027401d80f9018e05ec48a87c081f300bc0cf809d03720084175816f14fe154c39640c7813a067c01d80210f820a54541875a813b02740cf802f05f2110c06389690aa60d8a063c44305d60a742d6409d813a067c07c817b122a00bc17c8419007604540878055002a154c063411585d60a743db859d0e5d03e604e841f007e03e414a81b703d903e601d84470f35027604e802f037200840cf844305d60a7408a84470d721aec0ad82f901f223cc3c188ec82b70084175815b14fe1c820adc02105d6115c53f8728822b111c21e409d8a7605ec01781c90832067c2ca86a905f2111c10b809d005e25a42a9815a813b06e401082eb013a))) (q (q (ReplayFast.packedGroup 6 0x65410083130c49079e0fc81f70d1e1a2434b86a50aea08041898693048a191a073c00d0ac207e40fb81e701ee1a5c34786930402091406485e6811b00a423580f3011902ce0fc81fd021e039c05941fb85ca00340fd82b10d26091426182f906a61a9a0fdc01d05ca003435287f10a0a148418f869303f61a9c17d82f50d5e1a7414f8186863f1a940358620862f01ac09e84fb0a4a1882028c52100a20612046c46d08f607dc0fe8317011907ee0fc81fd03f50c562b489f4859706bc0bd83d500250ace0b9893a856303ac50341fb822602ea006c69500d20034344805f0d2905762978148801b1a6434a82fb05ea00320aac47908da07ec0fb81ad005605541ed815c84b3243c2b284ff04b208aa0aac1ad00560552147c13d00460aca119c201032a188a113c2450c1105560bd8154841308041e585ee83ff1a6c16286a283e70b14524400d8d5e003434e41e781e2281a0e2c5fb04b217d2003c02105d6066c0218a010a0a001c52b418783361e0a0c1c2ef05d623520acc17b035e0f541928013082e131c104414182820b14165877a82831dd416387a0827703742ce411b92fa0dd207ec8f1072223d2077c447009300dc17a8780806f00dc0068049005226ac2de87388093003439c834b001a1b0c39c82e5006e0a7c1558735142a0124398848301de1b0c010873d01ca010c28584ff093e1e0c23e87170e7e090407e40ef8042127c07787168093003402489250e85012600686c30e720aac39a8a15010d01161f18598801b003401b8049005226ac235829f088e1df43d582df083a037409d818d008a03b4395824502360be43d9413b805226ac20e846b0f5626e43958351048a15ec2aa8545000e280a024c00d006e00a44d5846b053e01243c8879712de151c0768720801b003409d8679082104ee00681c5055600341678037085e1b3402487730f2a00b40c1400d855600340ea806505560034052c4990ee5003609d8187014a04ec0c380650276061c01b814103fe04ec0c3803702821b441d186c5030e04f401386d105be107414f800d05f210e44ad86d2801b079c2b585910562000c0ac841d053e0d344ac800d087629420f3c41d053e15cc0acc2f90da50506155806506ae05ec016842f035e0f540ac814103cd061e36687910ee6066c4fd878e8277061c09d81c580ca110a0c3c13b0556061c09d81c5124a07cc03281ff832a1b120f9c13b00ca04ec0f9844f0db507ce01b813b038a1b2449286c5004e0b7c4c383c1054e159427f847d0482091423286c083cf04fc1f88412838b111c03286d6830f01940ea413b806e0aac21786cd00921dcc016813b144e0b3c3ca8183810e0f8c3cb81af0b32029e0c182d9014e056209dc02d02f612ac3cb81af07aa0f840ac819b02761c82094c2eb051d046e1a9897b141100de094845503ce00dc247874303621cd415d82df0e621bf4011813d085e08040ca890f078216ec21487470aca13144c1873c806f079c22a8129006e123c0c3811b089a1dea08dc11b089a1c3a08dc2bb089a0b7c0e2804b02361ea44d882f90f61046e05e80f102361ca20e2c18d03621ee40e0c3c9044d061e2268756806f11540948315091e00dc381877705c2035c1d5877d05f216c43bc4037891e0c5422a812905be00dc38881b1009602f438585b105f21c3201bc45505760b7c18a81e7004a0c7c11980d707460c4c4ef80d71306158c28c81f3069e0b6c2ae85690aca13fc4d88313027a061c01281c10872071415882ad000600dc24a88dd010207fc191423388aa079c18a848f05760c7c11987aa830f06540c34233832a04a40d884550576079c155842f046608041668622863f1d4c4d882f90ea90c5622a831505820aec3ba43158252079c22a831505be0b8c2df83990e050c5609481e708aa0c7c37f8703032a10743468691053e009c22387110362012c07886fb048a11f429f84ff095e15c415389db07820f341e18429062a0efc1b483a70c590c7e09481e7091e0c7c1cc85bf80960eae0d8877c873302f4078871d02361d2a18fc48f025211541d5804b03620be43d98399063e1e8a1d5c129091e079c22a80f1055610bc11985bf01e2171422780bd04020c0408d872b0e5e1c9c0d881950756189a2e2c399063e1c8c14f8a2b08660cc22dfc71914921d422dec4470e8516b6223877c891f111c22ac1e7009301243a7441185560a96513877283cf246c094414588aa0a92094c1450d9a05140f382ab085e104439c879507c61dcc1678a27010e1e5c0d7841d0252123c16c8599833618e2247c1af06aa1e54225879a82530bac38381290f2110460a281e7091e1042255c5d1010d123e2e8808702fa1e5a208c773028b05142088443889a1b52208c14503ce05f41abc4470dad05160a28065069711343a04145828a0aec0f38065010e05f43a141e786ae012420881e706960aac05082cd05760b7c35f86cf074e026418f844f0622171436986db0b820eac18c44118d86079e03281e70e750d5e3a7873100ca1b121aac4c508510cc6083835706a60cc2119c20b091e1214105820504661044234821307e1079e16082e5003e079c24180430a16141427f856906aa10e41568321074b0be439f434b8ee6051639a80a580ca1b22024c5990ee60124052411d832a16b2024c7390f2e06c420e804b0092) (ReplayFast.packedGroup 6 0x9fc112c6310c96097432c41e78eee079c429839d09d9079e18c83bd0ee907260168075063205441ea81e7028207241128283056a1dda16cc3d107aa240a15ac30f0ee90a0e18c885310aa0cfc1ce84070ced089603a802d044a1c2c13fc30d0e110896188831300ea1e720f3c319024a079c11288e510b20c4c0e4c1c90c21089619f81c9061a0c4442d41e7863223544698851067e0c3c0e4c4070ccd01d61ea807502630504092c03b0ee501d61e8815104fe04c415a83fb07aa240c26084c5005a0a0c1b5840500ea049406f8706824b117406f871480eb1304262815104fe04c415a83fb07a20f54481828306d607240a8827f02620ad41fd807505b21304016802b00220f441ea890306120bcc4bf8225043e079c124894f066604943ea88030b861f1a184c3ed03ce0ccc36742b585b20f5415a802b0ef61b54045833c856b0f541e1413185b2054401583d5084a121c2628095087d01d626283d504d20f541e88151098a09fc03a813106ce13041fd8283893600441e883d503920c24271861e83930ad429b832c8263240c24083fa80eb0da413f84c501fe00ac00883d500ea0e141d68481078602d40e4407586ce0da416c827f02a600b401583d5084a0a0c1df83cd03f20f0c258813100ea1f2440385c30fad01d638780df00ea17fa258c12f03f10a0e008846c83930efc14181c888db0da44a742d9898a0f54240827f02a20bec17a82d907f60f543de87950707113c3dd42819042022c412427f87aa0b4a07fc0ff02a60544212828081ff12c407f84d509a2136207fc1510056109407f890104ee09fc17c855481ff134c27784c5070612c454580fe887f07c419e40ff82a600b40158011084a07e407f810102262732140c4b1005a00ac008843f0b560a044c084c509de02ec2ad443f805611b4277843e8ab703fc0fc443f887e156a2b6c2fb067911b625884d908da09fc2adc2fb0aab07a419e44d9939e0bdc26c433f8c32184419f86128a8f19bc29c867089130a7416f857a86d70dac2444519907e1f2c07187dc85371d5c0d788f684231c8410880650e2d084610880e50e49084605e851900ce1c6c10880670e36151c39783b1052a131414d454788ba1ca228cc5190e46151c38e80bd13861cbc1f982c501160bec2a5c44f0e5915261d884f88a8f084428cc0670e350846395802f0e39048e10a82110245141e03583510626260c2ae85630a42146448889ea89db18d4327825d0cb512a6189835f0b0e12bc4bc8156882726cc00880b5129e02e41ba82790826092221cc0630d8d08e61738438812b08e42544093812a024a25ac5ab085910ce19082db072612d42c9843306f912d616083210ade12d2204c69b001b003420444e9883a15ea12cc4190af507fe0bd801282ab067412c400d8d3e1a64006802f0d0a1a640aa8697033a07fc12cc13d0796106c174854304b20f7a273c19714250eae4ba83aa89c7107c20444db808a1ada204c0450d3d101620285d90812180a202c407080a175a236c27709b50f3608a846c869f068c19e4341879a1e241a04063869e018c3b044ab8eca019c3c8439982160e62253c6c300c60d3c44644958056011a249c0e301a220ea247c6ef00c21e42241c72100c21b7a23dc19b14fd11e609086d101a21b02090c0e5019a1c9208ac121022911c601b873688db1af4366805f0d850f0e0a0803b11ad0a0e1e182830fad0f0e06680d910cd07262fb86030c0a138c1e140398072072402a4455887a22f422388b6887b116c22488da88770af44ae856d132510e618989de836b24e40da896688530bac1534269894e120423f8426843303c40d88937129e10b20edc4930515057609e8245043209a40ed815d0a95108e20d862a882f0a741738a0c8827119c23a858106350f3e215842d07a60f3c21e441193da25d42a143f1883604f4211893f03150f8e173830d05460d921efc0270ab50f6e233847307bd0f363c4877a8787091444440798166163203bc0b30af501d603b807500f101de2db80770bd50eae15e89ec860b0c1405c43a7864219321ccc2e712d907ce16f81f287230bbc2bc437f85ce29aa1abc2e714dd018e0338062869f019c526434b8746228a1a2c3ad13a10c8e0c7867c863f01b44d641558ac205520c1c2e503050c761628614859706bc192415785ce16ba0a5c2e102ad04160a5891c815704141cf830d05ce0d442c189df01561612164c10513450ac60858353072607ea13ec5050a0e15a425789f507ea0a9a079c0f312dd095e079896484ab039428441a5834a27ea128c27304fa04da127c2e70af908764cc84268437044c4f74219848a06142a48268841f063c53341fb86420dfc15741f984ae09440fc85e7049e17a20fcc25d04aa17d20fbc1f703f21974273868083f31394276866283ef13ac27484e30cc1079e11289dc81cf131421640b38a5615144a4408d86160202022c08d00b61a2404680670d321a6c046800d008a1a5c0cb81fb0d1e02cc349849f05f61aba022c08d0d5a07dc16581af068a011417a82ce808b0bec23886af041e087410c821b05920bd4022869c811b0234342405180a21572046c69b001a02340f3806103f2039c35641f9811a11b423d831d0d5a1a3c2b081f70d321a5c0fc86a483cf11ec236800d011a1ab4073831d0ac2079c34d41f98362)) (q (ReplayFast.packedGroup 6 0x12741d3428b824a016c14586c88487008c121428b824a016c15d86c1024a016c36782b1050b0bdc3694243827a09140ca849f00d613420f8c1250556017c193806103e2166c12180e905ee1c043a480470ece008c008833712d60aec3b280e3062613cc1fb4243866e0184155805f064e166c01a829f0e021d2438d8025093e0d4c278422d90e2134c26a41f18cf60492095c3ab13b5049601a841f085e0cec09281b11356012c215842d005202f41e984b704161c1c3a783c103b20fcc1008195051e14b429884630a1e15342d2826d04de140c121828503da07c40dc840d00a618a409584eb045a0a2a092c12508771d8402e8738824b0cec01a829f0b3610ec0d889ab07ce272c00d80bd01d20c5c17b874f006a0a7c383848d14160492246c87f091a23aa21dc43b0ee5155642888ad00460c5a21dc33b009e131c2a8859b0e0e038c01a82f70f2610ec3c74551891e230a263c59b12ce03dc49c818d0022006c383896b0e9e08043b0835b0e410c5e46a88ad10a20c5c43c433b8ee60cec366804f07e6165404541fb8fa620043fb835303f512361a9849e85430fcc15582a086ef266412442a18f8a208c150808a800316140008a5686eb082c24884c706e90c16078804a815b1234056831a84c711d4182807304c5072608481c8824b0c4c216842b096e0f0409242af869a079c1bb82ae8a7b022c46b41738f2a1d840b9874e8a6f0684371453581ca1c2a291c4590db5146616f82e10fd90c0e181836c89fb24e4008896a89f703a44b744f3871a13c617b876689db0b8416f877689d303dc38d83e70e55138e06482dc89b306543ad44d5919a158445444d380d6091409e849f09a313f416d862a8963008c24f43c78e960f1c3be44a385f61eb224fc0c900d604f412284fb0a4a169a24dc6e505661b8a24bc6e702aa1b8a23fc1550eb50cfe068833e88e30aec37340a98a4614f4054445f84020512143c28705121dba22ac7a5006e1bb2214c4bd1279102e37a80370f7d01fe100830f013201fa203c0dd0aa226f2202c2c713090ff61a588a087ef0d340f343c3832a2542193c3f706d60f0c1e64315948a0c9c2ae83fd06290fde1fb87368807100c14741ff883606540ff43f787ee0daa200c53f02ee169a1fbc73505be0aec1fb891b0e6210040aa87428803246c398846b0dfa1cd40d88201032a04f44bc890e87ef1cf415d829f07ee1d0c25e82df033a055420d8a3d0e621c5c4b781ad01da1bf418980250abe115c1e081690e810fde15d81b10ac226ac39880290dfa260c2b28533032a25e4147436b86d60fb2059c0b309110fb637080610e650fae0a483f713e90fa6189835e87a30d440048a7086d70dac1e1c2fb04950dae17d836a86c30d341c68360877b002451e415d804608040ae43a1861a0e740f34239869a0e3411c436b8e66114c3a2436784020d6e064815c83ff14d4147416982f607c40ff81690b4618fa1abc34d071a079a19fc41d06a2091419ac0b304510cce0ca828e849711c43a2416d849607e20b3c167081614e20b4c4910ab1056e06585068107030c0ad407f8106000403f401982d205b400c432b880214e41fd4329803a29da0fdc10b072a07ea184c05b10350c0646780d110ed0b6630e8742856b22c4422835710d50a5e03086e885071e2c15d879684ff0914437427d834611543be427580d21cd2138c1a304c106161a7818484bb09743994269804225da130c79700c21bd212ec05f0dc9029617f80a483fb008c0fe41e181c60782126c19114e508a614f84e883b702640ed40d3804210a204ac47f012902fe05f80d2844b0b9c1ad415b833a056a0a5c34d0295085e15f827c828b00940a241fd834e09d20f3c2e713bd061e177818683c30bb44f440ab818a02aa003c0cd000d04ee176813a81df049c07741df8336127a0edc025134907260858716830b1b24033877282bb091409e815d03c2077c0a481850a59071606482e7004a141a0b5c2eb14b1055e0e2824d04c217e20a8c0df0a1104061d0821681ff03642e940e187aa1b5206cc1fd00e6187a03ac32905e20caa015c3d505a600ac0a8802d00ea03fc070810101b20f5416c816a81b30ebc27880d88203054407080ff039213c40ab83fa81b30404202851901b2037406a87ce839303fc03a83b282af054401583d107aa10940ab81eb067a0bd417d83e882d709a41fd415787a20f541f5816b05e614e2070c0ff071201d4016802b07aa109425b83c101c2079c3d4877b0e1e07243d840e181c200ac1ea81da81c303fc016802b07aa12dc1e082250ffa0e24177885f11ae038418989f302ad089603a83d511d9079e40287d10fde201c1a682e7062617740ab41c9869a0bbc07084a881ff0f5407f879501fe01d4016802b07aa10940e481db8daa016c17c86f283930cd425187a90daa1dec38787b100820d341c684a882a7126c24b83fa8283016c377412585ce27940ab409589e6025207fc07502a600b41ea84250632072414b80ff024a089408888d511a60c3c428411182221e4207fc3d5039209a42708487095a08a407f8297005a01d418c8153084a05040f381db0e161094016815301fe01d418c81c9052e121c1ea84ad045209a4270814103ce076c12e83010cc90976188879c83b7097418986650cd61964226845f07460e3413881da84bb) (ReplayFast.packedGroup 6 0xd341c6875f064e06c41f3859b0ee202f4254870483e31c7c0ca83bf044d079e3bd8729038a1c3a0e0c76501c61c020c0c25d00d20fb20bfc0dd01c61bf20bcc0e302e105ce1d18a4e82df0b841b0412585e6049401a8780800702c40018052824b0bcc17d80350203248436540e1840203542f440d3858a0e8202cc539088101460288059117d014602887c300c21f9a028c067061100d617d803500a215841e64051806a04941e6805101a6036621d86ea81a7049401a83cd00a20aac4d581b1005210ac2168341059e121c105870704661d3a028c2ab064e01a402f825d0dc61bcc4d581b1005210ac36e86e707820b7c1348970806b0bec01a80510ac20494155833d035e0d04167804501c2173c25980d901a603d42328721019a039e0cd85e081a701442b0833d131a0f0409282ab068200d43b980d901a6159c28682eb0e0e066c19440d980a2158419e80e1035e01142e784b3131a039c09282ab059e0d0401a87c501b211940fd82f70ff5036640086b1096613043e680d90fa6091406485f705ee0da44e7865509ca195a06cc0d90459038607080510ac20cf409282ab068200d43b9808b0306008437587910336039410b804281c300d402885610d9901160e7828d03d900d617d80510ac20494155833d03b206bc1a0803501ce011402d828108ba1be2022c0510ac20cf401a898d01c206bc07381fc806b00d402d86ef0dce016c0cd89fb0dd900d60288561067a1af402885610a3204941558341035e107c02286c90daa1b4401a86bf02021b04068810d80021b3a080c68703fa0a542cf81ed02f205bc0868952806b00d41898983004a038c2ae85630a1e15a448881010db60a5417b81ed0da60abc4fb400186a20c341ce83a100020d7a0b8c313004a079a0afc197031d014617d81250556057c19e859b068205c4375815f024a0cf42cd82ab068205c40b982cf02fe107c3a784c70e0e06542a880e30bae03a4028417186720b7c0b8849b0de505c616f80610ed21d240e0870082bf06042cd812502be0aac1a0874f0dd61e543668773032e04f4175831482bf049415581810b3607c41a081d9042a1b8c35e8281032e1b9c172826b031e05c4066815f0dbe0f841bb8464842b166c155834100b61b1436a86c9032a04f416f831483e30aac1a081d903e21b8c35e8281032e1bbc37380e5031d07c627682ab0682016c36286d50d92065409e83148303049415582cf06820a7c0f881b113560f9c4e5842b085a006c0748999090e132410583dd052a167c23b81ed12c6072c0c082f7121208dc1c482150dd600d418b82b502221c1c100864a842b06c42158999085a121c4e584c90b3e0a540f681cb030208f410a83dd08ee082c25b83c107ce03a405e89ab003613b414582f7050a097c3bd428b8dc608cc36e4285939613b40d8829503da072c215842d096e0f041f380e9017a26ac00d82ab05ee0cbc12f828f0ef20c843ba426b80b61b8c14084e70dcd07f622e86da83e3049415581f1054a1b3415582d10dd6066c14f80350e0e037c3a78795040204f412181fd0e420bbc3c880eb06ea17aa0f8c12504d6016c37186dd0dda1bcc0f882f70de109ae092826b0cf20aac16886c50d7a0a7c15580350d9e1afc10082430d820bdc07586d306ea01c4190832d0c9909ae142805b0dc61b7413586f2850b1b1436786d10daa1afc1458284851f19cc1fc83ff0a8d09ae172815104d6142a145c2e101c6279c2c5826b8a6604f40ca82010046100a134c5650a660cca0fec2010046010c0fe850b0a0a14cc2b483ea845b03ac4b541c1879208040ca8926831f0f240aec2eb04d1014614f82ab006a0574030818f05c208b41618051051e21a40e0886c80a3211c41c8843048a01444b8422d909a22ec1478874831f212c11680251171057614f826b0aaa0574463884910de0afc0c7415d853e1554173815d057e0acc435818f108905763ab885f02ba220a135c8b11186216c0ae887e83e30b940a885050ad20b0c4c98321000a0ab41fa81fc824b0bec0f88561024a0fcc19e82b1054107c614581f1135606c421583c100520bec09282a708e21b8c37386dd027a065416f826a82ef1af436f86e3143a1b74172813d003e010c483817683e30a2c0f882fb024a0fcc158c4710d7a022c37341f185160bec0f8428b8516049415582a706d601a417d86e4854f049417d86ea80c7018c253843900d21b32145c28b0b3615b2145c125051615b42ba80e905ee011c008801b12d61bac19c84710dba0a9c40e8239103d0a9e24786f10473038c11c428b824a0bec145428f848613540e288a483430684100802306b5063e0e28243116105760c7815c85171b9429b828b0dc6008c36e428b89061b8c1b386dc82ef09140bb84c283e30a84092c1250ac2013c095c9250679049601a829f0556049402f832703e204ac2cd81b113560f9c4e5842b085a006c27680bd01d20f0425b82f704be1c0c3a582430e39097e15d82a704be1c9c38685070f4d097e2b189110aba14841b0872504be1c2a095c12500b61b2414581250556017c193805b05760b7c3628027051e271c36982b10da21b3c186812a8563271c36986c5004e0f8436783c109490a3e362802705761afc14786d10626038c17b83570da50a3e36286bf04020aac07582f712d60dd416686cf0da6)))) (q (q (q (ReplayFast.packedGroup 6 0x226407e812f88a2223207ec895069a138407e812f036226ac0258029017a016441e412f8032226444a829d0fb60306010818681271184060803d0032113c3b6844f072e006409781b1009a012c049813986d210b2049c1b11236113c389875b09b20804049412f80321b62057c0af0e89030600b803d0032113c097876d089e0e5c06082ff0db21eb44d589b100521c4a060c7e1113e06c44d5804b005202f40b38840815f017c37b409389c212d40ab8626807b113c00b801900ca1d1200bc0170f26006400b844f0f69005e05784510182069c00b876113961b3200bc03d015e03040b681a705ea0a7426684e100320bac0108139117e10740cd81cf01d6298c0878553143e005c049884904f6037c02186070baa0dec28241cf83361074437827f06a6073a09cc03d12d20304057844b099a138409c892505d607440ef872083a3066c20e88af10d60d4c12281cf819a0cd209cc19b0032107c167834103a206bc14d81cf03be220c0758553027218120e8c4b50c79069e0b680c1015e00f40d3879105ce1b342ba859b0926103c20b8584834f03040b6819b082a1e420b6c7730183113c057c1e5015e00f400c80c101ca15d42cd872d03421c4a072c0670db10306033875b0ac21b62057c0190f3200f400c80c101ca1dfc3b6801913961b6401e82df0032066c25c816d0e26154c39687a50a760d4c12280cd0a0a14842b482f5015e078c3c6416d94fa1e92072c0e500321db2072c0190eb6249422e87ba81830064072877f05be069c46780c10fd215d42cd8877060205b442741a7872e069c36c87ad0b360f9c0d8834d0e2602f402c41a781821eb20b6c2450b52278c20740e580321dfc0b688cf115603942b087e881cb0d3400c802101ca034c465416d82da1b6448d875a82db072c3d6403d834e11440b6803d0ec1069e0b681e483070184378416d889e00f400c86f7003201843b6403d807a272c1f3859b036202f40b687730f261e44383834d071e01620b6c03d00320f9c07480bd0b36272c097829d05be05b43da87270f4e1c341a8836e82db00641f380bd0b36272c227839703621eb43898167869a0162097c44f0efd00f601e812f0d99055e1028485046207da097c16d007b059c270808f030607440f8874f0f261bac270808f03ca13340ab83f30116006424c80f503ca0ae40ef872113f201b4232831f00e20764204894f049227fc08d846f025e00f447f81d703dd055e38381a705d6006410080df099e1c8407581eb06ea260426e85ab02ad07ae07581ea83e3060c0e881e5089600ec10141eb86ea17ca0f2c0190f3107463b98183830623041f983e50115060e00c8182839f135c2d5821c8397066c20a416782521384047801902ce1dcc14e81cb0d8a1fe43e287ff0ff60d340ad41cb82ce1e4c3c881670ee6138404780c10e9d059e0b3816d8032072a0b3c4e1011e016c37186e70de20304377415b827a10740e3819512b103060d38414811f158419e801902b603040d783d502f60a444e283d703d625cc04740c18032059c060816d0f29030606081cb889e1b62060c05b0181060e22e83828253060c09481fd0fd505b6225879882cf06dc3cd415b8ac210b40d7833c80330bec00c415385ce0fa20a7c0df0a6904fe07484fc824b0bb4214410185da0ef205fc02502b5024e008809280271204009409585d60862037c2df0809016617384a880a3065405f4045853a089201ac19907e100ae14a8548803300d41798019024a186c0284019824a15841798035045a04942b08125035e10ac0228059006a0bcc11384ef012a04940d784bf0056059c17d801880b304940d7805903a207b202cc03505e601460808780808b04942b080448033107c26d8341059e07d40a9832b07f6187c109813f00de0062022c2fb05ee00d41798051024a06bc215804505e6089c02c89cf029e059e0b381e50881053e1798035044e0114092834103ea0b3c0d7809503960caa07fc46908e61322022c1250ac200d4179822d008a2634092404585ee04941798035008a0bec10f4045806a0bcc113812506820b3c02280ff0a3e059c0a782fb02da0da40f8416d844e03fc28f842502da073c0f6416d85f604942b08236829f0edc07e865b0cea19dc1fc84eb11c503fe4cd8226808b04941138425047a053c02283b309820da40fc822301fe05b20fcc125029e109425981f8808b049411e82270a3e158417d8425008a08de1798035139e07dc11b423d824a158417d8227084a10fa0e5c1cb03d508ee1938890843f15840284059843e09dc139805880df01bc4ca423791c21fd402d882a81270c1c0494227844e049411b81b3085908de1798035045b0bec02842278b9e0492049c093065d07d63f9808b11a1004e2ab823b002503f607e8227045a07d444b41c983920d2440b4233804a008435f41f193420f3207ec1f101fa226a116c39b071e2252113c3a906960e5c44e4219804224b210bc2f50679055e0ab85e90be2094c2f34215842a1fe407187cc842b039406f885a840714f43fe41fd85ca14620dbc1b70db507ee17a83cc83e3080c1fe4125824a00d41798780824b0bcc01a874d05e604940fd803503e21d7c17d829683e30bdc4e582fb043206c4216811f0f0e1c7c374810b03e107ee092803505e60bec17b87850dd21e1c170806100be) (ReplayFast.packedGroup 6 0x14e0278067018a1c040998767003e02042b08749004e1d9402989b10e65031600c876d01021d9400f82df13720312099c0190eda02042b0874905f209742cd81c10e0208040338132818b031438d41338eca007c189808105be113c0e281450ede1c6c04b83af02650206031801f069e019c00c876d029a020419e82f9098a0ec410b875f0ece1d8c166839306420c0c33640c181ea270a040c76501021d9c19e80190eda1d8c06082f50ebd0536227876e81030be419e40538b3602042ba881f00a62032040c081107208e443940818032158416f80bf109e0584421405b8032249400b802b1012202c3f2841d12d2069c3ec402b898a0ec414a89c300560d1c27a80f5084e0db4206831b03de11d40e684de8047106c011401f803e1d72016c2670299007e00f877700b60204016891b0e960be43bc846b0e060f1438e813f02dd0206373805b003e1ddc0dd80190efa061449c859b12ce246c00d8703027e06343a5871d027a0804122806b019208ac29f85410a2e0a4c040893306160d143bc41bb8dce007c3bb805b0efe06144e585ac80b7007c3bb86c900b61dec0dd801908ae1df20ddc05b0ef611343bf405b80b61b9c17d877f037624942d641bb80b61b9c032873505ca1d2c4b481990e3906d602d86f4824b0664392810f0aa6053c0924199833214ea0d9c73d00be1bba0d3c11d06a62552082c1af098a0a541aa84f9020a07a41ec80f909590666483811c802b043c00a4193822629a200fc01f0eb903162b081610e91008e0628351033a008a0c1c0dd01a21c5a0bac6c1014e1b5a092c19b0a12241c00a40098e560d4400441018da6019439f400986b21b5c3958121083a066c122800900ed02ee053871680ab1e8c0808722802b10744b0847d0372090402a80150175008e0c18124803f007c011817505c2064c38e80a70efa15840b0874a832703a41f385ac82eb064c0b7c03705ea1dc20b0c351083a04740ca84ff001215c207dc1b11356012c01480fa80471dfc00c877d0046029c38e4023803e00b43bf8193024e00643be86e705c213ec3a584bd03660f1c17b8779034e12f40cc813d00460804071816f0b1614cc27f854f029228fc137845902c2070c0ba41b389f61d2c0ff81a78b361c0a0c9c6e7030b017c39a4183848a01e2053c19d020100b617d877e803f1b24016874b1182007c053877f05ea1dc417c829f030e1de2053c2fb118100b6364805b0dce066c0c18703005a0bec3bf84470efa06bc492877b05ea0d041678771014e24120c1c19b05c21fc417a85050ee20a7c17d877f141a0be43bc4179897a0b9c1e582a902f2159416d8a2c82f30b9c4f282a880070d4c085800282db0b542654157920e1fc203ec07d06fd04e60e985e480fb0d0c03e412f883a06f41e8825a82470e341a682bb02e1045614e82e7041d03fe035825a81b30b9c19f40c187260c841608433053e0d342b9856b0b220ab421b837c81270a740604053871a0d340bc4005800a1dac0028093000a014c12e87608127068c3ae405381260014029876101b206d43b240d98eba1d8c14e830d069a0e341718a3480cf1d74162876280a700141a7875c800b014c002827500a61dca002c005036a014c364806701fd014e0d1826108b6068c0298260816f020451b826c80a7068c06c80050346024c375833d01ee12543a7878f022a1e041798a3a800b00143be8271000b116c3b981a30aa2068c06c81a30dd6061404982e903460a741a6841b032626dc0dd85710a22256427f80050b2e014c12081030216120c07480b6823f07842c48982822b0af42084109861a0aa42c480fc820f106c4e440ff869e1dca07ec34d05da0e2c1ae40e581aa16d2070c0990f1d024e049876681530c341ce831d01c627ca049c7930306068c3bc404d81ca1db2024c6d900b61bda01ec05b02ed005e00b8793002e00f43694017802e138400c809301fa03fc024810905320a1c02680f1134211ac1ba80a908a2229c0708848815322d40708862809b0e6c00c804d031a06cc08a84cd08a221bc13f80c3020e29540548590822b232444388b5034211ac431404d873600640268799099a1144437833110910426024801700c5012607f80fd0736024c00b84e100320a2402481b1009a1e642668109006e012c07882f510ae0cc443d4109803206c425a804d021203c44b7893706ea02d409182350bfa18bc1328648821300644a281c9023e045408440498126005c00c87990092005c1e64115896a04e42ea41098392047c08484dd0c1904260e4811f0c1d03fe07e839b0126005c2708019076e0a2407f8299021212ec32f85ab0cc213343cc410991de114446140ff822a03f4049801709c20edc1cd8019025e06c407f88ef099a05b448d8195116103fe0d884e1003212d414e839b05ce0d3406e84bb081e16142bb8157099a1a0c1c0850101fe042421884350cfe190c29382f50dd5055e25d82890032246c4d588b5005206544318201080d04be08a80fd012604a43c8812f053a037425d85a0825f006447781cb0ffd0456049877281fb024c00b8019113204bc00b8093111e03f408a81a709c2006444c81b1096a13340ab84e10771055e0d8804d123620f40ab888a834f0e5444941158032226408a803705ea08ea0abc1570419045608a87da82db12d432040fd8032)) (q (ReplayFast.packedGroup 6 0x1314047404380aa008416f819b00e2010c28584ff009204b436f404983be0122015c2c7005e00ac17a8282805701540178019005601c449280478f7601d4394403980aa011c0cf8039035e066c0ae83c106aa023a023c055005e011c03880730e561ecc1a980b3013901ce02a8925011a01cc2268728811b06bc00c819b0f7605741e0835508ba1f02039c05500e6046c3cf809f0e1901d608d87b080e724940d780f505ea0b3c073407180aa1d643aa871900320d4c059875a808f0154017815f00561cac0ef809c80570064015804680ab033410840478f76077c394402b803200ac00b87c103be1cba01cc08b02be031a004c001075a002407581130326086c03880730afe01d41c340098002014c00f82df001200e407b82f708d6246c2d984b7007a0aec178874d012e1c1201ec44708fd00e600f8053001200bc22382f70db1002600080530012272c4b3893901ee0d14274846b1236063400d85b306161c443ac84b7019201ac1008245016d00260008053003e002436b82f901190026023800900720be40d78019075a0b7c053803d03361b6422786db098a0c94082403d803200f402a86bc814f0ae40ac803a807b0574045820702d60f041f9818905a6172201cc2f9008e00e4362819b007900e60ca801905f2011c004817705be029c16284b900722992053c055031e022a02ac6c10d7e1b6436781c714da15744c5404785f203d44e180190092113c0db403983321c8a004ca1d0d82032435f4001801200e4029801f008e000427d80cf09f60b7c02a84bd0b36029c1c6834d01f206a41e580bc81f30a7437f8313020d02f625e829d083626ec4fe40a78e1a1d5404bc3cb03fd01563d9838d069a166c38880e30bb605c2000c2df053a00043d387250f560d4c122819d08360b742bd80bd0a8a25bc0c5813d0ea5000616f829d1432000425e8055014e1bec3938313071a041a02ac001012e095c0c682c500a9025e07c80a7012d03e607980a701a7055438c40978df6047c39340478012025c0748113016a004402340cf8f3a1eac3a982c502a9025e01c801f00a6002404b80cf05ee1eb2067c039003e014c0048097018b111c3d540978002025c162819d00a9025e25e859b014e1bec0ce815508360094189871908ae157c0d681e7078205a2000c5db0e56034416f80010f45002601c8053003e025c00480c5019e028c3698a650dae1b3c1a6838d097a0b7c14e830d01fa272421082a2819f007c02980c505ea033c36b86d303aa047c2a986be819f014c17d801f053a008401787b3030e1efa062c2df138e0be406286d70d7e12f405486ce818b00bc046c5db033d002600f80530072025c004808c814700bc0da4009803e014c01c809702ea007c0298039012e00bc004809d85f61efa004c01f00a600bc16f8008812f1b4401787aa811b02342ed802f14c902360cf86d70d820314367403980a6007c01c808d07ce03a42b0859b0032025c3d687a70e4a1c2c1e28752812f26ac00d83e701d2158405e859b00322864069809d012d023601c805313560be400d83e701d202f42b0859b0032049c00f829d011a1eb439286ef0e161d4c0358201038e090c09e819514da00cc01885150a5a157403d8149063a01bc04d408d87ce03a42b08019011a027616282df09721c8c0b08750811b26ac17c801b07ce03a405e859b03620064046809701a60d442a5872e812f1c8c0e28708811b0a541d7859f03da03e40b281d70442028c1284081802e06da01cc01f00a600e4532801f00a600e404e83e48073025c01c80810da21b4c1a686bd00321b6416f829d089e1b6c14a815b0d8a11344e280668073025c04682f50aa608cc01c86d10da61afc36580e3024500e6087803905ea006416f80cf0f5a1e14092819b0ea624940d787a9059e0fbc48240cf8aa6053c00c80cf021b1ed42ef8356819f046404ac30d0336025204bc08d00320b7c4e3811305f2012404086d10d7e038c189844f0db60a541d78137012e051410086c502fa1134033408180320202046c10d011a006409080cf0f5a1e9c392811b86a602ce122819b083a02ca040c0810091033e04681210032046c39687b503360e340d580cf078212dc213411b80422864069811980420a740c3879e811b0234086c6d10d82034416f810c811b048404682f9028102360108019011a1cb41a880d30f49023617c8081889a022a033c08b0da9014e00f813f011a04fc399808100a6019c38d80f1003e0b7c00c89a1060a1db43a4818d08d6107409e870106ea035410089b313e200440c080b9016a11b417c82410afe04643b3811b05ea062c2f985ed0ebe15141bc8228827f020402980670e3604ce235813e80cf014c040801f00ce1ccc235870103e61d8a046c1a304b9019e033801f0102014c235870101ee12543a48939003602340d186e50ed6032403584470a861db42ae82f70a4224cc3b3408d840203240358053010200643b683c5023a1d9c29f83450a2e0232029c13300a60012099c067003e014c0d1825d0eca04cc38d89c70e02260c2b189110eca007c380831300a61dac16f81c1097a111c1b284f30ed904ce3b28351003e014c3b582df053a0772062c30d073a0d4416f829d097a03444e4842107c5014e3b28081003e0b7c14e80190ac21db43a481330ece0d34029815b0dc9) (ReplayFast.packedGroup 6 0x434072405182060414028846b024e0284078805b021a042c057410d8416122c2488a3280a311ac028805a815b00e4056807281c30384057410b81320392028c0af00a201ca056c989123e076a01dc2d3024e028401e80af00720264188803b0792170405685c6820f176c05b80c505920202082c103024e0f32081c0330063009c0818035006203dc08240318bb6011c01c8031089200aa018c91b0b36016c01880ae820700d407b8105019a106407b8103096e11144ce8066820b272c4e1802b08a2019a081c0f712ce125401c818d07be016a000c0010221038600080e08203000410a40fd8002251a07dc00111f503e600086a081cf00043ff40d580021f6a067c0010fa503360008796818f000446f40c58002218205fc001116d02f600088c8817700043fd40b980021e4a05bc00111b102d600088508167000443140b18002216a057c0010e0d02a600088648147000441e409d8002212204dc00111b5025e000879881230004462408f800221e2046c00110750206000888480f700044434075800221aa039c0010e4101c6000887a80df000443740698002215a033c0010f350196000878e80c30004459405f8002229a02dc0010e9d014e0008844809b00043f1404b800222d2023c0010dd5010e0008780807b00043ca403980021dca01ac0010d9900ce0008790805700043b0402780021ce200fc0010fd5006e0d4831301c605e2001c0f106e50006000800308b6007a004c191025d000e000877d0002007c00c84530efd00060048003000207640d1845b0de9000e00c801b000600ac2b0875b004e1eb423580010e2601a403083270dee15d40d0872c804f006c01380190036000c015878d05760b7c000859b00c21c4c37b80bf0aea1cb2015c04d03b20002013c32700d2000200dc01900060bd437b800980c20002001c4530003014c00f80010006006c193805f0012009c078846b1366246c0258011036202d405c89f104f2092423383db070a082c01982fb0dd211c40154033806a0bf4023803901aa0822004c32700be009c235891b0066002437486e30dba11c4028802b003202ba019c2fb004e246c01980398eb600dc3a64033804e11ac023832700be00cc396878d03e61152019c03700a21c7a013c32700ca0f34365803705f608ba00dc0010006006c0fd80f10825006e00f80530002000c0fd891b08d6009c02f82f500360022013c01f053a1c5c39886fd048a04f40ca8243019201ac10080270a4a1002013c0270a2e14bc257807b02920c74037809102c6026a018c3c3137e00b61e583328057125c37a401b8dba07cc37640038002014c00181b3094600dc17a8784800700ac001800100a6007c00d802d1372006416c82df007a017c36e84bd01521bb2016c2fb00370a7401c8173003602bc4dc817f005a0b64018805f02961bc2016c173036200b402f80330db900b639f81670df9006e0b9801b097a26e422382df053a177c3da841b13b1006e0b9804302fe00c400d87bf0e2200b43d9401b82fe06c44d5801b05ea011c02d878d0576043202dc173006e059c3c340478e2600dc38240318e8a1cfc01886fc8087013c01482f5135600d201cc9b905f202bc01c844705b100f616f86fd097a02a439d40398362158401c805f0dba1b8c18981950dba1bb40508319013216e201cc6e10e621bf41e1853f095e0c7439d403588161e2a019c1670de100c61a684170b0a054a016c4170b0a093a015c001005a000400f83cd05f60f34117802b0d86037417c8101082e16144ae86ce80570a740108065030e0e92001c00100a600ac00181b301f603142514003805600040018053003e0b7c14e80fb0062002416c80330746008a018c2fb006200f41d1804f0046102c17a878a80671c5c5308742806302ec3a1402b80020f3400f805300020bec1178037005600b639e80650da100ae015806505ea1b2a015c6c30e8a001c38b40098e2e017c36f400383061cf406187248003014c00f80010012000c0998969005600b40518a64805b00ac4b4819f0dae148c0158969033e1b5c0aa86c5033a1af40758295076200b435f845700ce05ec3678295063a15942ae8915026a13fc28781b90206163c4da402d88ca0c7c545402b92d203ac4e180808007000402980031272006c4b3818d08d603dc4b78009003e00ac162837100621c8c16f829d06a6091416e89bb019214b437f83cb027a00b401a4031803e014c4e581468057007c02980010012000c01589390036259c0c6846b01ee25bc4e58127007200c4069872a8063007c16f829d06a600c40aa84e30dfd00c600f82df053a1d6438886f5048a04f425880c900d608042d380330062243c2948525079214cc28b84af029201ec4c5809a80731ecc0aa8754805711ac07b896f13960bec01c82c509721c8c17d846b01ee25bc4e58447005500e601c803d8e56111c3964039807a00ae3d987590e220f143df400380120004029801f00561b04369824506a600e435e810b00061b6400c86d7033a106c244852b0a8a185c058400386a610740e384890a2614ac001403980720bd40ea40398d821b4c1a9824505be0a7401c86d7033a106c4db84890ad6151417a822b0d9e2904365403985be0a7400c805b08861b62015c02f007200ac0da803900560b1c02a802f0032010c02380498596))) (q (q (ReplayFast.packedGroup 6 0xe2b08002800f002401340038012009c0088019000e00040018075048a032400c804b000a0be44b389cb00c2063402f835309961912003c01100060064002800b05f2272c0038091017a0f1403740118012000c00c80a3016a02cc0468053032a004c034801101b202c2008c195003202cc008809d01ee270c22880a880270bd400240118006023400280b50032272c05882e705ea005a001c00b01e2000c4a780111365000e006846b01e228cc13189d70005003617c8004800700142ba8003130e0ee2004c039000a004c02d80090056246c01a8015019a007c0064015801200ac09380050032006a004c005024e00e40ec81a30026016c2b080088027003c00a801300470014010c1a30071007e27b8086802700540098004802b00140938019002a006e17a801a802b0054093801f08d6018a00fc143024e038405080af01ca018a00ac019012e0014039801f005628bc00a401f800a0064093801b00e6030c04b80fd023a15041498a0905e202e2002c005008d0006002800080270bec006400f800a011c17d80008017001400c8000801307640314007815e06840394001808e00cc0048065000e0bd4009800b0aea092c07080a10632000416680a50b81002e0328009000e004c17a800f0015005e059833f00d1002e18c8001059a029400b84bd033a19a431883bf035a194c122800a802f01fc05b401385ea003c0098575134e03b412582cd014a0ed41cf86008027166c125839f002600dc00b400f935600a418c800105ea0b34052800f0142009c07085c0801f06c431889ab001e15842ba8117048e194c0ca824500e9001e0038064801b03340778096800f00d400382f9004e036c04b80b9069a003200dc097006e010a006c41d004a00e2003c00705f200d40cd80af072202e2003c55308f2001c073809b09720252003c039006a001c039400980660194004800d034602fc00681a30035005e01180fa801b003401540018002005a006c01f004e018c2b080af012e016c006807c803f009c03180971372064420e803901ba01cc07e835100f2274a006c00d0a35006e21e80b6801b13fc191400984fa01940048561006a0034255401585f202e2006c02b05ea010c0d280388013025c0048033001a00d401580af0aea03fc039400d8b3600d2004c05b0956066c00f82ef0a16066427f8323002a01ba002c0650012025c00c80cd05ee0012005c0d3011d001600d800d001600ec01c80b900660e2c010800501e600c201dc00d003603a40058033017200e4002896f0063042402d400b8172006c006803905d204cc039859b015e09141a9819d00d6032449982dd0a52002c211401b809e0cf401a802f001b009c018801900ba00ac006801b08d6028401d81071236016c05680ae807703c44b7805b01e225bc07080e5015d006e02783cc801b00ac02b8039006600d4186839f001a033406e804d097a04ec02d858b0b0a06b427f852101060674039806d01da253c2f1400d861a028418c80cd01c202bc00d800d00b5008e011807a8063025c004c00900790096173829d1286160a004c05d0056002402b803c802f0c3c05a400d835a06742dc4009806a246c01c80350012005c173805b137200c2004c035004a076401c800d0012005c1ac830d063200f41cf805b01f202bc05080e101ae17341da83bb0036033401d81b1093201641e78351056e01ca01ec009004d00ee06b809905ce0c3422f40258072002402d8035004e04c401d8017015626e40394017809e01440194013818e008c0384009802e004c0048039012602e2010c0af073201ca00bc017004200d42b08013001202e41a6802b00b6045401c40178026008401c82e7010a00d2009c013009e049c081803f0679004e01980130042049c0278103007e005c0d780f50092270c022813105a6010401e40138066009401c8127009e040c01f801700420124169804f014e022c0d782eb015e262c2ae8521132e01cc07589c30026010603384a10c7601043014025801202e2010c081007203340278127007e040c00480b907160b9c186829d083212f44ec40098072013c0938021007e040c01282e70112271c0048072811300e40278127004200fc0818025037e07641868359085e0c6405780e3011201cc074813881130b9c0044025809e049c010803f020600e41738025005602162b083e700b603a4018c16100e5009601284490199009606680390056013c0938021007e040c1868025015e271c079807300b603440264025809e049c010803f0206006c012803100b613ec0394021824e013c00b80810256008401a4081809e00d4017833c80ff02040e280c480fb038c03f404d835205e2002c0190009011611f8088804300e40988045138e00841758073038e11ea022c09f015d00c620c830d05ce0a741a88045019601ac01885010a3a161403e403185da096200bc01706c6035200bc04d002e0434085801f85de095200bc105009a00c400b801f02520a740ad8161069a033c4e380ba809b02140264031806a005c018805301620bbc0858100806300d40428031021b005c019410182021422018c19702ae264200bc027067a043401880f500b600bc4e1803900ce005c4e381df00e502262ab892f011104360578031010a00e4175815102170b5c285402f819a00bc01c40e581e2) (ReplayFast.packedGroup 2 0x401a819b001a02e40078005007225a414e82eb00e6015407e835300ed0006000800b0056003c235891b002200e4174829d000a025c057805b000e1064016800d0aea14b405c89a900e5004617d800480030004066400b800a00040ec80208007091406f801d037a09340b6847a8003000c00c846b0001)) (q (ReplayFast.packedGroup 1 0xd4004802f004d000e0038001001e00d400c809700160ec426289ff00e600140158003018202ba005c0670032025c00284510055001600c8097083a) (ReplayFast.packedGroup 0 0x10006008a000c0030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16893 : (runProg 6 (evenMask 217) (s16893,get4 s16893 0) p16893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h85 h98 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16893 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7015 u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u30 Z1324 30),(R u56 Z2659 56),Z5150⟩,⟨⟨Z484,(R Z7372 u104 104),Z484,Z484⟩,(R u91 Z1598 91),(R u121 Z2974 121),Z5851⟩,⟨(R Z723 u94 94),(R u56 (R u8 Z2031 8) 56),Z3327,(R (R Z6752 u4 4) u68 68)⟩,⟨(R Z1039 u68 68),(R Z2406 u39 39),Z3726,(R (R (R Z6848 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7114,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1388 91),(R u56 Z2754 56),Z5432⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z7478,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,Z1726,Z3069,(R (R (R Z6000 u4 4) u68 68) u104 104)⟩,⟨Z774,Z2175,Z3441,(R (R (R Z6771 u4 4) u68 68) u104 104)⟩,⟨(R u30 Z1106 30),Z2449,Z3823,(R (R (R Z6865 u4 4) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z7200,(R u8 Z261 8),(R u8 Z261 8)⟩,Z1447,(R (R Z2854 u117 117) u120 120),Z5493⟩,⟨⟨Z673,Z7656,Z673,Z673⟩,Z1823,Z3192,(R (R Z6715 u4 4) u68 68)⟩,⟨(R u65 Z866 65),Z2240,Z3522,(R (R Z6789 u4 4) u68 68)⟩,⟨(R u21 Z1161 21),Z2541,Z5012,(R (R Z6883 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z7269 u104 104),(R u8 Z363 8),(R u8 Z363 8)⟩,(R u30 Z1513 30),(R u56 Z2879 56),Z5737⟩,⟨⟨Z689,(R Z7775 u104 104),Z689,Z689⟩,(R u37 Z1907 37),Z3264,(R (R Z6733 u4 4) u68 68)⟩,⟨(R u27 Z941 27),Z2353,Z3635,(R (R (R Z6821 u4 4) u68 68) u104 104)⟩,⟨(R u8 Z1218 8),Z2594,Z5092,Z6944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7030,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1356 u94 94),(R u56 Z2666 56),Z5210⟩,⟨⟨Z508,Z7394,Z508,Z508⟩,(R u30 Z1622 30),(R u121 Z2978 121),(R (R Z5958 u4 4) u68 68)⟩,⟨Z733,(R (R Z2112 u97 97) u109 109),Z3376,(R (R (R Z6757 u4 4) u68 68) u108 108)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2435,Z3746,(R (R Z6852 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7138 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1394,(R (R Z2801 u117 117) u120 120),Z5440⟩,⟨⟨(R Z639 u5 5),Z7506,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1737,Z3100,(R (R Z6014 u4 4) u68 68)⟩,⟨Z783,(R Z2219 u108 108),Z3447,(R (R Z6775 u4 4) u68 68)⟩,⟨(R u30 Z1113 30),Z2455,Z3854,(R (R Z6870 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z7230 u104 104),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R (R Z1495 u85 85) u94 94),(R u56 Z2863 56),Z5607⟩,⟨⟨(R u30 Z677 30),(R Z7665 u104 104),(R u30 Z677 30),(R u30 Z677 30)⟩,Z1832,(R Z3207 u94 94),(R (R (R Z6721 u4 4) u68 68) u98 98)⟩,⟨Z904,Z2244,Z3598,(R (R Z6794 u4 4) u68 68)⟩,⟨Z1180,Z2557,Z5018,Z6897⟩⟩,⟨⟨⟨(R u8 Z373 8),Z7308,(R u8 Z373 8),(R u8 Z373 8)⟩,(R u30 Z1521 30),(R u121 Z2932 121),Z5759⟩,⟨⟨Z699,(R (R Z7800 u104 104) u108 108),Z699,Z699⟩,(R u37 Z1911 37),(R u56 Z3281 56),(R (R Z6739 u4 4) u68 68)⟩,⟨(R u91 Z977 91),Z2371,Z3642,(R (R Z6825 u4 4) u68 68)⟩,⟨(R Z1249 u120 120),Z2641,Z5116,Z6980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1379 91),(R Z2695 u120 120),Z5373⟩,⟨⟨(R u27 Z520 27),(R Z7453 u104 104),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1649,(R u121 Z2982 121),(R (R Z5963 u4 4) u68 68)⟩,⟨Z753,Z2132,Z3384,(R (R Z6761 u4 4) u68 68)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z2439,Z3752,(R (R (R Z6857 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7151 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1421 91),(R u56 Z2807 56),Z5464⟩,⟨⟨(R Z644 u5 5),(R Z7540 u104 104),(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1788 u39 39),(R u121 Z3132 121),(R Z6072 u104 104)⟩,⟨Z822,Z2226,Z3493,(R (R Z6779 u4 4) u68 68)⟩,⟨Z1137,Z2477,Z3880,(R (R Z6874 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z7249 u98 98) u104 104),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u30 Z1503 30),(R u56 Z2868 56),Z5637⟩,⟨⟨(R u30 Z681 30),(R Z7737 u98 98),(R u30 Z681 30),(R u30 Z681 30)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3245,(R (R Z6725 u4 4) u68 68)⟩,⟨Z925,(R u37 Z2285 37),Z3604,(R (R (R Z6799 u4 4) u68 68) u108 108)⟩,⟨Z1184,Z2574,Z5033,Z6913⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7337,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1560 27),(R u121 Z2938 121),Z5763⟩,⟨⟨Z706,(R Z7807 u104 104),Z706,Z706⟩,(R u103 (R u101 Z1995 101) 103),Z3302,(R (R Z6743 u4 4) u68 68)⟩,⟨Z989,(R Z2378 u109 109),Z3661,(R (R (R Z6839 u4 4) u68 68) u98 98)⟩,⟨(R (R Z1253 u72 72) u120 120),Z2646,Z5125,(R Z7001 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7087 u104 104),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1383 91),(R u37 Z2703 37),Z5379⟩,⟨⟨Z578,(R Z7466 u104 104),Z578,Z578⟩,(R Z1656 u94 94),(R u121 (R u91 Z3038 91) 121),(R (R Z5982 u4 4) u68 68)⟩,⟨Z761,(R (R Z2165 u98 98) u108 108),Z3417,(R (R Z6765 u4 4) u68 68)⟩,⟨(R u21 Z1102 21),Z2444,Z3810,(R (R (R Z6861 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7176,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1427 91),(R u56 Z2813 56),Z5468⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z7646 u98 98),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1818,(R u30 Z3173 30),(R Z6614 u104 104)⟩,⟨(R Z829 u72 72),Z2231,Z3512,(R (R (R Z6785 u4 4) u68 68) u104 104)⟩,⟨Z1148,(R (R Z2486 u104 104) u108 108),Z4957,(R (R Z6878 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R (R Z7265 u104 104) u108 108),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u30 Z1507 30),(R u56 Z2873 56),Z5708⟩,⟨⟨(R u30 Z685 30),(R (R Z7745 u98 98) u104 104),(R u30 Z685 30),(R u30 Z685 30)⟩,(R u37 Z1883 37),Z3259,(R (R Z6729 u4 4) u68 68)⟩,⟨Z932,Z2329,Z3619,(R (R Z6803 u4 4) u68 68)⟩,⟨Z1201,Z2585,Z5085,Z6931⟩⟩,⟨⟨⟨Z478,(R (R Z7354 u98 98) u104 104),Z478,Z478⟩,(R u91 Z1591 91),(R u121 Z2943 121),Z5776⟩,⟨⟨Z715,(R Z7814 u104 104),Z715,Z715⟩,(R u103 (R u101 Z1999 101) 103),(R Z3316 u120 120),(R (R Z6747 u4 4) u68 68)⟩,⟨Z1026,Z2394,Z3668,(R (R (R Z6843 u4 4) u68 68) u98 98)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u56 Z2652 56),Z5136,(R Z7010 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7017 u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1347,(R u56 Z2660 56),Z5154⟩,⟨⟨Z485,(R Z7373 u104 104),Z485,Z485⟩,Z1603,(R u121 Z2975 121),Z5852⟩,⟨Z724,(R u121 Z2093 121),Z3339,(R (R (R Z6754 u4 4) u68 68) u98 98)⟩,⟨(R Z1041 u68 68),(R u103 Z2416 103),Z3729,(R (R (R Z6849 u4 4) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7129 u98 98) u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1389 91),Z2778,Z5433⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z7482,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,Z1733,Z3089,(R (R (R Z6002 u4 4) u68 68) u108 108)⟩,⟨Z775,Z2193,Z3443,(R (R (R Z6772 u4 4) u68 68) u108 108)⟩,⟨Z1108,Z2450,Z3830,(R (R (R Z6866 u4 4) u68 68) u108 108)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z7203,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u30 (R u21 Z1449 21) 30),(R u56 Z2860 56),Z5571⟩,⟨⟨(R u30 Z674 30),(R Z7661 u104 104),(R u30 Z674 30),(R u30 Z674 30)⟩,Z1824,Z3196,(R (R Z6716 u4 4) u68 68)⟩,⟨Z883,Z2241,Z3524,(R (R Z6790 u4 4) u68 68)⟩,⟨(R u21 Z1162 21),Z2551,Z5013,Z6892⟩⟩,⟨⟨⟨(R u8 Z367 8),(R Z7270 u104 104),(R u8 Z367 8),(R u8 Z367 8)⟩,(R u30 Z1514 30),(R u56 Z2882 56),Z5751⟩,⟨⟨(R u30 Z690 30),Z7793,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u37 Z1908 37),(R u56 Z3269 56),(R (R Z6734 u4 4) u68 68)⟩,⟨(R u27 Z944 27),Z2354,Z3637,(R (R (R Z6822 u4 4) u68 68) u108 108)⟩,⟨Z1228,Z2600,Z5100,(R Z6951 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7036,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1358 u94 94),Z2677,Z5248⟩,⟨⟨Z509,(R Z7403 u104 104),Z509,Z509⟩,Z1631,(R u121 Z2979 121),(R (R Z5960 u4 4) u68 68)⟩,⟨Z739,Z2117,Z3378,(R (R Z6758 u4 4) u68 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2436,Z3747,(R (R Z6853 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7144,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z1399 27),(R (R (R Z2802 u102 102) u117 117) u120 120),Z5443⟩,⟨⟨(R Z640 u5 5),Z7510,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1765,(R Z3101 u108 108),(R (R Z6016 u4 4) u68 68)⟩,⟨(R u8 Z785 8),(R Z2220 u108 108),Z3449,(R (R Z6776 u4 4) u68 68)⟩,⟨Z1114,Z2464,Z3861,(R (R Z6871 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7232,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R (R Z1498 u85 85) u94 94),(R u56 Z2864 56),Z5608⟩,⟨⟨Z678,(R Z7671 u108 108),Z678,Z678⟩,Z1835,Z3211,(R (R Z6722 u4 4) u68 68)⟩,⟨Z906,Z2245,Z3601,(R (R (R Z6796 u4 4) u68 68) u98 98)⟩,⟨Z1181,Z2560,Z5019,Z6902⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7312 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u30 Z1524 30),(R u121 Z2933 121),Z5760⟩,⟨⟨Z701,(R Z7803 u104 104),Z701,Z701⟩,(R u37 Z1912 37),(R u56 Z3282 56),(R (R (R Z6740 u4 4) u68 68) u104 104)⟩,⟨(R u91 Z980 91),Z2374,Z3644,(R (R Z6826 u4 4) u68 68)⟩,⟨(R (R Z1250 u72 72) u120 120),Z2642,Z5117,(R (R Z6993 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7050,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1380 91),(R Z2696 u120 120),Z5375⟩,⟨⟨(R u91 Z554 91),(R (R Z7461 u104 104) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1651,(R u57 (R u27 Z3012 27) 57),(R (R Z5966 u4 4) u68 68)⟩,⟨Z754,Z2135,Z3390,(R (R Z6762 u4 4) u68 68)⟩,⟨(R u21 Z1099 21),Z2440,Z3754,(R (R (R Z6858 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7154 u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1422 91),(R u56 Z2808 56),Z5465⟩,⟨⟨(R Z665 u69 69),(R Z7541 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u103 Z1797 103),(R u121 Z3138 121),(R Z6262 u104 104)⟩,⟨(R Z825 u72 72),Z2228,Z3495,(R (R Z6781 u4 4) u68 68)⟩,⟨Z1140,(R (R Z2482 u104 104) u108 108),Z3881,(R (R Z6875 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z7250 u98 98) u108 108),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R u30 Z1504 30),(R u56 Z2869 56),Z5663⟩,⟨⟨Z682,(R (R (R Z7741 u98 98) u104 104) u108 108),Z682,Z682⟩,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z3247,(R (R Z6726 u4 4) u68 68)⟩,⟨Z929,(R u37 Z2291 37),Z3613,(R (R Z6800 u4 4) u68 68)⟩,⟨(R Z1197 u85 85),Z2578,Z5039,(R Z6924 u104 104)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7338,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1584 91),(R u121 Z2939 121),Z5765⟩,⟨⟨Z708,(R Z7808 u104 104),Z708,Z708⟩,(R u103 (R u101 Z1996 101) 103),Z3303,(R (R Z6744 u4 4) u68 68)⟩,⟨Z1002,(R (R Z2379 u102 102) u109 109),Z3663,(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2647,Z5126,Z7005⟩⟩⟩,⟨⟨⟨⟨Z35,Z7109,Z35,Z35⟩,(R u91 Z1384 91),(R u37 (R u21 Z2710 21) 37),Z5405⟩,⟨⟨(R Z590 u4 4),(R Z7467 u104 104),(R Z590 u4 4),(R Z590 u4 4)⟩,(R Z1658 u94 94),(R u121 (R u91 Z3040 91) 121),(R (R (R Z5990 u4 4) u68 68) u98 98)⟩,⟨Z764,(R (R Z2167 u98 98) u108 108),Z3418,(R (R Z6767 u4 4) u68 68)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z2445,Z3813,(R (R (R Z6862 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7180 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1428 91),(R u56 Z2815 56),Z5470⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z7648 u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1819,(R u30 Z3174 30),(R Z6616 u104 104)⟩,⟨Z830,Z2232,Z3517,(R (R (R Z6786 u4 4) u68 68) u108 108)⟩,⟨(R u21 Z1151 21),(R (R Z2487 u104 104) u108 108),Z4981,(R (R Z6879 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z7266 u104 104),(R u8 Z357 8),(R u8 Z357 8)⟩,(R u30 Z1508 30),(R u56 Z2875 56),Z5710⟩,⟨⟨Z686,(R (R Z7746 u98 98) u104 104),Z686,Z686⟩,(R u37 Z1885 37),Z3260,(R (R Z6730 u4 4) u68 68)⟩,⟨Z933,Z2339,Z3620,(R (R Z6804 u4 4) u68 68)⟩,⟨(R u8 Z1207 8),(R Z2588 u98 98),Z5089,(R Z6938 u104 104)⟩⟩,⟨⟨⟨Z480,(R Z7362 u104 104),Z480,Z480⟩,(R u91 Z1592 91),(R u121 Z2944 121),Z5780⟩,⟨⟨(R Z720 u94 94),(R Z7815 u104 104),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u103 (R u101 Z2000 101) 103),Z3321,(R (R Z6748 u4 4) u68 68)⟩,⟨Z1028,Z2395,Z3670,(R (R (R Z6844 u4 4) u68 68) u98 98)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u56 Z2653 56),Z5146,(R Z7011 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z7023,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1354 u94 94),(R u56 Z2664 56),Z5156⟩,⟨⟨Z506,(R Z7374 u104 104),Z506,Z506⟩,Z1606,(R u121 Z2976 121),(R (R Z5954 u4 4) u68 68)⟩,⟨Z726,(R u121 Z2100 121),Z3372,(R (R Z6755 u4 4) u68 68)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u103 Z2417 103),Z3742,(R (R Z6850 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7133 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1390 91),Z2797,Z5434⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z7502 u98 98),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,Z1734,Z3096,(R (R Z6006 u4 4) u68 68)⟩,⟨Z776,Z2207,Z3445,(R (R Z6773 u4 4) u68 68)⟩,⟨(R u30 Z1109 30),Z2451,Z3832,(R (R (R Z6867 u4 4) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z7207 u104 104),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u30 (R u21 Z1455 21) 30),(R u56 Z2861 56),Z5587⟩,⟨⟨Z675,(R Z7662 u104 104),Z675,Z675⟩,Z1829,Z3198,(R (R Z6717 u4 4) u68 68)⟩,⟨Z896,Z2242,Z3525,(R (R Z6791 u4 4) u68 68)⟩,⟨(R u21 Z1163 21),Z2553,Z5014,(R Z6893 u104 104)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z7271 u104 104),(R u8 Z368 8),(R u8 Z368 8)⟩,(R u30 Z1517 30),(R u57 Z2929 57),Z5754⟩,⟨⟨(R u30 Z691 30),(R (R Z7797 u104 104) u108 108),(R u30 Z691 30),(R u30 Z691 30)⟩,(R u37 Z1909 37),(R u56 Z3272 56),(R (R Z6736 u4 4) u68 68)⟩,⟨(R u91 Z967 91),Z2355,Z3639,(R (R Z6823 u4 4) u68 68)⟩,⟨Z1232,Z2626,Z5106,Z6958⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z7041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z1377 27),Z2688,Z5261⟩,⟨⟨Z510,(R Z7426 u104 104),Z510,Z510⟩,Z1640,(R u121 Z2980 121),(R (R Z5961 u4 4) u68 68)⟩,⟨Z751,Z2128,Z3380,(R (R Z6759 u4 4) u68 68)⟩,⟨Z1095,Z2437,Z3749,(R (R Z6854 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7145 u104 104) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z1401 27),(R (R (R Z2803 u102 102) u117 117) u120 120),Z5447⟩,⟨⟨(R Z642 u5 5),(R (R Z7523 u98 98) u104 104),(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1786 u39 39),(R Z3102 u108 108),(R (R Z6018 u4 4) u68 68)⟩,⟨Z810,(R Z2221 u108 108),Z3488,(R (R Z6777 u4 4) u68 68)⟩,⟨Z1133,Z2465,Z3866,(R (R Z6872 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7234,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u30 Z1501 30),(R u56 Z2865 56),Z5609⟩,⟨⟨(R u30 Z679 30),Z7675,(R u30 Z679 30),(R u30 Z679 30)⟩,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z3219,(R (R (R Z6723 u4 4) u68 68) u104 104)⟩,⟨Z908,(R u37 Z2278 37),Z3602,(R (R Z6797 u4 4) u68 68)⟩,⟨Z1182,Z2561,Z5022,(R Z6909 u104 104)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7333 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u30 Z1525 30),(R u121 Z2934 121),Z5761⟩,⟨⟨Z702,(R Z7804 u104 104),Z702,Z702⟩,(R u37 Z1913 37),(R u56 Z3284 56),(R (R (R Z6741 u4 4) u68 68) u108 108)⟩,⟨(R u91 Z982 91),(R (R Z2376 u102 102) u109 109),Z3645,(R (R Z6827 u4 4) u68 68)⟩,⟨(R (R Z1251 u72 72) u120 120),Z2644,Z5119,(R Z6995 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7060 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1381 91),(R Z2698 u120 120),Z5376⟩,⟨⟨(R u91 Z558 91),(R Z7462 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1652,(R u57 (R u27 Z3015 27) 57),(R (R Z5970 u4 4) u68 68)⟩,⟨Z755,Z2140,Z3412,(R (R Z6763 u4 4) u68 68)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z2441,Z3756,(R (R (R Z6859 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7155 u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1424 91),(R u56 Z2810 56),Z5466⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7544 u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u103 Z1808 103),(R u121 Z3144 121),(R Z6264 u104 104)⟩,⟨(R Z827 u72 72),Z2229,Z3496,(R (R (R Z6783 u4 4) u68 68) u98 98)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z2483 u104 104) u108 108),Z4908,(R (R Z6876 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z7251 u98 98),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u30 Z1505 30),(R u56 Z2870 56),Z5665⟩,⟨⟨(R u30 Z683 30),(R (R Z7742 u98 98) u104 104),(R u30 Z683 30),(R u30 Z683 30)⟩,(R u37 Z1875 37),Z3257,(R (R Z6727 u4 4) u68 68)⟩,⟨Z930,(R u37 Z2294 37),Z3614,(R (R Z6801 u4 4) u68 68)⟩,⟨(R Z1198 u85 85),Z2580,Z5072,(R Z6925 u108 108)⟩⟩,⟨⟨⟨Z472,Z7339,Z472,Z472⟩,(R u91 Z1585 91),(R u121 Z2940 121),Z5769⟩,⟨⟨Z710,(R Z7811 u104 104),Z710,Z710⟩,(R u103 (R u101 Z1997 101) 103),(R Z3314 u120 120),(R (R Z6745 u4 4) u68 68)⟩,⟨(R Z1014 u4 4),(R (R Z2380 u102 102) u109 109),Z3665,(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u56 Z2648 56),Z5127,Z7008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7112,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1385 91),(R u37 (R u21 Z2716 21) 37),Z5409⟩,⟨⟨Z592,Z7474,Z592,Z592⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u91 Z3041 91) 121),(R (R Z5994 u4 4) u68 68)⟩,⟨Z765,(R Z2168 u98 98),Z3420,(R (R (R Z6769 u4 4) u68 68) u98 98)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z2446,Z3816,(R (R (R Z6863 u4 4) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7194 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1429 91),Z2850,Z5472⟩,⟨⟨Z671,(R Z7650 u98 98),Z671,Z671⟩,Z1820,(R u30 Z3178 30),(R (R Z6713 u4 4) u68 68)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2233,Z3519,(R (R Z6787 u4 4) u68 68)⟩,⟨(R u21 Z1152 21),(R u121 Z2516 121),Z4992,(R (R Z6880 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z7267 u104 104),(R u8 Z361 8),(R u8 Z361 8)⟩,(R u30 Z1511 30),(R u56 Z2876 56),Z5735⟩,⟨⟨(R u30 Z687 30),(R (R Z7751 u98 98) u108 108),(R u30 Z687 30),(R u30 Z687 30)⟩,(R (R u37 (R Z1888 u5 5) 37) u39 39),Z3262,(R (R Z6731 u4 4) u68 68)⟩,⟨Z934,Z2350,Z3632,(R (R (R Z6819 u4 4) u68 68) u98 98)⟩,⟨(R u56 Z1208 56),(R Z2591 u98 98),Z5090,Z6940⟩⟩,⟨⟨⟨Z481,(R (R Z7370 u104 104) u108 108),Z481,Z481⟩,(R u91 Z1596 91),(R u121 Z2945 121),Z5820⟩,⟨⟨(R Z721 u94 94),Z7836,(R Z721 u94 94),(R Z721 u94 94)⟩,(R (R u103 Z2009 103) u104 104),Z3325,(R (R Z6749 u4 4) u68 68)⟩,⟨Z1033,(R Z2403 u39 39),Z3713,(R (R (R Z6845 u4 4) u68 68) u98 98)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u56 Z2654 56),Z5147,(R Z7012 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7027,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1355 u94 94),(R u56 Z2665 56),Z5171⟩,⟨⟨Z507,(R Z7375 u104 104),Z507,Z507⟩,(R u30 Z1620 30),(R u121 Z2977 121),(R (R Z5956 u4 4) u68 68)⟩,⟨Z728,(R u121 Z2106 121),Z3375,(R (R (R Z6756 u4 4) u68 68) u104 104)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z2431 u109 109),Z3745,(R (R Z6851 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7137 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1393 91),(R (R (R Z2800 u102 102) u117 117) u120 120),Z5436⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z7504 u104 104),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,Z1735,(R Z3099 u108 108),(R (R Z6010 u4 4) u68 68)⟩,⟨Z777,(R Z2217 u108 108),Z3446,(R (R Z6774 u4 4) u68 68)⟩,⟨(R u30 Z1112 30),Z2453,Z3840,(R (R Z6869 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z7228 u98 98),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R (R Z1494 u85 85) u94 94),(R u56 Z2862 56),Z5589⟩,⟨⟨Z676,(R Z7663 u104 104),Z676,Z676⟩,Z1830,Z3201,(R (R Z6719 u4 4) u68 68)⟩,⟨Z898,Z2243,Z3579,(R (R Z6792 u4 4) u68 68)⟩,⟨(R u21 Z1164 21),Z2554,Z5015,(R Z6894 u108 108)⟩⟩,⟨⟨⟨(R u8 Z369 8),Z7303,(R u8 Z369 8),(R u8 Z369 8)⟩,(R u30 Z1519 30),(R u121 Z2931 121),Z5758⟩,⟨⟨Z698,(R (R Z7799 u104 104) u108 108),Z698,Z698⟩,(R u37 Z1910 37),(R u56 Z3273 56),(R (R (R Z6738 u4 4) u68 68) u98 98)⟩,⟨(R u91 Z971 91),Z2367,Z3641,(R (R Z6824 u4 4) u68 68)⟩,⟨Z1238,Z2630,Z5115,Z6973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7045 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1378 91),(R Z2694 u120 120),Z5297⟩,⟨⟨Z511,(R (R Z7445 u98 98) u104 104),Z511,Z511⟩,Z1642,(R u121 Z2981 121),(R (R Z5962 u4 4) u68 68)⟩,⟨Z752,Z2130,Z3382,(R (R Z6760 u4 4) u68 68)⟩,⟨(R u21 Z1096 21),Z2438,Z3750,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108)⟩⟩,⟨⟨⟨Z88,(R Z7148 u104 104),Z88,Z88⟩,(R u27 Z1402 27),Z2806,Z5463⟩,⟨⟨(R Z643 u5 5),(R Z7531 u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1787 u39 39),(R Z3103 u108 108),(R (R Z6022 u4 4) u68 68)⟩,⟨Z813,Z2222,Z3491,(R (R Z6778 u4 4) u68 68)⟩,⟨Z1134,Z2471,Z3868,(R (R Z6873 u4 4) u68 68)⟩⟩,⟨⟨⟨Z300,Z7236,Z300,Z300⟩,(R u30 Z1502 30),(R u56 Z2867 56),Z5610⟩,⟨⟨Z680,Z7676,Z680,Z680⟩,(R (R (R Z1867 u68 68) u98 98) u104 104),Z3236,(R (R (R Z6724 u4 4) u68 68) u108 108)⟩,⟨Z924,(R u37 Z2281 37),Z3603,(R (R (R Z6798 u4 4) u68 68) u104 104)⟩,⟨Z1183,Z2568,Z5029,Z6911⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z7335 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u30 Z1526 30),(R u121 Z2935 121),Z5762⟩,⟨⟨Z704,(R Z7806 u104 104),Z704,Z704⟩,(R u37 Z1914 37),Z3294,(R (R Z6742 u4 4) u68 68)⟩,⟨Z985,(R (R Z2377 u102 102) u109 109),Z3647,(R (R Z6828 u4 4) u68 68)⟩,⟨(R (R Z1252 u72 72) u120 120),Z2645,Z5121,(R Z6997 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7074 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1382 91),(R Z2699 u120 120),Z5377⟩,⟨⟨Z565,(R Z7463 u104 104),Z565,Z565⟩,(R Z1655 u94 94),(R u121 (R u91 Z3029 91) 121),(R (R Z5974 u4 4) u68 68)⟩,⟨Z758,(R (R Z2164 u98 98) u108 108),Z3415,(R (R Z6764 u4 4) u68 68)⟩,⟨(R u21 Z1101 21),Z2443,Z3763,(R (R (R Z6860 u4 4) u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7169,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1425 91),(R u56 Z2811 56),Z5467⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7644 u98 98) u104 104),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R Z1815 u97 97),Z3158,(R Z6570 u104 104)⟩,⟨(R Z828 u72 72),Z2230,Z3510,(R (R Z6784 u4 4) u68 68)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z2485 u104 104),Z4911,(R (R Z6877 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z7257 u104 104),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u30 Z1506 30),(R u56 Z2871 56),Z5671⟩,⟨⟨Z684,(R (R Z7744 u98 98) u104 104),Z684,Z684⟩,(R u37 Z1882 37),Z3258,(R (R Z6728 u4 4) u68 68)⟩,⟨Z931,(R u37 Z2296 37),Z3616,(R (R Z6802 u4 4) u68 68)⟩,⟨(R Z1200 u85 85),Z2582,Z5078,Z6928⟩⟩,⟨⟨⟨Z475,Z7341,Z475,Z475⟩,(R u91 Z1586 91),(R u121 Z2942 121),Z5771⟩,⟨⟨Z712,(R Z7812 u104 104),Z712,Z712⟩,(R u103 (R u101 Z1998 101) 103),(R Z3315 u120 120),(R (R Z6746 u4 4) u68 68)⟩,⟨Z1022,Z2389,Z3666,(R (R (R Z6842 u4 4) u68 68) u98 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2651,Z5128,(R (R Z7009 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7113,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1387 91),Z2753,Z5431⟩,⟨⟨Z603,Z7477,Z603,Z603⟩,(R u37 (R u1 Z1672 1) 37),Z3052,(R (R (R Z5998 u4 4) u68 68) u104 104)⟩,⟨Z772,(R (R Z2169 u98 98) u108 108),Z3436,(R (R Z6770 u4 4) u68 68)⟩,⟨(R u21 Z1105 21),Z2448,Z3817,(R (R (R Z6864 u4 4) u68 68) u108 108)⟩⟩,⟨⟨⟨Z247,Z7196,Z247,Z247⟩,(R u91 Z1430 91),(R u103 Z2852 103),Z5479⟩,⟨⟨Z672,(R Z7652 u104 104),Z672,Z672⟩,Z1821,Z3186,(R (R Z6714 u4 4) u68 68)⟩,⟨(R u65 Z859 65),Z2235,Z3521,(R (R Z6788 u4 4) u68 68)⟩,⟨Z1158,(R u121 Z2529 121),Z5002,(R (R Z6881 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z7268 u104 104),(R u8 Z362 8),(R u8 Z362 8)⟩,(R u30 Z1512 30),(R u56 Z2878 56),Z5736⟩,⟨⟨(R u30 Z688 30),(R Z7773 u104 104),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u37 Z1906 37),Z3263,(R (R Z6732 u4 4) u68 68)⟩,⟨Z935,Z2351,Z3633,(R (R Z6820 u4 4) u68 68)⟩,⟨(R u8 Z1209 8),(R Z2592 u98 98),Z5091,Z6942⟩⟩,⟨⟨⟨Z482,(R Z7371 u104 104),Z482,Z482⟩,(R u91 Z1597 91),(R u121 Z2973 121),Z5846⟩,⟨(R Z722 u94 94),(R u56 (R u8 Z2030 8) 56),Z3326,(R (R Z6750 u4 4) u68 68)⟩,⟨(R Z1038 u68 68),(R Z2404 u39 39),Z3724,(R (R (R Z6846 u4 4) u68 68) u98 98)⟩,⟨Z1321,(R u56 Z2658 56),Z5148,(R Z7014 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16893 ok16893)
