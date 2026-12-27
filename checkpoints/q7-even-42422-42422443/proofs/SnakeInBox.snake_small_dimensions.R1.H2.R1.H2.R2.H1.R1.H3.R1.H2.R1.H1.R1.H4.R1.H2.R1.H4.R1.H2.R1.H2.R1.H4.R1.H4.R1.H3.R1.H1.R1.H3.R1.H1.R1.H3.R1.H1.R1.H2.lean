import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486529178191163850776) (lf 57349) (lf 57349)) (node (lf 8560118005452542083208) (lf 7896161336625625464904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127556839325832) (lf 90167201529868) (lf 127556839325832) (lf 127556839325832)) (node (lf 113643491687329514818043960) (lf 122052099637316) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122891) (lf 8265096193911231774748) (lf 122891) (lf 122891)) (node (lf 7583703085) (lf 1144040757645934694) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608357357961242) (lf 8560027918612425900046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926621089889)) (node (node (lf 101715094446217) (lf 7822320299542938452008) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 13289021510) (lf 12416524441) (lf 12416524441)) (node (lf 131407143297191) (lf 103365099356196) (lf 131407143297191) (lf 131407143297191)) (lf 3424567)) (node (node (lf 95119098552483) (lf 1008900882047959084) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 74771354189832) (lf 12953575611) (lf 12953575611)) (node (lf 139654017630382) (lf 17180917852) (lf 139654017630382) (lf 139654017630382)) (lf 3482023))) (node (node (node (lf 1089541) (lf 9150341751067296202780) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 9372081006510169096264) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 999895880608120844) (lf 5839167571) (lf 5839167571)) (node (lf 68727732019261) (lf 7248511064) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3288457229) (lf 1035913683719208988) (lf 3288457229) (lf 3288457229)) (node (lf 1482931) (lf 974860) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424395685918) (lf 1044913185855569934) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3318163)) (node (node (lf 87421711769747) (lf 9298185926231953539112) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026797) (lf 2023532) (lf 35738222026797) (lf 35738222026797)) (node (lf 57731273269289) (lf 14898937898) (lf 57731273269289) (lf 57731273269289)) (lf 3260741)) (node (node (lf 8412526040113556504708) (lf 9297996778346138517550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 9127690248) (lf 141300197744817) (lf 141300197744817)) (node (lf 2007267) (lf 1071946878649974820) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 6862972507520915324956) (lf 1006706695) (lf 1006706695)) (node (lf 12617908397) (lf 1117009263874408532) (lf 12617908397) (lf 12617908397)) (node (lf 48934106587207) (lf 1153030364848504844) (lf 48934106587207) (lf 48934106587207)) (lf 70927023726687)) (node (node (lf 83418980732527781374738436) (lf 8412670147600688250910) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 16576774156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17181712606) (lf 9932832788) (lf 17181712606) (lf 17181712606)) (lf 3227925)) (node (node (lf 51131384569877) (lf 9371756731943835041836) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 135802974158916) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835670185) (lf 108864268189756) (lf 136904835670185) (lf 136904835670185)) (lf 3359063)) (node (node (lf 1384489) (lf 8412670162993851039802) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 81369766199308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121131093) (lf 9445777891021384646692) (lf 8121131093) (lf 8121131093)) (lf 9150287705672744402968))) (node (node (node (lf 2751668233) (lf 7822257242551085383708) (lf 2751668233) (lf 2751668233)) (node (lf 131404458745999) (lf 1117015860944175200) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769429) (lf 90169483231246) (lf 66526963769429) (lf 66526963769429)) (lf 70927023841401)) (node (node (lf 2080563219) (lf 6862972514117985091624) (lf 2080563219) (lf 2080563219)) (node (lf 1368215) (lf 12013748250) (lf 1368215) (lf 1368215)) (node (lf 128108474425509) (lf 96767358402586) (lf 128108474425509) (lf 128108474425509)) (lf 3162411)) (node (node (lf 855771350710796430) (lf 9150485875051465343020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103915996946589) (lf 12013240408) (lf 103915996946589) (lf 103915996946589)) (node (lf 13429734148749317144620) (lf 13288276038) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408231)) (node (node (lf 97318121824393) (lf 7896161332227578953792) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200121478) (lf 13288128524) (lf 126458200121478) (lf 126458200121478)) (node (lf 9298276040562678857908) (lf 96762929381424) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7379562404179991855128)))) (node (node (node (node (lf 286727) (lf 6420178592157042720796) (lf 286727) (lf 286727)) (node (lf 90067113590792198824411146) (lf 9150539933640156676168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745539) (lf 4563746828) (lf 745539) (lf 745539)) (node (lf 9445854497302812360888) (lf 127550328897604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887652997285959254020) (lf 9150539909450900865052) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91882494649641645491191848) (lf 1144050653250650224) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332555767837) (lf 7305703364793423233038) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002337)) (node (node (lf 828746454143238280) (lf 9150485872852442087464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064422427) (lf 1466460) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266164902) (lf 11006607396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955)) (node (node (lf 125905692565667) (lf 1026915280557473836) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 81372987424776) (lf 12819325103) (lf 12819325103)) (node (lf 62129856946225) (lf 15570141288) (lf 62129856946225) (lf 62129856946225)) (lf 3506547))) (node (node (node (lf 4630585349) (lf 6641602571436743295004) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 9150548947436481200212) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 108856349327372) (lf 14430134419) (lf 14430134419)) (node (lf 68727329366077) (lf 1071984262045827164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 1134992876326748188) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 135801497583628) (lf 1482805) (lf 1482805)) (node (lf 140202699579551) (lf 8560289127390813863950) (lf 140202699579551) (lf 140202699579551)) (lf 3326217)) (node (node (lf 86871888846994) (lf 9298194933431208296488) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064504349) (lf 98417296883748) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500738633) (lf 17180917802) (lf 66527500738633) (lf 66527500738633)) (lf 3211591)) (node (node (lf 6912548903) (lf 9150611976940543574062) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 1044909887320522760) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2023651) (lf 8191147092427720228900) (lf 2023651) (lf 2023651)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 8412499009715336232988) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060971) (lf 9372062998708729348180) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609976533143) (lf 7248510988) (lf 122609976533143) (lf 122609976533143)) (lf 141304358887647)) (node (node (lf 86321931657349) (lf 1134993975838375966) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123072213014) (lf 140754065293324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504023779) (lf 9932996628) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 10537353364) (lf 837764096207568940) (lf 10537353364) (lf 10537353364)) (node (lf 106115557187765) (lf 135804584968260) (lf 106115557187765) (lf 106115557187765)) (node (lf 9150634525732254580904) (lf 127555966140476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178845)) (node (node (lf 31338833158153) (lf 9298122885732774887482) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 10334978060) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566517) (lf 96764271394858) (lf 8389566517) (lf 8389566517)) (lf 8412471985918548705304))) (node (node (node (lf 92919001325703) (lf 9150422815860589019164) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410574) (lf 9372063005305799114848) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 66526426865689) (lf 9530015758) (lf 66526426865689) (lf 66526426865689)) (lf 70927023808625)) (node (node (lf 10268893319) (lf 9150368779262130241576) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 16577232932) (lf 4362543157) (lf 4362543157)) (node (lf 127558718603428) (lf 10335485978) (lf 127558718603428) (lf 127558718603428)) (lf 3309867)) (node (node (lf 2885984291) (lf 8412670155297269645356) (lf 2885984291) (lf 2885984291)) (node (lf 7084401006900703232156) (lf 140754065293400) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1957999) (lf 13288439878) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 97318121808009) (lf 9298113881832055013440) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 15570108428) (lf 40136939708425) (lf 40136939708425)) (node (lf 974951) (lf 96764271722544) (lf 974951) (lf 974951)) (lf 900803495874592792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6346436651858344083484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 8486529204579442917448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 122052099260428) (lf 6375989319) (lf 6375989319)) (node (lf 8523849851) (lf 127550597431364) (lf 8523849851) (lf 8523849851))) (node (node (lf 5301985295) (lf 1008892085954936860) (lf 5301985295) (lf 5301985295)) (node (lf 864788446912544936) (lf 9127223304) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839366271999406669852) (lf 78071500144654) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224555201)) (node (node (lf 32437673631771) (lf 9150539916047970631720) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124557991190806554) (lf 16577708126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 130852890460196) (lf 66527500755045) (lf 66527500755045)) (lf 3277117)) (node (node (lf 125905424130181) (lf 9150620983040286703660) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 96766150443016) (lf 17114325167) (lf 17114325167)) (node (lf 62129722695729) (lf 17180917868) (lf 62129722695729) (lf 62129722695729)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 7822194192156302082076) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 9150593983432754987092) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076821) (lf 127550328700940) (lf 51133264076821) (lf 51133264076821)) (node (lf 114852565098911132447113276) (lf 1153052355081388140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403094675) (lf 9372080982320913285148) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 108863664209932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144037465621446814) (lf 84672327663636) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3260685)) (node (node (lf 1286173) (lf 9372080988917983051816) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 12013043754) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 11811881008) (lf 66528037642281) (lf 66528037642281)) (lf 3162443)) (node (node (lf 11342766215) (lf 9372080992216517935150) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231119024) (lf 74774039166984) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2056403) (lf 90166128050212) (lf 2056403) (lf 2056403)) (lf 3473791))) (node (node (node (lf 13355786375) (lf 9297942725255005323292) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 9150611998930776129622) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348821) (lf 122053039210508) (lf 53332287348821) (lf 53332287348821)) (lf 140204578824383)) (node (node (lf 117110136316053) (lf 7822194198753371848744) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 98415820865550) (lf 1515671) (lf 1515671)) (node (lf 1876069) (lf 792714904183635988) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 52228882915351) (lf 7822284272944942678060) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 16576774212) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742763) (lf 13288128580) (lf 7315742763) (lf 7315742763)) (lf 3342685)) (node (node (lf 89462576903014139050622984) (lf 9298194943326812946490) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98531217821732469624815622) (lf 891797393312530444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712114389) (lf 127550328700970) (lf 16712114389) (lf 16712114389)) (lf 7822194189957278826520))) (node (node (node (lf 110512261111941) (lf 864776897878818844) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719405) (lf 9298194966416557129828) (lf 3288719405) (lf 3288719405)) (node (lf 103972048137830297584173128) (lf 122055320911886) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 70927023743041)) (node (node (lf 10671546503) (lf 8412553059507934543912) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 11811577904) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 130852219371546) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 15235063971) (lf 9298113870836938735660) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 1044957171353976926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69826438291503) (lf 15570108504) (lf 69826438291503) (lf 69826438291503)) (lf 3162479)) (node (node (lf 128104447385737) (lf 9298167925027583557696) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 90162772344844) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023655) (lf 1044931877821808688) (lf 2023655) (lf 2023655)) (lf 8412670144302153367576)))) (node (node (node (node (lf 1204359) (lf 7822176177757792567324) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 9150620998433449492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989263) (lf 846773490995822604) (lf 6375989263) (lf 6375989263)) (node (lf 17114833147) (lf 108858899660870) (lf 17114833147) (lf 17114833147))) (node (node (lf 11678113926) (lf 1026906484464451612) (lf 11678113926) (lf 11678113926)) (node (lf 105564995944616) (lf 98416625664012) (lf 105564995944616) (lf 105564995944616)) (node (lf 1826911) (lf 8191246159524894654478) (lf 1826911) (lf 1826911)) (lf 1157564759124213952)) (node (node (lf 85231410240267290920763402) (lf 1008898683024703528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029082) (lf 16577790056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454243913) (lf 557098) (lf 62129454243913) (lf 62129454243913)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1144008871808729132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705601584) (lf 9127526408) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 958547) (lf 90164517224484) (lf 958547) (lf 958547)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 774704905331245084) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 9298185950421209350228) (lf 59927477723149) (lf 59927477723149)) (node (lf 16376307922) (lf 108857557303308) (lf 16376307922) (lf 16376307922)) (lf 140754468946108)) (node (node (lf 7748434236364146507923) (lf 7822194193255813709854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 135804584968204) (lf 134702591025301) (lf 134702591025301)) (node (lf 70925010329693) (lf 96766955749396) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 51129237069837) (lf 9297942734051098345516) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 135801497911344) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608659657) (lf 11812044848) (lf 128108608659657) (lf 128108608659657)) (lf 3293515)) (node (node (lf 11745419399) (lf 9298023806540972556346) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 9932275724) (lf 680003) (lf 680003)) (node (lf 1728691) (lf 891802893421166628) (lf 1728691) (lf 1728691)) (lf 6198808653873847435288))) (node (node (node (lf 13355901063) (lf 7822230220953321111580) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 1144031961552912470) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332287348761) (lf 1153052355081388044) (lf 53332287348761) (lf 53332287348761)) (lf 9445881521099733975230)) (node (node (lf 7822230218758660702340) (lf 774711502401011752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 135799618699284) (lf 1466519) (lf 1466519)) (node (lf 57731139018789) (lf 81371108933652) (lf 57731139018789) (lf 57731139018789)) (lf 3326245)) (node (node (lf 105014032031887) (lf 9298023798844391161900) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 135802974339142) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129722662957) (lf 15570108484) (lf 62129722662957) (lf 62129722662957)) (lf 3277151)) (node (node (lf 89464347826477860678565896) (lf 7822320312737077985344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 126458200129735) (lf 344076) (lf 126458200129735) (lf 126458200129735)) (node (lf 16980549813) (lf 7248478250) (lf 16980549813) (lf 16980549813)) (lf 774702706307989528))) (node (node (node (lf 900812293645844612) (lf 900805694897848348) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446959) (lf 9298276031209849946212) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869907) (lf 140747018862606) (lf 6241869907) (lf 6241869907)) (lf 70926889590849)) (node (node (lf 1253401) (lf 9297996775047603634216) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 12617932860) (lf 16711622837) (lf 16711622837)) (node (lf 108203214782563847118798886) (lf 84668301475866) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424565)) (node (node (lf 55528357437477) (lf 9150548925446248644652) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 135805658841196) (lf 4228341791) (lf 4228341791)) (node (lf 140203773452463) (lf 14898937948) (lf 140203773452463) (lf 140203773452463)) (lf 3309935)) (node (node (lf 128105521160329) (lf 1144019866925006912) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012103) (lf 90165859352588) (lf 15638012103) (lf 15638012103)) (node (lf 70926621024345) (lf 1044943972181000260) (lf 70926621024345) (lf 70926621024345)) (lf 963853890657894424))))) (node (node (node (node (node (lf 286725) (lf 1026904285441196056) (lf 286725) (lf 286725)) (node (lf 8560118009301034123400) (lf 8265096218100487585864) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745551) (lf 1153011673150554124) (lf 745551) (lf 745551)) (node (lf 136905641238713) (lf 127550328864836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221195) (lf 8412670146501176623132) (lf 221195) (lf 221195)) (node (lf 4362477609) (lf 9298276032309361573990) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057755) (lf 738668411462385678) (lf 68725987057755) (lf 68725987057755)) (lf 70926621089857)) (node (node (lf 828746454143238280) (lf 8412616109902717845544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622825) (lf 16577511494) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266394310) (lf 11006410788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522871)) (node (node (lf 99517145063587) (lf 9150593961442522431532) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 891787497707765768) (lf 12953575599) (lf 12953575599)) (node (lf 139654017630382) (lf 127558247841886) (lf 139654017630382) (lf 139654017630382)) (lf 3391859))) (node (node (node (lf 872488965) (lf 9297915703657241051164) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 8265105231896812109908) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107619411) (lf 1044931877552914444) (lf 6107619411) (lf 6107619411)) (node (lf 70926889492573) (lf 122053039210584) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3288457225) (lf 9150620974244193681436) (lf 3288457225) (lf 3288457225)) (node (lf 1532083) (lf 2023436) (lf 1532083) (lf 1532083)) (node (lf 140202833862871) (lf 78072574050318) (lf 140202833862871) (lf 140202833862871)) (lf 3326211)) (node (node (lf 102815008792731) (lf 9371972902526925963304) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 15973376110) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 15570108458) (lf 66528037642341) (lf 66528037642341)) (lf 3293509)) (node (node (lf 8412526040113757855876) (lf 7822320302841473335342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 130851011411976) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007251) (lf 1153011673150603300) (lf 2007251) (lf 2007251)) (lf 3441021))) (node (node (node (lf 4764803079) (lf 7379481341585722294300) (lf 4764803079) (lf 4764803079)) (node (lf 12617883812) (lf 1135023662652325972) (lf 12617883812) (lf 12617883812)) (node (lf 52232775721031) (lf 6174736396) (lf 52232775721031) (lf 52232775721031)) (lf 115457138711704186634747966)) (node (node (lf 83418980840616371656237060) (lf 954849989938020382) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 130853897093132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1859683) (lf 9932865556) (lf 1859683) (lf 1859683)) (lf 3277077)) (node (node (lf 51131384569869) (lf 7084387488397454164012) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 16576610372) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117020816129425608) (lf 12617187388) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211609)) (node (node (lf 22542605918217) (lf 954865383100809274) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 81370034634764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121131061) (lf 1153011673151143972) (lf 8121131061) (lf 8121131061)) (lf 6346436649659320827928))) (node (node (node (lf 4899151881) (lf 8412553052910864777244) (lf 4899151881) (lf 4899151881)) (node (lf 855780697969049742) (lf 1135030259722092640) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 53332287332377) (lf 9529802766) (lf 53332287332377) (lf 53332287332377)) (lf 70927023841393)) (node (node (lf 5838725143) (lf 7822203205952626606120) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 16577151002) (lf 2023591) (lf 2023591)) (node (lf 134705812644005) (lf 103364428267546) (lf 134705812644005) (lf 134705812644005)) (lf 3195179)) (node (node (lf 999903581552459926) (lf 9298059827641410191404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 127555362160728) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314407980) (lf 13288308806) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457383)) (node (node (lf 128104984289447) (lf 8265096213702441074752) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 720908) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 891809489148756016) (lf 2023543) (lf 2023543)) (lf 7822284261949826400280)))) (node (node (node (node (lf 286739) (lf 7379409283991684235292) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 9371900862525073948744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876611) (lf 108856349114380) (lf 876611) (lf 876611)) (node (lf 1153058410315284664) (lf 7248511044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 9298113862040845713436) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 1144052852273938544) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725987057693) (lf 8191147080333092323342) (lf 68725987057693) (lf 68725987057693)) (lf 141304358969569)) (node (node (lf 101165338640520) (lf 8412670153098246389800) (lf 101165338640520) (lf 101165338640520)) (node (lf 67624059232299) (lf 974940) (lf 67624059232299) (lf 67624059232299)) (node (lf 9076870067985174806694) (lf 122056797306916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506491)) (node (node (lf 125906229436579) (lf 9150611975841031946284) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 84671522357256) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202601) (lf 130857453863016) (lf 70926084202601) (lf 70926084202601)) (lf 3539315))) (node (node (node (lf 1409392645) (lf 6862963500321660567580) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 9371909876321398472788) (lf 59926672416805) (lf 59926672416805)) (node (lf 117661972979858) (lf 5906137100) (lf 117661972979858) (lf 117661972979858)) (node (lf 68726792364093) (lf 1153049056546455644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1543675923) (lf 1144000075715706908) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 135802302988300) (lf 31339638464533) (lf 31339638464533)) (node (lf 139653010940118) (lf 999877189850349582) (lf 139653010940118) (lf 139653010940118)) (lf 3178765)) (node (node (lf 102265185861787) (lf 9371981909726180720680) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570860085) (lf 135800692228132) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500738601) (lf 103365904662576) (lf 66527500738601) (lf 66527500738601)) (lf 3227975)) (node (node (lf 6912598055) (lf 9298194936729743179822) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 891787498916200456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2023635) (lf 792723701618835492) (lf 2023635) (lf 2023635)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 8486285986010308657180) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 9372081013107238862932) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553951382) (lf 130849266434060) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358887615)) (node (node (lf 99516339658901) (lf 9372080983420424912926) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515699) (lf 12013649934) (lf 1515699) (lf 1515699)) (node (lf 15369789603) (lf 130851816718356) (lf 15369789603) (lf 15369789603)) (lf 3244315)) (node (node (lf 12617752730) (lf 9150422824656682041388) (lf 12617752730) (lf 12617752730)) (node (lf 106115557187757) (lf 127555362160708) (lf 106115557187757) (lf 106115557187757)) (node (lf 1117020816129196200) (lf 12617351228) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3244381)) (node (node (lf 57728185999397) (lf 8486529196882861523002) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821735768226848834) (lf 792718200033984524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564565) (lf 1071953475719790634) (lf 7852564565) (lf 7852564565)) (lf 8486258962213521129496))) (node (node (node (lf 110511187370119) (lf 9297996768450533867548) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664227982) (lf 9372081019704308629600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287234073) (lf 108861181181966) (lf 53332287234073) (lf 53332287234073)) (lf 70927023808609)) (node (node (lf 14429659287) (lf 9297942731852075089960) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 417834) (lf 3825639465) (lf 3825639465)) (node (lf 1099005867797004452) (lf 10335518746) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326251)) (node (node (lf 2886000675) (lf 8486457131592242069548) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401697964) (lf 135805256138844) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69826572574823) (lf 130855172161606) (lf 69826572574823) (lf 69826572574823)) (lf 3260781)) (node (node (lf 128104984289445) (lf 9371900858127027437632) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745223) (lf 884748) (lf 57730333745223) (lf 57730333745223)) (node (lf 974935) (lf 999895880608481328) (lf 974935) (lf 974935)) (lf 9298059816646293913624)))) (node (node (node (node (lf 1106053) (lf 6420223628153316507676) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1026930673720262728) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 127550328487948) (lf 7449731143) (lf 7449731143)) (node (lf 8389615707) (lf 1153049056546455620) (lf 8389615707) (lf 8389615707))) (node (node (lf 81605370723245044522893318) (lf 9298167905236374257692) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318457409704) (lf 12013600776) (lf 97318457409704) (lf 97318457409704)) (node (lf 12839492374438441861148) (lf 1044913185855406094) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303956119745)) (node (node (lf 32437539397651) (lf 9298113868637915480104) (lf 32437539397651) (lf 32437539397651)) (node (lf 138001394393243) (lf 15570108467) (lf 138001394393243) (lf 138001394393243)) (node (lf 57731273498697) (lf 140748495257636) (lf 57731273498697) (lf 57731273498697)) (lf 3309885)) (node (node (lf 99517413499013) (lf 9298194935630231552044) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 103363220307976) (lf 17114325151) (lf 17114325151)) (node (lf 70926084186161) (lf 140753461313646) (lf 70926084186161) (lf 70926084186161)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 8264916049926136627228) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 9371954912317672259668) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972254741) (lf 7248314380) (lf 48933972254741) (lf 48933972254741)) (lf 141304224768189)) (node (node (lf 14161191059) (lf 6346436652957855711262) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 135802974158860) (lf 103916265447589) (lf 103916265447589)) (node (lf 139652943757470) (lf 6493947549655459119124) (lf 139652943757470) (lf 139652943757470)) (lf 3293453)) (node (node (lf 15944730714125) (lf 7822203208151649861676) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977645) (lf 16576446506) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129453998121) (lf 11811913776) (lf 62129453998121) (lf 62129453998121)) (lf 3195211)) (node (node (lf 15503532199) (lf 7084387492795500675124) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620096901296) (lf 9529573388) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2056371) (lf 1044925280483311652) (lf 2056371) (lf 2056371)) (lf 3539327))) (node (node (node (lf 10134610055) (lf 9371729701549977747484) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 1035945569556414550) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526426882133) (lf 127550597431308) (lf 66526426882133) (lf 66526426882133)) (lf 140203773386943)) (node (node (lf 6641530511650192507012) (lf 8264916056523206393896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 12013699092) (lf 2023609) (lf 2023609)) (node (lf 59930162520133) (lf 792714904452071444) (lf 59930162520133) (lf 59930162520133)) (lf 3490079)) (node (node (lf 52228882915343) (lf 8265006130714777223212) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 135805658841156) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449960491) (lf 720964) (lf 7449960491) (lf 7449960491)) (lf 3162463)) (node (node (lf 89464347826477860678582308) (lf 1135009369001164858) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127008023060679) (lf 999883785980035084) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712114357) (lf 7248314410) (lf 16712114357) (lf 16712114357)) (lf 7895981166252251250712))) (node (node (node (lf 110512261243017) (lf 7822320292945868685340) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695688749) (lf 9371981942711529554020) (lf 62125695688749) (lf 62125695688749)) (node (lf 103971162662587912732344344) (lf 127552879132686) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 8486340035802906968104) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 12013928496) (lf 12953526453) (lf 12953526453)) (node (lf 61029942616135) (lf 792718202718519322) (lf 61029942616135) (lf 61029942616135)) (lf 3211569)) (node (node (lf 15235080355) (lf 9371900847131911159852) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808193998979228) (lf 135804585082974) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 110621361578709332567834702) (lf 884824) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211631)) (node (node (lf 101716705222793) (lf 9371954901322555981888) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166948361) (lf 792723697592205324) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023639) (lf 103360267583548) (lf 2023639) (lf 2023639)) (lf 954846691403137048)))) (node (node (node (node (lf 1335431) (lf 8412471988117571960860) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 1117002666804641864) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731087) (lf 891809487940616204) (lf 7449731087) (lf 7449731087)) (node (lf 16980598971) (lf 999907976175927366) (lf 16980598971) (lf 16980598971))) (node (node (lf 11678236815) (lf 9150611967044938924060) (lf 11678236815) (lf 11678236815)) (node (lf 434227) (lf 135800021008396) (lf 434227) (lf 434227)) (node (lf 69825364418591) (lf 8560181040999756775438) (lf 69825364418591) (lf 69825364418591)) (lf 1157564758855778496)) (node (node (lf 85232590831888008332066826) (lf 8486529186987256873000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998078618) (lf 884787) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243881) (lf 13288128554) (lf 62129454243881) (lf 62129454243881)) (lf 3178821)) (node (node (lf 8412526040113757855906) (lf 9298276000423524368428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664571351088) (lf 9127559176) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 111830139851395718072385586) (lf 891802890870800420) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 9150359765465805717532) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 1035944470044786772) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295908500) (lf 108857825738764) (lf 14295908500) (lf 14295908500)) (lf 139105000128700)) (node (node (lf 1220629) (lf 774706004842872862) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 127555362160652) (lf 103915996881045) (lf 103915996881045)) (node (lf 70925010329689) (lf 103364025614356) (lf 70925010329689) (lf 70925010329689)) (lf 3408145)) (node (node (lf 51131384569883) (lf 6862999537914772619308) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 1112511165563125808) (lf 68723839311917) (lf 68723839311917)) (node (lf 136904835915977) (lf 130853695766576) (lf 136904835915977) (lf 136904835915977)) (lf 3342667)) (node (node (lf 15503581351) (lf 7822320309438543102010) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 792714901499052044) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224480056518695862450) (lf 90166128214052) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7822122132363240767512))) (node (node (node (lf 13356032135) (lf 9297969746852769595420) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 9372081014206750490710) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526426882121) (lf 81373390077966) (lf 66526426882121) (lf 66526426882121)) (lf 9445881518900173848766)) (node (node (lf 7822230220957683957892) (lf 9150359772062875484200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 98416223518740) (lf 1564839) (lf 1564839)) (node (lf 64328745918533) (lf 81371108966420) (lf 64328745918533) (lf 64328745918533)) (lf 3375401)) (node (node (lf 122606218076303) (lf 9371810775139363586092) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557073053) (lf 1044943977214443590) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930605) (lf 884804) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)) (node (node (lf 97318121824421) (lf 8412616123096857378880) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661167575174) (lf 11811553292) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547861) (lf 127550328897578) (lf 16443547861) (lf 16443547861)) (lf 9150359763266782461976))) (node (node (node (lf 900812294652502150) (lf 9150485866255372320796) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703087) (lf 9372063007504822370404) (lf 7583703087) (lf 7583703087)) (node (lf 8255152219) (lf 738668408778031118) (lf 8255152219) (lf 8255152219)) (lf 70926889525345)) (node (node (lf 48929945329673) (lf 7822284270745919422504) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526441) (lf 16577429564) (lf 12953526441) (lf 12953526441)) (node (lf 108203214782563847118569510) (lf 1044919782925172762) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473717)) (node (node (lf 88255274378863047984037892) (lf 9298122878036193493036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 140749501890668) (lf 8523341883) (lf 8523341883)) (node (lf 17047609574) (lf 15570108508) (lf 17047609574) (lf 17047609574)) (lf 3342703)) (node (node (lf 6789194545579406164104) (lf 9298276011418640646208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 90166127788044) (lf 13490512009) (lf 13490512009)) (node (lf 113643749955258445950943320) (lf 108858899480644) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9150548914451132366872))))) (node (node (node (node (node (lf 90119) (lf 1035911484695953432) (lf 90119) (lf 90119)) (node (lf 8560118009301034107016) (lf 8412670170690432434248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 876623) (lf 96760244813836) (lf 876623) (lf 876623)) (node (lf 141303956185273) (lf 7248478276) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 352267) (lf 8486457122796149047324) (lf 352267) (lf 352267)) (node (lf 7583703081) (lf 9372081023002843512934) (lf 7583703081) (lf 7583703081)) (node (lf 68725718605853) (lf 792711602964348942) (lf 68725718605853) (lf 68725718605853)) (lf 70926620958785)) (node (node (lf 84122707067016) (lf 8486403086197690269736) (lf 84122707067016) (lf 84122707067016)) (node (lf 16711622809) (lf 1466456) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266394278) (lf 108862657576996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)) (node (node (lf 125905424130211) (lf 9371954890327439704108) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575583) (lf 74772696367112) (lf 12953575583) (lf 12953575583)) (node (lf 62129856946281) (lf 14899052638) (lf 62129856946281) (lf 62129856946281)) (lf 3424627))) (node (node (node (lf 1409359877) (lf 9371702679952213475356) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 8412679184486756958292) (lf 59927477723179) (lf 59927477723179)) (node (lf 102157552558725185994768402) (lf 96764271394828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926889492541) (lf 1153049056546455640) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3288440841) (lf 9298194926834138529820) (lf 3288440841) (lf 3288440841)) (node (lf 1466531) (lf 98417296834572) (lf 1466531) (lf 1466531)) (node (lf 123710025162911) (lf 1071934784022446094) (lf 123710025162911) (lf 123710025162911)) (lf 3383707)) (node (node (lf 102815008776339) (lf 1035920280788975656) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311931) (lf 16577839214) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454227529) (lf 884778) (lf 62129454227529) (lf 62129454227529)) (lf 3342661)) (node (node (lf 1368103) (lf 954858786031042606) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 140746616209416) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007219) (lf 792723700276658212) (lf 2007219) (lf 2007219)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 7822203199355556839452) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 1144030862041284692) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 127550328864780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138711704186634616894)) (node (node (lf 86321931657363) (lf 9298113863140357341214) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 135805658841100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6913040483) (lf 122055723565076) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 103914386186389) (lf 7822257251347178405932) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 12013240388) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117020816129425576) (lf 12617220156) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277145)) (node (node (lf 26940786647049) (lf 9150539925943575281722) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940565910645915652) (lf 999880487445102604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389566565) (lf 846773490995822634) (lf 8389566565) (lf 8389566565)) (lf 7084306412609045069848))) (node (node (node (lf 4899282953) (lf 8486340029205837201436) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176731410598) (lf 1144037459111051360) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 66526426865737) (lf 96766553096206) (lf 66526426865737) (lf 66526426865737)) (lf 70927023841377)) (node (node (lf 10268893331) (lf 8264925063722461151272) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 135800021352474) (lf 2023575) (lf 2023575)) (node (lf 134155989721314) (lf 10335322138) (lf 134155989721314) (lf 134155989721314)) (lf 3244331)) (node (node (lf 999903581552427150) (lf 9371846803936382615596) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971869) (lf 12013371480) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429788191944845590572) (lf 122059079008326) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309929)) (node (node (lf 128104447402121) (lf 8412670166292385923136) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 753676) (lf 48933166964805) (lf 48933166964805)) (node (lf 991351) (lf 96763197980720) (lf 991351) (lf 991351)) (lf 7822320290746845429784)))) (node (node (node (node (lf 548883) (lf 8412426952121298173980) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 963880278936961096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876635) (lf 5905924108) (lf 876635) (lf 876635)) (node (lf 1121531563521933496) (lf 140746079043652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154239495) (lf 9371900838335818137628) (lf 3154239495) (lf 3154239495)) (node (lf 106114751783085) (lf 9372081032898448162936) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718556701) (lf 792711606990929934) (lf 68725718556701) (lf 68725718556701)) (lf 141304358772929)) (node (node (lf 101165338624136) (lf 8486457129393218813992) (lf 101165338624136) (lf 101165338624136)) (node (lf 94905178124558541550665770) (lf 2023516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 127554355527716) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 99517413531813) (lf 9298185928430976794668) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 90169080578056) (lf 17114325179) (lf 17114325179)) (node (lf 62129856913457) (lf 140753058660456) (lf 62129856913457) (lf 62129856913457)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 7084324429206577840156) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 8412724220483030745172) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 6174572556) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419772) (lf 140746079174748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1812111379) (lf 9298275991627431346204) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 12013043724) (lf 64324987297813) (lf 64324987297813)) (node (lf 123160269340830) (lf 8781650056275731136526) (lf 123160269340830) (lf 123160269340830)) (lf 3195149)) (node (node (lf 102265051635858) (lf 1116985074618597416) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064438813) (lf 98417297096740) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731139051561) (lf 11811717168) (lf 57731139051561) (lf 57731139051561)) (lf 3260743)) (node (node (lf 11342766243) (lf 1135002771931398190) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151800) (lf 8560181037701221892104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2023603) (lf 846766897147379748) (lf 2023603) (lf 2023603)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 783712104586002460) (lf 10134560903) (lf 10134560903)) (node (lf 34637770743823) (lf 9150593984532266614870) (lf 34637770743823) (lf 34637770743823)) (node (lf 1108003719927611542) (lf 140746079043596) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358756543)) (node (node (lf 117108525703317) (lf 6862963506918730334248) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 16577052686) (lf 1564857) (lf 1564857)) (node (lf 15504007331) (lf 140747421515796) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 12617752724) (lf 9297996777246626889772) (lf 12617752724) (lf 12617752724)) (node (lf 106115557187741) (lf 135805256138820) (lf 106115557187741) (lf 106115557187741)) (node (lf 1117020815994978472) (lf 130854501072956) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3277149)) (node (node (lf 57727112224777) (lf 9150611983537613340730) (lf 57727112224777) (lf 57727112224777)) (node (lf 98530627489893313900199942) (lf 846761396367736844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980582645) (lf 103361341259818) (lf 16980582645) (lf 16980582645)) (lf 756688307798474776))) (node (node (node (lf 110512261111943) (lf 9371783744745506291740) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 1035953266137808996) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 9530179598) (lf 66526963769369) (lf 66526963769369)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 9371729708147047514152) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1466410) (lf 3825639449) (lf 3825639449)) (node (lf 134155788370084) (lf 127553684439066) (lf 134155788370084) (lf 134155788370084)) (lf 3359023)) (node (node (lf 6644129827) (lf 954857686519414828) (lf 6644129827) (lf 6644129827)) (node (lf 9298023808194401697948) (lf 12013371484) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856897071) (lf 753752) (lf 62129856897071) (lf 62129856897071)) (lf 3309933)) (node (node (lf 101716168319113) (lf 1008911877164236864) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 15972810764) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040055) (lf 96764271755312) (lf 2040055) (lf 2040055)) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204357) (lf 6862945485923151052828) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 9150611991234194735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302181903) (lf 7248101388) (lf 5302181903) (lf 5302181903)) (node (lf 8389615675) (lf 140746079174724) (lf 8389615675) (lf 8389615675))) (node (node (lf 96217938911367) (lf 9371954881531346681884) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564995961004) (lf 9127780360) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839492372788973043740) (lf 78072573886478) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1157564759124410592)) (node (node (lf 50029725442067) (lf 9371900844932887904296) (lf 50029725442067) (lf 50029725442067)) (node (lf 855787295844221082) (lf 15570722920) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731273498665) (lf 11811553322) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 125906229502117) (lf 1116987273641852972) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 9127362568) (lf 1581121) (lf 1581121)) (node (lf 111225898279995991999184944) (lf 792723697592254500) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 8412490002516081475612) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 1026937270790029396) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 130849266237452) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719037)) (node (node (lf 10403111059) (lf 6420223629252828135454) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 12013207564) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 51129237069845) (lf 8264925065921484406828) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 16576774186) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500509225) (lf 122057602613296) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 11745419427) (lf 9297996781644673400884) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 78071499702284) (lf 565315) (lf 565315)) (node (lf 1859795) (lf 90167201792036) (lf 1859795) (lf 1859795)) (lf 1135030259721961539))) (node (node (node (lf 11208351879) (lf 6862999529118679597084) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 9150621006130030886998) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106603545) (lf 1153049056546455564) (lf 48934106603545) (lf 48934106603545)) (lf 9445881521099734106334)) (node (node (lf 7822122132367603810436) (lf 8412490009113151242280) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 16577101844) (lf 1564851) (lf 1564851)) (node (lf 59930430971973) (lf 8191147083631627206676) (lf 59930430971973) (lf 59930430971973)) (lf 3227941)) (node (node (lf 10551960982613777399830) (lf 864785693971841068) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138605) (lf 140754065293380) (lf 106115557138605) (lf 106115557138605)) (node (lf 68727060930667) (lf 753732) (lf 68727060930667) (lf 68727060930667)) (lf 3211615)) (node (node (lf 89464347790445215167578120) (lf 9298276008120105762874) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127007083520135) (lf 1153006175592333324) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980549861) (lf 6174736426) (lf 16980549861) (lf 16980549861)) (lf 8264916047727113371672))) (node (node (node (lf 756688309476966532) (lf 8412616103305648078876) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288719401) (lf 1117018059967430756) (lf 3288719401) (lf 3288719401)) (node (lf 103972048137830297449857048) (lf 9530343438) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 70926889590897)) (node (node (lf 14429642887) (lf 837761897184313384) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 11812134960) (lf 12416622761) (lf 12416622761)) (node (lf 61029808365639) (lf 792718202986954778) (lf 61029808365639) (lf 61029808365639)) (lf 3375413)) (node (node (lf 1017911383462019235) (lf 8486466138791496826924) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1564735) (lf 127555362193512) (lf 1564735) (lf 1564735)) (node (lf 110620845065368920025317422) (lf 15972810840) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244399)) (node (node (lf 128105521225897) (lf 1116998268758130752) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 846766893925957644) (lf 57729259970569) (lf 57729259970569)) (node (lf 2039929) (lf 1153024867290349628) (lf 2039929) (lf 2039929)) (lf 9150539907251877609496)))) (node (node (node (node (lf 1335443) (lf 8486258964412544385052) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 1135017065582559304) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843401) (lf 96762929217548) (lf 1843401) (lf 1843401)) (node (lf 17114816699) (lf 9445777909713082318918) (lf 17114816699) (lf 17114816699))) (node (node (lf 95668115988614) (lf 9298185919634883772444) (lf 95668115988614) (lf 95668115988614)) (node (lf 483379) (lf 417804) (lf 483379) (lf 483379)) (node (lf 105785658228184424664186958) (lf 891790798793261070) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1157563659344150720)) (node (node (lf 85232590957989897477251082) (lf 1026913081534218280) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548349) (lf 1466476) (lf 1548349) (lf 1548349)) (node (lf 66527500755017) (lf 720938) (lf 66527500755017) (lf 66527500755017)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 9372062976718496792620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421873) (lf 122054918258696) (lf 106115691421873) (lf 106115691421873)) (node (lf 2023669) (lf 1044925280483098660) (lf 2023669) (lf 2023669)) (lf 3375485))) (node (node (node (lf 90169886703749) (lf 9297933718055750565916) (lf 90169886703749) (lf 90169886703749)) (node (lf 103365905588388) (lf 9150621005030519259220) (lf 103365905588388) (lf 103365905588388)) (node (lf 16376307860) (lf 1044943972181000204) (lf 16376307860) (lf 16376307860)) (lf 140754468896956)) (node (node (lf 29139004465171) (lf 9150359766565317345310) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 135805256138764) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010313305) (lf 9932668948) (lf 70925010313305) (lf 70925010313305)) (lf 3440913)) (node (node (lf 33537050976269) (lf 7084360466799689891884) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 135802303381564) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835915945) (lf 140749300564016) (lf 136904835915945) (lf 136904835915945)) (lf 3162451)) (node (node (lf 15503515783) (lf 9298059835337991585850) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910847266882) (lf 81368424022028) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8389599349) (lf 90167201955876) (lf 8389599349) (lf 8389599349)) (lf 8412417942723020161048))) (node (node (node (lf 7305658333200028598407) (lf 7084387479601361141788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 1026943867859796064) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106505241) (lf 666610816350584846) (lf 48934106505241) (lf 48934106505241)) (lf 9408965512754617893054)) (node (node (lf 7822230220957885309060) (lf 9297933724652820332584) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 98416223551508) (lf 1564823) (lf 1564823)) (node (lf 59930162274341) (lf 90170288537626) (lf 59930162274341) (lf 59930162274341)) (lf 3424553)) (node (node (lf 122606218043535) (lf 8412616112101741101100) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 108863664521286) (lf 139101174472877) (lf 139101174472877)) (node (lf 68726792429613) (lf 15972810820) (lf 68726792429613) (lf 68726792429613)) (lf 3514795)) (node (node (lf 92919941079177) (lf 900825486107148352) (lf 92919941079177) (lf 92919941079177)) (node (lf 126457260597382) (lf 12616957964) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547829) (lf 140746079174698) (lf 16443547829) (lf 16443547829)) (lf 9297933715856727310360))) (node (node (node (lf 900812294652502148) (lf 9298059818845317169180) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288703017) (lf 1117019159479058534) (lf 3288703017) (lf 3288703017)) (node (lf 6241869851) (lf 738668410120208398) (lf 6241869851) (lf 6241869851)) (lf 70926889525313)) (node (node (lf 10330573028832560988180) (lf 7896071247040891846696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 1466436) (lf 12953526425) (lf 12953526425)) (node (lf 131407277777123) (lf 11006197796) (lf 131407277777123) (lf 131407277777123)) (lf 3359031)) (node (node (lf 88255274414894044026257412) (lf 9371909854331165917228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 140754065293420) (lf 8523341871) (lf 8523341871)) (node (lf 16040902830) (lf 884828) (lf 16040902830) (lf 16040902830)) (lf 3441009)) (node (node (lf 8560118009301034123428) (lf 9372062987713613070400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 999889283538255884) (lf 128106595147913) (lf 128106595147913)) (node (lf 113643749955258445950943288) (lf 1153030364848504900) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1008889886931681304))))) (node (node (node (node (node (lf 155655) (lf 1116976278525575192) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 954873079682203720) (lf 32438747504683) (lf 32438747504683)) (node (lf 647179) (lf 103358119886860) (lf 647179) (lf 647179)) (node (lf 1153058410315284712) (lf 130849266401348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3020136461) (lf 954848890426392604) (lf 3020136461) (lf 3020136461)) (node (lf 7583834161) (lf 1135043453861691504) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057749) (lf 999877188910399502) (lf 68725987057749) (lf 68725987057749)) (lf 70926084087873)) (node (node (lf 101165338640532) (lf 900812291967615016) (lf 101165338640532) (lf 101165338640532)) (node (lf 1531963) (lf 2023512) (lf 1531963) (lf 1531963)) (node (lf 9076843046387410583718) (lf 11006574628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)) (node (node (lf 99517413499043) (lf 8486529189186280128556) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 78074452492296) (lf 17114341567) (lf 17114341567)) (node (lf 70926084202605) (lf 140752387571806) (lf 70926084202605) (lf 70926084202605)) (lf 3473779))) (node (node (node (lf 2483101701) (lf 6420241642551826022428) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 963886876006727764) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 103360267517964) (lf 14430150867) (lf 14430150867)) (node (lf 70926889361469) (lf 127550597431388) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 149536802717704) (lf 1116978477548830748) (lf 149536802717704) (lf 149536802717704)) (node (lf 1466515) (lf 12012830732) (lf 1466515) (lf 1466515)) (node (lf 140202833862815) (lf 1044913185855602702) (lf 140202833862815) (lf 140202833862815)) (lf 3211529)) (node (node (lf 837756402579759250) (lf 9150620980841263448104) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064504365) (lf 17181892736) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454227497) (lf 15972810794) (lf 62129454227497) (lf 62129454227497)) (lf 3162439)) (node (node (lf 3154452519) (lf 9150539919346505515054) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 74772696825864) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056439) (lf 792723700545093668) (lf 2056439) (lf 2056439)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 7895990175650529263644) (lf 4764917767) (lf 4764917767)) (node (lf 26941189349391) (lf 9298276022413756923988) (lf 26941189349391) (lf 26941189349391)) (node (lf 118211661586583) (lf 7248478220) (lf 118211661586583) (lf 118211661586583)) (lf 141304358985967)) (node (node (lf 99516071190675) (lf 9298194927933650157598) (lf 99516071190675) (lf 99516071190675)) (node (lf 516153) (lf 140749501890572) (lf 516153) (lf 516153)) (node (lf 7181492323) (lf 127553281785876) (lf 7181492323) (lf 7181492323)) (lf 3408153)) (node (node (lf 103364630364308) (lf 7896044227642150830124) (lf 103364630364308) (lf 103364630364308)) (node (lf 95509714830349899919622172) (lf 16576643140) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1049465172316979368) (lf 122058407919676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)) (node (node (lf 57727649128485) (lf 9298113878533520130106) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 1044916484389896204) (lf 1630279) (lf 1630279)) (node (lf 8389566549) (lf 96763197653034) (lf 8389566549) (lf 8389566549)) (lf 7822176175558769311768))) (node (node (node (lf 79791760605869319544422404) (lf 837755300114546716) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071953480082833550) (lf 9298276029010826690656) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48933972287513) (lf 103363622961166) (lf 48933972287513) (lf 48933972287513)) (lf 70927023841345)) (node (node (lf 10671562903) (lf 8412499016312405999656) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 12013830180) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1099005867797004452) (lf 108861986488346) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260715)) (node (node (lf 1335331) (lf 7896161321232462676012) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 16576774232) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314358828) (lf 127556637229126) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178861)) (node (node (lf 101716705222821) (lf 954868681635692608) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259987013) (lf 14898937868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040503) (lf 1044931877553242160) (lf 1040503) (lf 1040503)) (lf 8412616101106624823320)))) (node (node (node (node (lf 548899) (lf 711654510547943452) (lf 548899) (lf 548899)) (node (lf 90068884532266470469812234) (lf 9298122893429356281928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519692063621130) (lf 6174359564) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1153058410315186360) (lf 1044957166320730180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154370575) (lf 8412724189696705167388) (lf 3154370575) (lf 3154370575)) (node (lf 106114751766697) (lf 16576774195) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861204) (lf 8781442890692871716878) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224751841)) (node (node (lf 1269787) (lf 954855487496159272) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 14899634270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243941) (lf 11006738468) (lf 62129454243941) (lf 62129454243941)) (lf 3178813)) (node (node (lf 125906229469349) (lf 1035922479812231212) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 9127149576) (lf 12819226783) (lf 12819226783)) (node (lf 70926084186217) (lf 15972810860) (lf 70926084186217) (lf 70926084186217)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 7379472334386467536924) (lf 4630618117) (lf 4630618117)) (node (lf 59927477755949) (lf 1008922872280514644) (lf 59927477755949) (lf 59927477755949)) (node (lf 51133264076869) (lf 122052099473420) (lf 51133264076869) (lf 51133264076869)) (node (lf 114852675792889672658288700) (lf 1153049056546488424) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10134659219) (lf 9372062967922403770396) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 16576446476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139653010940062) (lf 1044913186124136462) (lf 139653010940062) (lf 139653010940062)) (lf 3244301)) (node (node (lf 102265185853586) (lf 1134999473396514856) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860077) (lf 135800692441124) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642313) (lf 108863462883376) (lf 66528037642313) (lf 66528037642313)) (lf 3293511)) (node (node (lf 11745435815) (lf 9298276001523035996206) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231151792) (lf 1044909887320686600) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2056419) (lf 90165859614756) (lf 2056419) (lf 2056419)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 9150368772665060474908) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 9371954913417183887446) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553853078) (lf 1044957166320730124) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204578824415)) (node (node (lf 99516071190661) (lf 7379472340983537303592) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515687) (lf 98415820701710) (lf 1515687) (lf 1515687)) (node (lf 126459139874978) (lf 738671707312914452) (lf 126459139874978) (lf 126459139874978)) (lf 3293467)) (node (node (lf 1302559) (lf 9371783753541599313964) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 12013371460) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449976939) (lf 140750105870396) (lf 7449976939) (lf 7449976939)) (lf 3293533)) (node (node (lf 57727649128457) (lf 1035930176393625658) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 84666958954508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712114405) (lf 5906137130) (lf 16712114405) (lf 16712114405)) (lf 7379472332187444281368))) (node (node (node (lf 92919001325701) (lf 7822284264148849655836) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189365801) (lf 9150621013826612281444) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426767385) (lf 9530212366) (lf 66526426767385) (lf 66526426767385)) (lf 70927023743073)) (node (node (lf 14429642899) (lf 7822257249148155150376) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 2023466) (lf 8120639529) (lf 8120639529)) (node (lf 134155989721252) (lf 10335649818) (lf 134155989721252) (lf 134155989721252)) (lf 3408175)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 16576774236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69826572574767) (lf 14898937944) (lf 69826572574767) (lf 69826572574767)) (lf 3342701)) (node (node (lf 128105521160357) (lf 9150593972437638709312) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 17180917772) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089207) (lf 999895881548021808) (lf 2089207) (lf 2089207)) (lf 8265096191712208519192)))) (node (node (node (node (lf 1335429) (lf 7084306414808068325404) (lf 1335429) (lf 1335429)) (node (lf 33538393350187) (lf 1035937872975020104) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 140746078633996) (lf 7449862223) (lf 7449862223)) (node (lf 8523833403) (lf 1044943972181147718) (lf 8523833403) (lf 8523833403))) (node (node (lf 10604372102) (lf 8486529180390187106332) (lf 10604372102) (lf 10604372102)) (node (lf 105564995961000) (lf 16577003528) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492374438441811996) (lf 891790797451083790) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1157564759124410560)) (node (node (lf 50031738724379) (lf 8486466136592473571368) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 15570231400) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66528037642343) (lf 12616957994) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 125906229436549) (lf 1135001672419770412) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 108860778528776) (lf 70922862567473) (lf 70922862567473)) (node (lf 13577380161132323209264) (lf 846766893926006820) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 8486276978811053899804) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 9150611997831264501844) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 140746078846988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140754468946164)) (node (node (lf 14161240211) (lf 9150341752166807830558) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 16576643084) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690051161) (lf 9932455956) (lf 53332690051161) (lf 53332690051161)) (lf 3162383)) (node (node (lf 33537051025421) (lf 9150368781461153497132) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 140754065293354) (lf 68723839311925) (lf 68723839311925)) (node (lf 108807456308923179341512744) (lf 127555160834096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260747)) (node (node (lf 15503515811) (lf 9298023803242437673012) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 1044913185854963724) (lf 581699) (lf 581699)) (node (lf 1859763) (lf 1153011673150816292) (lf 1859763) (lf 1859763)) (lf 1144037459110920259))) (node (node (node (lf 13355835527) (lf 7084360458003596869660) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 1117010363386036310) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526963769431) (lf 140746079174668) (lf 66526963769431) (lf 66526963769431)) (lf 9445881521099734106302)) (node (node (lf 7822230220957885309074) (lf 8486276985408123666472) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 98416223354900) (lf 1466535) (lf 1466535)) (node (lf 59930430971941) (lf 891794097328144404) (lf 59930430971941) (lf 59930430971941)) (lf 3309861)) (node (node (lf 87421577519247) (lf 9150449846254446313516) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 135802974306374) (lf 106115557138589) (lf 106115557138589)) (node (lf 68727060930661) (lf 14898937924) (lf 68727060930661) (lf 68727060930661)) (lf 3244383)) (node (node (lf 89464347826477860678582280) (lf 9372080998813587701818) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023044231) (lf 11006148620) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980549845) (lf 122052099637290) (lf 16980549845) (lf 16980549845)) (lf 8412490000317058220056))) (node (node (node (lf 900803497552822404) (lf 8486403079600620503068) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695688745) (lf 1135032458745348196) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376104027) (lf 130851414065166) (lf 6376104027) (lf 6376104027)) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 9150422822457658785832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 16577331248) (lf 12416622745) (lf 12416622745)) (node (lf 61029808136231) (lf 8191147086930162090010) (lf 61029808136231) (lf 61029808136231)) (lf 3391797)) (node (node (lf 1351717) (lf 963864885774172204) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 130853897093228) (lf 4228341807) (lf 4228341807)) (node (lf 110621361578709332567638062) (lf 17180917848) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3285391)) (node (node (lf 128104984289417) (lf 1135012667536048192) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 90164517175308) (lf 57730333745161) (lf 57730333745161)) (node (lf 70926621122649) (lf 108857557303364) (lf 70926621122649) (lf 70926621122649)) (lf 8265105198911463276568)))) (node (node (node (node (lf 89070240841860) (lf 756690506821730332) (lf 89070240841860) (lf 89070240841860)) (node (lf 24741897609229) (lf 9298276015816687157320) (lf 24741897609229) (lf 24741897609229)) (node (lf 1835208) (lf 96763197653004) (lf 1835208) (lf 1835208)) (node (lf 2072701) (lf 1153030364848816198) (lf 2072701) (lf 2072701))) (node (node (lf 1006739465) (lf 9371972895929856196636) (lf 1006739465) (lf 1006739465)) (node (lf 417827) (lf 1466380) (lf 417827) (lf 417827)) (node (lf 105784551419033653416149022) (lf 78071500308494) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 9150611973642008690728) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 974956) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500754985) (lf 753706) (lf 66527500754985) (lf 66527500754985)) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 9372080991117006307372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744829) (lf 127552476479496) (lf 141300197744829) (lf 141300197744829)) (node (lf 2056437) (lf 90167201579044) (lf 2056437) (lf 2056437)) (lf 3391869))) (node (node (node (lf 1105927) (lf 9371720694350722990108) (lf 1105927) (lf 1105927)) (node (lf 11812577444) (lf 9298194957620464107604) (lf 11812577444) (lf 11812577444)) (node (lf 1761367) (lf 108858899480588) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 29139004497941) (lf 9297942726354516951070) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 12013371404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17248821471) (lf 108861583835156) (lf 17248821471) (lf 17248821471)) (lf 3457297)) (node (node (lf 51129237020685) (lf 9297969755648862617644) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 108863664209988) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904835899593) (lf 12617023548) (lf 136904835899593) (lf 136904835899593)) (lf 3391829)) (node (node (lf 8486285992611741450374) (lf 7896161328929044070458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 891794094777597964) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121131109) (lf 90167201988644) (lf 8121131109) (lf 8121131109)) (lf 702645112269930520))) (node (node (node (lf 1122313) (lf 7379535384781250838556) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 9298185957018279116896) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882073) (lf 84671925010446) (lf 66526426882073) (lf 66526426882073)) (lf 2105473)) (node (node (lf 5838675991) (lf 9371720700947792756776) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 135799619026964) (lf 2023615) (lf 2023615)) (node (lf 107598678076773038304280612) (lf 10335109146) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457321)) (node (node (lf 122608365592719) (lf 900814490990870572) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 135802974470214) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408036) (lf 17180917828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391845)) (node (node (lf 128104447402149) (lf 9371846814931498893376) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789254) (lf 557068) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443416757) (lf 846773494217146416) (lf 16443416757) (lf 16443416757)) (lf 9371720692151699734552))) (node (node (node (lf 106507) (lf 7896161312436369653788) (lf 106507) (lf 106507)) (node (lf 62125695672361) (lf 1135033558256975974) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376087579) (lf 8191093037137563779086) (lf 6376087579) (lf 6376087579)) (lf 70926889394241)) (node (node (lf 84122774184073) (lf 9150449844055423057960) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 2023492) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777095) (lf 96768029491236) (lf 131407277777095) (lf 131407277777095)) (lf 3408183)) (node (node (lf 88255274414894044227608580) (lf 8412724198492798189612) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 9126903816) (lf 8523341855) (lf 8523341855)) (node (lf 17047609518) (lf 15972810844) (lf 17047609518) (lf 17047609518)) (lf 3457393)) (node (node (lf 8560081976655523119240) (lf 9372081002112122585152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15638012041) (lf 1044925280483049484) (lf 15638012041) (lf 15638012041)) (node (lf 113643749955258445950812216) (lf 6174736452) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9150593950447406153752))))))
set_option maxRecDepth 524288 in
private def p23975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cae3c6872a884b1e6421246ff8f321bfa34fc7990d3d1d1e3cc87708e7b1e643a9459b8f16166a39cc7890b351cde3c2859a8e6b1e1c2cd44818e8e1202212c73d0849103e39b840e8e671cd420747318e66103a380c739081d1bfe398840e85931c0416446a38dfe0b22008c6a300211a7e34f80109dff0ed41fa84d50052100a729c5ed1ca53a961be8ea49d4f10a475342698bde09a2741c5f11d0539d62f78e74895317bc2544e6d8bda39b2738c5ed1ce111862f684609cdf17c47374e6587ea399218dc2a3063519762f7865c8caf17bc32b460d8bda1832304c5ed0c11181e2f686068cb717bc32d40b9854e02e2161c2a10585141e2f885069c7717c471d450b8be2142a281c5f10a0514162f885048a1317c42844175854a05d271bc5f31c6d112e2f9844a889f17cc2274eb58b5a3ad23acc7770eb13a6e03f8133015a3a6c0444efd8886103c1e687330f361ca276cc25505cd1de63ad87788aef19042bb46a984ba15f2203c04d009e0b9a202c54f0aed100e1e082799ce6158203ec7150d5101ee03d801300f907be0f782791db107be20384030809068e0f782e68337068c00b819a9df7015412f80989df3055c1734ef783f20b9a381c2c90e321c0a761c6991d861a6a77ac54d0a9613242854ef38482068a777c15b1ddd3bc65ee8ce39a8a04e46714df584623bc2356c79b0d5937ce6f986231be93bc610d8c068e9b1d343bb87209ddf3b740944ecf8c56158a370cecf0dc13bb6025803700e93bae25e8d6e86330a8c1c583189dd33ba40a1813b17913ba65f2813719d51fb62f687ec8b0716bc2838582862f0a8c18b4ee78c4a18ac6c04ee586122f62226c5f308993b8e0f6810100e93b8630282e68f071e0c2cd4ed9880e100c76c4edf8036067276ec019012d1b4e3ae86d29db70aa40694ed9868e047471f870e9daf039c7554ed585ba0ea2769c0e70d413b460d782648d831e3436046c98d923b3e3cc871a9d9b0c1417346e780960262202c40506121b9c366811c9d97067c15b82e69d9312f42474ec78b4216bc31d4ec58c9215fa761c5cd0c75186e30d83169d7f12e42494405880e101475f4ec19cce1d9a388c76b068e1ddc38846b58e2a1ad275fc30904193af602580969d7702c40944eb98be617bc2594eb78be617bc2554eb585ae16dc28245378a6e0f02759c6030b751b363bb86cc8c6718cc31a85ba9d63135c6d74eaf854e0a9400f4ead8daa158a755c07900ee0c04083476d8eb61db2754c30102153a9e077844a8dfb17bc1c686fc8cb317bc32c4ea58c22179c331856f0c853a8e15080cb05ee0b0a18ac2a306293a865ed81391a651cee39d840e862b0e2c18a460b8bda182a3fbc5ed0fed183e2f6860e9ca70c14729430f853a04441874e9f853a0c3a3d4c7ab0f513a7616e83b08e3b1e6c38e4e9b823638fc35547f78a821fda74cc6b50e2a1c9237cc7950df11c163d587049d2f04e45c542b185360ac232ac5ef0c32195239fc7a10e7d3a5604f8c5e9d270a841ac82f30bb20b0a746c2ef0bca3a32748ce8b03ad1b7e3c086de9d1f0a8c30e831a8f271e543c94e8d83ae1804745c6df0f021e5a744c13517913a1e26484e48ec71e043b14e858bda174c17c86089d07132428346f78f421bda37ec61d0cb11a9635286fd05911b763ca86dc8eff1e043bf4e818b660b9a73fc5dd058939f62f783910cb2196c2d9825705cd39ee09c8cc285830a841aa82c09b8b0a8416042c585420b126cacd951b9208dc6024d95843e08846124c5d84723712186c29d06192fce6d58bf3044e36523a0c7ab0e8109a630c865684cf099c16d826891ff030439086c38eee1b0a31ec2a3062e169c17342bf85420afa31cc63d0b3e18e247ec2a3062923ee2eb863a89df17c40db84cd0a0913a647f88fd08a623ea1d9c4e90b4213ba086c42f08663172082c10d05a204121d7c3b3059a0eba532c9f314ca1a0c5344e7993ea2a1c3338a889cef176c2724e758d1a0e1c32c47658602080a350c2fd02150e9e1d383a105cd14de39185370d421d92739c7690e3f1e3438f4e7185fe183a3ffc71d0f361d0a3fdc5ed0fef0c0c307443d89aa163c53a443b8876168c21e46f18b3e16c421c42058f021bc20ffc1ff059e0812230c3030c19114623087f50ff611443ff47ed860a183a230c4570fee114c3f7445788ae11843f64e6f837613242824e6d8b9e181a254c0f309520e4c22585b10cb11bce356879b0de539ae04b809900f201dc079838f06020642734c5911cc5082e042820a9ccf1e643704e65876a135401483c09cc713542b04e618d62397e3bb874c9cbb0ed426e83c09cb70ed426e803507811ba635086e89cb300d41da83c102fa395e39186d78eb61b5a371c79b0dc51ae635c86e29cab154c124820a9ca717343054e518036005c727c1f700f1393618081fc8e4f1e643934e4b8b121582724c5510ac1391e0f480789c8b1b843cc86aa9c8707c403c41b3872618640d94e418d561ade3cc86b69c7f1e6436446b98f361ae236ac76d0eb61aca344c78d0da906ce2f784a70d121962064c0c50192007a0c8c5f103660b9a0c2c1850322007a71ec2fd020d38ee0dd850a9c7338e453e8527124d38e628785151259144e2878513143538de075844a83c707d40f182e69c6b01641f04e33898a13e22fdc5e50bf5) (ReplayFast.packedGroup 6 0x24fc18f894c864b0c944a1832b12790c96192833712753e460428f9098bb089c62e4df987e60fb46fc4ffb81d2039400f4ff9838e24727fbc55711b93fd626e84d718613fce74c80889fe303b400f4fef97fe13746294fed8c223ed4317875b0f593fae165860c9207011420a80928a5b14b448147d98aae20f23ebc7dd0fb2155c3eb4fe98a3e22827f3c7050f392936298851b143128c628c852f0a66249a514c5f10bde15ea511c05907b9118e01d80d288af135426b8b2c88a3114422b846308b2115451844639452118c526445788d2115c22f8a229d0714e47414f9f8076035c06a82a11f3d14b67f3852d0a66149448f452d9fce24b42968a749fcf14bc29a85291239240e4818fe7142614ac50d4fe78a4e14c450a4903920e24242918902983b30842218c1c9fcb056c75e4fe3846216242b14fe1829e12b208dc13908fa046a7efce6109213e0e0428f829fbb01141e740f181e2039c03b4e4d80ee01e40d78e4c9fb7397c24b4fd98e7a1c6a7ebc6b50ef53f5618082009d5b3ab40444fd388863f4602283cc9e1711f47854fcf88623c027e6c74d09291d4636887509f971aac0444fc9877e1d342484741859e042239ac1010def0ad406946c78aa2083a362c043079916fe01483f31e4d166636f8734888b012c27e42ed8b7e17ea07ec1bb0a09037e06f82ed01fa1b1436387410dee11142cc82b09f8f128c73a85b11c6d3f1600f8eaf036a0b9a7e1c30502153f061be85129f7f0ff402887849f7b1a6c34c85cd08c13eee30b8e9e9f73171c246862e9f6f015c04c4fb58c22144a7d9cd891b1a188c6bd431982460c627d8c6190cb13afe23b8ebe9f4b0edc7d24faf872619727d6c6ff0ece158a0b5c16b0356082a1c5c38b1d753eae02983a69f53397c2474fa78bda1512008c0ad08fa00427d2c78b0a9e3e1a0bdc16902f53e8e01a86e11cb9100e1da84d50b22100a7d0c15b1d753e162ee8f849f3f02bc1734f9d9eda0a2c0738eec8f1b1e343804f9b8b223bfa7c7c22b0a9e3e3c7b94f998106154439d86d10dd63dea72bce5702f539a610d8e689f2f3b647cac15d012d3e4e00c80d89ef73dec08d4f918aa2086c2b08f8f8eda1c027c6c03509ba0f127c5c5510dfd3e2637883169f0f1cac3994f85832a37127c1c5510e613aae2248eaa9f03154410d820a9eff15441054f7d83e2067a3aec0510eb93dee005820a9ef31b841e04f778a0a0f8230ec61d071a195a1c5c38b02593c860198f209eeb1d6c31646b9849e1ae276bced700ed3dce26e8e4a9edb012c76c87831ed93dc635a80889edf055c0ac878305ce3db60808eec9ed703cc2274e4b8a9e392a3ffc3bf0ffe11ca77bc1e51ded39a62a88e689ed311fc7b3c4170dfd3d6e0258f5b1ebd1d761ed875d07b93b6604b8ed901313d9617b82c29ec73cdc0444f6184be09841734f5f80961e1a7aec15d02be0b9a7adc0970132040407f8ed9871e3b627acc0390096391a7abc42908993d560c5801e9ea70b340b14f518aa6082a7a7c05300aa0b9a3c5c4130f153be60ac8ef89e9b0e3430e83169e9704042034f498036067a7a3c42d01b53d1602d82e69e87153c2b685609e830bdc0854f3f8d821b2a0cec5d303393cf606985df01a93cee17a8dc49e73104c27983ca9e6f3a641e04f3581a603542ef8dc49e67087c3d94f318e561d2a797c44307991ece2a981690f653cb639887549e2314143b0c5b508951d4e2098f10833b0be430540dd803a067206bc0dd002a035a26fc7610ea6137a795c3890c353ca621a80c09e4f10cc1df4f2587ce3c8e26c83c09e4310d41df4f1f8d3a1a6c78ec6190cb93c6e26485049e33109c2254f0188ee3c0278bc3cd1e2b3c4c1df4f1189b20f9c7884f138e4e1c6a788c3c109e61c6c39383ce9e1f13740b485651d82082a786c64909553c2e056813502353c261738f0781da03c400f46b981261ae41054f0582d2082a781c5b509d93c0625b84909d37014400f4e7b8c46164c2b140118aa205a4008873a9cab39541054e6b880e01d272ac6eb0e7538ce1218298899f05c4267475f8ebe1d823d9c24f04151eae23b873a8f4310bc1df479f82de007a3cdc70d0f651e6609f802b01111e5621a83c48f1b1de42ba478b89e60f3a3c4c3cf0aea1cbe3bc872e8f0f00e40f4807489fb097404c44e183c60a5a267c4e109fa133a3c2c4ff07b91e0e0f081f305cd1e0602b80968eef07ac14c4537876a14da3b8c0e702151d760258e6a8b07169c2c1473780563a6a38cc22f1be911b60998e7a88af11b422b4209810a0822107c085041d19162f48e3289f717a427d44f98bd213e21dfc3b5077d08460428210841b02141064643810a39521e1c3b507850f161da83c4877b0ed41de43c1876a0f02188c29d062111162f584448bff17942ff45fd8bca17f2300c5e50c01179e2f386448a27179c32141198106046208fc083023d0476041811c87970edc1e543d1876e0f421e7c3b7079d0abe28885128237020c08d429b85360aba049c08101250f361db83cc811301fc044461b8546186a386c7190e191c563ca873685931e5416440118e2a0042375c7150dd51b6638a86d88da31c5436847318f361cc2240c75d09011afe3c086be8ebf1e843c1475b8f421e7a3a9c7a10ebd1c1e3d087068ddb1eac37647138eb61c4a3a2c7770e89)) (q (ReplayFast.packedGroup 6 0x4ba724c21b1c913eb637486d702f609dc7824f8f8a9e16247d64711845e164c31287110ac5077e1da8f8e8347077c0d150d9856e066286bc76d0ac91a8e38386a2a1ab02c40a28462a15b020c856456189ba08ac2b050778f0241dc7db50d3849215d21b8c30706e1434602580391d5d433e025805708013d5612c809b070a0a52236c46d1eaa04fc6754f5588da32c20cbc1971ea93a4e0cd8e930531037600a80dc9ed338ec1fc85049dd334846938f6919bd338e7748ce2a19b0534848814aa19700bc09c90c7219339840444f9580a63e52863c47d0272124a862c0551db1430e12c809aa18317c42f9805707c104f609e8143027e32ea09ecd45027a330a213c427087142fe09e8433217b02245b0ce99077d2b763ae807a8d933c843648f0a95b72b7421a842f15b52b7656e843316c142ee5c48b9b21733c8474c8798a16f05a472b50b599823c846b650b39af604fc6634ff18eba3edc12c82550f02012c01b90851dda3abc0808f6d211617c41f0475d9f6e09643c08445009607dc0f9875d00e20f741ed8eb501e606423aec1f303ee3edc12c82550f0211140258eaf0eba422c1f085f109de3fc2858cd091a3e35fc7a8c1691ea142be686821f1a4542b623f86fe9ecf11dc2a98f66a107010c841509383ce424a727c04b006e393a855c2a105460dc2854c2a7054604b2853c0ed01ce118a852cd09214704e466e50a1812e055c76c509f82b6025a84ec2871071426e1fd83daa13302c40a2803b0576036a84bc5f908e9425622684b2a1270acc0cd5091816204ba847c5dd1b8942362cf85af09d5422e2f980f305cd42261b5812306e53e9e2f88fa6a10f0a4c14a82fb040115de20b8576950313cc2c5864115013fc6025878300e23fc2842c0ff1dd9416e0738ed8a01b039c083500b8576066a223c0ef088d395e01a8e569e1f08e4806432984423c3a191c32906451d4e01a87529fa70ffc72744fb835213ea007c67520b50036007800c9f3710547e94f258052402a6fcc21b1f3531761fb8df898330c7460c4a3184623172482ca3112091cd601b87349b2f08e46cb4425806a3c921dcc3b908491e5601987949ca30ffc728500f8072403a7eec4151fb941061bd90409f8703ac7e14fbb86f63eea13cc2790781415e1ac90568d1f1a3c7294ea78be63a9a841c3e70f15420602883fb1c8d0a7e14e829f0446083a83fc3ff083d406e058901b003d41f60f8807a893f11dc24f501d843e3952223c0eb088e407283dc42f07ca3f8280ac03b20293dce1158f72a0f313cc2ba4e478072391a83bc38f04c9390e01c8e42a0eb142c2a346e5860a182a344c6890dc941ce2178f00a0e3031c00f47d98fb220e2837c5d10c0d41b61db847708221bfa835c4a70cb141a61f78fa49caf395c1e0506788ee3d9a832c54f0b0a158276bc04b1d7a3b5c373435186a23caa831c37b0c2e0c343cd8512a0c302c4093505f80b61e7a797c4111e5d417607581068c5f18543174f658b8a18542ab862c9de33ba477845df8bbe03447b24cb385de17f237ac7050de92eee65981391775416e2de85310bf941662e482b0a0af0bcc82ac5d91b89414e0658106828f032c0a35051844e345a827c21f1a4941361108bea98af17343034c178f523ed2601cc1718ae0884601504b8722196a2f3c6110bcd399e09c8f9889f7146c27d401180620042104ce671c7e0834104840d0016047a824c75b0f21411e10f82271b7941161c88fb0a0870b8413550418c2e179a162c2f50bba063c162503f87f21e1281ec5d305f2183281dc2f90ba6371281cc245052d40de67481391ad940d61138088a0671c7c3994ed7871e01dc03c80f11dae04040d782e6a06300dc083502f85c209921adc35b075d40b601c82b303da0662204c397081140ae0a7809aa053015c3c083db029e10fc24f42bf85ee0afa813c55302d2087c2ba877b041540960288078a04701143c55021886211ca80fc25d1f6d407679e843901a93b7e0098edea037006c27783dca02f104c803477b8dd61dea6e9c3fb0d9f01441ee440b843e374a204c627068d0036204800d0816405c18486cf20331ba41075017861204ec08f501585760662809c0570f0940460a28fa0a01f07740b78198a01b18ac2a78eaca0170fcc3d04f9b8aa23e6a380c0830aa20894184840f0e021b34374811f00161b1a72ec0351cba1c8c374876d09ba05a411085511cb21b1c2b282a9060e187c1b8500980963b5c75e4fe1805e0efa322c43f1fc105ae0b58644a00f010c1e75005877e1d3424750038eda157a800c42701e6112a215c0b708553f7e7ef80889e8b0e8c0f3829880b301647a24fff82b604ba7fec5f907e2282200bc01d002e0362300c1d31d16180221bc421086d3f4602b83da875b0bf41d64f9385ba0b340854f4980760364649c01d033d320e7a48074990300dc7c9807498f710547e84c1d88860f945004a4d8bae18da4b0c3930cb524ee49d8c7b19021354641493b9276136426e8cae9277325426b8c929213112c228432986720cfc19689b2863f24ec1918829063e20b2191c93b06460ca449e4233847208ca482ca4d1212145c482494392be25742918960927720ac49d833512853066111822d18ba3722602cc5d183208946024c1b983a306a6cbc237044e365a119c2230466367a192c32512b2) (q (ReplayFast.packedGroup 6 0xa5c76980d31e7a0bcc160512d848a097486e8d26a16b00bc5738ae91a22097477d84fd0136014c68491390e4a1ad404490a50286056477c8d0103c642c61d182969e870ed40be8577005e01fc2a78f2d1e86405c26e8e5b1f021c8c38d87250dae1ba435a808908da04c409e8eef225a0e9489a90b12262347a858ccbf2172358a80bccb5217234227a1c17d1e5a153c2b483b50aee00bc85a84dd1cb61c8c38d87250eda1ba439386b50112458489890171e8642c28b0c13100fe358c83381391aca3e8467350b5805e0ed46828d09216a44e67928d06a16b153c03f871b0e4a42d483386b508fa342c0448cdd02623e82796c54f076a15dc03f83f90f023edc7e8841f029e091421f84a5096a3cb472d91590e36347c8338d209e5b34246858477082e3cb424f457780fe084c11b822704723d5467e81eb05260a64122825d04aa2bbc68b8aed1a4e3d141d2854f05ce34a40298f950b0e4284690857719bd05f604f817d18b644e485c8c6ea273027c8b5417d813e00bc8b5913918d605f463081eb21da0224357871f18de41ec63650eda2c21c8c3748c63040a08ec87f90ed2029458601783c109a2402c102cc67028631ba0bec09f227231ac8b580bb04da00bc26e8e5b0e461c9436b86e90d6a02248b08c630aa205a486e817b221605f436381a703920d0c2e482b106ee08128b0ce5b09ba44c46375139813e45ac0178c6f22c231840f5913901121abc38f8f2518d944e68b08c6100762b2c5668131028604e46338c5f047643fc15d80b102523d141c790a7227145860178e5b0e461c9437486b50112050c09c8c6718be02c48728c63060e45828b5c22718c545a688d819ea20307ac01d90e91f4e0fe402b87811fa215340798fc322023b628b3c4b5083d446e150911aa2cb00ec15d900b202a00740b88e7701b5458e1d28372a2c305a43634f79a02a402c0b384d11ef23dfa8afc23b074a0dba87fc23b05253ef626e90dd0d1205ea78fc59d0b4e17bc87f4e6788ee399a230cf1f1f7a11842cf865ca2bb153c26a858504f1456e38881431f95456672d90798dc23d427c5c41320f115de20b8f8b0aed455e0f38296a1e30ecc8798a128e0311fc09b87009f5311fc72a4e998476424a300c2ef0c01385e26e910a9b83137426a8dc0975b1e6474c87948acb43c47c68fa90ac92eae70b8bad07e20f9c5d54bad9c2e2ebc1f28bac9c2f0fd41f983e91c2d43c601787690e3e3e3487883c489bf188c26f454989da15228aac40f22a7397c24a515183d600e489f43df80a20f7a8a7c5b10c6d45362c78e628acf159c1e040c381f2030a8a5c54f0b0e157a8a4c54f0b0a157a8a3c5ef0b01440e2fc898a93bb0aec88144058b0e106c2028a1d0cce2772881d103202942fe01790bea28b137472d87230dae1ba489ad0dd226a05ea7d4c721081a3ea226fc58709bd3e062c38f80a01708ec8055143826202228a0c5ed0bde1a6a720c0891c82024a7b8c72502623dc277fc54f0b0a3bfa89cd05f05cd288e221849e890b01fc391871b0e4a1db437f86b50aca1214044478589fe1e14511913903c544fe1fe9024a27b00bc83d81431fe53c3e0a18f0ea27744dc2ea854c8f0b13fc3c2854b1446016c30282e72273096c3258580a26f15342a584c9899213b2104c309026e08247e55135838240e2899c1b91f8944c601787250d6a022438d807f076a153c85a8485221544be660842f198544b66c090671b0d44ae01b8ed6a1ab0aec86a4b59a1822d622b1c02f07823f8426885629e6f02242688f36a2530c2410451278a9e16147314f49815e3d22892c13f0c463ab2876c24521d9448e0258e42a24305c400f511f8376142288ec5510ac936e61148db8a2370bcc173511989b2395a6cfc2290432367a88bc05707ba44567db81bb20ed444e2178fcd1e49443e792847d221d3c9e0198f26818303ec09a80c0a223034c06b84e3016702cc21c41a38b76138c0d1510fa16a1c6a3c6c54f0f194436278878c8ea344343a88f0a8fff03ec3ff510d88fa10d409a8490a16f0adc06b50958b62425210ac4d9042a42da7c5c47f0e621dca759c0851f15068e17381a31d661512129cea707c1081612982050df5442e1e08e730ac94426393910780863cba882c54f20cd440e00e8462a16b153c20986fe8e73153c20987308903120439c4fdb9fb61c827b3c435086635b22dfd0b51e4a16fc6614f498162058a388c0851ecd158e2168f4889f310bc5cc4397872e1c4226fc54f0ac5131626284df09f1440615b8f48a1ff18ec34b50fd9c921c8a7d1cfa321b943ee26e8e489cd3164473450f982b61e0286fc10121bd40be16e902e8acf1c8c3b68566a1ef137472b50f58b6a1392879c4dd21e3135468643298aa20ca2877c4dd04f143b60b38f7ea1d73a2c2fe50e985420a940cf47ff806610cc3ff50d389e6434a791c0351e45439e15082a50b4a16dc272819e8ebf0b6c0b141dd83da077417344d389a61d7a872c1450259438e0048f2ea1c3039c17350df856e118a07bc0ff015e03da86ec55104423c12734c4d50aa2086c734800304f13e062a782789d8311f409d87009cd339a47608f809dc70e24132415d8072012c0ae8ee2a1a7154c86950d9807207b486c4fad803a0662771cee305cd3926115876d0aa23eb472450db845e3b3a76ec15b1dba) (ReplayFast.packedGroup 6 0x39407f8d1d0b1e32dc21985f90fda10f452091211ced1c061fd902486e3089c109801706e20684691857783d200e41ff8fd31e8a01ec026810689f31a3c89d41a1844e06821b8c227046e084c00b8cfd03d240547288d228583096c17341138b3a139200bc113002e00bc27c84d507821c8c392876d0dd21ad41608b8f0aa2089c81a8e632216457409887010b1e187c5d180991df6014c5cd87d902862e4a160c02f09f213541e087250d6a1c8c3748113002e0ed45c382c1011204c45c785512216187c5cd90bb090a050c0488b93041a08ec15d837089f3005c5cf82c1002e00bc2bb80890d5e1c7c1df84f9173515de00b8b8f022607ac85d8b9b02862e4c11d90ff048a00bc7bc42c1844e005c5c7417d83c60a4a089c113002e00bc54b8a93171a137411b8e5b0e461c9436b86e90d6a02240be915d1746158c77d809b173604e40a18b8b17263be41d19135171d05f6089808b04da005c5c680a70d7a1b7472d87230dae08dc26e802f171e05a47d1817b1cb2069c17581d6822705f400b802f00fe0ed45c38b8d1cb61c8c38d87250dd21ad40448131171e05a486e86c7011a0c1c34f80a9022604b45c5417d802e08dc5c640178582005c0be8e650e4a1ad439186e90eda1c6c26a802f00fe15dc04481310e023edc04d809900aa014c3eb85511cc6442c2c7861f0fb204f46718fa102b22b4c0a18ee716122c3417383a722ad2b4e6a28d4120da351a3ecc23b21563d147aa829505ce0e9459347d7802e3994391876d02fa0b042bb802f0e4a1ad404486e90e02026402a809b15da2bbc68f81390286337c68b90ff03ce3be2380c13122ba1354122825d0e021544731910b041a163c30f83070662364c8af8d4c8aef084c11382390aee1c0404c805500a62bb45778d171e8a3d54173470184ba349a2bbc239044e084c732871b0e4e01fc1da90830aee3edc68d45778a9e15a412a8aed15de345c68d87811e8a3be47ae8ee88583005c0be8e650e4a1ad439186e90dae1c6c26a802f0582089c2a8903522ba158c7db85bf1a1215dc85c8cb48b7f07340bd4577826201fc6828d09214a41b47d08d0a8ac709748968d10858300bc00b8e650e4a1ad40be81a1011204c48ae807d0e461b5c26a8cfd1a4e073427e817f0032004c01f82a91a3e019c85c80f901a632da0d0c23719f905f673287250d6a1c8c3b684d5005e027c0be8c6118c6089c2a890351cc6442c098858f0c3e31e463790b90286316c63382bb0476458a0bec09f1cca1c8c36b84d5005e08dc0e6817b18c5005e01783b5013e005c58a8b1918e605f40d08fb7013602646b3805500a60b046bd90b9198e348c2a88563059a079c14b8ad3074e13447d9910a8ac72c6458a82e71eba3be47aa8d8319da08ec20887011a910b061138d2283432c6458a802f00fe0ed4122825d04aa09646918d8b044e15446bd90b9198e068426883c122161c6c898862b20ce359c6a48d830f0208ec7a28f5c8343089c6c58b19162a06846b384130582079c17380531f2a025c8508d83029e399c67642c196322b4c8058097058235220d0c03b1b162c6458a87810582352411d82bb1d320684173908b09de38d2160c20922b633b40ad8d8282fb00bc68690f3046e396c39187250dae1ad40448131017e026c04c80190026014c16090b2817f396c39186e9048a44b48ac8d22802f00bc1da817d0aee02fc0f580170b7e1f5c0f583b502fa15dc017824504ba349c2a88d7f2172332c2b184d10782442c391862b0dd235347bf823b02ce40522b1c25d076a15dc6bf90b919962c94693825904aa09140f5802f20162b4c6a680970ac608240ab8cf08b7f02fc0f583b502fa15dc01785bf0faf026c04c8293052e0064009801b00aa014c11d83850fae13440ca83c10e4a1ad40448131027a3b4c06947d79f4e45a22dfc54f02fa0ed42bb80bf002e00bc7a18e930b7e13443eb45bf82fa0ed42bb80bf002e3d0c749854f005e16fc3ebc3c1090a1c6c6b18d6d221235e22dfc56902fa0ed42bb80bf002e07ac01787d90b7e041439287d70d6a08ec09e80888fb307ac7d3825904aa00ec8058ad3012e158c057815701ce007c671814b01aa429c37888fb030e1f622b1c1eb007643a47d3802f1d960b9c05882b7224238ec2a283050ac63dc42314f4382fa09542a781eb076a15dc0178f951e8613441e08f8122161c6c392861f0d6a02240988eef08da338c8b0823b22620a648558d81161a0e9a7a1c1eb1f4e3e5412c8255005e3d0c04b8edf15a608ec2df8f47827a3fca7a1c25904aa00bc04a815b1d9611b47a14ecb805e00ec8058eaf19c6052c1738089056e1abc0cf871f003a3d1c1df4e938826105c6b247d789a23a4c3eb80611fee2362569c03b21d2006c0298eca802f00bc86083f90f023edc7e8841f04aa096407984a502c6005c5698f4381121abc38f85be95a704c409e90a904763d1477c401787f23f443c080f3083e129478c8fb704b2058c02b81eb007602c4880801f032e062400b8ed3053102fe1da817d0aee00bc7a190b509ba396c39187250dae1ba435a807d011204c4896809b013200640098055007e44e40e081f502fe019c15480f9017e034c56a8ad31df211b289cc09900a6004c00c809b02620a4c14b82c108da04f476dc34b02590b0616081c11d523b6c0bf42c18526)))) (q (q (ReplayFast.packedGroup 6 0x138e046823920a1106666390bf1ae10ab601b80791e9601ea05ec01703ee02f401c82ad07fe3f4c03d804d083210f618281068833023400b81f7017a00e41ff807b16523f4c027804d080a084c156802f0a9a13447a383c0880b1f64149829907060e9c1d64371a17e332a175c19d0c16173c0cf42ad802e02f401c82ad00963f4a156c2ad002e02f401c81f7011a0bac1b883ff1fa62ca403d804f009a04041e78b0915f244f458243cf85ce045c14b83870afd0dc617583c7055a005c05e803903ee00bc1b883cf09a2138c1e0871b0e4a1c9c35a808902860ffc20f8fd321da2ca403d804f02023bd430584bf1ada3e6c6bc43cf86e20bac15683cf1aea44f46bf43cf817a005c01c81f721d20dc4156808d005e0f3c6368d1d160e0ffc7288fd30a9a093c03d819f0032013c026820902020af4751819d074e33a42038297071204b21e7c017055a0bac20980bd007207dc8748371011a44f4637804507fe39447e9854d1f4e01ec2a3819f0032013c026810109e20af4751819d074e101c1e782970e52347c12283890dc604b4675437185d60ab400b81f7011a00bc1da8c671a9a106c022854f07fe0dc426883c1079b12146a243719a86151c27883cf0e52351438e907a85d7005c05e803903ee0bac7df8b0116060ffc20f8fd300f6013c026810105ce045c2bf82970ca6194473a42eb802e023405e82c1055a00e40fb82eb0e86454458183ff083e3f4c03d84b5009e03e477a8d610bea358c2178474869707dc89f42eb805e1ab40448143227e358a160d0811a810ab600b80bd007207dc10987d907fe39447e9829305322ca486c8383080d02f605e808d005e0ab41608f471cb50ab605e801703ee02340178037055a396c3928e330d6a022409883ff165201ec03c81010032338c854812d0702101a160c0bd202d0ab600b8037017a07dc0468d010e023414683913d1a11045e12b82c0817b365c046c371022e02f400b81e9015208ec0468f5f1d7a039c0e5cf45020d045e05e8017011a0dc401780bfa1e60f0439186e90dce158c8ae80bf1a1902f600b808d017a0ffc7ac40bd802e07dc046804b088a0dc401780bd07821c8c37481170dce3af41ff824504aa158c03d8b291e5a0f340738ef51f460c145738ed8822f005c04680e5809600dc7e940bd83ee134426e8ae715d21b9c75e83ff0fae09647ce854d00f60c1480640a9847600bc8b2900b02623cda046c02f06e202f41e087250d6a02240548017011a08ec391876d03d204c48b28299074a045c85c871b0e4e42cc07285511cc6163c6c04117998e32dc6668551229902f6054808d002e07a41b884d109aa402c66390b91af502a6046823b002e15dc046823b002e07a47289014811b045c054801706e20c7402f802f00fe09b487983c10e4a1ad404481cb069602f485c8d1f07821c6c1da808c817b045465b408d9f4605a40468e59017a1a7a0e5c02f21e60f0439186e918e631840538c6303961aec2a8816921721d6c88582791cb21b1c2c782ad0c5d0ac60a28eba851717e421e4117817602a41d9801706e20c7402f802f00fe09b487983c10e4a1ad404481cb06960454691828b21e2107c2c784b51a5212fc68f8d211a3a10bc2b284190aaa101208ac3c10e461ba436b871b076a3e8c2a8816902f60244126910b0dfe3964363861305d61724158811702290a2e00b83fb005e0f0438d87271a46346c68e915d008a3f747978d2709e234842bd857d0c9234a42c785f9131229d4742906f0fda0a2c6404405805e0f041da84851a3d0d2e01790f30782005c1da8d0d19fa154413c858f1a26342424284150832341468583fb055712fc20f41cba1e60f0439186d718e631840538c630d7a15440b4817b0df2442c72c81cb20b1045637a8e9e81530dc400b850d00be00bc1da807f04da045415590171cb61374391871b0e4a1ba435a808902620f347d1855102d2451472e8091011a3964363834b0dfe1a7c08b80a9017a04b465843cd996e42e468f42ab98c2029c62d8c6309ba1af47d181690dba395c72c81a70556075a08ac01707fe07dc594837100f600bc1da807f006e04043808fd3003200fc6cd84051cb61c6c39287270d6a022409883cd1f4615440b491451cba024437f869f073a0d2c08a840721ca2b821e6c3ff007e07dc5948aed1a3634742038415079a3e6c1ce843f1a420a5c1c783910965101600b83ff03ee01ec08080370e023f4c00c8b29083e13e41b88ae71a0e341467e8407082a0e7414b824504b60e2468890e519ba1b8c39487731f36101468584bf1a251b8e2a8802f076a1ab43718f830112045c1064d9b98c22b2c63191451b270e742034b298be217b42a54779874a0a621b8c01704260dc43bc8f591ebe1b9c75e83ff04b2039c5948b2b807207a43ec900b202a3d6c26581129653041c81682b30746424c26584e50b3e1754844831b06d52b4e17282d3020d1f6615082a503311dde1d287768ef3005c1b88445044e08dc109802f16562ca46d0854f0dce09143eb8d9d09aa16141e087230ef21f647c58d9a8fb311146d08d9d0b0a0fec87847d79d7a012c1ff81f7053201ec1d1905a86e3089c1098017005e0dc426a83c10e361c9c0d080e58a1a42040f480391a36318c5768aef008a1e2c6938f4505260a6412b825b074a0b9c2038e6b1a52) (q (ReplayFast.packedGroup 6 0x3bb484281011db1039607281ca863713cc26a858514d9072e2d5831b039602a42228bec86370f8c7ac80a909f22ffc1f88bf883971b9c12284f901521c4c8408beb0a9e072c5e38bbf09aa161420984f30aea1dcc3ba871d0e560f04000878a839702a427c871303d2420475e8f5f0dce40345f582fd05ee00e40a782590066072c7f28be909aa45741e082130e46066c0cc876d099613948a4859f0baa0c6c5f2836b0d9218ac5e641cb97ce2f8c5f48be109aa072a389c5ab01522f5a37ac4d91c4d16ae3738ebd09f2091437a83e30e261f5c3a187870b563f423ebc3e301522b7403d81c10f66304c1f38c0a8f6700d41108fbc8f0f0f8c37382551d7a111407387431ba63c447e8474381521cce3998c3d07e230e2399c3e707ca3112389c0a918a60fc462346f58dce09140548bd91f462faa371ca9b15320b9a370c64114b11aee48b8a530a622952310c0390fb1173e0258abb157a3b622bbc5a902e9152638f83c487870c2c0a68128839700cc21984430c420f0a054c549002e13e40e580370aee07a4054821316561f643708f5a815315dc0f481cb006e3fc427c8549002e00bc05485cf01121abc38f83c109a243a47ad8b5f16ce2dbc89e8b3c8aef11142a480170dce091427c86ba83973af42a480170396084c3718114839713e437382451d7a152400b84450aee1aec2e7846d1ebe08ec0ab81ca8dc73d7c0f486e289f30ffc27c46e381ce38f414c4577805e15dc04482a916c11b8659a822316791af65bb8b7905cd1aee08a8d0f1b121aec35e46c7963a2c8417346bd9a4a343c7a88d8e8d771b8479146ad9ece44ba329c0e702c519462da85048c5341e479146218e361c9c79c454987c63d6427c83b31d7a012c222854907e20f9c6b090c10eba2b746e980e71d6a3b64182852c8a930f8c27c86e704aa3af422285490c272b747e88dd301ce14142da844b0b57129420f45499ae20f946b344f98dce095475e8f59088a393c0fb807b0582107c073843d1dea44dc7e885a309a71294225430b825e04a41a6834f05310b062f685f10b3a16a42a442338b4e3a02107c3371079079e6cb81e6823b21e443b851710f504664828a1b142e147c48340bf879a005c05f8233061635cc00b8d4b058242046b4913d1af9002e08c811d0016103410742c1802e00bc6878f230e4a1ad42e78088846702fc1e6850d002e08cc18581e9015213e42694233817e0f3400b802f06160b042d58f2309b21c8c39286d70dd21ad4044813116422c746be83472172332405887351a4a1ecc0bd82331b1e070407f8117052e3b6c14945ab802e343a2bbccd921723882154c433085e336a119c03702d205ec72c81c1055201d400c80d2817f005c05f861283cf08cc6e6821f1b5902fe2bb8213079a005c05f8b2119922c746be8f21086a1c843a285ab007207a47a28299073a0e947358d911ae603e425e9096817f02fc63a40c383d23b7c0cd87870552030a0edc1e703b60b9a2bbc213079a143400b82c10b56027c5d090811ad210542bb86139a96088c692457783d235cc8408d69163a2c8401d83b500fe0aec2bb9015201e35f46778d25003641ec23e80750e3e1ccc07f81010aa60f3c6c745cf9a96050c6be45ab802e04522bbc14503d245922b2c34d025d0ff6028909a879b0f341fe456385c20b3c0834555995a3efc64c45479f8a06e417344e381f610cc3f24481859e12021e6c3cd002e0c2c2718cc909f342e46be44e387fe07dc03d8b29002e084c14c829305fa0e0c58e84071c8e0452269c01719911206166826a823f047c005820e88830c1c84844238c4e3afa20cc4430976190452743cd86160b041e683fd802e36221e6c0171ae607dc01b8017005e0ffc380841f00f612d407c83cd085e0efc38d87210e4e1d146b48fdd08ea13c42fa854a879b005c6be437194520f3a185c30b05810d1e6be813919dd0c2e00b80be8583005c63a429fa08e37620bfc3fd07b505b607f8e6a822b413c68740bf813e2e8205ec5ab0871023674b8b9a802f045400b86e704b23af422284e3017a023401780bf1ebe039c0b6915d164a2c8c6a68d751eda0dc20b6c017022a3af401784e3017a02fc7af80e70dce09640468d49162a2c646b88f6d217e331a08ac0170616023427184d5005e0f0439187250d6a0224102811521021c6c39386e9076a01fc0bf8143026e347c2a8829f2216188431483310d8e08340b680910dfe358c5858d6d18f63e6c220848082ff0c2c046801709c6135401783c10e4a1ad40448205022a0ed41608d17082a15441e64115805e138c26a83c10e4a1ad4044808d027a02f41d9802f09c613541e087250d6a022438d87270e461b5c046807f017604540a1817f1fba34241218d1f02f6146c4c4417f805e005c27184d507821c8c36b87250d6a022405e83b3006e01fc04680bb022a050c6b1870107f607044ae828f13b60cd40bf8d08822b340408a8d168617138c05e808d1a9231cc2a38419017a005c8408d67082a07a45898b17011a3524271802f076a01fc691855109f2022435986ab0d5e1ba438986b70e4e1bfc38f8fdd18f60efc2118555048a093c14b839506160f042e5816b89a605aa185c62106160d1a2aac02f041a0824481830719da053c84844f989f235222a3cd49005e43cc1e087250d6a022427cc1431af5) (ReplayFast.packedGroup 6 0x10e248ec51b123d246e48d8bab123a14444924bab8a56147c536491b8a62145c291891a97532ea468784d91ab52ea626a84d71a050f5e5d58e0318ba2ea207acea7003e0f5c07a844e97e7185c2b785130b2e24fe3bf87b0899b06dc2668174927b0b6c16681fa842b0fc410a411f823e1dba47fcf930ca51fd63f987c70a621fd21a1c0ad006604cc47f8fe0867f0f947cd433d846e1522008c04500210ce63b6911c866b0cd419c8345067e26da19cc33512b20d0c49e433586720cf419a893e84bf097c77c49b58c2a18b47f38e9e90b738bc6e08e1290ab0a8417a82e68a730e140b2439b87223c721ccc5391e350b1e1cd82c707310d0642a832706820cfc435485590b621541a289b490b70cbc196885a93670d0419789b2866736545f9432186420cec19989b4965f2cc473c8b2f13f1079e6a581e717ea08846034c19859e0b8408541c5838a073c6864a31983228c2598c63f16612cb63368b2c9b4308ec7a24d9f83763da21c5c0b107151b461bd86d081cb00bc07245d187fe448a07bc04d01ed109e2e88426801f0bbc00740ef81de3d5a6cec0851ca9366e2098fa49b330f9c05f4d9787da441a3cfc0b107161e7a585c4111615353625b90209a8f0fe420f4d41897e351a518ca311b9a08646ef4d2783e244fa0bec4fd00a609747aa817c99fb13f477d8faa842b071c10a4cfb8a9e3f8a671c1831e75336e50387f308de290266bce1b19ae1d0c70c4cd9846236e24f4ccd913d227ac33e8a4a93d3198c33889e899b3290c4f386671489325e1188d9e990325cc043888c93bf2cc459e89de9817117c3f4422d845a44f25ffc44d0b6a141a397d0230e5e15d2322c9030c8a31ea5fbc591146915d62c284f30a9e104c2ba4bc7988e30ac62284d50b220ecc7fc8bf88bb739dc2ed85b508712f0e64b83e719412ef67fa8bf696f3005400c807896ef08a41188dbe96df2b041324b61968a30b42188bbc968b10cc2178bc2967b2cbc73c8b35965e2cd2598cb3d1cf22cbc5984b3d8cd219c433189fa966b19f45464b2f8d0619b45974b318cd219844fb4b2b8cea2caa597c67915152cb6330866b13e12cae29784651c492c8e16c85b908952c76334867112ad262e4aa89970cce26622a4c02f0a91261e4c38fee8a931524044498789aa1364600495d930e257428e898a9617110c25b907b1fb2127a573d0cd02552b76771809a95af17443064ac382b612ba483c1b7099a141a448c0a9079921760db801e90af0bf482e479f887602c486f80bd153200e4203885701fe1e7c1734857887602c437890d5120d02f62ce80bc864722ac453866b11210c7e18f832310ba2154190885690bb0ccc193885c926b24d456189ef0ce229a2561c66f0d0e27f249ac6830d0219a44f940e981ce03a404b48e5926a234c13888e4926b09d413e89348e830b843a04ac181320e3c04b46eba1662fa2368c6170619047e36886eb023d2af602b83dc8ec71c9c7ee429184d60a4237dc7630df52a6e0378069003d125620684948c4307a431042a5854a0a9c01b8e9a953316942dc843894b3035417b80da94ab088c8ad4a5381620c4c872464d8d3a1a64302864d05cd293e1f9801693b717742dd4989844e34624bac0b10295245e10e8f04920f0c5c096487b82b6026a43bcf4d096515262a486ae8fb32f741128bd88faf056c256478b844e2e3a3bbc23b0eed1e1e0ad81288eeb056c8484761816243923aec043082641a2389ce651e26420a35dc6232295004604280108b570bbc0e9420b897e2fba054c713041602a457f420b841602a45ef44f984763502222c0011e5d082e222820b015242046a84445888a104c10581e9007202a427c850d09e61b9c75e8245029e439c7ad8cbd1aae34646ad802b1fca089c2c285ab19c9111624c83c704163d7c054836b09f2354c1e384450a1a1b9c12a850904163d7c75e80e709e607a401c804b08863abc76c83050d7513e605484f91ab1082e054844504162d4c10580a921822d043738b3309f209145978b4d155e13cc20990270b0a2d423a1c13f0f3239847e74713815211146ae420b888a02a46ae820b00961c4c01b8eae8e2702a456b8b2d155a02a43738b31048a087c7a886e90d661e645a2420b8e26082c7f880a91aa11c4e0548bdf041600dc7f880a9009611143738ebd1fa6091412a82591eda3e742848f6f1f2a03cc3898d5709e61d0c68c821f1a051d0e4ba84431aa51c4e03f8413076e37446d98cfb1c1e154c0b4821f1f51184e042855302d240722e7c4ef02ea1d841f0420b81522f7c0548d030b9e13e410580a91c221b9c12c82551d7a0ecc6fd875d07f63f4456e852d060a422a105c6e7048a13e40548d591a32354c65e821f07d6082c3cc8d548b571cdc099840d0b55082e2a986b30d561ba4393820a86371494299817a8417082c004878a83970c6c0e58bf6863708dc18d45cf89f211143738ebd04aa173c1fd86128b9f02a427c8d030766111437382550a1202a46ac84d70b0a29b42798d508b5702247eb857486d703ac227431b844230220e5c2271b3100c60728bbd00622fda072c02d0056333a054c44501521c4c0f480e515862b141b540e583961c4c7af810101fe07a401b8ff10152111407286e704aa173c28490e706d616742d48ac11566139418d43c1844205ea1b5c1cb0096))) (q (ReplayFast.packedGroup 6 0x40f2065c05d075e05dc2ef816f079e14440a380cb057e0bdc2958195021638cc0df806b08ca0cb20dfc869115a0cbc41d41958a6a06fc4568823032a20f20dfc65f037e09bc2ecc81104ee20e2137c32f04de205229ac84110a20cbc413452b8b82171c456419584de0652291c5311965146623285fa8a2f352c61282171829144617b905302de0eec1c282f720c2041a147c28f0a310f3e09883bb070a05bc1e781788a07140c244848b1471140e516848d14bd10164838e3287770bdc02e83a8857f017417b83830751082617b82bf1b8a38cc2d0817484030bdc719801f057e00e408141d1844608220dcc38502c5023e1c181b92235017604782f70a520bdc0858179011e033c1f1805d1fa6074205cc2f7018e02e20e8cd5911222fa20d6c0c7019e0a341c182f7223606b48998292832b069c30040cb90622184197888a811f06542ee81d1057e033c06580c70ba61674150808f0a9a078c0fb8dcc811f01746ac81d100ba06542ee85df057e032c06385d30bb216740b782f70542042c05481bd20c208041ea83830776023a1eac78305590eee1368375070e0e841dd889b1132220c595889c83a307440ca408f8152210c4058891011d08065f48ced026e35220cac3d51e8205bc75183ad05ee0b0c6e28503033a08041c3805d080a145c2888e13032a153228bc6390a45101631c816f1d460eb417b82c31b8a140c0ce820107060e1c16d82df019e01742958517080a06542a68fb28a5706746a7829304260654723854d00a238947158c55227a38720dfc52b065e21a442081bf102914ae4088827107606fe0d381be8a2318e428885238a2e148c6f98d4a8a47189c3128e0a8a2f22a445686691161144631c8d4f1c1a385472a8c3686470c8c288867b0cc62252288c8ad0d02224a1a2cced1a462fa46a483090689080617b82011b890eee1dd8889108a221c44688610cd22fca1eac2f71b8a0f540f4810a87ab01741ea8b2916310f5617b82a107420b0c1568f40811f023c5db4345844620aa02ec50d207a0172196c87d10be0cbc41741198a460464482851d0a6a2492157c2af057a207428b881e857b14c47f442af9042229c28d88a2837b0e14288419790be147443241278bde0e1c88d405d855e049c0cb8293032a0bdc29d81870a5a01740de8e330586049c0e8c2bd02f106c617781d11d1617fa02ec5f105ee446c1c2805d1c66041a02ec06b07aa026c02e4197832e0abc0b782f7051a0e0c292853b0bba0b0c75180c7036206e488d83450a62147c4e7898f065a22821a2c3450a2e207446b832d11e50d1640f88f5065a23620cbc2af068a14940cb853a8a4b0e0c2f881bb2235065e0938345055e143417b82a10bba0b0c06385250a46065c294c06b021514962f881171cdd148e08c890514fa14844964345855e0d141494511825a0582281c385079f41847784345855e049c28682f70542061c0ca852d0a7617c40bc81b71c660f541e78508865b021c1968aaa855f0804093428f855e149450c8523142d08060f48f4082f30bdc08340b98586168c05c412785ee37142d0859d057e032c06390572076423c286816f0542140c88d83a7070a0e1c1c18127051e08043a08179068a272c44b8a6f14e229cc19686611a9d0d161a2851f11e2206c47389211246185419681ab0ae21bba1a2c9cd14f6247c44d89a914f21854196857103521bba0bcc3451a9e05e428a8511104223dc45b808702222f320bcc1790a5624a4330892a82f3228c493808702f22fd2100c2f7057e40ec847850d0402186c0398ba90a3314a428c8a6d0a5e29ba28cc51d0a3229d2294ca151422145c50945258a4a14a453e428f85ee40ec84782bf0a1a23f4147820100e6250c30d895d055e14a44c8461b85ee0804034861a91fb0afc17b8dc50b4240ec847850d0a761d06283852d07aa186e2668e328a070bdc15f80c7019e40ec8478e09036e14ea1a2c503065e0d1440a852b10d1140e281832d104614ac456450393a2145447c4381913a218c1978834836f06dc281416f85ee0e040b787411b8914ee48d8e3914ea24745374503837a38ca0b7c38105ee0a847318e3b062e169c733816e837f16ac2de8e7882df39d417b8381062e08cc1d48e631c7623f4092859f0586033c82f82a10b4e076c2d78f4d0c3605bc0df82f707520b0c15083ad0afe140c29d8e769cf33a2c2fd4e778d2a0a8417b90a1097e059229dc3a903b614ec156810a9ceb0bdc1c083170466167c161816f037238ca733c4071da5398e3a08ea29cab08e4315883c9c7738ec1c08ebb11f9393e02a80969c770bdc1c082c30e83167c18b463d906620f4243883082df05bc31e41b1832e423a0d6c2f705420b9c3c18741036206b4719c0cf20e138260d88e089c3718541bd8fb520c61eb410d8f749c33185c38287a90da209247e046ef86ee09c41038251061a1c1c3774e1787ca41cc7988f2e8183009421880c09c2312f431190c69c1f13640e68e569c1306b400f4e039106119444d4dfb8aa2406219ec4dd0679377e1da87109bb300bc0a18f629ba30fd400b444f8f02025c029844e9b9b0b347c98f349b83137426b8e088d73154c35c4db99d62380a6d9cba91ab136b626581748b7f009c2df4d95a1e62ea46c448cb806a385a45fc8c9117e15bc4654c078d2613025d5c5b50b42) (q (ReplayFast.packedGroup 6 0x81c1bb830c85db081c36841a784fe14c417783810f1e1e5c37686df0efe069c4d0852513a209460d482ec834f14c413f856f034e0df41288595044216aa1ddc05d06b20c741bd861702123eec8208513021e12640dc88bf119214942b588c6870301741ac82f70b82148c659851f14fe0dd61a281068587185c38287a902123eec82082c311890dae039810a86673eec82082c3821e12640dc41e585ee0794083426f8b8e0b0a0f2c2f70216017406380cf074a0794586820083cb2f94373826e832b01ac0ca81e486630e1c32c42018706023c7e24179857e2f7a088c46d06662f92035c0d102f2017415d820100d62fac5ef84dd17ad01ae02e835706d605e4067806b0576031c100834905ee0a840f2810b066206f48308bdf17c62f242178883118204444e0436b84022f92199ce8917710c4609a8bca8587032c7dc8611129d0afe6aa813f1979080617b8201020d09c609f833c84030b0c138806b00ba0d5c1a482f70542033c06382bb1e820cc40de8311098208041ce8eb907a9080603580cf1e820a8417b805d04e2031c15d833106220ec416f805d05ee08042a68543099a2a6a100c201057e14b2188c3a5073e0c44100852d03220a3a198c0a900960cc41cf83111c9a0262198c0a907620b7c76b430f87d2005a0c5c18b1a6509be1378d32858701ac20f428b8c2a04247f380ca84e301ac0f2c5d30bda017417b82a1207a182c1cf81070216446c0f282ac80d70bdc035903d07fe042a0d6cb9b013e31ba0c5cbe5014a2e6a0a3c9370a4a2642035c2f70216051c0c5805d06aa0bdc039806b020e0ffc1fd82710526149429d8b19035909c617b83b11582101429d81ab8402308a05cc5030171051e136818b00ba0d541ab834906b20c7417b810702160ec415d807300d60dd41c28387070602740a381aa84572ddc115414784e209f447688e3116a204c47588e711c223a42e586610aba051a0d5c3ff03562fbc5e38be917d60a2c5ef41ab835602845d48c6d220631e2137c0a118dd062e1f1805d06aa0d5c1ac82f7074a0e7c083810b019e031c15d807300d6062c19885ef06660b0c1378d7d1a12347c72e8d5485870b0c187822b989208ac5fd433386aa0d5c15d834906b20ccc3b08d3317b6338409c863c86630d6434a430f97b609bc1878c0104362fc2187c26f04562faa137c63d04de122c244897084df3f14472418b80ba0e7c1d2865f0d1a01741ac835505ee041c1b582bb068a14ec1ab80cf018e0d2418e876102de2c64198818b0666209c41e826f1069062e686818b192e0c3a1a2c5f106890dae2a28fa7068b06dc88d43118a9a06442a14161870a0c440b0433187063f12197d04d17ad0cb61c28539062302a41d8430f8456314a161cc97066505ce150911b080e05cc00f42bf9c12446c1ce81fc84eb0aec0ba8e3282df05bc67640d185ee034408342098576041a100cd3703570284639416f82de35ea0c1c2e3218905be09c8be8828f04444da40b9913a220c243888e80bb0bdc02e80b905b60ea2084c379061d032e198862e8173032c286903d0a2202e4065805d021201be28682f703fa1d9403780690306007a084c0cb0a22051c1e782f7021217740b7908e8213032c17b852d021214a41044109879e14440a380cb0a5a0abc28682f703560b0c2d08507021200e438041ab8196143415f812705ee14a4719857f09dd05be286818f1d0e0aba065c05d019606ac2888147079e05bc17b9055083e02e417b810b07fe01ac1008187068906ae34883ae8197032c09381ab00ba1a541d740cb83560bdc06585d320760b0c0c3810b1c6606fe035841e83570bdc0658f850a22051c1e783bb070a0dd415f812700ba05bc2ef83af0cbe1a4c0d581bf108a2024429884f109221342e58275102632cc3c787a90bce3ed424c849b0ad215ac423884b1c6e0dac2da83d30a9a14120dfc2f70bbe0dd47c281ab037e218c406889f1106226444d8ea50a561ebc1888793103617ec0c68e03127a01cc43a41bf85ee177c1ba8f85035617140df88a710ce203c455831104ea207a188c615053a17940d382ef19661e3c38287a90d4a179c7da815119c2092418841bf85ee177c1ba8f850356171417b81bf115e09d441281a705de32cc13b87970dbe0bb60eb827b80be042a13ac18d047906fe2ab856f1d4a1ec43bf827b0b2906ae43588b110a2222c44e88a9115a185c2e5856f0a261ebc3c982ed19661194411810b00e621f2065c511028e0f3c15f812700ba05bc06581ab0a6a06fc1d7865f04ea21ac41e88a9040e15646e4427584de15745188c2484df20fc41c856f1d4a155c49f8594837f05bc15f83cf0a22051c02e8127019606ac29a8271019605bc1e78511028e017409382bf035614d413d8838835734ac0d581bf107a20fc41588271076198470c879d1eca20e20dfc1bf1a5506ae69581bf207605dc17b85d30586177c41e8831107e209c2e382751022060c7198069040614f441b88390ad606ac2ab84c4819714440a383cf057e049c02e816f019634ac137903b065a063c0df85d9104d09be69585df05ee09bc196c84904e220d2137d08f031e062c0dfcdf51a95062e41e8831107e20ac413883b1022171c3308e190f1e32ca065c511028e0f3c0b7838105ee423c2ee82c3031e062c02e83af01961a4c20f81958a7e) (ReplayFast.packedGroup 6 0x7520cbc5dd057613b20a8c387094e0cb432c81b914a6040a0a3c5c7032a01741aa8349063a05444a5899d0cc60dec7f6856f0ad6051a0a8c67504de1e8c3ce87930e0a1ea400788df119a1844199810911650476068819500ba0d541a4835911ba266c4b8894d05de14c42e0811d133e19a40a8878f0bf9047602e835901a20d544b8819513361704298806f05ee0e1c0938fc7076206944bd826d08a609ec7464087891a23444b78945001e19d430a878f0e0a1ea408488b9070a0ec41998973094e39f4149406f81a2065402e83550692197c1d2868d03ca01bc08e8197091a021c0d385f1035223444b9896f128a25ac007837b0ad6305c3c741a9891a0d2418e81b115ed069e04381e500de065c246811d0d1a01741cf83a50cbe03440ca835506920c7488d81a51e82017c0d3855b036206dc0d488ef138a003c17785311d2106a60eb85bd149206a47dd8a3d0e0e14943d68ea5134d075e30a862d136a1e8c1bd87931492003c48a41b782722f6a0d8c27f04e6244448a88ef11c616f42928e1b0ad624320d3c8d112e625bc4a2800f05de14c430885bd06f61e3c3cb87910f521b7c3ad851303ae1624316408785ee042c03582c5018e033c17b805d073e0a840c881e500de065c246811d074a03441aa81a712d6382414080871552446a0d3c05d06ae0d5403582c5018e033c17b836b073e0a840c881e500de065c08e868d0cbe03440ca8349063a069c704911a834f12342f983df034e06c40d489bf137627141e4845b16ad06c65248a2b1902282c1e4845b187106a61bd856b1f761e6c7da41a782722a8a0cbc05d073e0e94068806b06b20bdc0cb81a71226063c16280cf018e382488d81fb0b5201a413a41a780ba0c741ac80d10cbe01bc0cb8349138e1a3452582c30db60654523835512e204741cf82f704fe0bbc298810b00be075c0d281a9223617c451f4197823a1a3402e839f0cbe06541aa834906b20bdc0cb894d13aa275c0d881a711f106c602e83590692065c0ca89d5073e0e9403582f7054206440c782c506d6274406780c7137a3824232911b03f617cc1ef82071391065e08e868d00ba0e7c1d2865f032a0d541ac82f7032e267c54685c1036e446c2f985f114b62a1422981b1057608041b581fb14420f7c103c3c916ad0806498827f167106c60ca805d06b22a341aa899f00d60bdc73f82c5020605dc498805f04fe06a40d841b785ee041c171805d06b20d544cf82f7019e031c0db8e0904022a144988581136215b413f82071b95065e08e806f03ca1a3402e839f074a197c18e837b0c2e05443c781970a261eb43838fbb02720abc551911b05ee0b8c08380c7019e1a3417b82010b022fb2157c05d073e0bdc1ba4197832a01741ac856f0ad6065c1c089af0a4a2a0a0cbc05d06aa0d6417b8197135624a40d7911b13260a040438aa8832f0a84292819111d5054638287a90775047603781e50d1a197c068819500ba0d241ac831d02a204743c787050f52065c2468a8b0776274a0cbca451386185c7dd90410212043c24c81b911850546543848d1481047603781e50d1a01741cf865f01a20d541a48359063a0bdc150811d02a2065c29282af091a243c51d836b035e281c88d851d0be617ec22d8a26855f047432f8a43125e29fc1b58a1d08ca14742fd4197855e12344cb892f135a2a2c4e98191040e065c53f42af92da243c4d28a45138606441038a3b032f15c4831415180ba0d64068811d00de07941cf865f05ee041c659851f02a212341a28a3a82a301741cf865f01a20d641c08a42823b17042de8a4280df1a3402e839f0cbe03440ca835506ae0d241ac831d05ee0a840cb811d107222ac037884d040e418c2b88375114101be02e831d06ae197c1d2839f05420bdc1ac834906aa0654068868d032e04744538839115622a430a81510f1e16f4443806b0a4a0abc40f82c506d606bc063887900de1462157c2bd196505461bd85e5053a1c143d4830d1f764104289884d021e12642b481b904ca203c0d281af02a2207c17786a4823b0a8417b805d063a0d641a4835706aa0654068865f073e1a340cb82af107620c441e883f0b7a18541bd811d0f1e1ea42898ea50ad6209c2928836823b20ec291881103220dac417811d0a310abe15782a105ee017418e835906920d5c1aa819501a2197c1cf868d032e0bb4456888b116214ac1e7878f07aa208c0c8836b023a146443e43cf8c2e0dec38287a9061a144c428856b0a4a2292176c6150ab618b429585bd11110abe15082f700ba0c741ac834906ae0d540ca80d10cbe0e7c34681970f461e743d287930e0a1dfc17681c106fa0f5430a800f061a213c29282af079d0f5602e839f0cbe03440ca835706b222b41c0888a879f09fc007855b114622bc2b5859486fb20ec007883c85db1e743d482a105ee017418e835906920d5c1aa819501a2197c1cf868d032e0df4176883f10220dec7da81910ad620da1bec823116206441bd86170a2615ac45242ed8f3a1ea438282a105ee017418e835906920d5c1aa819501a2197c1cf868d032e0df441282ed06f63ed4292856b10390df617b806b031e0b1406780c7021638241bbcdad15350476297811c832f20ac433886b10da2184434855b0c2214ac31687a30f26003c40a819106d6217c0cb851885db20941768812861b))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc672802d031e338426e8e5b0e46392466f417387c606946788fbf19ce05cc67241a599ca063c6708ae315c23dcc3b4871f1f1a028462f912b196210cc67441979ff6041a0cac551044a3b3a0c7cce519de2f240c7819719cd063e0ca8cdd19de339426e81a5179208dc0c78b8b00a23f4c01b8ceb175a32c20c7ccef031e2f220d2c19519de339467683b3034a2e2c6e88bc8834b33bc0d28cf10b0a065466e84dd07f6069c50941a599de33940d28ced1792005c0d3c3f119d106961fc8fbf20262e2c74a8bc8831f063c67241a182c60e4c2bf419782e6005a0cacbc919de339400b819502e6339a0caccef179233948408b8b031f293c674417387ca33a20b2c1cd1a1d04560d0811482c30c043b8415182a20a14141887082a3207c1438816824f0e3c784411d871e438208cc5c9066e0a6a081c1230629033e06a80d90576052a035c06b05ae0b5416582d90d8d01b6512845f146d01ae02e8a93160a2bcc5278a9e80d308940b484dd0aa2396c4658e590e460cac6fd405d820615a40358eb50b6e169403484eb15e6017403680cf051e02a42b48eb51ba62d6c08e83e516c501b608c806d00e23aba08cc1030ad201ac75a85b70b4a01a4275805d15e602a4165811907c6183429d811d879a2aea08ccaf305aa040c2b482d7015209ac14b806b1d6a16dc2d2806909d60b2c03d81190c120a3c58a411995e6107c05485a5059616e416c82a305420a9c1d284bf0872041c29c8037219a036a035c11900d32bcc081856901520b5c16a85ad00d10176081856915e602a416b82d50b5a0174034d08103d201a41ff8ef504d601aa02ec05d169d01ae20f82970d2601aa02ec1030ad216dc2d284ed023201745a58eb50b0a374c53684f3167d04662db85a509da2bcc081856905960b641ff81f7023240c403d41198b6e0b5c1ff81f70e0241d2081cafd0206049c57980a90b4a0b5c16a82cb0b720b6421c8119083e12fc35e8b6516da182c5bd842f157e3ff405f8b7507ca3efc5ae411995e6040c08e8abe8207049c57985b90b4a10e405485b305ae0b5416585ad05b20a8c15082a70206420431081e9007201a4109823b07fe18ec20f807b097e041c1d6860b01b60a5c77a854b026243341228579029e05440b0802f01121aac35b8b01120604620b0cab507ca2ac20a8c0bf13be2b1a081caf3024e16dc2d284ed02a2017405482d7059616e43068439162a040c1f183fb017e2ac42838aa5084a14ec01a872303822a9c36b83c082071694165860d0b6e0b5c0818507054a2b6c51a8a370a5e28120a8c5a505960ffc0fb841f0a9a12fc30541479e260cfa034caf303d201a2093c127160201441fd8b2307b5049e16c8af301520b540b28b0f15fa2a7c57680a9159610541db82d705aa0b2c16c82a3054e00bc09786c715c22c242a88227027242b47e5411d81520f8c05f411995e602a45678ad102130f9405f41038b6e169408c828f03d2139a071c2a3054e3ffa068cb31167a27fa067c5a51fd5032e26c88d4818f0fd405f4087805e4572037c7670e8e15d2035c5a50596182a034c03921cd01768798457169500461db84150021003e7a0805d05ee082402e8069001e06541ac806b009e049c34a406b85ee01ac73f80c7019e003c2ee801f0996107c1ff84ea80d30bdc02e820905ee01ac73f80c7019e01a4007819500ba0a84037839d010e032c2a58b292236101c42e40cb87fe021e02e82f700d639fc063800f019e01bc2ee84eb073a16a40b9406f876206fc16d80ca80d301ac17b818f058a031c0438376801f01ac17b806f001e063c16280cf018e3d040348087019736b400f408785b607841d8400f85ee041c035805d05ee0aec007810b07fe0eca007c05d057601ac2ee84c900ba0aec0078195010e152c08c90ae810f003c0ca805d05ee152c08c81070576343462982211825003e0ca805d06aa0d5c007883b10220bbc1ac883d00de0bdc41c867506fa14c41428d3d0f2e0a4c36f852504a220da007c05d06aa0d640078997001e065402e8355132a003c02e835506922524043800f00ba0d5446c8615053a17942e3848d00ba0d5418e82ef01a20de408487090e1a1e9c06586610206049c7e381a50592038c4bb410380ba0d544cc40d18b8e123402e8355063a040c08e80d11331047638687a7019619844cc410380de01741aa82f702a222ea068c6150cc23ee43ce87a9066622ea043c06f01a2065402e835506920c74468896f128a0bbc30a810312e61984043811d1f7604e45f7411d8e0e1eb482084990981040e068805d06920d544a2829d032a25bc2f2806f063a0bdc0938fc702a206944b388b906f2042407186a2810f034402e834906aa251430a819512de16f40378357063a0bdc065879d0e0a0424083810b1172031c1968161202206f2007c06f01a2065402e835506920c7417b811d010e040c468896f128a003c2de86752092032a081c2f700ba0c741a48355032a0344037811d010e01ac2e38147070e049c7e383b1034a09b40a881030cea065c00782ef0a621e5c3c886df0e7e1d6c0e980cb02ee251c73f8453017610da0cbc8cd051622ca081c147024e06942e3819500d601741aa8349063a0bdc46d894b12f20a7430a85eb084222f408487090e1a1b7438a87a70986032c318858f032e39fc081817700be) (q (ReplayFast.packedGroup 6 0x2e22189c4810a8d09562e38d7282cb015c7db878104aa055c2e7412b8c46148a094c1651b110376094812b016e079406e831313b50036112800c87b70aec1ed440d8c5613747c686270e46103486b46279f9a3e32310c3e50f41186e75986ab2069125631586b30d621db472f849521b5077601c81dd00e9185e31286271bd918562428f8c8c1711f45e946099c8a1e62300c7ed033a1fec7368c828bff167431b45c58bf2135c53a445b8b8a117422d45fd88861b822fdc13f0c461e641c286b1081a454a2f5c63914a618da2f3d0f31779174e01a85d28bcb00cc1f884028bbf0fac39745dd87e2176626a84068003000470b43bd87e20ef22ead0c11681174e26e90fd1f1908be2a7822e82db0b940b645cb88223e1c6cb4147828e09ba19fc42f067e0f9478a45c99f063022214c4290259171e07d8cc884a7015c83b911504a6417a227cf6b089d122e34e848b0d3514fe29f80c088b7116c40345c5941a1fe42378a568b83265c33089948017088c00545b387c6445a250c759094116b609f87991cc212422cac9950cda2552192c935064a1654342867315111656192893513f219ac4fa45838b1a434a210c2f90841066e736819a853b0fb414e418385ae060a067c03b019d0576868815c853b009414e458187ea383a0c1c2e1030515f66ca8db28aeb106c35c4571a1e636e2131c2e305be098c26244b18962118a0cdce850ff6066a2b7c6ad1aa50e7e33d839e83cb00547d6419183ca0bec0c8405b907e20ec335883280b3016c02c44378d321a743258ecc873f1a0434389fa84e709cc1cf8a670d0627c21cfc67d0cf619d44f7433b89520f82193c02f2179091e1238b2d14ce199c4f7419187be080c0c88436864b24d45328a610cda27b2190c321064a0cec4db83271371034659880d1165e0e7c33a89fc86430e54190832487b702c401d879f01b50166845805907b507160e28d368adb0e4c7d841b98372025a07bc0370a8903c601b80f101ed10263ca874d0921085e184821702761024894870e8ad711f47e445679c1207f22b2c47d02723f7a0b6c03702d915867928f131b2d156e77b82ac893f104422184b7093d1566327864709811516058801e8a8710bc7e4453f9e7e3c2a294c03b01b225d4294453996c2310c6158435178114d632484bf095d14be11d9164877b10bc26a83bc8a5b193c2c144b1802a324a08dc11b029e12c2211c143084514ae6058a1a89d713cc2754529a16e3e7a291c62b1a9d147e808877502b621da047c01b009a023c0cc451d899a007a28cc23b0ef113ae02284ea82ab096c1498297073a090a070c69f01c20552289c38b02e5144609c81728a0715445ec44ef8aca04a2275c24f0aa60c42273c00f1cd5138e79191190e36146c3b14491886a1242006c00d1d81134e0fa90b089971b6439d44c982b63b747278adc898b17c48a344c381f632f204ecf5d0139126e011802917bd124e0a7815b1e1605ca007c0ff001d122e2bc839a89130e442a34457876e11dc77e406f80de419221ccea102e510de0d7857c884b0b4476a4421859e0bd41c0422f9f1a39cc2b041bf845e06fa1d4c2d305be0ea2205cde11bd213746d24407805e3d8a202c6ad1a590f7e16882e104050f760508b7e87ab121c0c543cf80be10021e4cb6f01310eee5f2862b17b90eae1f2801686770cec4d9439f8ce22cd21c6c2fd20190e1e8a0864c82bb057c0ae4385805644921c0cb291de90df61f984e286f717b478f4379876e1ce20a9c15302e50dde252816286eb0d3c7a6436b872641aa0e5c1cb1866102c6da4359871a3a3a174c39304d10466174811885df4324249400b8612002a066c0cd087508761778235043a3772177cdc3044a368a0ecc2ef03b10d5e2a790f304f10d560528d3c86931754272434585a23a720bfc05102fd083e414820f105902ce06b80b301a50cde04f8c68866704fc56a432f865e0ccc4c2866913050cce337868113390cbe4ca89990cd626020cfc4ef1e36067a188c4130f1109fe180827e826704cc1888c1e861b01ac57e413d827a0c345dc814117c90cb65ec821b17b50cae0df8d38861b04f45ee41d9a1d60762179cde7194202a45d742ed870a0e0c04d42db81e6134a16ac5a321e90b163788a4c813b3d3c04e42c385e60d541d542bd8be206ec17342af8af606ec2bf42a59c1637046d842a381060ed4887429d808603ec033429b814234e2104c0a11a5d05ee01a817a840f0824103428b87e60f3213fc1af023909d626a83f10acd09ce5308a630cf227b2137c3e51e4d09462f985f107b1091e5348a6b0cf227ca104c20912b219844ab42098cda199c4cd4207933e256c33c899c84030bcc17d819e83f70a0c3d94133826605ca0f2c2db059a080a0bdc4d902f507862a8821b080505561bc8e9f02aa1b4c38540c1815a03020ebc1db052d045608a81d5865e2f620e9cfbf1ad106fe5f581bd8462086469241a7959a4304581418f87e23c9a0b9c17319da33940d3818e83732b040b1418f99de337c672817319da063c6708df91cd22e2c12282470dce317a0d2c2471cd1016e02d850107b905ce0b98b8b031e069467041b78c563c942178fda82e705cc66e8bc9031e338405085d118bd06c601c8d2683531dec321417382e633ba0d2c0a5179105ce5e4818f19c205cc0528b8a82e7) (ReplayFast.packedGroup 6 0x12fc3b684df1749083633d84571acd04b65ca84571ab103de049808b01c21a946ad8b950b0a42046a880f71a3103565ef83f30936017c0828bb9087603ec3f980670a6211d2049cbeb08b6022c5f2854f0742017c20d80810ad22f7c1da8f25085e1c8c38d876d0dfe419c23e8be702e603545f0812d03d60fe4049823b036e00ec05890d50562417c7c98ed3052106de5ef805f020a2ee421d837c81272f9420d808117be0ed42a7845b1e4a1c6c37f847d02e61adc39186e9085e01045ee84e717b2093c112809308820832096cbdf17d2161426a91490d76120c5f784bf14ba176c51740d597ca106c0408bdf076a153c22d8f250e361bfc23e817320ce2f9c23c847b0e4a01f439087450e4e1adc21783f309361c4c362812d01f203ec5dc90d501aa2f72096c45b0836401c27a84f715422a740bb804104da019c09684b5097e11d45f785f70b3216aa096c62d0c890356058803b01f211640db8131066a04b406a44e780be04145dc843b029a04f407d87ba89030a641498383090209ac17184e7201d115e84081e90072115a22dcbdf07422f94040856916fe42045f083e5008a2f642a9829b17ce180c22d451389ba1aea275cd411a9d116e5ec8beb17c2177c5f4445787fe3f4c33a907c8743022c070438f876e172a19ac62f0279083e19a820e871300e4300435787c6116a19fc4111445002e09b800a82db0b640b642cf8826160a012c0290049060e16781828537104422b408f8026023a08dc5850235082e22880ef01b103de1f584ea81d70f3436640e18c2a03841ab80f70cc2106c075829b0db103ae07083570c2a198420d80f70a1a03ac28986e082a71d0c65e40eb86ae03841ff81f7058201ec0a983fd01d60d2a0a9c0e106ae0ffc20f84c103ee01ec5bc826d061a185407b802d0cc2106c2b4820b067e00dc1568fd3074200fc14b8299048a0e3c1c48213025e05cc0a981391c810cfe2b18381087a1a4c16e829681ef19846858d031a1e00bc19f8d05076a1434040854f0142419c67f8749051641cc5c6813f2146014472880f719691986684850d0c621a3410881f707f21a8a30ac0e117ca2f5c5f3847717be10bc5f583b5083602042a786da8417355c36e8d6481c30d5c10580e0842335541458b9a8417106c108820b0db218c414dc6150535082e108850d0836198410586bd0dc3356c1458ba08d7b106c289c6150d99082e136830d0a1a0ffc0fb841f058201ec25f85131ab6364421786d31ad20ff41a58449094600dc21d820a8a2700b411b86150a9e357c2c38623070a3ab465e81310272144c1564661842214346aa868d05160fe45cd81f707fa107c1a5807b0892128c25f80371b0210ec356820b90ae10f410542118a1a34246818d0f085e028467f828b002e1b4c5c683e31a0a07dc1fe8701083e01ec22484a3006e12fc21d8857087a344c105d13b13d1038624c841b01022f945eb8bdf076a00d41058b7f00823c94391871b0dd21adc5ec824f0aa605a448b821101261bfc23e847b01c1082e5eb8bdf17ca10bc1ab8beb07fe13747c687230eda107c35d820a86af198437083570d721bb401686ef0d9a10bc04f84d90d7a0f12377c09f17351bb66ac828b173d0d5e33083570dc11a366aa86dd1ac50d5e20d83570afa1b943468d591b12185621786148d1b00b42b486a51ab608dc83287670ede1c9c35a868d0f3202246a88cbd02720fec0288037203605ca372cd7b0d4a3552370cd0d1a060fc405f83568cc319845ef4615876a00b42a7823709ba18522e2c6230b8a135c62b8a7687371a6c1cd869c8dbf110c39687451a991b7602287530da51b6e8198f8c8da3398424b4609843e182479946b9813e1b421abc6470d721b640508d39046e0d5a36cc0a11a591af639186e90d791b4e1f283cc8da302845c846cd813e2e5235ecf33171d1ae60508cfe8d4b0fc405f43578b0a00d41f883568c0707ac01c90811ca20ffc7e9907d083e013c25f838105d6180c37246a387fa0d2c03d80eb81d6112c01b85a3087a44da348c06b15591a361f5902282ff3aac0bf422f8b1208ba340c67b173235841f48d528cf719ec5cb83f31aa119ee1f283ed172919e60518bda8ceb013c026843d070112b62568b8518560fa461c44ad895a0fb41f98c28895b2e0c1f28b8085d30ba425646698cd20fdc1fa8d528cd32e641f88b9487df0fbc1f58b988ccf199c1f883f51709199e61583f7170119865f48bd7006a0fc45f58585022a0d5a327c3fb2102009a174c2e909551936200841e8bbf093c2ef464ba1822aca220c14f0881191e0508d368c5b093c5ec461781423452297c1450a5d103669586171a7904b67c4812c846b18b414c4141846a10d40a0840c88e710bc23943db828a0f6a013c987076615cc01342dd85ba410a321c4cd01e918f60508d308c630284699462f82620e2c778462d8746364a313c47d0f19173e1ae82408b8f0f4c25545c187a63c321a1c0fb068515ce5a28bc1086a310a01ec03d003d12465d18b9d171e2e2423b8ddf0e921242244c5ef0911009e21d8a04804b009c0128cce881f1704331866913350de6170875e826704cc5dd42659a6203ec65c41bba05e015c8608265059e06ec1f08ea70a8d046e1db847d00fe153c20786cd06f21dcc39484f31b363ce42b98007087e18fc08d4523827e))) (q (ReplayFast.packedGroup 6 0x2a745508bd916fe2f5c2a8804109360fcc792816909ba43dc46580691f461c6c2c08e5904f2070c0e48623049a1a7c2cb877d0df20b24055905880632f945cd8dd101a90046045801117d6356c35286d303a63622008c04d022a019c136830d01c214341ff804f20fe3efc0fb8371096a01ec0758bdf1a32340c65e80311aa2003c3cc80111a7e1acc0b986e9016a40e486e40eb86e2022c07586d31a0a09c465f40eb822a2f645eb8be1028e15441f284bf1196188c5f740e1809a045403383b301c22f7c6ac8d0301ea028c6ab8743197a00dc07583e304d604b436740eb809a019c07083b31a0603d40518d571a3215445ef857d022a020404580eb0582011414d40f59ab205546af40eb9ab20fec6e98a13099a163c6af80a301ea355c01b815281c315f408a808b085e03845f482dd175a15246b38cc702de01446e9803701621472070c57d022a022c1f886a517b22f5c0b48e5702c207045f08701006e193a033c08b02123efc089404d8116013403380dd97d6356c35286e080cf0134001808b00ce143406a80e10cf60a4454e8aa117be2f645f08b7f01ba0ed42a8841509363c941dd8bdd0e461c6c11286e90e4e3acc885900708f611e426d816a81bb0134033850d099e07ac001808b01aa038411d867b01160354136830d0a320a4c12280eb0cf62a8c5ef8be116fe2fbc217849b1e4a12f4311871b0e42401435b8e5f08fa240c24b8173029e04c406e40e183d605dc136830d078e13fc81f83f90a960f6400c8013003609443c28fc3084e0bac0ce82ff0332036411d8371029a04f431c885910de221c44288191116046437d84fa81ab08445f24067809a022c08980d501f2019c20082c1082a01f41db80d50cd2044c05f83bd17b22dfc38d81b71d6611f4070817281f3022c06a8669022605b403e40d58dda2fa2033c04d00ce01f63668bde80cf0134334808b085e02fc1de84d515462f645bf87230e421c942a8804109361db43a2807d03b203540338bef0c46163c2af4067857608ec136830d0a320e940e0825b00ce02bc07c90d508c605cc098856a83b312dc25e8be703e62fba089c6e517c901360459081009a044c2868beb1ab61b4c6b4411397d6356c3528d88809b07a4840803900be05dc136830d01160424089850d07fe013c7288fd320fa2ca421d8371009a065c21e81dd1c7a0bdc0a6813d10de216444388191112170c34181d88227022c840810901020b0402282dd04d6044c12b816d817e1f640b642579a3234fc2a8862b0536355c05183890c72357c2fc858f150d05b605f83bd09aa2f641dd83390e45044e16e81e904da0c3411d85191b420a641498389073a095c137900b202a05b40b8811305cd09be21d837106260e0c05f826f17710e0e4c48bde84df02fc13784d517b22fbc39185510c46163c80143718d5a10c465e431392da2344298896e85bb2fa43698d5885832f846a886a51acd04266aa8be50212358a157c0a11a750a4604580ea84d70fac1f88d50828f2ee45f08bdf028e2f9a133c5c70af5096e14a829904b6076a07ac3fd01ea374a05ac38d1c7a02d4277424b885e174a11ac7ed20de03620f9c4bf083e192425f85c10af50796058814521521cd401b8dd307fa17c4280844707160b9a0d2c3f10349077611d823482ff135c11085be82c3154426a8035044205a42718278822f0fec1fe82510e02107c22484a303e6045c2bf40a38c9212fc257841f055e3c341fd857b01e62ffa027c04f014505562c785c481c3435415881610a5d013e0f483ff1c8641f4027804d02020dc2051c3ff03ee0b040aa82ac8127089c68a400381262f9405080031a66024e2b480030116099c070817f0126079401c80a3049602845dc8beb17b210c42a7821b087607742f28be903e20ffc4d183e50e022f82051c08b01c2000c049817f03ca00e465c8bdb1a723454015813f044e40d43a186b30d5e34d43b6871f03ba449c83d8f211a6e34bc1f180a283cb0f745c841dd8db22f7a0bfc5690006022c13380e1007607741258093083602845f58b7f17b20cb42a7858917be0ed4217817f057607940b9847d1f22367426884d502ce3df45f441e58006077412585690116099c04980a117be10bc0bf8b7f07b603820bfcbeb065a09041dd817f126507760018bdb1a2a07740b9843908fa34e420d82271a5a0ed40178eb31f9507760018d15049e15a4045826717b603840498b911a72089c696842f07b6090469589330c5605fe37888fb127104b632183fc81ef0ffc15540a380a205fa049c0a30006027c5ed408f8daa4192001c093013e03dc049808b01c204b401d826d061a15a40018b95152e2e845cf8b8f005e0f340f5867b1a8e12d4108842f001e2e4c11d82bb05260a640f282dd03b9003e0a1862b0da240d2001c0f7025a024c04580e104da0c342b4908100060ed401786d31ace346c3018d631aca023c52a84f8800742040f4826d061a106c04585691ab62bfc6ac8d511a32153c30183ff1aaa0edc12782271aae0ab400784770e2208ec6ce86ab066a000c81a420d85260a640eec3830625023e01d81e90901003e136830d15fe2e540f4829305320b741c1808f04d60774007900e825b024c04f8093011603842b480f7025a02fc369820d21021b845c48b9f171e089c6a384b50422148c3cc84910d66) (q (ReplayFast.packedGroup 6 0x1dd48088131060e0e5c5c942f1837a153c73d876b1cbe05cc7088b9885d70f8c17582ab17490bae5ca802f1736153c12b85871e1e2e4c175847d02e640445c4878b07090bae5cd8b95005e161c7878b930c462a5c12b8a9305d6015c5cc84bd085e123c3a7876d19f6144c5c88b8d1b423e5a175c67b17310b7602f8104859f3ebc32e82c98722026a162c057222a0f82117c3e322cd01260f5822f0331011e3a683bc800f051406b4005888610441f2842f096e11dc38d87210e4e1cf43a28e5f1e5e0f2c19f849d08e211cc2478005000e011c024837f0c2216f4178906d07721c0c263859a800311dc0008fc8842308c4113821085830b8c2bb41d787c60c9a0cac25d09fa026c67e805302b2075a08fc551032a11f408f400380061552157c00305e5069e00181a6855b000c5e1420580060812149c00312750436001810c8523000c5d9427980063272138c003192909be0018c8c84d7000c63a42638006316a12dc00318f9029e00180a684af000c5c34251800631e2127c00318d909360018cac8477000c6474237800631da112c0031949087e0018c668423000c642420d8006318a104c003193107ae0018c8a83d3000c63841e58006321a0eec003195107660018caa83a7000c64441c98006326a0e1c00318d506de0018c72835b000c63041a98006328a0d2c003195d06660018c7e82f700bc0de808882ef06f4203416d82da1f4c4bc846912cd05b60b687d108be25ba0b6c45508a61f6a0b5c0190026034a0b0c25d1d8905561ab852b1419054e66d8153143611a43f4415388ca119c4034147800631a2096c00318c901be0378d3300062e6c0548c6e8233015c560878103060fe47e880f30896422c1d381e30b4616c430282990d2e44dc11d863a80df2e6c0378d7c8213000c63740f1843206a4167406f800601bc63783ff0ba22c245868d551a1244ac356822e80df000c0378bb5194e08c464f8c91010f0fc4043406f8dce091413685691af62f946aa84d5046201bc04385b31ac5035638c8c04816b130420f409f876a0edc6a84027804e39cc732408b986a13cc618405d8f6e19543da4003800602d2013c4d52291003e26e879480070424001800f004e03c2027c4c11ada35dc0278d6e804f017404f802680bb035408c81f7011614341e683e316522de403d8569025a093c01783b5083609b402e8003006e0ab407f8fd3007e08341098d6d028e341c0b48f330c2615d4374847d029e1acc0b991431d75051e6b681f704da017430181dd1ae635bc19a84770c350466096824f005e03540018147210235c408c8d06828f000c6b080d50006054c6b8412d80063472007c00f1ae903ae5cd8ba508462e4a04fc0031ae6000c6a98003013e341c11b84dd01d5027e04f810921020352015c02b027e3ca208cc41b1e661a2408c409f813e000c5cc80d5000604b46b081471ae2354c0a9c08b1b31051e00780bb0006115c6838d6d0c123472096c00f000635d208cc21f0c520c6c0bd8521204d023e11b84d7011e022208bc3f30685044e07d83ed0dbe365a07cc34f1dba0522050c231046e3692027c4b9048d003e07880b5014201ac00180f91a6202d4027800f022604260018108822700dc08b40f9800634c405a804f001e000c07c8109813e2e6207cc0371ba64204096404f816a000c6b0863d00062c146a9800f0116366405f8d7107d2013c5cc40f58a223552070c96912fe121c4c640dd876a1eaa055c1bd1a61024611880dc801f003c04f80b4801f0244078800f004f000c660400f816a009c06a8003011602fc1f1800f1b32000c6b0400f9ae628a420f84b504da01740178d6d0d5a35c409f833d03ee341c7238d1d03ba003c6a1402781c2009c0018ba6804f038401380031761009e0708b8901c2009c055808b171a08dc26e8bad0359038607080f18006354a070c0ab004e03840018d7281c33efc0018cc121e6038411b800301d72eb46b640e18006341a013c0ab004e000c5c24027800630ac0018c4700062f047df83fb000610ec01990f3076631145fc8027188615cc3ca8a350e4614cc36b83c1181903762c985fa815702d405580d58142000c69840b580062f8a055d0810123000c5cc408184460c9a03ec42f064d01a626c81c71215019e23e813b222501362d1914e808b168c78140418c463b22008c6a50515000e00880031aba000c0088bed0082000c008808b008a2e8c14582ae808b000c0088d7f0082363c04582af085e362c36981f71ad644fc0d880371a2209c46654041800600445f68d5d0006004404586a5055d00c65d280fb199900460188bdf00221b62018c01100621ae433c8b7e8063004401880410c8e185c7df86310116098c1ff804507ca0822022c42f005e3f8438d87250e4e1ad4050830d1a7234bc113903518f61e640988439087e32e4078838b0ab5010601783b507e201042178fe10e4a1ad40508d391a2a135481a82270aa237642428bad087234ac20a8cb903ca34ba020cd331a3e06946be4031802202045f28bd917d62f6c2178551034a2fa41ff8fbf17c201141f2829b17ce0aac5f786230b2628741628a068023004403e804d022a022c00880dd04da0c341da8031085e010405f86a5005e293c1f1867b173e2e3c54b8b8d0f0a154426e8f8d174a12143118091065101061da80030102) (ReplayFast.packedGroup 6 0x27a2086c87b000504261958093865a06f404940e386a63caa06ec00301ee014c02a805700260064054815b1d72038c02e809b0a8e097408681e3021203741e1830b0702108428f82431f86109c294410d8006056c04d825d01ee0064097805300ae433c155861d212a000c07b805300ae056c04d825d021a11342da90cf0b46139400c8787025e017418b834d06a6447c054803f0cae181c14780d107ae3154709815f1c5d0436001815b0fae12cc25f82528213000c0ad8eb901ee015402980e300ba0b9c02b80dd02fa078c14c82ff070103de84f800281bb000c0ad8eb901c60064029805d03c60c2c20e81d0818f43e400140ab8046144404486af0e3e3c9405580c3149e0fcc03ecd7d068e01f2061c0031ae6005c1f183e91ac202fe075841e8157029469840918866045a028c0ab17c5002e0018223001501266bc8d6d17ca000c6be8049007e02a46998efb0462347c2a88051198611b40a486ad087617944188d7b0ba208fa028c0030dce091475e8b09161a44ac0ae83e31f463422024cd7d00be293c0c5400380060422008c3fb007d000e148824f00920144001827105e202fc00883e5007e09e401b834a80a3051c02486a500220eac01f8003006e06dc1a581c2809309ac024824f028e04b40d6824b041901261358211028e04b4127842f014a00fc02480510122081410f817b0bba12540db8589207e08da048c24f028e029401f8049012214442ee81b1036d02461ed80028093093c0a3842f014a00fc00181c307ca08b4193821f07b61442001c109018e000c02482630186094412d8147086a06dc12784bd031e1c8472f8091092d030e0518147036e09ac26a87950e461db412d8291039209ac096824d046d0246135862304a101261358291018e098c2868147086a01247df81c301860944048812d0da6093a061c0f700050126063800304c6096c1488147086a0cf40d683ff08ae04b411282ab04a1000e14881470212093c001803f04c63c943908e5f027e3f3c0f4400384c6051c084824f087604340018049018607741f890b904320792061c13f005e1d0c10d823107e20692024c13f005e01240d581a903d5012609f802f009211dc25b8f010e8610243a5821309a21b04061829280931a940ee4003827e08a41f2800300920374104908103b20cf40cc40dda0fe12d40fb83ff027e11dc3a184090426134414c8c070a99012609f81d303d63efc11d80dd04dd000e1368003037a1d0a001c3e5000608242b481b1009108a61ff850d027e00bc10d90b9079a07ac13e8229120207c40cc425b827e0a42126c2311c950896048826280070f941f8800303b90726136805f006602fc1788225055e1b4c21981c9067a4204686422587e20894156808f2102096a036c06d08d2115452841a987e2086a024c24d00920762063c33f018e00fc14881a90516374409641a9867e00fc14881a902590a2e179803e8353093c1458146818f0cfc1378291007e06a40d280c704e106a6148850d03520a2c138433f8522029401f433b95823f1404c4047808e41ca10dc47704350ce6284911f00aa026206ec477082e153c03f83b5005e037488291550d6a1c6c044855d07890cde21f84f107a10cd61fc911684cf07cc20f90cf0802026404b82670af20cea0f9c4bf03e6193218dc16b0627051412142db800a0ef208cc41f2182407c3c08fd102320b6c2d882ce849312fc32641d182b62b0c7a68ae6801316342a9824909e60022005c02f0112074435986ab048a1ba471f800a862310ec3dd4307886a174a0e6c1cd039e33fa179c337052100ae23586c10055046e209811a85e306940d486a504e10bae17d885506410b86141828513cd0b2626b84d91c29095e02f8031806235da10dc4b70a85057e00b835481d7015c3c08fd1158203cc1bb408d85c2014c1e4405d82be430a01fc03f17462dfc02e8b9a807f2e845c7803f1722086c5488a9504ae2dfc0758b9f17362e54017808d01120c1c5ce82eb20260b22046cb9517362dfc0758b9f17422e3c01f8b91043602342a8808504ae1acc355876d1cf62e940ef8b9d20da0bac8098b9683bf056c29a40eb97422e3c01f8b91043615445ca802f0cd2100a01fc08d171e2e842a8808504ae097404c901f013600fc5cb815b173a2e6c0758b9f17320fbc14d40eb84ae023412e809b02b62e745c78ba10aa22e6c80f8b97010a41b43a481590132014c54b8a9303063be426984e119fa03ac5bf400ba056002a046cba1171e095c5bf8227173602345ca802f01121abc38f8b9903be10bc5cf83bf07c6404c33d42eb95222a541fc82c997322e5c078c00520f5002607880090621077e5cc866900f901765d081df174a0bc402e42538cae057c16441df85d62e740ef84b71731077e5ce82f3172206f423b84170a9e01fc2b4825706262e541da80dd03be16b488286b5171a2e2438d817b007612347f08b9904a619ea189c2f3172206f423b841700fe3e3c1da8b9480bb2e741798b91037a11dc20b807f0ad2197c311864109723e3c260805c85e711dc20b854f04ae01fc5ca83b5002e1cc41f18755083e12d45cc90290cf50bae1898b9105d60bca189c1bd04ae0c1c5cc8b95085e0c9c1f182aa860f04c42888fa10a450bc617582f117220bce00b8b9485e3161c2a78257037a0e145c482f11f42)))) (q (q (ReplayFast.packedGroup 6 0x2a401f8f251afa293c5f2402597ca2f9c5f081131771006e001801301ba00f40ac8183015200fc27e901f04ba113c04d84c5029e063c1d3819505ce138409682950766013c2008c5d03823f541818855042612d40aa831b087600942bf863f036602d400d806d0aae335c61f406d80da1f9a00dc01b012a1a9c38e8117077e355a04ac29d1989006e2088d9708861284396401384da0c3400180dd0026097404a84c5203e00f40ac818305ce05f40f184d30982006c12140958006025427e40b58fd6287c22f8a0e8027004c286815d000602a405b80dd0026056432d80b9016a361a05cc00301ba00f405484c102160c1417e8324816f000c09280b901ba056432d8013016e03842608d47089e361420c8d6881c3037409a40b781ba049405c80b70026038409ac4c1083e0f8c083c10717d9038600181f501ba02a401f85870982038425d84bd1af10496009850d02b903863fe8061123102e6009850d02ba000c06e80131b0e02a405ac03f01c202d41fc80b91abe000c054803f149e158462640b581ba02d205cc003015202e401f40e1800638b47188e1508ee3c9425b8561082e1c6c70f873d07f240a205ccdfd149e310205bc00302b2063c01e8183015200fc17380b716aa2df45b48a4f159102de001803d030603740ac865b031e0b9c2f986c7160e069c5888b250b0e17f201ec00300a6055c04b401384da0c340018013016e025a009c003002606640ab815901ba196c0c180a9007e130420f840121820b9c0ed8da10c7200f4082814d027a038412b8d8d01721efc3dc8e6d0a621f02070c4c1064639c408b89e88173000c0548105007e095c6c687bd0f7e149c3dc403d8006368431c80dd0982107c05484012182013c0ac865b030602c415b803b046a14a40cf85451da60a6406881890a763632009c0030332055c06e8183015200f405b80130982107c1d98401026a360409280b9028a090c6a7821d01c104962f5804d0b42112c7bb40b781ba0256260804f8006433c20f4013800603740098099048a045402784c1083e0f8c1d9857d0352297425c8eea8027000c01e80b10332055c0ac80dd0cb6060c054801300ae0254284908702ca0b9c1898a58807b000c0cc8157007a0492027c04f0b16163c6c7404f9b16161c6c4403d800602a4082815901ba196c260841f219e100404c803d051a02dc75383e11b3e16842d786070c6e24240274125800602a4082819902ae056406e865b0306421c04a84c1083e1004860803d05ce048405b81251d4e0f846cf85a10b5e181c31b89091aee034419783a30a4a06aa0ccc00302ae03740c180a91e3206620d5c34103cd066600184c11756107c2828401219e0f820b2c199164d00f600180a902ca00f20d4cd7b1aaa342468f86291afd06962178d70810335645f48d490102348a0ccc1a716222c945408b1882b3000c12c81590135063e136830c82bf008c177415d9ae603746b88d5302ba005c5f1415d800609b418680a907c61a0420f81190981051e15290f30dea36fa09ac85b026a0b246e14135a1e6135c6db412d825a000a097c1cd038904b612e82968037000c0c1825d09fa04b414b80130036107c7418200825b1aa400141079aba005c6c740c39aa2005c6b44051820e03ec0158d6d1aa6045c0018cc11dde05cc09a8be3025a030c0018be30152402402881d6825b000c5f18eef0072030e01f80c301dd041e001802b01f63bbc6608d6d1ae6341c0b98d53022e04d419e8be281f7038c0a440ef9a6202945f140ad850e243a015c02b16c2000c07d80ef097e3e540718149022200ac21d80ad020a041c71e8305060202a475e886f111220642538283111a19b469e40fb800603bc25f80e3029204440158031007e02a475e84a7094a10ec5b0887f08ba117c439888907fe1fdc7388c5702a227a469e40ef80063e540718149022200ac07d80ef006200fc75e814f08762d84440846b02e62ee45f286c917bd03ee0018105020e38f418080a908762d84437881905062f6a077c0e30292044401580ac81832f6c0e78be8815b10ec5b087ba806303ec5dc402b81c6000c0158173006200fc0548ebd029e355465e8d2d08fa06f439b40318056130c0158d55021a11b40a4805f020a0c42015c003006200fc7f2846d1d7a02a401786ad02e603040158cb9037a0c9c11785648057000c0a784930ea21b24056802b0d95030624c806f009235fa018c05f0062062c66180dd012205ca018c3f3014a00bc35683bf0e421b0c38d8e3f006232e45278cc88063000c24980c10f0205cc01880dd01dd038e06e80e301dd045e3568d55021b0dc42b740ef8992000a071c0c70061035651880d50a2d00c60018fe50d02000c086826102b6045c0a380ef025e00c480883170b623e5422640318006037408b810d028e03bc3c3814d0212056c097834f08763f9408280e303be00c409687d50fba0f543e8412d825a00fa018c105094610744b287cf12be258c3318030828f000c7f2803f01ba056c3eb84b30a3e041420e8edd1dde0dd408487cf025b0294132411780063f9401f81170fae147c082843b083a2f8c5ef837d1771045e0018fe5007e077c0ad843f01de045c1588bb917de2f945f18bdf097a1ffa08bc003021a056c097878701c609840ef80dd062e3d341d786f117de2f945f18bdf085e) (q (ReplayFast.packedGroup 6 0x4c101404b8096000a092c01303fd04660098da48227004c6d5410b802636a2083c0131b4d03d60098cfe8137026c0014097812e000a04cc099000503be0ad800281c3004c610405780ae000a06ec7c500ca1f82060c0130181030e001816b01a63d2404b40bf802600fc082826500d90096052802481530ce400140a3860a047204ec33b000502360018013011901560018055035e0262045cbe5096e2f8a018c031010b004c077407f85ca0b7c0b1406b97c6330409f8d6c80630294018405d91a6237433b88da80a7091c02986770cd61a144ff405380a619cc33f8a8c80a727ec33289fc809f004c097404d80262f6a013c0131a61008e4ce899f0cee261200bc0a303e5004e0018027009e004c0548023002e0f8c20f80eb0d01008e6aa80030026009c07a804f015200fc011817308fa01341db80530136097402e8d5c80a7000c136830d00d6004c03f8d5d00a6058405c407f800602a401f804f0026009c07a817308fa01341db802300bb104c30d8d18809b000c00981731aa201747db87810a9e3464122814f009901ae013804f002601ac07a8d551abe000c01380a9007e008c03f90351a3101fe3588e5f004e004c0b98e111aa501ae0018027015200fc6e88a4f00d602146b8406b8006009c054803f149e022c6b0405d8006354480f8d5c809f013c6ad40538006060c12e809b098a3d74029404f9afa000c0c18013004e1444136806b015200fc01181731ae62c8423e83f3085e086c8898543064e361430f84b5097a084c7ca805d1b221b1c1d380e0809b000c054803f004e008c11390350d661aac3748e3f1ef5009e5f58003030609b406e8f9500ba009c348808500fe3adc17381e3009a05841d38605052e0e1c34d82450c3e186404e804f17f230ac1948c0c809f000c013804f015201fc136869101ba3adc0268f9500ba078c0c183a7052e09140428161070e0b9c302869b0c32027405f8013007e05cc5ef8be105462fb205fcc2d181e3e8c5fd409d8006060c3bb863b1d8e168c28581a2809b000c06e8f9504da009c348805d00fe3adc0428be3005602745f280bf0c46013425e8a630b0e2fb2026c2e9009a113205fc003002602a401f8bd5188231641518c36813b000c0c182e704ba138426983ad017d01fe0018027009e09b434880dd00ba3e5400984bf17c600ac04e807f048a030c0838c2d189a312c60785871f462fec6d0814b1de218e461386251151041e5ef800301ba12fc5f18013015200fc2178f250e42397c0b9847d00822fba061c00304da1a440c18013015200fc17386e3156e192c55782a3158901fe001802b04da1a4402e8f950306026c03f80bf15463d7205fc0030132060c00982d303ea134c14b814b223605aa04ec00300ba3e540c1801304ba131427e84e100fe027488d83a3029605aa042c00300260fe40758d46809f000c00980a907c602fc256402797d2000c08380dd1f2a030c860805704da1a4476c8fb7048a013c5f680a9007e199c5ef8eff004e042c0428c0f0c4a3e8c6138da117f5042e311812b1b42300a083c00301ba3e5406190c100ae09b43488ed9009e2fb40c184bf074e2fa45ef8003015200fc77f80270426187c070c29906061a72061c00301ba02a41248be90006030c06e804f17da02a401f871301c1030e00180dd009e2fb400980a917a2310461e80c31875038600180dd009e2fb400980a9179e30b461880c3186d013e0018183015209740f9901f09fa14b404d804f06d615fa06ecbe70006004c24c80dd0f0202e402b81b901e63f441fc8183203e38d428285a10c1a09b43488fb7218204745d5841d08a22f8a06ecbe10006037423f8083015200fc5f18503071d0376009817280a7000c009825d09fa026c02981a0818711f40418623007e1d740138c2881730b447a940b78f02000a05acfb700050256139839f012a19fc33b89f4812b0e7c4fb8685150d022e00180a9061e00fa042c003015200fc7068e2b1ba23132003c2b5000d006e0458c288027006c6b980030026006c06e826d061a05746b68d6f1a3a11dc0428551016a358402b8fb7203e02546a982451aea0f841da8585082e443205ac0031a3a02146b680dd1ade11dc583826d061a02a401f80b50eba06546ba40b5876e35b46b78d1d1a0e104423b80850aa2132c0bf407f800602a43508ea9052d01b603f806d0f96149c400407f900a1f3428a880280db143c28d87c88037000c00980dd007a006c036805700fe0fe405a8b231d6a0f8205ac00300da00f406e8013003601fc1fc90c102b2060c1d380b5083a118205ac0030026006c0368fb7007a037403f8057012a0f846cf8bab0b5e0fe40c183992182056417383a7053210740018213059e02a401f839b1d861a6417c83051b42187c1b380d7016a02dc5278255055215f43f840b796c200c44c387f0816b00fc0bc8bdf1aae355425b847702bd0256001803d0026060c86083a701ba01fc1fc8fb702b2112c2d882cf083a1184761869905320d9c1a8842880ff000c0c18fd1157a2c8c22581190ca101b6001801b002600f40ac8183015200fc03683e307e60fb462e85d5167e078c770838080db006c06e810700fe01b40618be080ff000c054803f1b0a355c5278be680db000c054803f0086365c394871d00da356c5ef8d550a9e01fc14d406d8006) (ReplayFast.packedGroup 6 0x4412180cf00ea00e46ca83b3144a01a468584431a09033e18282fd015b0b8405684e880f300e403c83e305fa05440d48205064e0132054c01103ed00ae071802a80cf0c1417c80d88057052c77880cf17c600ac03380cb048a034c07780a70152005c5f78bd917ca2f74026821702e503be01b804b1d5e031c42f824107ca2aba054c011014e2f845f480a910ca13cc5f640d380960c5404b406797c62f945ee817317be019c1dd8bea819f2f747728172815700e405580a700f1032e0258098818f012c01b8097013201de03c827f007d017e02f812a807f01dc01f407980f200fa03ac075007d01ee03d803e817f03fc01f40b7820200fa05ac1ed007d01ce039803e815f07e401f40ab83e200fa038c071007d029e1ff803e806f00dc01f4039807200fa025c04b007d028e16682ea80030f9400040938276047a048c0f9029900660588018811f17b4051408d8212092a042cdf900090206052800480ef012c03b4079809601e203ac04b00e901b60f58b5e80cb001405340359f46088426e81691cae00d42a890ef04ee013a02bc0ef02e5013e002803f048a0792023c05707c101160f58b40805307ac5ab400785f6056a002c00500ae06a4014805f008e013c00380f700a2000c1fc8125076601941e980450a7640f47e1842701ae04c40e180f502fa023c0264045800a001c02b80f700060fe40d940038006107a003c04f008e001402b8201016a02dc02f806501e6058c12580f3089601142da85b10b46400409280fd036602fc29d903d1f86183417f800701ae084431d831902ae0c82032c00504a6013e0238155000a017c0238057207e04940d483b3022a0194879804f11a901960d483b300be04940e281130252032a02ec13f031d0166026821102860652023c00500ae011c81f824a808f017c002806d012606a40558059007a017420e81f71e32011c102823b020a1f92023c059007a017c002806d0126017420e81f708960b5478c80b703d602d4186820900760adc02390991d52091a02ec005016e01b40f580b5061a0164104803d00be024c0ec805700ba019401d80b1056e448402386a11d520c1421b848b06920f841238f192131011e00280b700da07ac05a830d00b2082415b80b1007606a4055805f0126435406980d9004e004c098842d064e02040e6819f008e0382032c05f0876081411d81050fde062c046808480bb0014036805f01260c34106805d0876081411d810500ca1fbc3f981910d0e1f8a02ec20d000a02dc03681eb016a0c3402c8209007a017c0498057040200ec05882b7046a017435083251f62025202ec005016e01b40f580b5061a016410482b7016200ec01e90d501a60564009812300b901660d480ab000a01b402f8093016e053c02b8201016a07ac18681b9017223fc04880f3044a03b402c80cf07c2107456b8579015e08340ad8324815f122c34a822706be093c4ee405d842201b40ec800500ae08040f5820d0c7208fc0cd82eb00ba01843ee409380ae03dc126841d000502460d480930332067c0b280910355024e099809281570fd41f98d70812706a404981830d920582049c1a90052086c0bf853f039d019602f81a9087608ec08282050f8e062c04280651e4a1c843a2808d08ea17d43fa81b2811b12dc0d7406d800a015c10080b500be0c34129823703d2023410f8093018e306422581bb05aa00ec11d806d0365024e02f81a90316013407580aa8033006405781b8800b01340028093031d002e09b800a812704bc0e1805f031602140d480291e4a158439281af0d6a06c40498088836304c40ed822e800b00140e880bb00a206c20e8c12f035200a41f480430822009c21984431e2d04d64b0904b013500160d4800507d20fcc09a4005817601440d781a91e4204bc0e881d7000a009a084c3f903c503561b7836d05760552009c01301a903ae0098108800703ac001425380260b14001425184a6000a127c0130b9d093613380028497004c19a80028493004c1e48002848f004c7794243889e000a07cc0f90005028600980a08483192c001423f802610320ddc0130376000a11ec0130acd04ce00981328477004c1324237802644540014191802606420dcc1b9000508be0098438845b124c00142298026102a113c0130849089600983de8447004c1d440938026024a10fc0131da1087600983448433004c161421385da000a0c5c013031508460098d2a841b004c69e420984be000a102c013080903a6074800284072af400142019582000a0ffcf95000507f6808800283ef3f4400141f59ec2000a0f9cb59000507ae860800283d3004c83b800283cf3be400141e58dce000a0f1d0130005077e009835a83bb004c60d41db9f42000a0eccefb0005075e0098af083a7004c57b41d180262bd20e7c01319ed07360098c248393004c6f641c5802637c20e1c0131a7107060098de8836f004c6f741b3802634da0d8c0131bd506be0098d34835b004c6e341ab802637920d4c0131a59068e0098b3a8343004c59c419f8026307a0ccc01319a506560098d32831f004c65c4183802633420bfc01319a905f60098d3a82cb004c67a4161802633ca0afc2610005057600983ae82b7004c1d84159802609020abc01304790556009823e828b004c68a41358026378a097c0131a5d04b600981fc8257))) (q (ReplayFast.packedGroup 6 0x151400980c11d8e05d2015cbe517d600cc0108aa3153a2a845ef8bb9018e029c008802b17c62fa45f082db17cd00ce0df8bdf17d605040198bd70b2202ac5f4403397be18ac0a08bd701562fa45ef8be3006609d201ac0fd1a96001c5ee81bd1a8a2bec57c8d17006a0f8c063841f1a8632ec3a184ea806b154469f8bdd005e06f420180351a0202ac6a4400781d6001a01dc04b012e00e4010807501da01540d081e702c1008e050829e80332d245a38aaf15b21d0c5a14007804605640038023008e006407e81ff0042197c02580cb012e080402d803b094e0254134803700a6055406081f48077197c02d803b01a1016e01b80210bda023402bc0a7018d00ee01b865f06ce0d8c01d83250042014c20e80c680a716742d386368077173472980b28033011c00c80fd0096080401d80cb009600dc00f81b5049100ee02b865f0982011c01081d902aa00ec07e804b0156030404b808d00d608cc17385ff00a5015e02380190cbe130409a86fd00ae018406a815506c200ec02d86590de20364074827b00ce025202dc39302be026a023c04700b6024407e80618096032c100806080b7016c023865f00a21bf41b681550326061c0c682b3032e03f403a405b808e197c0288057a08a15b404d40478cbe011c08b843b00ae27ac4f1866f13cd015e21d80570ce61a1c5224057946619c4517404780a21302003c0230cbe077c0ae806d000e0d7417f82fd008e016c260832300ae03f4012807a80b7014432f800700da0bf402bc0fd01cd011e03682fd0426086400381df00ae01440b580d70132025c37884a9094e09442bc841f02aa011c07684b1007644441e7405780da0bf417f821d09820cc42d886f1121205545f1808101d9008e32f805b00c6026410080fd00ae01b400382ff05fa01ec03a80ed014e004401b805108760094260824302da35c405b8023066204d484685790a7502de7d880ff107d015e07e80630402025c04c80210cbe015c2f784a90152018402881ff01ee129c01b80c707c6029c046809504d2186431c81f50c6e0d6406082b9016e175c1b4820b0262354c5f180270afa05da046c60f060a0c0c03a40618cbe130482286590b3e107c06d809480bf01fc063811080af016c32f808d00b6256c05d883f00c6025c07b80611de2031430f805f00ad031632f8207033a0dca05dc05b12b6018c04b865f01ba126402881ff01ee052c0308985094a25f405d899f0cfa266205dc31d01fa00dc05d8063040202641b28941018a1f7c01f807501be1fdc22f899c80af015c0ca40c5806e008434780b7019a03144ce854712e6114c58340578352015c865804c80c301840ca84bd004d037602d865f011b02342608984811b01840ca84b9035d01864ad805f850e266202dc061081e017c32f806d000e0bf407e805b00ea01c601b805080b7017c32f806d05fa03fc00380610c7e03f403d8075006e1304012805a80c703f4025406180be197c17f806c80bf197c038805f00c2018c2e6808d11b22554141800501b7029c303408d80c219bc338841d12a5018e31f898b0cc619c44ac406180be01c42f6802100c2018c06380e90879017e03885ed0042197c02a830300be012c04b81e70fee031c0a48111107219c4416405f80e20c0c031854100bd01c658e859480c70204002807118662f8c2c9895f07ee0fb406d808d1851018603d800500c6018414180dc80c71f0c03188ce81ff0d7c0ae40fd81a6001207dc1b50a8a158a07cc04b0766061401c8074810f2c845518b0715fe074c5928b190462021a077c1bd03a903b601c80b481cf00dc03a40db80e230c2069c0a5006300c45ef40859b0a2c6c58f80f11ad101c6040803080db084c0ad4049804208048458096800f084c003404380de38a2000c42f008600cc5e28001177d010e10d860b0a8501060368b7280632f640188be700822f8402187291b2e2f8a021cbeb00822f840188be708220ed47c1847717c901065ec808d00822fa2018c08100622fa45ec8041810a2faa018c08100622fb4071817317c62fac5f282a3011a2f82018c08101c605cc5f183f309320124792847d085e1c6c39087271cbe00c40848be100862fac0208bef097e19242bd8337095500c60408be30932038c0248f250e42397c217817308fa005c5f7804117d500860698131153216dc2d282cb01b6012c7578097006e00e407d8b231612403427680310982008403d8b0505ae0b2c09680710d1614f42bd824880e30c340a9828102aa05b2010cb230152012c75780210b6e169416b82cb07c6029c038860d0a0e14ec6b88b7104362d2a018cb230152012c75785b70b4a0b5c16585b905b2107c05380710c1a141c484803081a72a6416582d905420a9c069805105b242a40dc804b01b7020454f40d381ae036c13d803680bf015402f40cf966601145a48b43076e024e20885511f06367439490e2801b0c24315809303de0032060c0b7016b02d403a406d8bc62a3c078806c8147012c05b809c80d70b4407680e71e0e01d40c0823c80d338047118e691bad004e16981d9009600dc05b809700ea004c0ac82f50146040c107405d807a076417340318a7635c2012c05100d6017401886eb014e0fe4012403180ba045c035805102f210ec018405d809a01740ca40318a1a01a416e80a5018200c43e340698a1a) (q (ReplayFast.packedGroup 6 0x14440154015812e001c03f8017010d001605f8009002a03ac002802900462d1c0228ae507d611f40678007000201145a384bf002e046c5a94023812e012c07e8001002a00140d48039004500a6025809701fa000400281a9002a00e45a68023804e01da002c009002a03ac0118b190002012c07e8097005e005400480eb004605bc04486b30dd200e403b83e3008e01bc7148043000a02e2011c001005e0fc42ee8511006a08ba00ac0eb1642356c04b804b01fa000401c807707c601f4004cd71002a35cc0758001009603f404b80390012135481b840707c60f9c01480768013025c02580fd0002030c05f8039035237fc5a18cf900ee04e423e83e3002237dc1db8dcf00123e647038411000a01a200ac0bf000235c400d80230ae200540d48dff1b5e33e42c8802d038e04e402e86f30111008e00d8dbd1c0a136400a401b8046000200ac00101fa40dc203854907c60f9c014800d816e045a000c0fd000201c403180fd017e2f9400080f7000a005400880a717c22fa4006801b076e06a46198c35179e164420980830c4d00360008015009a00345f54015800e012c07e8097097e3adc03b400d81fa012c1f180a7001a2fa2002c0fd000e12fc20f80a7002d000600080bf01fa025c02580e1185e314455c8c11000a01dc1f180a71cd2313a002c0fd000230446288c2f01c22f9401c803717fa0c1c5e2400181862f940008c3308ee2f8c0028c29076e104424f85c90ea9001604b804b017603f40038aaf0152004410180f32002112c03b80b7014a168c2da80390a7213b400280af0c0a44da002cc33035230c42f38bf6800303f45f28057000200dc5f1800500222f84061849f0eaa1d5c38e872b088a1882002c04b01fa025c5f28be3085e01dc2f98241017a3072000c057011603f404b804b17c615cc02480110002090c053843b154600140518563071a023c04980ad03b9001607e800500ea005401c80f9130e242c02682851469001604b80fd00aa026c07682fb0766261c002400197ca04440004049800e025c07e8063087601ac5018693071a282403d87e500aa0bec22f80491401015e02580fd012e0f8c02b80ab00721ccc0f5807680af015c07e83e3016e2f8c1f2824080af05540758007012e0f8c20f8be3087615cc0368693071a25bc23787d0800f025407e805b0156015c0408007011a06f4033806521720fc402c405b80ae0204003808d00b6019c03083070121015e06280fd0102001c02b805b00b20184018821500c9031602580fd006e020400380ab0182023402b81bd00ca0164217802107e2144419340c3829e025a05fc245009502ee0318200812f018c04b404b81fa032a010c0210095010e010804280bf008402f4077804201da05bc021018d023e010808e8167008424440a580420af2051c02104fd0286010811c813f00842a34007800e083204dc02103cd02660108632812b001c5f74005800a2792049c00513c102460038d90811b001c6c04085804216ea040c0071abd01b6002895080d700144ec4067800e3332032c0071b1901860038d2880bb0014144405b800e344a02cc0071aed015e0038b26803b00740618f3d19c5014e01b80bf0145012e025820100ba002a027c04b012e02ac17180bd0492426400b807e808709145b5804f0086059c0ec8126809f03ac6ed8f7f1c4d00c60108056802718d42f0400b80960804124821f01f601d2002c0050062002c05280058016004c0de804b012e00840028d5515fe356c01380c7197a1e643558e3f045a355c3a18d52804f06f406583e3014e00446ac809f1aa2009c6ae80091a31009e0038d531abe355412280171a32355c23b8092800b004c025800b005e009c1f180a7002200146be8d7b006b078468f4005805e002c0de8005006a011c28880f7009e35c40f08d1c809f00bc0058283050e013c26a81e10a6e17a46908aeb01e2346a027cd83162e2c4c0788d66808f17640d28326806b42e46b98cc9085e02140fe8347064d009e0038013001606f401080271b222c846be80c7199204fc3cc86b10556397c6b98fcf1b09009e009800b037a012c04b80cb0042009c0198039015601dc58c85f10b3a16a42f684e5051d00ce00380211a26342457480c7196a04fc3cc86b10556397c6838fcf1a15009e009800b037a032c12284dd03f6009a015c06f1afd009e68f8bad00422bbc0638cb68027012c04b80cb0042002c5518be517be004c03b80c717d600e45dc8bd7060e2f62009cbdf0196002c1f180a717d22fac006c2451cd22f62005c007000a0c7416387170d7e0192002c00b042200140d481c3009a016411c800d01ea02ac0d985dd004d00360e18211032a18ac02781a906520512005c0d3072a00d4015800b0286012c1008097019606fc0ac800d0492087c0da8013029a0a0c4084013809600dc0738e330a8a032418a831e801b0e5401a802b02b2002c0a1804b012e053c1008021037e00cc0238d5b15fe3464006817300260172023c395006a00ac0ac80330016050c0658245004206fc0bd86b30dd2011c0a5909c808f001c01b81d90096080401e85450026059c17386c71efe0dec59b4033806a00ac0058143037e00ca005c395006a00ac0258201004206fc0378b0d1aaa35fc0ac8d1f001605cc02e8013027a00ce0a6909c802700f402581d9006e) (ReplayFast.packedGroup 5 0x1fa003401c80010006001405a40038096000c07e8020800b018c04b8003009603f4075800d00720004007843b01f6023c050838d05ee002c0028007022e01b2003c09701fa0024001804b000e00340b8800f087600e400080770022090c215818902b2004c04c80850d2e156434e40058096018c04b80fd0006003401c800101f6028403b807301d6003c00f8121004a01e2000c015000200145864001800206a41188b50800b000400280fd0012003c1998015001a00e4569803f07c600bc00b82310076086c0d14017800200240208b66802b03f40048001001a00e40078ad3007e0f8c0558019161a0ccc85c804715bd003e05d80150006012c07e8007001a00e405880c1013e02cc2ce85a70bda013c31d82230d2d003600080c300120034098800f0036007400b81a7160e2c2c588401d8002003400d813f001e04340c78cb51992174c65b401b801a003c098801b1a12065408b8d1f0ba635f200dc0fd0006018c01b85450582005e001801500c603f405d8009006e15140588053013a039c37b801c801f03f400082bf0352356c57f8016801b00340078d53001203f400081cb0352356c57f8d570e8632f400bc027016d003e6aa800d8002003c0bd86b30d5e1c7c00b801b1a1235f400080fd1cb60cf41f183e503e6003200dc001005e38846dd90fb1ba9005e0008017001e05ec359801b000200bc6b98d0721f6347200dc001001205ec3588e5f085e41cc2a48d8509ba342a00bc0ef001f03ac00080bf005e022435986e9001e072408390dd0359003e0008009005e02243588e5f001e10bc8398549021613740db400f800203f401780890d5e1c7c0e0822902320684007840703060f8c05b4015807a000a004c0e3000500160878003800e02ec04b80fd0002001405580a700060aac121807f0ca6017c018843b0292002400a820510e61eec43f845d003608a42a44015800e025c07e80010012001405580a7055601fc01880e500be000c0bd86af0e3e005400d822b0c42336200ac0bb012e001c07e8001000a029c155805f001205ec357871f0ca602ac03f803101ca052421d841f096a000c121811702e600cc7f085490f7621fc2b284dd08ba3882004c097000e03f40008005014e0aac055807f0062039420f84b50396045c6aa856502e500160048d550186000407e8009000a072c0d480151ab605cc23e80270e6e02dc65e4009812e02ec07e80050012005c05c83790ca604b403d80e707c604440758001080e0c9c2178146802f001c07e80150012005c02880b707c603ac011842f0055008e07e8001064e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23975 : (runProg 6 (evenMask 217) (s23975,get4 s23975 0) p23975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5042,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1039,Z5753,Z1039,Z1039⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6956 u70 70) u118 118),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z3076,(R (R Z7749 u98 98) u108 108),Z3076,Z3076⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5158,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1217 8),(R Z5865 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2299,Z7091,Z2299,Z2299⟩,Z3281⟩,⟨⟨Z605,Z5373,Z605,Z605⟩,⟨(R u91 Z1428 91),(R (R Z6314 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2639,(R (R Z7400 u16 16) u80 80),Z2639,Z2639⟩,Z3575⟩,⟨⟨Z910,(R Z5490 u120 120),Z910,Z910⟩,⟨(R u91 Z1580 91),(R (R Z6721 u70 70) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R (R Z7478 u16 16) u80 80) u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨Z35,Z5085,Z35,Z35⟩,⟨Z1102,Z5788,Z1102,Z1102⟩,⟨(R u57 Z2067 57),(R Z6977 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3167,(R (R (R Z7820 u108 108) u110 110) u118 118),Z3167,Z3167⟩⟩,⟨⟨(R u8 Z356 8),(R Z5183 u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6043 u16 16) u70 70) u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2407,(R Z7154 u108 108),Z2407,Z2407⟩,Z3326⟩,⟨⟨Z645,Z5406,Z645,Z645⟩,⟨Z1502,(R (R (R Z6340 u16 16) u80 80) u118 118),Z1502,Z1502⟩,⟨Z2657,(R (R (R Z7418 u16 16) u80 80) u85 85),Z2657,Z2657⟩,Z3637⟩,⟨⟨Z934,Z5530,Z934,Z934⟩,⟨Z1641,(R (R (R Z6790 u16 16) u80 80) u118 118),Z1641,Z1641⟩,⟨(R u121 Z2932 121),(R Z7499 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5103,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z5811 u120 120),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2172,(R Z7008 u70 70),Z2172,Z2172⟩,Z3219⟩,⟨⟨Z481,Z5279,Z481,Z481⟩,⟨Z1355,(R (R Z6092 u70 70) u118 118),Z1355,Z1355⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z7195 u16 16) u80 80) u108 108),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,Z3415⟩,⟨⟨Z690,Z5442,Z690,Z690⟩,⟨Z1518,(R Z6536 u98 98),Z1518,Z1518⟩,⟨Z2693,(R (R Z7435 u16 16) u80 80),Z2693,Z2693⟩,Z3716⟩,⟨⟨Z989,Z5674,Z989,Z989⟩,⟨(R Z1735 u38 38),(R (R Z6910 u70 70) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2949 57),Z7563,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4918⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5129,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1194,(R Z5847 u120 120),Z1194,Z1194⟩,⟨Z2235,(R (R Z7068 u16 16) u80 80),Z2235,Z2235⟩,Z3265⟩,⟨⟨(R u27 Z524 27),Z5328,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1390 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2571,(R (R Z7295 u16 16) u80 80),Z2571,Z2571⟩,Z3517⟩,⟨⟨(R Z771 u80 80),Z5470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1543,(R (R Z6630 u108 108) u110 110),Z1543,Z1543⟩,⟨(R Z2776 u38 38),(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3786⟩,⟨⟨Z1021,Z5717,Z1021,Z1021⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z6937 u16 16) u70 70) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2998,(R (R Z7645 u98 98) u108 108),Z2998,Z2998⟩,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5059,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1063,Z5758,Z1063,Z1063⟩,⟨(R u37 Z1882 37),(R (R (R Z6961 u70 70) u85 85) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z3100,(R (R Z7755 u98 98) u110 110),Z3100,Z3100⟩⟩,⟨⟨(R Z272 u38 38),Z5162,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1223,(R Z5870 u120 120),Z1223,Z1223⟩,⟨Z2342,Z7109,Z2342,Z2342⟩,Z3293⟩,⟨⟨(R Z615 u108 108),Z5379,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1455,(R (R (R Z6326 u16 16) u80 80) u110 110),Z1455,Z1455⟩,⟨Z2645,(R (R (R Z7405 u16 16) u80 80) u110 110),Z2645,Z2645⟩,Z3593⟩,⟨⟨Z916,(R Z5495 u120 120),Z916,Z916⟩,⟨(R u91 Z1590 91),(R (R Z6749 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2863,(R (R (R Z7483 u16 16) u80 80) u118 118),Z2863,Z2863⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5089,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5793,Z1107,Z1107⟩,⟨(R u121 Z2106 121),(R (R Z6992 u70 70) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3176,(R Z7838 u110 110),Z3176,Z3176⟩⟩,⟨⟨Z406,(R Z5188 u120 120),Z406,Z406⟩,⟨Z1307,(R Z6056 u70 70),Z1307,Z1307⟩,⟨Z2427,Z7163,Z2427,Z2427⟩,Z3359⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5410,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1506,(R Z6350 u85 85),Z1506,Z1506⟩,⟨Z2661,(R (R (R Z7422 u16 16) u80 80) u85 85),Z2661,Z2661⟩,Z3644⟩,⟨⟨(R u27 Z945 27),Z5574,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1653 u80 80),(R Z6844 u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2936 121),Z7507,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5109,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1152,Z5815,Z1152,Z1152⟩,⟨Z2214,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2214,Z2214⟩,Z3245⟩,⟨⟨Z496,(R Z5308 u120 120),Z496,Z496⟩,⟨(R u27 Z1377 27),(R Z6100 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z7199 u16 16) u80 80) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z5450 u120 120),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1527,(R Z6552 u98 98),Z1527,Z1527⟩,⟨Z2697,(R (R Z7440 u16 16) u80 80),Z2697,Z2697⟩,Z3742⟩,⟨⟨Z1003,Z5685,Z1003,Z1003⟩,⟨Z1773,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1773,Z1773⟩,⟨(R u57 Z2953 57),(R (R Z7575 u85 85) u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4946⟩⟩,⟨⟨⟨Z175,Z5135,Z175,Z175⟩,⟨(R Z1198 u85 85),Z5851,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2239,(R (R (R Z7072 u16 16) u80 80) u98 98),Z2239,Z2239⟩,Z3269⟩,⟨⟨(R u91 Z546 91),Z5337,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R (R Z6296 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3524⟩,⟨⟨(R u1 Z836 1),Z5475,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1547,(R Z6652 u108 108),Z1547,Z1547⟩,⟨Z2806,(R (R (R Z7458 u16 16) u80 80) u118 118),Z2806,Z2806⟩,Z3813⟩,⟨⟨Z1027,Z5723,Z1027,Z1027⟩,⟨Z1822,(R (R (R Z6942 u16 16) u70 70) u80 80),Z1822,Z1822⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7670 u108 108) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z5017 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5073,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1068,Z5774,Z1068,Z1068⟩,⟨(R u37 Z1969 37),(R (R Z6966 u70 70) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3106 57),(R (R Z7763 u98 98) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z310 8),(R Z5174 u120 120),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1248 u72 72),(R (R Z5969 u16 16) u80 80),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2351 u38 38),(R (R Z7131 u98 98) u110 110),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3306⟩,⟨⟨Z621,Z5387,Z621,Z621⟩,⟨Z1473,(R (R Z6332 u16 16) u80 80),Z1473,Z1473⟩,⟨Z2649,(R (R Z7409 u16 16) u80 80),Z2649,Z2649⟩,Z3602⟩,⟨⟨Z925,Z5500,Z925,Z925⟩,⟨(R u91 Z1597 91),(R (R Z6781 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2872,(R (R (R Z7487 u16 16) u80 80) u118 118),Z2872,Z2872⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5093,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z5799,Z1111,Z1111⟩,⟨Z2130,(R (R Z6997 u70 70) u98 98),Z2130,Z2130⟩,⟨Z3183,(R Z7852 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z437 65),Z5192,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R Z6066 u70 70),Z1330,Z1330⟩,⟨(R Z2433 u103 103),(R (R Z7173 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3376⟩,⟨⟨Z671,Z5417,Z671,Z671⟩,⟨Z1510,(R (R Z6410 u85 85) u98 98),Z1510,Z1510⟩,⟨Z2665,(R (R (R Z7427 u16 16) u80 80) u108 108),Z2665,Z2665⟩,Z3661⟩,⟨⟨(R u91 Z970 91),Z5586,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1657 u80 80),(R (R Z6866 u108 108) u118 118),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2940 121),(R (R Z7525 u98 98) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5113,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,Z5825,Z1170,Z1170⟩,⟨Z2224,(R (R Z7028 u70 70) u118 118),Z2224,Z2224⟩,Z3252⟩,⟨⟨Z501,Z5318,Z501,Z501⟩,⟨(R u91 Z1381 91),(R Z6142 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2541,(R Z7231 u108 108),Z2541,Z2541⟩,Z3449⟩,⟨⟨Z737,Z5455,Z737,Z737⟩,⟨Z1535,(R (R Z6560 u98 98) u118 118),Z1535,Z1535⟩,⟨(R u37 Z2710 37),(R (R (R Z7444 u16 16) u80 80) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3749⟩,⟨⟨Z1010,Z5700,Z1010,Z1010⟩,⟨Z1789,(R Z6923 u70 70),Z1789,Z1789⟩,⟨(R u121 Z2975 121),(R (R Z7593 u85 85) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4957⟩⟩,⟨⟨⟨Z183,(R Z5144 u120 120),Z183,Z183⟩,⟨(R u8 Z1204 8),Z5855,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2244,(R (R Z7077 u16 16) u80 80),Z2244,Z2244⟩,Z3273⟩,⟨⟨(R u91 Z555 91),Z5357,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R (R Z6301 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2594,(R (R Z7305 u16 16) u80 80),Z2594,Z2594⟩,Z3540⟩,⟨⟨(R u65 Z866 65),Z5479,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,Z6674,Z1551,Z1551⟩,⟨Z2824,(R (R (R Z7470 u16 16) u80 80) u108 108),Z2824,Z2824⟩,Z3818⟩,⟨⟨Z1031,Z5736,Z1031,Z1031⟩,⟨Z1832,(R (R Z6946 u70 70) u85 85),Z1832,Z1832⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7682 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5079,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z5780,Z1098,Z1098⟩,⟨(R u37 Z1973 37),(R Z6971 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3132 121),(R (R Z7784 u110 110) u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z5179 u120 120),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6038 u70 70),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2382,Z7140,Z2382,Z2382⟩,(R Z3314 u120 120)⟩,⟨⟨Z639,(R Z5399 u120 120),Z639,Z639⟩,⟨Z1496,(R (R Z6336 u16 16) u80 80),Z1496,Z1496⟩,⟨Z2653,(R (R (R (R Z7413 u16 16) u80 80) u85 85) u98 98),Z2653,Z2653⟩,Z3620⟩,⟨⟨Z930,(R Z5505 u120 120),Z930,Z930⟩,⟨(R Z1630 u16 16),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u57 Z2917 57),(R (R Z7491 u85 85) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5098 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,Z5805,Z1115,Z1115⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z7002 u70 70) u108 108),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z455,Z5213,Z455,Z455⟩,⟨Z1349,(R Z6084 u70 70),Z1349,Z1349⟩,⟨Z2438,(R (R Z7190 u16 16) u80 80),Z2438,Z2438⟩,Z3384⟩,⟨⟨Z680,Z5429,Z680,Z680⟩,⟨Z1514,(R Z6468 u108 108),Z1514,Z1514⟩,⟨Z2676,(R (R (R Z7431 u16 16) u80 80) u118 118),Z2676,Z2676⟩,Z3668⟩,⟨⟨(R u91 Z979 91),Z5661,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6902 u16 16) u70 70) u80 80),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2944 121),(R Z7536 u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5118,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R Z5834 u120 120),Z1182,Z1182⟩,⟨Z2230,(R Z7036 u70 70),Z2230,Z2230⟩,Z3260⟩,⟨⟨Z509,(R Z5323 u120 120),Z509,Z509⟩,⟨(R u91 Z1385 91),(R Z6196 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2557,(R (R Z7275 u108 108) u118 118),Z2557,Z2557⟩,Z3496⟩,⟨⟨Z764,Z5462,Z764,Z764⟩,⟨Z1539,(R Z6580 u110 110),Z1539,Z1539⟩,⟨Z2766,(R (R (R Z7449 u16 16) u80 80) u98 98),Z2766,Z2766⟩,Z3754⟩,⟨⟨Z1015,Z5708,Z1015,Z1015⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R (R Z6933 u16 16) u70 70) u80 80) u85 85),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2979 121),(R (R (R Z7615 u85 85) u108 108) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4962 u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5153 u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1210,Z5860,Z1210,Z1210⟩,⟨(R u37 Z2281 37),(R (R Z7081 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3277⟩,⟨⟨Z565,Z5361,Z565,Z565⟩,⟨(R u91 Z1424 91),(R (R Z6306 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2616,(R (R Z7355 u98 98) u108 108),Z2616,Z2616⟩,Z3566⟩,⟨⟨Z896,Z5485,Z896,Z896⟩,⟨(R u27 Z1565 27),(R Z6704 u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2850,(R (R (R Z7474 u16 16) u80 80) u110 110),Z2850,Z2850⟩,Z3824⟩,⟨⟨Z1035,(R Z5749 u120 120),Z1035,Z1035⟩,⟨(R u104 Z1850 104),(R (R Z6952 u70 70) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z3069,(R Z7737 u98 98),Z3069,Z3069⟩,(R Z5032 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5043 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1040,Z5754,Z1040,Z1040⟩,⟨(R u37 Z1879 37),(R Z6958 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z3093,(R (R Z7750 u98 98) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5159,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1218 8),Z5866,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2332,(R Z7092 u118 118),Z2332,Z2332⟩,Z3282⟩,⟨⟨(R Z612 u80 80),Z5376,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1429 91),(R (R Z6316 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2641,(R (R (R Z7401 u16 16) u80 80) u98 98),Z2641,Z2641⟩,Z3579⟩,⟨⟨Z911,Z5491,Z911,Z911⟩,⟨(R u91 Z1584 91),(R Z6722 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7479 u16 16) u80 80),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5789,Z1103,Z1103⟩,⟨(R u57 Z2076 57),(R Z6978 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3172,(R (R Z7824 u108 108) u118 118),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z359 8),Z5184,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6044 u16 16) u70 70) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2414,(R (R Z7155 u108 108) u118 118),Z2414,Z2414⟩,Z3327⟩,⟨⟨Z647,Z5407,Z647,Z647⟩,⟨Z1503,(R (R Z6342 u16 16) u80 80),Z1503,Z1503⟩,⟨Z2658,(R (R (R Z7419 u16 16) u80 80) u85 85),Z2658,Z2658⟩,Z3639⟩,⟨⟨Z935,Z5542,Z935,Z935⟩,⟨Z1643,(R (R Z6791 u16 16) u80 80),Z1643,Z1643⟩,⟨(R u121 Z2933 121),(R Z7500 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5105,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z5812 u120 120),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z2175,(R (R (R Z7016 u70 70) u108 108) u110 110),Z2175,Z2175⟩,Z3233⟩,⟨⟨Z485,(R Z5281 u120 120),Z485,Z485⟩,⟨Z1356,(R Z6094 u70 70),Z1356,Z1356⟩,⟨Z2488,(R (R (R Z7196 u16 16) u80 80) u110 110),Z2488,Z2488⟩,Z3417⟩,⟨⟨Z691,Z5443,Z691,Z691⟩,⟨Z1519,(R (R Z6544 u98 98) u108 108),Z1519,Z1519⟩,⟨(R Z2694 u120 120),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3726⟩,⟨⟨Z992,(R Z5676 u120 120),Z992,Z992⟩,⟨Z1736,(R (R Z6911 u70 70) u110 110),Z1736,Z1736⟩,⟨(R u57 Z2950 57),(R Z7565 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4937⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5132,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1195 u85 85),(R Z5848 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2236,(R (R (R Z7069 u16 16) u80 80) u85 85),Z2236,Z2236⟩,Z3266⟩,⟨⟨(R u27 Z531 27),Z5331,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),(R (R Z6236 u16 16) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2582,(R (R Z7296 u16 16) u80 80),Z2582,Z2582⟩,Z3519⟩,⟨⟨(R Z773 u80 80),Z5471,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1544,(R Z6638 u108 108),Z1544,Z1544⟩,⟨(R Z2777 u38 38),(R (R (R Z7455 u16 16) u80 80) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3789⟩,⟨⟨Z1022,Z5718,Z1022,Z1022⟩,⟨Z1818,(R (R (R (R Z6939 u16 16) u70 70) u80 80) u108 108),Z1818,Z1818⟩,⟨Z2999,(R Z7653 u108 108),Z2999,Z2999⟩,Z5003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5063,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,Z5760,Z1065,Z1065⟩,⟨(R u37 Z1883 37),(R (R Z6962 u70 70) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z3101 u108 108),(R (R (R Z7756 u98 98) u110 110) u118 118),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z300,Z5163,Z300,Z300⟩,⟨Z1228,(R Z5871 u120 120),Z1228,Z1228⟩,⟨Z2345,Z7113,Z2345,Z2345⟩,Z3296⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5384,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1456,(R (R (R Z6327 u16 16) u80 80) u110 110),Z1456,Z1456⟩,⟨Z2646,(R (R Z7406 u16 16) u80 80),Z2646,Z2646⟩,Z3595⟩,⟨⟨Z918,Z5496,Z918,Z918⟩,⟨(R u91 Z1591 91),(R (R Z6764 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2864,(R (R Z7484 u16 16) u80 80),Z2864,Z2864⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5090,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5795,Z1108,Z1108⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z6994 u70 70) u98 98) u108 108),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3178,(R Z7839 u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u1 Z408 1),(R Z5189 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R Z6060 u70 70),Z1321,Z1321⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7164 u118 118),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3372⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5411,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1507,(R Z6352 u85 85),Z1507,Z1507⟩,⟨Z2662,(R (R Z7423 u16 16) u80 80),Z2662,Z2662⟩,Z3645⟩,⟨⟨(R u27 Z954 27),Z5579,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,(R Z6849 u108 108),Z1654,Z1654⟩,⟨(R u121 Z2937 121),(R Z7509 u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5110,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z5816,Z1158,Z1158⟩,⟨(R Z2219 u108 108),(R (R Z7025 u70 70) u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3246⟩,⟨⟨Z497,Z5312,Z497,Z497⟩,⟨(R u91 Z1378 91),(R (R Z6110 u16 16) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2523 121),(R (R Z7200 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3445⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z5451,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1528,(R Z6554 u98 98),Z1528,Z1528⟩,⟨(R Z2698 u120 120),(R (R (R Z7441 u16 16) u80 80) u118 118),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3745⟩,⟨⟨Z1004,Z5693,Z1004,Z1004⟩,⟨Z1786,(R Z6920 u70 70),Z1786,Z1786⟩,⟨(R u57 Z2954 57),(R Z7576 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4947⟩⟩,⟨⟨⟨Z176,Z5136,Z176,Z176⟩,⟨(R Z1200 u85 85),Z5852,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2241,(R (R Z7073 u16 16) u80 80),Z2241,Z2241⟩,Z3270⟩,⟨⟨(R u91 Z548 91),Z5338,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),(R (R (R Z6297 u16 16) u80 80) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2591 u98 98),(R (R (R Z7301 u16 16) u80 80) u110 110),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3525⟩,⟨⟨(R u1 Z842 1),Z5476,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1548,(R Z6660 u110 110),Z1548,Z1548⟩,⟨Z2811,(R (R Z7459 u16 16) u80 80),Z2811,Z2811⟩,Z3814⟩,⟨⟨Z1028,Z5724,Z1028,Z1028⟩,⟨Z1826,(R (R (R (R Z6943 u16 16) u70 70) u80 80) u118 118),Z1826,Z1826⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7673 u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5074,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R Z5775 u120 120),Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R (R Z6967 u70 70) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3111 57),(R Z7765 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z326,Z5176,Z326,Z326⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5970 u16 16) u80 80),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2353 u38 38),(R Z7133 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3309⟩,⟨⟨Z624,Z5388,Z624,Z624⟩,⟨Z1483,(R (R Z6333 u16 16) u80 80),Z1483,Z1483⟩,⟨Z2650,(R (R Z7410 u16 16) u80 80),Z2650,Z2650⟩,Z3603⟩,⟨⟨Z926,Z5501,Z926,Z926⟩,⟨(R u91 Z1598 91),(R (R Z6782 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2874,(R (R Z7488 u16 16) u80 80),Z2874,Z2874⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5095,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,Z5801,Z1112,Z1112⟩,⟨Z2132,(R (R (R Z6998 u70 70) u98 98) u118 118),Z2132,Z2132⟩,Z3188⟩,⟨⟨(R u65 Z441 65),Z5193,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R Z6068 u70 70),Z1344,Z1344⟩,⟨(R (R Z2434 u103 103) u109 109),Z7176,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3378⟩,⟨⟨Z676,Z5422,Z676,Z676⟩,⟨Z1511,(R (R Z6412 u85 85) u98 98),Z1511,Z1511⟩,⟨Z2666,(R (R (R Z7428 u16 16) u80 80) u110 110),Z2666,Z2666⟩,Z3663⟩,⟨⟨(R u91 Z971 91),Z5587,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u80 80),(R (R (R Z6886 u16 16) u70 70) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2941 121),(R Z7527 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5114,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1173,(R Z5828 u120 120),Z1173,Z1173⟩,⟨Z2226,(R (R Z7031 u70 70) u118 118),Z2226,Z2226⟩,Z3257⟩,⟨⟨Z506,Z5320,Z506,Z506⟩,⟨(R u91 Z1382 91),(R (R Z6174 u16 16) u80 80),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2547,(R Z7232 u110 110),Z2547,Z2547⟩,Z3465⟩,⟨⟨Z739,Z5457,Z739,Z739⟩,⟨Z1536,(R Z6564 u98 98),Z1536,Z1536⟩,⟨(R u37 Z2716 37),(R (R (R (R Z7446 u16 16) u80 80) u98 98) u108 108),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3750⟩,⟨⟨Z1011,(R Z5703 u120 120),Z1011,Z1011⟩,⟨Z1799,(R Z6927 u70 70),Z1799,Z1799⟩,⟨(R u121 Z2976 121),(R (R (R Z7594 u85 85) u98 98) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4958⟩⟩,⟨⟨⟨Z187,Z5148,Z187,Z187⟩,⟨Z1205,Z5856,Z1205,Z1205⟩,⟨Z2245,(R (R Z7078 u16 16) u80 80),Z2245,Z2245⟩,Z3274⟩,⟨⟨(R u91 Z557 91),Z5358,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R (R Z6302 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2600,(R Z7336 u108 108),Z2600,Z2600⟩,Z3546⟩,⟨⟨(R u65 Z872 65),Z5480,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1552,(R Z6680 u118 118),Z1552,Z1552⟩,⟨Z2827,(R (R (R (R Z7471 u16 16) u80 80) u108 108) u118 118),Z2827,Z2827⟩,Z3820⟩,⟨⟨Z1032,Z5737,Z1032,Z1032⟩,⟨Z1833,(R Z6947 u70 70),Z1833,Z1833⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7691 u98 98) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z5025 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,(R Z5783 u120 120),Z1099,Z1099⟩,⟨(R u37 Z1974 37),(R Z6973 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3138 121),(R Z7788 u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5180,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6040 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2401,Z7141,Z2401,Z2401⟩,(R Z3315 u120 120)⟩,⟨⟨Z640,Z5403,Z640,Z640⟩,⟨(R Z1499 u85 85),(R (R (R Z6337 u16 16) u80 80) u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2654,(R (R (R Z7414 u16 16) u80 80) u85 85),Z2654,Z2654⟩,Z3632⟩,⟨⟨Z931,Z5506,Z931,Z931⟩,⟨(R Z1632 u16 16),(R (R (R Z6787 u16 16) u80 80) u110 110),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u57 Z2929 57),(R Z7492 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5099,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1132,(R Z5807 u120 120),Z1132,Z1132⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R Z7003 u70 70) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z459,(R Z5218 u120 120),Z459,Z459⟩,⟨Z1350,(R Z6086 u70 70),Z1350,Z1350⟩,⟨Z2441,(R (R Z7191 u16 16) u80 80),Z2441,Z2441⟩,Z3393⟩,⟨⟨Z681,Z5431,Z681,Z681⟩,⟨Z1515,Z6476,Z1515,Z1515⟩,⟨Z2681,(R (R Z7432 u16 16) u80 80),Z2681,Z2681⟩,Z3670⟩,⟨⟨(R u91 Z980 91),Z5663,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,(R Z6905 u70 70),Z1726,Z1726⟩,⟨(R u121 Z2945 121),(R (R Z7546 u108 108) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5125,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,Z5837,Z1183,Z1183⟩,⟨Z2231,(R (R Z7038 u16 16) u80 80),Z2231,Z2231⟩,Z3262⟩,⟨⟨Z510,Z5324,Z510,Z510⟩,⟨(R u91 Z1387 91),(R Z6206 u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2558,(R (R Z7280 u110 110) u118 118),Z2558,Z2558⟩,Z3508⟩,⟨⟨Z765,Z5463,Z765,Z765⟩,⟨Z1540,Z6586,Z1540,Z1540⟩,⟨Z2768,(R (R (R (R Z7450 u16 16) u80 80) u98 98) u118 118),Z2768,Z2768⟩,Z3756⟩,⟨⟨Z1016,Z5711,Z1016,Z1016⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z6934 u16 16) u70 70) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2980 121),(R (R Z7619 u85 85) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4963⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5154,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1211 8),Z5861,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z2284 37),(R Z7085 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3278⟩,⟨⟨Z580,Z5364,Z580,Z580⟩,⟨(R u91 Z1425 91),(R (R Z6308 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2619,(R Z7358 u98 98),Z2619,Z2619⟩,Z3568⟩,⟨⟨Z906,Z5486,Z906,Z906⟩,⟨(R u27 Z1566 27),(R Z6706 u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z7475 u16 16) u80 80) u110 110),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,Z3825⟩,⟨⟨Z1036,Z5750,Z1036,Z1036⟩,⟨(R u104 Z1851 104),(R (R Z6953 u70 70) u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3073,(R (R Z7738 u98 98) u118 118),Z3073,Z3073⟩,Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5047 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1041,Z5755,Z1041,Z1041⟩,⟨(R u37 Z1880 37),(R (R Z6959 u70 70) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3096,(R (R (R Z7751 u98 98) u108 108) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z5160,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u8 Z1220 8),Z5868,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2339,(R Z7095 u85 85),Z2339,Z2339⟩,Z3283⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5377,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1430 91),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2642,(R (R Z7402 u16 16) u80 80),Z2642,Z2642⟩,Z3589⟩,⟨⟨Z913,Z5493,Z913,Z913⟩,⟨(R u91 Z1585 91),(R (R Z6724 u70 70) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2860,(R (R (R Z7480 u16 16) u80 80) u118 118),Z2860,Z2860⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5087,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,Z5790,Z1104,Z1104⟩,⟨Z2086,(R (R Z6979 u70 70) u118 118),Z2086,Z2086⟩,⟨Z3173,(R Z7829 u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u8 Z365 8),Z5185,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6046 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2415,(R Z7156 u108 108),Z2415,Z2415⟩,Z3341⟩,⟨⟨Z656,(R Z5408 u120 120),Z656,Z656⟩,⟨Z1504,(R (R Z6344 u16 16) u80 80),Z1504,Z1504⟩,⟨Z2659,(R (R (R (R Z7420 u16 16) u80 80) u85 85) u118 118),Z2659,Z2659⟩,Z3641⟩,⟨⟨Z936,(R Z5555 u120 120),Z936,Z936⟩,⟨Z1647,(R (R Z6792 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u121 Z2934 121),(R Z7505 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5106,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5813 u120 120),Z1148,Z1148⟩,⟨Z2193,(R (R Z7018 u70 70) u108 108),Z2193,Z2193⟩,Z3234⟩,⟨⟨Z486,Z5283,Z486,Z486⟩,⟨Z1357,(R Z6096 u70 70),Z1357,Z1357⟩,⟨(R u57 Z2490 57),(R (R Z7197 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨Z703,Z5445,Z703,Z703⟩,⟨Z1520,(R (R Z6546 u98 98) u110 110),Z1520,Z1520⟩,⟨(R Z2695 u120 120),(R (R (R Z7438 u16 16) u80 80) u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3729⟩,⟨⟨Z1001,Z5677,Z1001,Z1001⟩,⟨(R Z1737 u38 38),(R Z6912 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2951 57),(R Z7567 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4941⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5133,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1196 u85 85),(R Z5849 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2237,(R (R Z7070 u16 16) u80 80),Z2237,Z2237⟩,Z3267⟩,⟨⟨(R u91 Z541 91),Z5333,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),(R Z6256 u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R (R Z7297 u16 16) u80 80) u98 98),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3521⟩,⟨⟨(R Z775 u80 80),Z5472,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1545,(R (R Z6642 u108 108) u118 118),Z1545,Z1545⟩,⟨(R Z2778 u38 38),(R (R Z7456 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3799⟩,⟨⟨Z1025,Z5719,Z1025,Z1025⟩,⟨Z1820,(R (R (R (R Z6940 u16 16) u70 70) u80 80) u110 110),Z1820,Z1820⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7667 u108 108) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5067,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1066,(R Z5764 u120 120),Z1066,Z1066⟩,⟨(R u37 Z1885 37),(R (R (R Z6964 u70 70) u85 85) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3102 u108 108),(R (R Z7758 u98 98) u110 110),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z306 8),Z5164,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1229,Z5872,Z1229,Z1229⟩,⟨Z2348,(R Z7115 u118 118),Z2348,Z2348⟩,Z3300⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5385,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1469,(R (R (R Z6328 u16 16) u80 80) u110 110),Z1469,Z1469⟩,⟨Z2647,(R (R Z7407 u16 16) u80 80),Z2647,Z2647⟩,Z3596⟩,⟨⟨Z920,Z5497,Z920,Z920⟩,⟨(R u91 Z1592 91),(R (R Z6779 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2866,(R (R Z7485 u16 16) u80 80),Z2866,Z2866⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,Z5796,Z1109,Z1109⟩,⟨Z2117,(R (R (R Z6995 u70 70) u98 98) u110 110),Z2117,Z2117⟩,⟨Z3180,(R (R Z7841 u110 110) u118 118),Z3180,Z3180⟩⟩,⟨⟨(R u1 Z411 1),Z5190,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1327,(R (R Z6062 u70 70) u98 98),Z1327,Z1327⟩,⟨(R (R Z2430 u103 103) u109 109),Z7165,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3373⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5412 u120 120),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1508,(R Z6362 u98 98),Z1508,Z1508⟩,⟨Z2663,(R (R (R Z7424 u16 16) u80 80) u98 98),Z2663,Z2663⟩,Z3647⟩,⟨⟨(R u91 Z964 91),(R Z5582 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1655 u80 80),Z6852,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2938 121),(R Z7519 u118 118),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5111 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1162,Z5820,Z1162,Z1162⟩,⟨(R Z2220 u108 108),(R (R Z7026 u70 70) u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3247⟩,⟨⟨Z498,Z5315,Z498,Z498⟩,⟨(R u91 Z1379 91),(R (R Z6112 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2529 121),(R (R Z7201 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z5452,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1529,(R Z6556 u98 98),Z1529,Z1529⟩,⟨(R Z2699 u120 120),(R (R Z7442 u16 16) u80 80),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3746⟩,⟨⟨Z1005,Z5695,Z1005,Z1005⟩,⟨Z1787,(R Z6921 u70 70),Z1787,Z1787⟩,⟨(R u121 Z2973 121),(R (R Z7585 u85 85) u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4948 u120 120)⟩⟩,⟨⟨⟨Z177,Z5137,Z177,Z177⟩,⟨Z1201,(R Z5853 u120 120),Z1201,Z1201⟩,⟨Z2242,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2242,Z2242⟩,Z3271⟩,⟨⟨(R u91 Z550 91),Z5339,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R (R (R Z6298 u16 16) u80 80) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7303 u16 16) u80 80),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3536⟩,⟨⟨(R u1 Z849 1),(R Z5477 u120 120),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1549,(R (R Z6662 u110 110) u118 118),Z1549,Z1549⟩,⟨Z2813,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u110 110),Z2813,Z2813⟩,Z3816⟩,⟨⟨Z1029,(R Z5734 u120 120),Z1029,Z1029⟩,⟨Z1827,(R (R (R Z6944 u16 16) u70 70) u80 80),Z1827,Z1827⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7675 u110 110) u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5076,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,Z5776,Z1096,Z1096⟩,⟨(R u37 Z1971 37),(R (R (R Z6968 u70 70) u85 85) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3112 57),(R (R Z7767 u98 98) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z343,Z5177,Z343,Z343⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5971 u16 16) u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),(R (R Z7134 u98 98) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3311 u120 120)⟩,⟨⟨Z625,Z5389,Z625,Z625⟩,⟨(R Z1494 u85 85),(R (R Z6334 u16 16) u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2651,(R (R (R Z7411 u16 16) u80 80) u85 85),Z2651,Z2651⟩,Z3613⟩,⟨⟨Z927,(R Z5503 u120 120),Z927,Z927⟩,⟨Z1606,(R (R (R Z6783 u16 16) u80 80) u98 98),Z1606,Z1606⟩,⟨Z2881,(R Z7489 u85 85),Z2881,Z2881⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5096,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R Z5803 u120 120),Z1113,Z1113⟩,⟨Z2135,(R (R Z6999 u70 70) u98 98),Z2135,Z2135⟩,Z3197⟩,⟨⟨(R u65 Z443 65),Z5194,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1345,(R (R Z6074 u70 70) u108 108),Z1345,Z1345⟩,⟨Z2435,(R (R Z7188 u16 16) u80 80),Z2435,Z2435⟩,Z3380⟩,⟨⟨Z678,Z5424,Z678,Z678⟩,⟨Z1512,(R (R Z6440 u85 85) u118 118),Z1512,Z1512⟩,⟨Z2667,(R (R Z7429 u16 16) u80 80),Z2667,Z2667⟩,Z3665⟩,⟨⟨(R u91 Z973 91),Z5596,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6895 u70 70) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2942 121),(R (R Z7528 u98 98) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5115,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,Z5829,Z1180,Z1180⟩,⟨Z2227,(R Z7033 u70 70),Z2227,Z2227⟩,Z3258⟩,⟨⟨Z507,Z5321,Z507,Z507⟩,⟨(R u91 Z1383 91),(R (R Z6176 u16 16) u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2553,Z7233,Z2553,Z2553⟩,Z3491⟩,⟨⟨(R Z747 u16 16),(R Z5460 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1537,(R Z6568 u98 98),Z1537,Z1537⟩,⟨Z2755,(R (R (R (R Z7447 u16 16) u80 80) u98 98) u110 110),Z2755,Z2755⟩,Z3752⟩,⟨⟨Z1012,Z5705,Z1012,Z1012⟩,⟨Z1801,(R Z6931 u70 70),Z1801,Z1801⟩,⟨(R u121 Z2977 121),(R (R (R Z7612 u85 85) u108 108) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4959⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5151,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1207 8),(R Z5857 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2249,(R (R (R Z7079 u16 16) u80 80) u118 118),Z2249,Z2249⟩,Z3275⟩,⟨⟨(R u91 Z558 91),(R Z5359 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R (R Z6303 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2606,(R Z7337 u110 110),Z2606,Z2606⟩,Z3563⟩,⟨⟨(R Z878 u85 85),Z5483,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1553,(R Z6690 u118 118),Z1553,Z1553⟩,⟨Z2829,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2829,Z2829⟩,Z3821⟩,⟨⟨Z1033,(R Z5747 u120 120),Z1033,Z1033⟩,⟨Z1834,(R Z6948 u70 70),Z1834,Z1834⟩,⟨Z3052,(R Z7696 u98 98),Z3052,Z3052⟩,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5784 u120 120),Z1100,Z1100⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z6975 u70 70) u108 108),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u121 Z3144 121),Z7793,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5181,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6041 u16 16) u70 70) u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2403,(R Z7142 u118 118),Z2403,Z2403⟩,(R Z3316 u120 120)⟩,⟨⟨Z642,(R Z5404 u120 120),Z642,Z642⟩,⟨Z1500,(R (R (R Z6338 u16 16) u80 80) u118 118),Z1500,Z1500⟩,⟨Z2655,(R (R (R (R Z7416 u16 16) u80 80) u85 85) u108 108),Z2655,Z2655⟩,Z3633⟩,⟨⟨Z932,Z5507,Z932,Z932⟩,⟨Z1634,(R (R Z6788 u16 16) u80 80),Z1634,Z1634⟩,⟨(R u121 Z2930 121),(R Z7497 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z5100,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5808,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z7005 u70 70),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z465,Z5219,Z465,Z465⟩,⟨Z1353,(R Z6088 u70 70),Z1353,Z1353⟩,⟨Z2447,(R (R (R Z7192 u16 16) u80 80) u98 98),Z2447,Z2447⟩,Z3394⟩,⟨⟨Z688,Z5432,Z688,Z688⟩,⟨Z1516,(R Z6524 u118 118),Z1516,Z1516⟩,⟨Z2682,(R (R Z7433 u16 16) u80 80),Z2682,Z2682⟩,Z3697⟩,⟨⟨(R u91 Z982 91),Z5670,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1733 u38 38),(R (R Z6907 u70 70) u98 98),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z7549 u108 108) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4915⟩⟩,⟨⟨⟨Z139,Z5127,Z139,Z139⟩,⟨Z1184,(R Z5839 u120 120),Z1184,Z1184⟩,⟨Z2232,(R Z7047 u110 110),Z2232,Z2232⟩,Z3263⟩,⟨⟨Z511,Z5325,Z511,Z511⟩,⟨(R u91 Z1388 91),(R Z6210 u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2560,(R (R Z7293 u16 16) u80 80),Z2560,Z2560⟩,Z3510⟩,⟨⟨Z768,Z5467,Z768,Z768⟩,⟨Z1541,(R Z6590 u118 118),Z1541,Z1541⟩,⟨Z2771,(R (R (R Z7451 u16 16) u80 80) u98 98),Z2771,Z2771⟩,Z3763⟩,⟨⟨Z1018,(R Z5713 u120 120),Z1018,Z1018⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z6935 u16 16) u70 70) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2981 121),(R (R Z7631 u85 85) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4964⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5155,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1213 8),(R Z5863 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2285 37),(R Z7088 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3279⟩,⟨⟨(R Z588 u16 16),Z5365,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1426 91),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2621,(R (R (R Z7398 u16 16) u80 80) u85 85),Z2621,Z2621⟩,Z3572⟩,⟨⟨Z908,Z5487,Z908,Z908⟩,⟨(R u27 Z1571 27),(R Z6708 u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R (R Z7476 u16 16) u80 80) u110 110) u118 118),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,Z3828⟩,⟨⟨Z1037,Z5751,Z1037,Z1037⟩,⟨Z1854,(R Z6954 u70 70),Z1854,Z1854⟩,⟨Z3074,(R Z7740 u98 98),Z3074,Z3074⟩,(R Z5038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5051 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1044,(R Z5757 u120 120),Z1044,Z1044⟩,⟨(R u37 Z1881 37),(R (R Z6960 u70 70) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z3099 u108 108),(R (R Z7752 u98 98) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z261 8),(R Z5161 u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1221 8),(R Z5869 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2341,(R Z7102 u85 85),Z2341,Z2341⟩,Z3284⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5378 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1447,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1447,Z1447⟩,⟨Z2644,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2644,Z2644⟩,Z3591⟩,⟨⟨Z914,Z5494,Z914,Z914⟩,⟨(R u91 Z1586 91),(R (R Z6733 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2861,(R (R Z7482 u16 16) u80 80),Z2861,Z2861⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5088,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5792 u120 120),Z1105,Z1105⟩,⟨(R u121 Z2093 121),(R (R Z6986 u70 70) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3174,(R (R Z7837 u110 110) u118 118),Z3174,Z3174⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z5187 u120 120),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6050 u70 70) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2418,(R Z7159 u110 110),Z2418,Z2418⟩,Z3352⟩,⟨⟨(R Z665 u69 69),Z5409,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1505,(R (R Z6348 u16 16) u80 80),Z1505,Z1505⟩,⟨Z2660,(R (R (R Z7421 u16 16) u80 80) u85 85),Z2660,Z2660⟩,Z3642⟩,⟨⟨(R u27 Z941 27),Z5556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,(R (R Z6841 u98 98) u108 108),Z1650,Z1650⟩,⟨(R u121 Z2935 121),(R Z7506 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5107,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1151,Z5814,Z1151,Z1151⟩,⟨Z2211,(R (R (R Z7019 u70 70) u108 108) u118 118),Z2211,Z2211⟩,Z3239⟩,⟨⟨Z488,Z5305,Z488,Z488⟩,⟨(R u27 Z1363 27),(R Z6098 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u57 Z2499 57),(R (R Z7198 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3433⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z5446,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1524,(R (R Z6548 u98 98) u110 110),Z1524,Z1524⟩,⟨(R Z2696 u120 120),(R (R Z7439 u16 16) u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3739⟩,⟨⟨Z1002,Z5678,Z1002,Z1002⟩,⟨Z1765,(R Z6913 u70 70),Z1765,Z1765⟩,⟨(R u57 Z2952 57),(R (R Z7572 u85 85) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4943⟩⟩,⟨⟨⟨Z165,(R Z5134 u120 120),Z165,Z165⟩,⟨(R Z1197 u85 85),Z5850,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2238,(R (R Z7071 u16 16) u80 80),Z2238,Z2238⟩,Z3268⟩,⟨⟨(R u91 Z544 91),Z5334,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2589 u118 118),(R (R Z7298 u16 16) u80 80),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3522⟩,⟨⟨Z830,Z5473,Z830,Z830⟩,⟨Z1546,(R (R Z6644 u108 108) u118 118),Z1546,Z1546⟩,⟨(R Z2779 u38 38),(R (R Z7457 u16 16) u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3810⟩,⟨⟨Z1026,(R Z5721 u120 120),Z1026,Z1026⟩,⟨Z1821,(R (R (R Z6941 u16 16) u70 70) u80 80),Z1821,Z1821⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7669 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5069 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1067,Z5766,Z1067,Z1067⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6965 u70 70) u85 85) u110 110),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z3103 u108 108),(R Z7759 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u8 Z308 8),Z5172,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1238,(R Z5942 u118 118),Z1238,Z1238⟩,⟨(R Z2350 u38 38),Z7116,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3302⟩,⟨⟨Z618,(R Z5386 u120 120),Z618,Z618⟩,⟨Z1470,(R (R Z6330 u16 16) u80 80),Z1470,Z1470⟩,⟨Z2648,(R (R (R Z7408 u16 16) u80 80) u118 118),Z2648,Z2648⟩,Z3598⟩,⟨⟨Z924,(R Z5499 u120 120),Z924,Z924⟩,⟨(R u91 Z1596 91),(R (R (R Z6780 u16 16) u80 80) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2870,(R (R (R Z7486 u16 16) u80 80) u118 118),Z2870,Z2870⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5092,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R Z5798 u120 120),Z1110,Z1110⟩,⟨Z2128,(R (R Z6996 u70 70) u98 98),Z2128,Z2128⟩,⟨Z3181,(R Z7850 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z434 65),Z5191,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z6064 u70 70) u98 98),Z1329,Z1329⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7167 u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3375⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5413 u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1509,(R Z6364 u98 98),Z1509,Z1509⟩,⟨Z2664,(R (R Z7425 u16 16) u80 80),Z2664,Z2664⟩,Z3649⟩,⟨⟨(R u91 Z967 91),Z5584,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u80 80),(R Z6865 u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2939 121),(R (R Z7524 u98 98) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5112,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,Z5822,Z1164,Z1164⟩,⟨(R Z2221 u108 108),(R Z7027 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3251⟩,⟨⟨Z499,Z5317,Z499,Z499⟩,⟨(R u91 Z1380 91),(R Z6130 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7205 u98 98),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3447⟩,⟨⟨Z724,Z5453,Z724,Z724⟩,⟨Z1534,(R (R Z6558 u98 98) u118 118),Z1534,Z1534⟩,⟨(R u37 Z2703 37),(R (R Z7443 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3747⟩,⟨⟨Z1008,(R Z5698 u120 120),Z1008,Z1008⟩,⟨Z1788,(R (R Z6922 u70 70) u98 98),Z1788,Z1788⟩,⟨(R u121 Z2974 121),(R (R (R Z7590 u85 85) u98 98) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4956⟩⟩,⟨⟨⟨Z181,Z5139,Z181,Z181⟩,⟨Z1202,Z5854,Z1202,Z1202⟩,⟨Z2243,(R (R (R Z7076 u16 16) u80 80) u110 110),Z2243,Z2243⟩,Z3272⟩,⟨⟨(R u91 Z554 91),Z5354,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R (R (R Z6300 u16 16) u80 80) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R (R Z7304 u16 16) u80 80) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3538⟩,⟨⟨(R u65 Z859 65),Z5478,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,(R (R Z6664 u110 110) u118 118),Z1550,Z1550⟩,⟨Z2815,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2815,Z2815⟩,Z3817⟩,⟨⟨Z1030,Z5735,Z1030,Z1030⟩,⟨Z1828,(R (R (R Z6945 u16 16) u70 70) u80 80),Z1828,Z1828⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7679 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5077,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1097,(R Z5779 u120 120),Z1097,Z1097⟩,⟨(R u37 Z1972 37),(R (R Z6970 u70 70) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z3118 57),(R Z7778 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5178,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5972 u16 16) u80 80),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2355 u38 38),(R Z7138 u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3312 u120 120)⟩,⟨⟨Z628,Z5392,Z628,Z628⟩,⟨(R Z1495 u85 85),(R (R Z6335 u16 16) u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2652,(R (R (R Z7412 u16 16) u80 80) u85 85),Z2652,Z2652⟩,Z3617⟩,⟨⟨Z929,(R Z5504 u120 120),Z929,Z929⟩,⟨Z1621,(R (R Z6784 u16 16) u80 80),Z1621,Z1621⟩,⟨(R Z2884 u40 40),(R Z7490 u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5097,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5804,Z1114,Z1114⟩,⟨Z2140,(R (R Z7000 u70 70) u98 98),Z2140,Z2140⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u65 Z450 65),Z5205,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1347,(R (R Z6080 u70 70) u110 110),Z1347,Z1347⟩,⟨Z2436,(R (R (R Z7189 u16 16) u80 80) u85 85),Z2436,Z2436⟩,Z3382⟩,⟨⟨Z679,Z5428,Z679,Z679⟩,⟨Z1513,(R Z6448 u85 85),Z1513,Z1513⟩,⟨Z2670,(R (R Z7430 u16 16) u80 80),Z2670,Z2670⟩,Z3666⟩,⟨⟨(R u91 Z977 91),Z5606,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6897 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2943 121),(R Z7530 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4671⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z5832 u120 120),Z1181,Z1181⟩,⟨Z2229,(R (R Z7035 u70 70) u118 118),Z2229,Z2229⟩,Z3259⟩,⟨⟨Z508,Z5322,Z508,Z508⟩,⟨(R u91 Z1384 91),(R Z6194 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2554,(R Z7262 u118 118),Z2554,Z2554⟩,Z3495⟩,⟨⟨Z761,Z5461,Z761,Z761⟩,⟨Z1538,(R Z6576 u108 108),Z1538,Z1538⟩,⟨Z2764,(R (R (R Z7448 u16 16) u80 80) u98 98),Z2764,Z2764⟩,Z3753⟩,⟨⟨Z1014,Z5707,Z1014,Z1014⟩,⟨Z1811,(R (R (R Z6932 u16 16) u70 70) u80 80),Z1811,Z1811⟩,⟨(R u121 Z2978 121),(R (R Z7613 u85 85) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4960⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5152,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1208,(R Z5858 u120 120),Z1208,Z1208⟩,⟨(R u37 Z2278 37),(R (R Z7080 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3276⟩,⟨⟨Z560,Z5360,Z560,Z560⟩,⟨(R u91 Z1423 91),(R (R Z6304 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2613,Z7338,Z2613,Z2613⟩,Z3564⟩,⟨⟨Z883,(R Z5484 u120 120),Z883,Z883⟩,⟨(R u27 Z1564 27),(R Z6702 u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2830,(R (R (R Z7473 u16 16) u80 80) u108 108),Z2830,Z2830⟩,Z3823⟩,⟨⟨Z1034,(R Z5748 u120 120),Z1034,Z1034⟩,⟨Z1838,(R (R Z6949 u70 70) u98 98),Z1838,Z1838⟩,⟨Z3064,(R (R Z7734 u98 98) u108 108),Z3064,Z3064⟩,Z5029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5084 u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1101,Z5786,Z1101,Z1101⟩,⟨(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R Z6976 u70 70) u110 110),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120)⟩,⟨Z3158,(R Z7795 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u8 Z354 8),Z5182,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6042 u16 16) u70 70) u80 80),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2404,(R (R Z7152 u108 108) u110 110),Z2404,Z2404⟩,Z3317⟩,⟨⟨Z643,Z5405,Z643,Z643⟩,⟨Z1501,(R (R (R Z6339 u16 16) u80 80) u118 118),Z1501,Z1501⟩,⟨Z2656,(R (R (R (R Z7417 u16 16) u80 80) u85 85) u110 110),Z2656,Z2656⟩,Z3635⟩,⟨⟨Z933,Z5508,Z933,Z933⟩,⟨Z1636,(R (R Z6789 u16 16) u80 80),Z1636,Z1636⟩,⟨(R u121 Z2931 121),(R (R Z7498 u85 85) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩,⟨⟨⟨Z88,Z5101,Z88,Z88⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5809,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2170,(R (R Z7006 u70 70) u118 118),Z2170,Z2170⟩,Z3211⟩,⟨⟨Z471,Z5233,Z471,Z471⟩,⟨Z1354,(R (R Z6090 u70 70) u118 118),Z1354,Z1354⟩,⟨(R u104 Z2469 104),(R (R Z7193 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3395⟩,⟨⟨Z689,Z5441,Z689,Z689⟩,⟨Z1517,(R Z6534 u98 98),Z1517,Z1517⟩,⟨Z2687,(R (R (R Z7434 u16 16) u80 80) u98 98),Z2687,Z2687⟩,Z3708⟩,⟨⟨Z985,Z5672,Z985,Z985⟩,⟨(R Z1734 u38 38),(R Z6908 u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z7554 u110 110) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4917 u120 120)⟩⟩,⟨⟨⟨Z141,Z5128,Z141,Z141⟩,⟨Z1193,Z5841,Z1193,Z1193⟩,⟨Z2233,(R (R Z7053 u16 16) u80 80),Z2233,Z2233⟩,Z3264⟩,⟨⟨(R u27 Z522 27),Z5326,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),(R Z6224 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2563,(R (R (R Z7294 u16 16) u80 80) u85 85),Z2563,Z2563⟩,Z3512⟩,⟨⟨Z770,(R Z5469 u120 120),Z770,Z770⟩,⟨Z1542,(R Z6592 u118 118),Z1542,Z1542⟩,⟨(R Z2774 u38 38),(R (R (R Z7452 u16 16) u80 80) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3776⟩,⟨⟨Z1019,Z5716,Z1019,Z1019⟩,⟨(R Z1815 u97 97),(R (R (R (R Z6936 u16 16) u70 70) u80 80) u98 98),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2982 121),(R Z7640 u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4965⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5157,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1214,(R Z5864 u120 120),Z1214,Z1214⟩,⟨(R u37 Z2291 37),Z7090,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3280⟩,⟨⟨Z593,Z5370,Z593,Z593⟩,⟨(R u91 Z1427 91),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2626,(R (R Z7399 u16 16) u80 80),Z2626,Z2626⟩,Z3574⟩,⟨⟨Z909,Z5488,Z909,Z909⟩,⟨(R u27 Z1572 27),(R (R (R Z6716 u16 16) u70 70) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z7477 u16 16) u80 80) u110 110),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,Z3829⟩,⟨⟨Z1038,Z5752,Z1038,Z1038⟩,⟨(R u104 Z1863 104),(R Z6955 u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3075,(R (R (R Z7748 u98 98) u108 108) u110 110),Z3075,Z3075⟩,Z5039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23975 ok23975)
