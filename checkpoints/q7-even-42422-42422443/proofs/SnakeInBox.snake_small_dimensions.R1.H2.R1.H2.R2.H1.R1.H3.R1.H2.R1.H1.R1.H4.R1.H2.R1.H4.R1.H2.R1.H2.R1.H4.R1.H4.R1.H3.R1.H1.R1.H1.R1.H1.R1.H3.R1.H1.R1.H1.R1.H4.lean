import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371954881531346681884) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 8707908114877520871436) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332555817045) (lf 7674737337554715590692) (lf 53332555817045) (lf 53332555817045)) (lf 1153061709118423230)) (node (node (lf 1206988891270258698) (lf 1035945575461994582) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 104465954029718) (lf 8707800029585975410702) (lf 104465954029718) (lf 104465954029718)) (node (lf 15369789603) (lf 8707746005082144538672) (lf 15369789603) (lf 15369789603)) (lf 3506479)) (node (node (lf 121506572230797) (lf 107761266884616) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 2097280) (lf 17114341567) (lf 17114341567)) (node (lf 7315742819) (lf 9445777921807710224476) (lf 7315742819) (lf 7315742819)) (lf 3375473)) (node (node (lf 88255274414894044026257412) (lf 120955675049996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 8560136011600552755226) (lf 128106595131529) (lf 128106595131529)) (lf 16712114389) (lf 123157382692916))) (node (node (node (lf 872488965) (lf 9150539916047970631720) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 122055320911886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123160135106716) (lf 108863462883376) (lf 123160135106716) (lf 123160135106716)) (lf 8658034753)) (node (node (lf 14161240211) (lf 5239505895649074839560) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 90170288537626) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 8781695110963702595632) (lf 130307766132901) (lf 130307766132901)) (lf 3440961)) (node (node (lf 52228882915343) (lf 8781442887394336833544) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228420168508112928) (lf 127555966140476) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1957999) (lf 3359103)) (node (node (lf 8412526040113556504708) (lf 6493992581253686394892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630351) (lf 103364830920736) (lf 1630351) (lf 1630351)) (lf 140754200461496) (lf 15034024032))) (node (node (node (lf 2617368583) (lf 954873083842953262) (lf 2617368583) (lf 2617368583)) (node (lf 3288719405) (lf 8191093037137563779086) (lf 3288719405) (lf 3288719405)) (node (lf 53332690051153) (lf 122058944790596) (lf 53332690051153) (lf 53332690051153)) (lf 3227913)) (node (node (lf 101715631349897) (lf 8117206978352254140424) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064438813) (lf 103364830920736) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029808365639) (lf 8560280149878373056580) (lf 61029808365639) (lf 61029808365639)) (lf 3260747)) (node (node (lf 35736342749213) (lf 8191345235418162102280) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 129755660517446) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449944113) (lf 136350046027806)) (node (node (lf 31338833158153) (lf 140746884644876) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510330785989) (lf 8707863089876363362336) (lf 121510330785989) (lf 121510330785989)) (lf 68727329235005) (lf 138553766936676))) (node (node (node (lf 1188972293469052932) (lf 9150539925943575281722) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11363716799950966136868) (lf 8117360104038119899150) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 141302345490653) (lf 127558113624156) (lf 141302345490653) (lf 141302345490653)) (lf 3195163)) (node (node (lf 1286173) (lf 127552476479496) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 120957285662756) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 8707863110767084290118) (lf 66527500754985) (lf 66527500754985)) (lf 3162463)) (node (node (lf 864779649745649816) (lf 7305550241306580729868) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125358554259588) (lf 140752387571806) (lf 125358554259588) (lf 125358554259588)) (lf 2056437) (lf 116559775957036)) (node (node (lf 128104447385737) (lf 8560181039900245147660) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167513) (lf 140748495257636) (lf 5839167513) (lf 5839167513)) (lf 9445872513900345131228) (lf 9150548914451132366872)))) (node (node (node (node (lf 286727) (lf 8264898036627138740254) (lf 286727) (lf 286727)) (node (lf 97318390243469) (lf 9445795892225754628108) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725987057693) (lf 8560226089090658467876) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841401)) (node (node (lf 11543879812) (lf 1035953272043389028) (lf 11543879812) (lf 11543879812)) (node (lf 4362543145) (lf 8707854072781503954958) (lf 4362543145) (lf 4362543145)) (node (lf 59930430971973) (lf 8560181059691454447664) (lf 59930430971973) (lf 59930430971973)) (lf 3522869)) (node (node (lf 121508719763613) (lf 122054918258696) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 114361021104176) (lf 12819226783) (lf 12819226783)) (node (lf 8389501029) (lf 9445777922907221852254) (lf 8389501029) (lf 8389501029)) (lf 3252619)) (node (node (lf 125906229436579) (lf 130851279847436) (lf 125906229436579) (lf 125906229436579)) (node (lf 8560226109437932765320) (lf 8781532969282489057306) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16980549813) (lf 116560715481146))) (node (node (node (lf 4630618117) (lf 8486529186987256873000) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585039) (lf 140747018862606) (lf 61027123585039) (lf 61027123585039)) (node (lf 1826911) (lf 127555160834096) (lf 1826911) (lf 1826911)) (lf 141304224751841)) (node (node (lf 5838725143) (lf 6936606350433440595976) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 107762474844186) (lf 105016045559963) (lf 105016045559963)) (node (lf 134706081079493) (lf 8117459208518689669180) (lf 134706081079493) (lf 134706081079493)) (lf 3227973)) (node (node (lf 105014166282395) (lf 8781496930589865377800) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197744817) (lf 108864805060676) (lf 141300197744817) (lf 141300197744817)) (lf 7449927727) (lf 92369177608216)) (node (node (lf 6912598055) (lf 8191093036038052151308) (lf 6912598055) (lf 6912598055)) (node (lf 1071978771065127054) (lf 129753110380576) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 8389615707) (lf 16913072252))) (node (node (node (lf 11208302727) (lf 8264979113515059462196) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605737) (lf 103363622961166) (lf 35737416605737) (lf 35737416605737)) (node (lf 8657838175) (lf 114362497499206) (lf 8657838175) (lf 8657838175)) (lf 3195149)) (node (node (lf 101165338640520) (lf 9445372551661757775880) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 120957017227296) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 8560289157077627813956) (lf 131407277777095) (lf 131407277777095)) (lf 3244369)) (node (node (lf 10625612834976808796184) (lf 9445723832432693313544) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 127557308317776) (lf 581699) (lf 581699)) (lf 8657936489) (lf 13423149096)) (node (node (lf 89464347826477860678582308) (lf 8191147079233580695564) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 134154714497220) (lf 9445777888822361391136) (lf 134154714497220) (lf 134154714497220)) (lf 141304224768237) (lf 139654889193596))) (node (node (node (lf 756688309476966532) (lf 1135017070146060352) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098981675520925860) (lf 8781442890692871716878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 141302345474257) (lf 129757271130206) (lf 141302345474257) (lf 141302345474257)) (lf 3490079)) (node (node (lf 33537051025421) (lf 84671522357256) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 130852890460196) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121032745) (lf 9445723872015111913552) (lf 8121032745) (lf 8121032745)) (lf 3318163)) (node (node (lf 1008911880453079192) (lf 8559928838321111941132) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1468229558381068294) (lf 130857722298476) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 2056403) (lf 138550008840236)) (node (node (lf 128105521160329) (lf 8560226075896518934540) (lf 128105521160329) (lf 128105521160329)) (node (lf 8120967253) (lf 8191147092427720228900) (lf 8120967253) (lf 8120967253)) (lf 9335178535360133824700) (lf 6641602571436743295004)))) (node (node (node (node (lf 1106053) (lf 7822257249148155150376) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 90169483231246) (lf 130304007577741) (lf 130304007577741)) (node (lf 12839492374438441861148) (lf 9445723847825856102436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808609)) (node (node (lf 1215988393071165446) (lf 8265105231896812109908) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953526453) (lf 8781650056275731136526) (lf 12953526453) (lf 12953526453)) (node (lf 107598678076773038304280612) (lf 8191345257408394657840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473719)) (node (node (lf 990895282853224588) (lf 140746616209416) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1581121) (lf 129754184122416) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 8781713156148537688168) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3187075)) (node (node (lf 125905424130181) (lf 8559982881516640485388) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 9445732849527552720922) (lf 876635) (lf 876635)) (lf 2039929) (lf 139650460008506))) (node (node (node (lf 13221568645) (lf 7084360466799689891884) (lf 13221568645) (lf 13221568645)) (node (lf 105015240155279) (lf 8560009904213916385294) (lf 105015240155279) (lf 105015240155279)) (node (lf 12913153249393756520478) (lf 108864268189756) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 1157564759124213952)) (node (node (lf 14429659287) (lf 8559919828922833928200) (lf 14429659287) (lf 14429659287)) (node (lf 137451705688218) (lf 122056126218266) (lf 137451705688218) (lf 137451705688218)) (node (lf 9003074085041039229092) (lf 7674737355146901635140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439)) (node (node (lf 122606352326799) (lf 8560172030501967134728) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197728433) (lf 127556503011396) (lf 141300197728433) (lf 141300197728433)) (lf 17114718439) (lf 123155503644696)) (node (node (lf 15503515811) (lf 96766418878476) (lf 15503515811) (lf 15503515811)) (node (lf 15034097864) (lf 7305757417884556427296) (lf 15034097864) (lf 15034097864)) (lf 17114816699) (lf 138552693194836))) (node (node (node (lf 13356032135) (lf 954873084245606452) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 120955809267726) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510321745) (lf 129755660517446) (lf 6510321745) (lf 6510321745)) (lf 3162383)) (node (node (lf 32437673631771) (lf 1114120) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 130852622024736) (lf 68723839311901) (lf 68723839311901)) (node (lf 1044962122311188646) (lf 8781695121958818873412) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3277145)) (node (node (lf 123705863954589) (lf 9445732839631948070920) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459212463387459588) (lf 122060555403356) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7315529777) (lf 136350717116456)) (node (node (lf 128104447402149) (lf 7305757406889440149516) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376054855) (lf 107763145932836) (lf 6376054855) (lf 6376054855)) (lf 139105067049149) (lf 963880281621315608))) (node (node (node (lf 900812294652502150) (lf 9371954901322555981888) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516153) (lf 7674728318260832927758) (lf 516153) (lf 516153)) (node (lf 1153045214564942032) (lf 130857453863016) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309861)) (node (node (lf 51129505521677) (lf 6493992579054663139336) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808193998979228) (lf 1605700) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899561) (lf 9445777915210640457808) (lf 136904835899561) (lf 136904835899561)) (lf 3359079)) (node (node (lf 124255955353763) (lf 87970325725196) (lf 124255955353763) (lf 124255955353763)) (node (lf 114912455614661) (lf 7231862351899992031258) (lf 114912455614661) (lf 114912455614661)) (lf 8389599349) (lf 116559910174766)) (node (node (lf 8560118009301034123400) (lf 8560280119092047478796) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1549291054145634328) (lf 8560136017098110894116) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 14093889002893577273406) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335431) (lf 1035937876733116456) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 107761669537806) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709890928797) (lf 9445795905419894161444) (lf 123709890928797) (lf 123709890928797)) (lf 70926889590849)) (node (node (lf 11745353871) (lf 9371954913417183887446) (lf 11745353871) (lf 11745353871)) (node (lf 12953526441) (lf 8781713106670514438158) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681093) (lf 8560289146082511536176) (lf 130307497681093) (lf 130307497681093)) (lf 3359035)) (node (node (lf 18144022421519) (lf 8117360100739585015816) (lf 18144022421519) (lf 18144022421519)) (node (lf 70922862469153) (lf 108864268189756) (lf 70922862469153) (lf 70922862469153)) (lf 15906668716) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 8560009903114404757516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1958097) (lf 7231862355198526914592) (lf 1958097) (lf 1958097)) (lf 141303956283625) (lf 138551351017536))) (node (node (node (lf 1105927) (lf 9298023798844391161900) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410574) (lf 6493992582353198022670) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 17114587351) (lf 130854501072956) (lf 17114587351) (lf 17114587351)) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 6051171642093026263048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 140747824168986) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041038983332) (lf 8117504248913009967172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663)) (node (node (lf 8191210140627843072142) (lf 8117459179931387346952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695649) (lf 114362497499206) (lf 141300197695649) (lf 141300197695649)) (lf 7449976913) (lf 123155772080156)) (node (node (lf 8486285992611741450374) (lf 120955675049996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661972979858) (lf 8707745996286051516448) (lf 117661972979858) (lf 117661972979858)) (lf 70926889492573) (lf 138553498501216))) (node (node (node (lf 1188963496369373188) (lf 8265006138411358617658) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105564995961004) (lf 130851414065166) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332555735073) (lf 127557308317776) (lf 53332555735073) (lf 53332555735073)) (lf 3326223)) (node (node (lf 86871888846994) (lf 108860778528776) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723570745373) (lf 103365099356196) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274597) (lf 9445669823322025230406) (lf 7047274597) (lf 7047274597)) (lf 3244381)) (node (node (lf 106113677893785) (lf 9445804897225986129928) (lf 106113677893785) (lf 106113677893785)) (node (lf 125358554284229) (lf 140752253354076) (lf 125358554284229) (lf 125358554284229)) (lf 8657707057) (lf 98967589650476)) (node (node (lf 97318121808009) (lf 8560172032700990390284) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211594469526) (lf 122056797306916) (lf 118211594469526) (lf 118211594469526)) (lf 141304224522429) (lf 7896161310237346398232))) (node (node (node (lf 221195) (lf 1035944475950366804) (lf 221195) (lf 221195)) (node (lf 1515671) (lf 8707745986390446866446) (lf 1515671) (lf 1515671)) (node (lf 1153045214430625952) (lf 140753461313646) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3457321)) (node (node (lf 88521223397517) (lf 8560027915313891016712) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228243487) (lf 1818718) (lf 4228243487) (lf 4228243487)) (node (lf 1049465172316979368) (lf 8707863122861712195676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3244397)) (node (node (lf 29140078370853) (lf 103363488743436) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 129752707727386) (lf 114912455614601) (lf 114912455614601)) (lf 8389566517) (lf 139649654702126)) (node (node (lf 59926672416805) (lf 8560289126291302236172) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241869851) (lf 8191237164420267802660) (lf 6241869851) (lf 6241869851)) (lf 141304358887615) (lf 1008916278163537948))))) (node (node (node (node (node (lf 155653) (lf 9150620974244193681436) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 8781695091172493295628) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 8117459195324550135844) (lf 68725718605853) (lf 68725718605853)) (lf 1153061708313116862)) (node (node (lf 9887652997285959254020) (lf 1117010368754810966) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543157) (lf 9445669792535699652622) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 8781532981377116962864) (lf 15504007331) (lf 15504007331)) (lf 3522863)) (node (node (lf 121508719730843) (lf 108860778528776) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 103365904662576) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 9445804943405474496604) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 95119098552483) (lf 122055186694156) (lf 95119098552483) (lf 95119098552483)) (node (lf 128107132035209) (lf 8781496940485470027802) (lf 128107132035209) (lf 128107132035209)) (lf 16712114357) (lf 138550545711156))) (node (node (node (lf 2483101701) (lf 8265105207707556298792) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 127552879132686) (lf 1433647) (lf 1433647)) (node (lf 1135030266232471708) (lf 114361021104176) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8657838145)) (node (node (lf 115459056910483) (lf 76974940848136) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622809) (lf 1261594) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644037) (lf 8781713125362212110384) (lf 134705812644037) (lf 134705812644037)) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 7231970428395444469768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691421873) (lf 129754989428796) (lf 106115691421873) (lf 106115691421873)) (lf 7449960551) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 7231862344203410636812) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1958111) (lf 107762877497376) (lf 1958111) (lf 1958111)) (lf 136905574121656) (lf 15302459492))) (node (node (node (lf 4764852231) (lf 8265096203806836424750) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 8560027918612425900046) (lf 35737416622121) (lf 35737416622121)) (node (lf 70925010329693) (lf 127556503011396) (lf 70925010329693) (lf 70925010329693)) (lf 3293449)) (node (node (lf 828750302635278472) (lf 8190993954647226564616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860077) (lf 107762877497376) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208364209916567371814) (lf 8707854102468317904964) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3342667)) (node (node (lf 53328528793629) (lf 8560280116893024223240) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595480224) (lf 130855172161606) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8657952849) (lf 94569274638376)) (node (node (lf 57728185999397) (lf 7231916387398939181068) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206597) (lf 8781650066171335786528) (lf 134705007206597) (lf 134705007206597)) (lf 68726792364093) (lf 136354877866086))) (node (node (node (lf 110511187370119) (lf 9298167921729048674362) (lf 110511187370119) (lf 110511187370119)) (node (lf 1387172460931514421) (lf 8191147080333092323342) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 123710025212065) (lf 129757136912476) (lf 123710025212065) (lf 123710025212065)) (lf 3277083)) (node (node (lf 18143888236557) (lf 129751499767816) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399599773) (lf 122056797306916) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121032805) (lf 9445732873716808532038) (lf 8121032805) (lf 8121032805)) (lf 3211615)) (node (node (lf 1008894837821505688) (lf 7674485122781442850828) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 129757942218856) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 117659287601196)) (node (node (lf 101716705222793) (lf 8781541968785162420236) (lf 101716705222793) (lf 101716705222793)) (node (lf 8120967255) (lf 7231916400593078714404) (lf 8120967255) (lf 8120967255)) (lf 9445872513900345131196) (lf 9150593950447406153752)))) (node (node (node (node (lf 548871) (lf 8265006123018195828766) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 9445804899425009385484) (lf 130304007577765) (lf 130304007577765)) (node (lf 68725718556701) (lf 8191345250811324891172) (lf 68725718556701) (lf 68725718556701)) (lf 8658083965)) (node (node (lf 11544002701) (lf 1117018065336205412) (lf 11544002701) (lf 11544002701)) (node (lf 3825541145) (lf 8781641049076476379150) (lf 3825541145) (lf 3825541145)) (node (lf 59930430971941) (lf 8707755012281399296048) (lf 59930430971941) (lf 59930430971941)) (lf 3359031)) (node (node (lf 121508719730829) (lf 127552476479496) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 120958090969136) (lf 17114325167) (lf 17114325167)) (node (lf 7315693613) (lf 8781713150650979549278) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 99517413531813) (lf 140746884644876) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044945627757707400) (lf 8781587012478017601562) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547861) (lf 123157785346106))) (node (node (node (lf 4630814725) (lf 9150611973642008690728) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567662002214) (lf 7231817309306648477710) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 53332690034719) (lf 129754184122416) (lf 53332690034719) (lf 53332690034719)) (lf 141304224751809)) (node (node (lf 10268893331) (lf 7231754255613330292744) (lf 10268893331) (lf 10268893331)) (node (lf 104466222637210) (lf 108861986488346) (lf 104466222637210) (lf 104466222637210)) (node (lf 134706081079461) (lf 8560280145480326545468) (lf 134706081079461) (lf 134706081079461)) (lf 3260741)) (node (node (lf 122606352326811) (lf 7674728314962298044424) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744801) (lf 114362363281476) (lf 141300197744801) (lf 141300197744801)) (lf 8523735087) (lf 95667712540696)) (node (node (lf 11745435815) (lf 8707601870102859120652) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 130852622024736) (lf 1712209) (lf 1712209)) (lf 8389615675) (lf 17047289982))) (node (node (node (lf 13355786375) (lf 9297996781644673400884) (lf 13355786375) (lf 13355786375)) (node (lf 3288703017) (lf 107761669537806) (lf 3288703017) (lf 3288703017)) (node (lf 6510338081) (lf 120959567364166) (lf 6510338081) (lf 6510338081)) (lf 3244301)) (node (node (lf 828750302635278472) (lf 84671522357256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 122056528871456) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608413863) (lf 8707863109667572662340) (lf 128108608413863) (lf 128108608413863)) (lf 3260753)) (node (node (lf 10625756950164884652056) (lf 8560289124092278980616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 129756331606096) (lf 1613893) (lf 1613893)) (lf 7315726417) (lf 123156577386536)) (node (node (lf 89464347826477860678582280) (lf 8560081960708442816524) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 134155184283844) (lf 9445804910420125663264) (lf 134155184283844) (lf 134155184283844)) (lf 141304224768221) (lf 900805697581842456))) (node (node (node (lf 900803497552822404) (lf 1144024269400817728) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134153036562613) (lf 7231970431693979353102) (lf 134153036562613) (lf 134153036562613)) (node (lf 123709890896033) (lf 130856782774366) (lf 123709890896033) (lf 123709890896033)) (lf 3178785)) (node (node (lf 51129237069837) (lf 8191047997842755108872) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 140748495257636) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608659625) (lf 9445732879214366670928) (lf 128108608659625) (lf 128108608659625)) (lf 3342687)) (node (node (lf 1008911880453062808) (lf 8707502790911056789516) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023060679) (lf 140753327095916) (lf 127008023060679) (lf 127008023060679)) (lf 1859795) (lf 139649520484396)) (node (node (lf 6789194545579406164104) (lf 8781587004781436207116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6510256153) (lf 8707655926492527198244) (lf 6510256153) (lf 6510256153)) (lf 9445872510601273245884) (lf 6862963500321660567580)))) (node (node (node (node (lf 1204357) (lf 954873083440300072) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 1163278) (lf 103915460010125) (lf 103915460010125)) (node (lf 12839492372788973043740) (lf 8707863092075386617892) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658083937)) (node (node (lf 1215997189164187654) (lf 9150548947436481200212) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12416622761) (lf 8707908115977032499214) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132963) (lf 8560280138883256778800) (lf 130307766132963) (lf 130307766132963)) (lf 3522871)) (node (node (lf 1302559) (lf 7231916385199915925512) (lf 1302559) (lf 1302559)) (node (lf 35738221944865) (lf 130853695766576) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 9445804950002544263272) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 99517413499013) (lf 6493974566855176880140) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486246157188874250) (lf 8781695098869074690074) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 8658034793) (lf 13423345728))) (node (node (node (lf 11074117765) (lf 9297969755648862617644) (lf 11074117765) (lf 11074117765)) (node (lf 131404458762415) (lf 8707583856803861233678) (lf 131404458762415) (lf 131404458762415)) (node (lf 12913288357932669026334) (lf 120958896275516) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 1157564758855778496)) (node (node (lf 10671546515) (lf 8707493781512778776584) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 127553684439066) (lf 35738222026805) (lf 35738222026805)) (node (lf 8707908163813707907236) (lf 8117459212916736180292) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211591)) (node (node (lf 7010483411371519295630) (lf 8707745983091911983112) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197728417) (lf 129755526299716) (lf 141300197728417) (lf 141300197728417)) (lf 139654017630382) (lf 105563585773596)) (node (node (lf 11745419399) (lf 103363488743436) (lf 11745419399) (lf 11745419399)) (node (lf 14430150867) (lf 8560136014899087638560) (lf 14430150867) (lf 14430150867)) (lf 139654890217658) (lf 123159664394326))) (node (node (node (lf 7305658333200028598407) (lf 1008916279774150708) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 864788446912544936) (lf 122055320911886) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8657838173) (lf 140750776959046) (lf 8657838173) (lf 8657838173)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 96766150443016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661785629) (lf 140748226822176) (lf 33538661785629) (lf 33538661785629)) (node (lf 1071984270166769830) (lf 9445777908613570691140) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3490139)) (node (node (lf 106113677910169) (lf 8707908112678497615880) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221259480481796) (lf 127558113624156) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8657903697) (lf 138549740404776)) (node (node (lf 97318121824393) (lf 8560136003903971360780) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839052823) (lf 108862657576996) (lf 5839052823) (lf 5839052823)) (lf 141304224719069) (lf 1008916277895102488))) (node (node (node (lf 900812294652502148) (lf 9298276011418640646208) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1396149973103722518) (lf 8117450176030667472910) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1013431976714698912) (lf 140753058660456) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375401)) (node (node (lf 51131384602653) (lf 7231862342004387381256) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592303) (lf 1622086) (lf 4362592303) (lf 4362592303)) (node (lf 136904835670185) (lf 9445795929609149972560) (lf 136904835670185) (lf 136904835670185)) (lf 3408231)) (node (node (lf 1351717) (lf 90169349013516) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 8707601877799440515098) (lf 128106595147973) (lf 128106595147973)) (lf 8121131109) (lf 123156980039726)) (node (node (lf 8560118009301034107016) (lf 8707854071681992327180) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1549304248956256280) (lf 7305793448880598712356) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304358985967) (lf 900818891990007836)))) (node (node (node (node (lf 1335443) (lf 1117002670025932840) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 108861181181966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 139103322218653) (lf 9445804912619148918820) (lf 139103322218653) (lf 139103322218653)) (lf 8658067553)) (node (node (lf 95668115988614) (lf 9298276029010826690656) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953526425) (lf 9445795893325266255886) (lf 12953526425) (lf 12953526425)) (node (lf 130307497681061) (lf 8707863098672456384560) (lf 130307497681061) (lf 130307497681061)) (lf 3522875)) (node (node (lf 34636831121423) (lf 8191147077034557440008) (lf 34636831121423) (lf 34636831121423)) (node (lf 96718788228421268288241712) (lf 114361826410556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16913375404) (lf 3441021)) (node (node (lf 8412526040113757855906) (lf 8707583855704349605900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712271) (lf 8560027928508030550048) (lf 1712271) (lf 1712271)) (lf 141303956185273) (lf 139650862661696))) (node (node (node (lf 1006706695) (lf 954873083708735532) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 6936714440123032567822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1144037465621446814) (lf 108864805060676) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3547567)) (node (node (lf 1253401) (lf 78074452492296) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 90170691190816) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 8191291225207982391364) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 8191210140077751713934) (lf 8707754990291166740488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197630113) (lf 120959567364166) (lf 141300197630113) (lf 141300197630113)) (lf 7449976881) (lf 136349911810076)) (node (node (lf 1384489) (lf 122055186694156) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 8707755003485306273824) (lf 1744981) (lf 1744981)) (lf 70926889492541) (lf 139653010145376))) (node (node (node (lf 1188972292462395396) (lf 9298023806540972556346) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105564995961000) (lf 140747018862606) (lf 105564995961000) (lf 105564995961000)) (node (lf 8657838161) (lf 130855843250256) (lf 8657838161) (lf 8657838161)) (lf 3391763)) (node (node (lf 102265185861787) (lf 114358336749576) (lf 102265185861787) (lf 102265185861787)) (node (lf 106115557187765) (lf 107763145932836) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731273498665) (lf 8560280150977884684358) (lf 57731273498665) (lf 57731273498665)) (lf 3277149)) (node (node (lf 123705863938201) (lf 78074720927756) (lf 123705863938201) (lf 123705863938201)) (node (lf 116561655931012) (lf 127558247841886) (lf 116561655931012) (lf 116561655931012)) (lf 13577380159482921549872) (lf 102266124582956)) (node (node (lf 128104984289445) (lf 9445615748240659480588) (lf 128104984289445) (lf 128104984289445)) (node (lf 122060220711062) (lf 127554355527716) (lf 122060220711062) (lf 122060220711062)) (lf 139104664527069) (lf 8265096191712208519192))) (node (node (node (lf 1155085) (lf 1117009269243183188) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 8781532962685419290638) (lf 1564839) (lf 1564839)) (node (lf 6913040483) (lf 8117450194722365145136) (lf 6913040483) (lf 6913040483)) (lf 3359023)) (node (node (lf 103914654638235) (lf 8707601867903835865096) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 1900648) (lf 12953575611) (lf 12953575611)) (node (lf 1117020816129196200) (lf 8781650099156684619868) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260781)) (node (node (lf 55528357437477) (lf 107761535320076) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 7231916395095520575514) (lf 128106595147913) (lf 128106595147913)) (lf 7852564565) (lf 102266661453876)) (node (node (lf 33538393350157) (lf 8707863078881247084556) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376087579) (lf 8707745998485074772004) (lf 6376087579) (lf 6376087579)) (lf 140203773386943) (lf 1117002669220626460))))) (node (node (node (node (node (lf 90119) (lf 9298275991627431346204) (lf 90119) (lf 90119)) (node (lf 59927477723149) (lf 9445777877827245113356) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057749) (lf 8560181053094384680996) (lf 68725987057749) (lf 68725987057749)) (lf 1148555359906676926)) (node (node (lf 94568470126724) (lf 1144031966519083094) (lf 94568470126724) (lf 94568470126724)) (node (lf 3825639465) (lf 8191345238716696985614) (lf 3825639465) (lf 3825639465)) (node (lf 126459139874978) (lf 8117459201921619902512) (lf 126459139874978) (lf 126459139874978)) (lf 3391797)) (node (node (lf 103914654638221) (lf 114358336749576) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 107763951239216) (lf 12819325087) (lf 12819325087)) (node (lf 7315742821) (lf 8707908159957497610334) (lf 7315742821) (lf 7315742821)) (lf 3391859)) (node (node (lf 99517413499043) (lf 127552744914956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044949476249747652) (lf 7674728324857902694426) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16980549861) (lf 105565599039546))) (node (node (node (lf 4630585349) (lf 9150548923247225389096) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 129751902421006) (lf 61026184060943) (lf 61026184060943)) (node (lf 138553499295900) (lf 120958090969136) (lf 138553499295900) (lf 138553499295900)) (lf 141304359002361)) (node (node (lf 2080579607) (lf 76974940848136) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 96767358402586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134705812644005) (lf 8560172059089269456956) (lf 134705812644005) (lf 134705812644005)) (lf 3178821)) (node (node (lf 88521357615255) (lf 7305757404690416893960) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691421857) (lf 130854501072956) (lf 106115691421857) (lf 106115691421857)) (lf 8523735147) (lf 1638467)) (node (node (lf 3154452519) (lf 7305649320498383061004) (lf 3154452519) (lf 3154452519)) (node (lf 1826959) (lf 120957017227296) (lf 1826959) (lf 1826959)) (lf 140754200363192) (lf 15436677222))) (node (node (node (lf 9597689991) (lf 9150593962542034059310) (lf 9597689991) (lf 9597689991)) (node (lf 3288719401) (lf 8707601871202370748430) (lf 3288719401) (lf 3288719401)) (node (lf 53332690051105) (lf 130855037943876) (lf 53332690051105) (lf 53332690051105)) (lf 3326217)) (node (node (lf 87971199107208) (lf 8559928836122088685576) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860061) (lf 108862389141536) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777123) (lf 8781641078763290329156) (lf 131407277777123) (lf 131407277777123)) (lf 3178833)) (node (node (lf 53328528793625) (lf 8707854069482969071624) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602263833815416992) (lf 140750776959046) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8657952817) (lf 95668786282536)) (node (node (lf 57727112224777) (lf 7305703363693911605260) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960574963908) (lf 8707908125872637149216) (lf 120960574963908) (lf 120960574963908)) (lf 114852675792889672658419772) (lf 138555109113976))) (node (node (node (lf 110511187370117) (lf 954873085050912832) (lf 110511187370117) (lf 110511187370117)) (node (lf 103916265447589) (lf 8560081961807954444302) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345490641) (lf 130856648556636) (lf 141302345490641) (lf 141302345490641)) (lf 3391773)) (node (node (lf 33537319477275) (lf 130851011411976) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138605) (lf 127554355527716) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258153) (lf 9445777909713082318918) (lf 7047258153) (lf 7047258153)) (lf 3244383)) (node (node (lf 8265006124671624773784) (lf 8117206980551277395980) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468229559387742274) (lf 130857453863016) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2007251) (lf 123156845821996)) (node (node (lf 128105521225897) (lf 9445624755439914237964) (lf 128105521225897) (lf 128105521225897)) (node (lf 6510272537) (lf 7305703376888051138596) (lf 6510272537) (lf 6510272537)) (lf 9445872513900345000124) (lf 8486258964412544385052)))) (node (node (node (node (lf 548883) (lf 9150539910550412492830) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 84671925010446) (lf 103915728511117) (lf 103915728511117)) (node (lf 12839492374438441861204) (lf 8707854084876131860516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841345)) (node (node (lf 94568470126724) (lf 1117019164847833190) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120639529) (lf 8560289127390813863950) (lf 8120639529) (lf 8120639529)) (node (lf 57731139018789) (lf 8560226095687728234544) (lf 57731139018789) (lf 57731139018789)) (lf 3408183)) (node (node (lf 990895282853224602) (lf 129751499767816) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 122057602613296) (lf 17114325151) (lf 17114325151)) (node (lf 8389500973) (lf 9445795937305731367006) (lf 8389500973) (lf 8389500973)) (lf 3424633)) (node (node (lf 125905692598437) (lf 7305604284502109274124) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 8560280126788628873242) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443547829) (lf 136351925076026))) (node (node (node (lf 9463472261) (lf 9150620980841263448104) (lf 9463472261) (lf 9463472261)) (node (lf 97318524477583) (lf 8559982882616152113166) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332690001951) (lf 130853695766576) (lf 53332690001951) (lf 53332690001951)) (lf 141303956119745)) (node (node (lf 10671562903) (lf 7674476113383164837896) (lf 10671562903) (lf 10671562903)) (node (lf 137451705696443) (lf 114359544709146) (lf 137451705696443) (lf 137451705696443)) (node (lf 130307497435301) (lf 8781641074365243818044) (lf 130307497435301) (lf 130307497435301)) (lf 3293509)) (node (node (lf 88521357582479) (lf 8117450172732132589576) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557171377) (lf 120959433146436) (lf 106115557171377) (lf 106115557171377)) (lf 69826438324271) (lf 13423018008)) (node (node (lf 15503532199) (lf 8781388846397831544844) (lf 15503532199) (lf 15503532199)) (node (lf 22549364817) (lf 140748226822176) (lf 22549364817) (lf 22549364817)) (lf 17114833147) (lf 123159530176596))) (node (node (node (lf 11208351879) (lf 8265006135112823734324) (lf 11208351879) (lf 11208351879)) (node (lf 4362477609) (lf 108861181181966) (lf 4362477609) (lf 4362477609)) (node (lf 70925010329681) (lf 122059079008326) (lf 70925010329681) (lf 70925010329681)) (lf 3260685)) (node (node (lf 101165808427144) (lf 87970057289736) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738221912093) (lf 127554087092256) (lf 35738221912093) (lf 35738221912093)) (node (lf 1071984270166999238) (lf 8781650085962545086532) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342673)) (node (node (lf 10625756967207516225564) (lf 8707863076682223829000) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042021381) (lf 130855843250256) (lf 55531042021381) (lf 55531042021381)) (lf 7315726385) (lf 125355600674856)) (node (node (lf 97318121824421) (lf 8781442889593360089100) (lf 97318121824421) (lf 97318121824421)) (node (lf 1761367) (lf 96768029491236) (lf 1761367) (lf 1761367)) (lf 139105067180253) (lf 900812294651707416))) (node (node (node (lf 900812293645844612) (lf 9150593972437638709312) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134152768102564) (lf 8560136005003482988558) (lf 134152768102564) (lf 134152768102564)) (node (lf 141302345474209) (lf 140752387571806) (lf 141302345474209) (lf 141302345474209)) (lf 3277089)) (node (node (lf 51131384569883) (lf 87970057289736) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 1441840) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835915977) (lf 8707908152260916215888) (lf 136904835915977) (lf 136904835915977)) (lf 3514795)) (node (node (lf 11208532131) (lf 8781289767206029213708) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 140753461313646) (lf 15503909063) (lf 15503909063)) (lf 137455329886418) (lf 105564793733166)) (node (node (lf 8560081976655523119240) (lf 9445669791436188024844) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8120868889) (lf 8781442902787499622436) (lf 8120868889) (lf 8120868889)) (lf 2089087) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335429) (lf 1008916278968844328) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 96766553096206) (lf 130304812884133) (lf 130304812884133)) (node (lf 12839492374438441811996) (lf 8781650068370359042084) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658083905)) (node (node (lf 1215997190170861578) (lf 9150593983432754987092) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12416622745) (lf 8781695092272004923406) (lf 12416622745) (lf 12416622745)) (node (lf 128108474425541) (lf 8707854091473201627184) (lf 128108474425541) (lf 128108474425541)) (lf 3309881)) (node (node (lf 18144022454287) (lf 7305703361494888349704) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862567473) (lf 140749300564016) (lf 70922862567473) (lf 70922862567473)) (lf 16913375460) (lf 3375485)) (node (node (lf 125906229502117) (lf 7305631306099873546252) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712327) (lf 9445777885523826507802) (lf 1712327) (lf 1712327)) (lf 8121032761) (lf 123158187999296))) (node (node (node (lf 13221601413) (lf 7084387488397454164012) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221903) (lf 8781370833098833657870) (lf 131403519221903) (lf 131403519221903)) (node (lf 12913288357382577635358) (lf 127555966140476) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 1157563659344150720)) (node (node (lf 14429642899) (lf 9445363544462503018504) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 129752707727386) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003056068993060733092) (lf 8560181070686570725444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227975)) (node (node (lf 8191075032088930599054) (lf 8781532959386884407304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 130855037943876) (lf 106115288670369) (lf 106115288670369)) (lf 7449976937) (lf 13423050780)) (node (node (lf 15503581351) (lf 107761535320076) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 7674728328156437577760) (lf 14295916691) (lf 14295916691)) (lf 2072701) (lf 126458870415456))) (node (node (node (lf 1122313) (lf 1135017069340753972) (lf 1122313) (lf 1122313)) (node (lf 864788446912544936) (lf 127552879132686) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510321697) (lf 120960238452816) (lf 6510321697) (lf 6510321697)) (lf 3244303)) (node (node (lf 87421711769747) (lf 103363220307976) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810925) (lf 1343524) (lf 68723570810925) (lf 68723570810925)) (node (lf 1071983720075411622) (lf 8781713136357328388164) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178845)) (node (node (lf 123705863954585) (lf 8781695088973470040072) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910645915652) (lf 129757136912476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8657903665) (lf 139649252048936)) (node (node (lf 128104447402121) (lf 7674728317161321299980) (lf 128104447402121) (lf 128104447402121)) (node (lf 122060220809414) (lf 114360215797796) (lf 122060220809414) (lf 122060220809414)) (lf 141304224653533) (lf 1117002668952191000))) (node (node (node (lf 106507) (lf 9372062987713613070400) (lf 106507) (lf 106507)) (node (lf 1564857) (lf 8191237152325639897102) (lf 1564857) (lf 1564857)) (node (lf 1153045214564941984) (lf 130857722298476) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408169)) (node (node (lf 51131384569869) (lf 7305649318299359805448) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 1704016) (lf 8523358271) (lf 8523358271)) (node (lf 1117020816129425608) (lf 9445804936808404729936) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539303)) (node (node (lf 55528088969251) (lf 1146892) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514274869385) (lf 114359544709146) (lf 110514274869385) (lf 110514274869385)) (lf 8121131061) (lf 126455514972206)) (node (node (lf 1417261) (lf 8781641047976964751372) (lf 1417261) (lf 1417261)) (node (lf 6376104027) (lf 7674728330355460833316) (lf 6376104027) (lf 6376104027)) (lf 141304358985951) (lf 7084387479601361141788)))) (node (node (node (node (lf 89070240841860) (lf 7896161319033439420456) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062952877965025444) (lf 114358739402766) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 139103053717661) (lf 103365904662576) (lf 139103053717661) (lf 139103053717661)) (lf 8658067521)) (node (node (lf 1234031379621265427) (lf 9372063005305799114848) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 16711688377) (lf 9445804900524521013262) (lf 16711688377) (lf 16711688377)) (node (lf 134706081112293) (lf 8781650074967428808752) (lf 134706081112293) (lf 134706081112293)) (lf 3350935)) (node (node (lf 52229017165839) (lf 8560081958509419560968) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288176160) (lf 120958896275516) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 138554371768492) (lf 3473789)) (node (node (lf 8412490009117514285188) (lf 8781370831999322030092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1827015) (lf 8707601881097975398432) (lf 1827015) (lf 1827015)) (lf 140754200461544) (lf 14228717652))) (node (node (node (lf 4764803079) (lf 1008916279237279788) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 7231862345302922264590) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 114362363281476) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 2214797321) (lf 6493893499862860808200) (lf 2214797321) (lf 2214797321)) (node (lf 33539064504349) (lf 1310752) (lf 33539064504349) (lf 33539064504349)) (node (lf 61029942616135) (lf 8560226106682844512324) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 1318945) (lf 9445624753240890982408) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 122059079008326) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8657952873) (lf 138548935098396)) (node (node (lf 26940786647049) (lf 127552744914956) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933445) (lf 8191345248612301635616) (lf 5704933445) (lf 5704933445)) (lf 70926889361469) (lf 126459138850916))) (node (node (node (lf 9740061028098481635332) (lf 1135017069743407162) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105564995944616) (lf 7231916388498450808846) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223393) (lf 140751448047696) (lf 6510223393) (lf 6510223393)) (lf 3424531)) (node (node (lf 102265051635858) (lf 120955406614536) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557187741) (lf 108862657576996) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121032807) (lf 8707854103567829532742) (lf 8121032807) (lf 8121032807)) (lf 3293533)) (node (node (lf 123708011454621) (lf 5682236762817187397644) (lf 123708011454621) (lf 123708011454621)) (node (lf 125357748953220) (lf 129757271130206) (lf 125357748953220) (lf 125357748953220)) (lf 1007733) (lf 105564659515436)) (node (node (lf 101716168319113) (lf 8117459182130410602508) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510272597) (lf 129753378816036) (lf 6510272597) (lf 6510272597)) (lf 139104664395965) (lf 9150539907251877609496))) (node (node (node (lf 1206980094170578948) (lf 1144030867007455316) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564823) (lf 9445624756539425865742) (lf 1564823) (lf 1564823)) (node (lf 7181492323) (lf 8191237171017337569328) (lf 7181492323) (lf 7181492323)) (lf 3440943)) (node (node (lf 121506840682651) (lf 96766150443016) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 1933420) (lf 12953575599) (lf 12953575599)) (node (lf 1117020815994978472) (lf 9445732885811436437596) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309933)) (node (node (lf 55528894308389) (lf 108861046964236) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035269) (lf 8191147086930162090010) (lf 128107132035269) (lf 128107132035269)) (lf 16980582645) (lf 105565196386356)) (node (node (lf 59926672416781) (lf 8781650055176219508748) (lf 59926672416781) (lf 59926672416781)) (node (lf 104576584825608357357961242) (lf 8781532974780047196196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153061709118554334) (lf 1135017067730141212))))) (node (node (node (node (node (lf 155655) (lf 7822176178857304195102) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 8781713105571002810380) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332555767837) (lf 8117504231320823922724) (lf 53332555767837) (lf 53332555767837)) (lf 2105473)) (node (node (lf 10470137988) (lf 1117015866312949856) (lf 10470137988) (lf 10470137988)) (node (lf 8120639541) (lf 8560280120191559106574) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 8191246178216592326704) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 121506840682637) (lf 120955406614536) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 108863462883376) (lf 17114325179) (lf 17114325179)) (node (lf 8389501035) (lf 8781695136252470034526) (lf 8389501035) (lf 8389501035)) (lf 3506547)) (node (node (lf 125905692565667) (lf 129751768203276) (lf 125905692565667) (lf 125905692565667)) (node (lf 936859236700815496) (lf 8560172040397571784730) (lf 936859236700815496) (lf 936859236700815496)) (lf 16980549845) (lf 13423296570))) (node (node (node (lf 2483134469) (lf 9150593959243499175976) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 130851414065166) (lf 61026049777679) (lf 61026049777679)) (node (lf 138553297895580) (lf 122057602613296) (lf 138553297895580) (lf 138553297895580)) (lf 141304359002305)) (node (node (lf 5838675991) (lf 6493884492663606050824) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751533025091610) (lf 103364428267546) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 128108474179749) (lf 8781532987974186729532) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 88521357615247) (lf 8117414143935113560072) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691323553) (lf 140750105870396) (lf 106115691323553) (lf 106115691323553)) (lf 7449960495) (lf 86871619387416)) (node (node (lf 6912548903) (lf 8117306059743079727116) (lf 6912548903) (lf 6912548903)) (node (lf 1958031) (lf 127554087092256) (lf 1958031) (lf 1958031)) (lf 8523849851) (lf 16644636792))) (node (node (node (lf 10134560903) (lf 7084387492795500675124) (lf 10134560903) (lf 10134560903)) (node (lf 4362477615) (lf 9445471634152094990350) (lf 4362477615) (lf 4362477615)) (node (lf 6510338129) (lf 140750642741316) (lf 6510338129) (lf 6510338129)) (lf 3178765)) (node (node (lf 101165808427158) (lf 8707502788712033533960) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738221977645) (lf 114359947362336) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108608643271) (lf 9445723865418042146884) (lf 128108608643271) (lf 128108608643271)) (lf 3211601)) (node (node (lf 53328528777241) (lf 8781641045777941495816) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 120960238452816) (lf 565315) (lf 565315)) (lf 7449747505) (lf 105564391079976)) (node (node (lf 57727649128457) (lf 8117360102938608271372) (lf 57727649128457) (lf 57727649128457)) (node (lf 134155184283858) (lf 8781695102167609573408) (lf 134155184283858) (lf 134155184283858)) (lf 114852675792889672658288700) (lf 139654620758136))) (node (node (node (lf 110512261243017) (lf 1008916280579457088) (lf 110512261243017) (lf 110512261243017)) (node (lf 103366442524836) (lf 8707655914397899292686) (lf 103366442524836) (lf 103366442524836)) (node (lf 141302345490593) (lf 127558247841886) (lf 141302345490593) (lf 141302345490593)) (lf 3440927)) (node (node (lf 51129505521691) (lf 140746616209416) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557138589) (lf 129753378816036) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500738601) (lf 8191345275000580702288) (lf 66527500738601) (lf 66527500738601)) (lf 3277151)) (node (node (lf 1008911880453079196) (lf 8190993956846249820172) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468220762288046086) (lf 140753058660456) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 2056419) (lf 136350985551916)) (node (node (lf 128104984289417) (lf 8191291194421656813580) (lf 128104984289417) (lf 128104984289417)) (node (lf 8120885273) (lf 8117360116132747804708) (lf 8120885273) (lf 8120885273)) (lf 9445872513899808129212) (lf 9150341751067296202780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724190796216795166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 87970459942926) (lf 130304812916909) (lf 130304812916909)) (node (lf 12839366271999406669852) (lf 8781641061171104284708) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658083961)) (node (node (lf 1171471) (lf 1144050658216755320) (lf 1171471) (lf 1171471)) (node (lf 94300641436780481642561560) (lf 8707863079980758712334) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 59930162274341) (lf 8781587024572645507120) (lf 59930162274341) (lf 59930162274341)) (lf 3424567)) (node (node (lf 990895282651873420) (lf 130851011411976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9371810785588751483038) (lf 127555160834096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68726792429613) (lf 9445804944504986124382) (lf 68726792429613) (lf 68726792429613)) (lf 3449251)) (node (node (lf 125906229469349) (lf 8191048000041778364428) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249731208) (lf 8781641055673546145818) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443416757) (lf 138550948364346))) (node (node (node (lf 11074084997) (lf 6862999537914772619308) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 8707556835206096961550) (lf 131403519221927) (lf 131403519221927)) (node (lf 12913288357932669026390) (lf 107764756545596) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 1157564759124410592)) (node (node (lf 10268893319) (lf 8117197971152999383048) (lf 10268893319) (lf 10268893319)) (node (lf 137451571470490) (lf 120956614574106) (lf 137451571470490) (lf 137451571470490)) (node (lf 134705543946405) (lf 8781695117560772362300) (lf 134705543946405) (lf 134705543946405)) (lf 3342661)) (node (node (lf 105014166282383) (lf 8191237149027105013768) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557105825) (lf 122058944790596) (lf 106115557105825) (lf 106115557105825)) (lf 69826438291503) (lf 116558433779736)) (node (node (lf 11745419427) (lf 9445471633052583362572) (lf 11745419427) (lf 11745419427)) (node (lf 15101206729) (lf 7231970441589584003104) (lf 15101206729) (lf 15101206729)) (lf 16980598971) (lf 125358553464916))) (node (node (node (lf 13355901063) (lf 9298023803242437673012) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 114358739402766) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332689952801) (lf 127556637229126) (lf 53332689952801) (lf 53332689952801)) (lf 3326221)) (node (node (lf 17044376608787) (lf 90169080578056) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723839311917) (lf 129753110380576) (lf 68723839311917) (lf 68723839311917)) (node (lf 1071984270166999206) (lf 9445732872617296904260) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227993)) (node (node (lf 10625756967207516209176) (lf 8781650052977196253192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1459221260487139394) (lf 140751448047696) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8657936465) (lf 126455112319016)) (node (node (lf 92919941079177) (lf 7231970430594467725324) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839151175) (lf 103365099356196) (lf 5839151175) (lf 5839151175)) (lf 139105067180221) (lf 900818891721572376))) (node (node (node (lf 7379454317793297612932) (lf 9298167925027583557696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134153036538020) (lf 8781496933888400261134) (lf 134153036538020) (lf 134153036538020)) (node (lf 141302345375905) (lf 129757942218856) (lf 141302345375905) (lf 141302345375905)) (lf 3326241)) (node (node (lf 33537319477261) (lf 90169080578056) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401632412) (lf 1540156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835899593) (lf 8781695128555888640080) (lf 136904835899593) (lf 136904835899593)) (lf 3391845)) (node (node (lf 15235063971) (lf 84671790792716) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575462789254) (lf 8560009910810986151962) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2007157) (lf 13423198254)) (node (node (lf 8560118005452542083208) (lf 8191345237617185357836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8120967193) (lf 8117414159328276348964) (lf 8120967193) (lf 8120967193)) (lf 70927023726687) (lf 6862999529118679597084)))) (node (node (node (node (lf 1204359) (lf 1026930677478359080) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 103363622961166) (lf 130303739076749) (lf 130303739076749)) (node (lf 139103322218709) (lf 8781713118765142343716) (lf 139103322218709) (lf 139103322218709)) (lf 8658067577)) (node (node (lf 9961448981879698046982) (lf 9150593984532266614870) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16711622837) (lf 9445777878926756741134) (lf 16711622837) (lf 16711622837)) (node (lf 128108474425509) (lf 8781641067768174051376) (lf 128108474425509) (lf 128108474425509)) (lf 3326265)) (node (node (lf 52229017165851) (lf 7674638242969750470664) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567457) (lf 107764756545596) (lf 70922862567457) (lf 70922862567457)) (lf 138554371768492) (lf 3391869)) (node (node (lf 125906229436549) (lf 8117288045344570212364) (lf 125906229436549) (lf 125906229436549)) (node (lf 1827025) (lf 90170691190816) (lf 1827025) (lf 1827025)) (lf 13872528070710125199416) (lf 136352327729216))) (node (node (node (lf 13221798021) (lf 9297996777246626889772) (lf 13221798021) (lf 13221798021)) (node (lf 1071953480082833550) (lf 90169483231246) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 17114603743) (lf 129754989428796) (lf 17114603743) (lf 17114603743)) (lf 3162371)) (node (node (lf 10671546503) (lf 78074452492296) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 130852219371546) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074083391570215076) (lf 9445624786226239815748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)) (node (node (lf 8191210140627843104910) (lf 9445615746041636225032) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695665) (lf 140750642741316) (lf 141300197695665) (lf 141300197695665)) (lf 8657952877) (lf 116558702215196)) (node (node (lf 15503515783) (lf 108861046964236) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 8560172043696106668064) (lf 14430134419) (lf 14430134419)) (lf 68727732019261) (lf 136354475212896))) (node (node (node (lf 9740061028098481635332) (lf 9298167918430513791028) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318457409704) (lf 129751902421006) (lf 97318457409704) (lf 97318457409704)) (node (lf 70925010313297) (lf 122059750096976) (lf 70925010313297) (lf 70925010313297)) (lf 3260687)) (node (node (lf 837756402579759250) (lf 107761266884616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570810909) (lf 96768029491236) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 9445804930211334963268) (lf 1908841) (lf 1908841)) (lf 3195229)) (node (node (lf 123708011454623) (lf 8781713103371979554824) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 130856648556636) (lf 125908377215173) (lf 125908377215173)) (lf 7047094321) (lf 95669054717996)) (node (node (lf 101716705222821) (lf 8191237151226128269324) (lf 101716705222821) (lf 101716705222821)) (node (lf 122060220809366) (lf 120957285662756) (lf 122060220809366) (lf 122060220809366)) (lf 141304224653501) (lf 1135017067461705752))) (node (node (node (lf 122891) (lf 1008922878186094676) (lf 122891) (lf 122891)) (node (lf 1515687) (lf 8560172033800502018062) (lf 1515687) (lf 1515687)) (node (lf 1153045214564843680) (lf 140753327095916) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424553)) (node (node (lf 10478164998020038606860) (lf 8117306057544056471560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228341791) (lf 1802332) (lf 4228341791) (lf 4228341791)) (node (lf 1117020816129425576) (lf 8560289170271767347292) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195245)) (node (node (lf 29140078338083) (lf 96766418878476) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035271) (lf 127553684439066) (lf 128107132035271) (lf 128107132035271)) (lf 8389566549) (lf 136351119769646)) (node (node (lf 26941055082509) (lf 9445723834631716569100) (lf 26941055082509) (lf 26941055082509)) (node (lf 8255152219) (lf 8117450188125295378468) (lf 8255152219) (lf 8255152219)) (lf 141304358887647) (lf 954873082634993692)))) (node (node (node (node (lf 1089541) (lf 8265096200508301541416) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 120955809267726) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 138553499295956) (lf 107763951239216) (lf 138553499295956) (lf 138553499295956)) (lf 8658034785)) (node (node (lf 10403111059) (lf 9150621013826612281444) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 87971265249306) (lf 12416524441) (lf 12416524441)) (node (lf 130307766132933) (lf 8707908134668730171440) (lf 130307766132933) (lf 130307766132933)) (lf 3375425)) (node (node (lf 34636696870927) (lf 8707655911099364409352) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788228421268019740704) (lf 122058407919676) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 138554371768492) (lf 3539325)) (node (node (lf 8412526037914533249156) (lf 90169349013516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1958087) (lf 96767761055776) (lf 1958087) (lf 1958087)) (lf 1153058410180968632) (lf 14362935382))) (node (node (node (lf 1543626759) (lf 7822284274044454305838) (lf 1543626759) (lf 1543626759)) (node (lf 26941189365801) (lf 7305649321597894688782) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510338141) (lf 120959433146436) (lf 6510338141) (lf 6510338141)) (lf 3211529)) (node (node (lf 88520954929289) (lf 7231763262812585050120) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860085) (lf 96767761055776) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 8191345268403510935620) (lf 57731273252903) (lf 57731273252903)) (lf 3244363)) (node (node (lf 18144022470681) (lf 8117504215927661133832) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933595545776) (lf 127556637229126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449944145) (lf 139648446742556)) (node (node (lf 57727649128485) (lf 129751768203276) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241820741) (lf 8560280130087163756576) (lf 6241820741) (lf 6241820741)) (lf 68727329366077) (lf 136354743648356))) (node (node (node (lf 1188972293469052934) (lf 8412670162993851039802) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 33538930286629) (lf 7305703364793423233038) (lf 33538930286629) (lf 33538930286629)) (node (lf 70925010214945) (lf 122060555403356) (lf 70925010214945) (lf 70925010214945)) (lf 3162395)) (node (node (lf 102265185853586) (lf 122054918258696) (lf 102265185853586) (lf 102265185853586)) (node (lf 139101174472891) (lf 114360215797796) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274537) (lf 9445723866517553774662) (lf 7047274537) (lf 7047274537)) (lf 3342685)) (node (node (lf 123708011454617) (lf 78074720927756) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276696404100) (lf 130856782774366) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1666398940121808978) (lf 13423181868)) (node (node (lf 128105521160357) (lf 8191246158425383026700) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120885333) (lf 130852890460196) (lf 8120885333) (lf 8120885333)) (lf 139104127525053) (lf 8265105198911463276568))) (node (node (node (lf 1206988890263601156) (lf 1008923977697722454) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1368215) (lf 8560226076996030562318) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 8560172052492199690288) (lf 15504023779) (lf 15504023779)) (lf 3457327)) (node (node (lf 103914386186381) (lf 103363220307976) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 1949806) (lf 12953575583) (lf 12953575583)) (node (lf 7449976939) (lf 8781695135152958406748) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 114358605185036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 8560081968405024210970) (lf 114912455598217) (lf 114912455598217)) (lf 16712114405) (lf 13423247412)) (node (node (lf 33538124849165) (lf 9445732841830971326476) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810525) (lf 9445615761434799013924) (lf 1810525) (lf 1810525)) (lf 1153061709118554302) (lf 9298167905236374257692))))))
set_option maxRecDepth 524288 in
private def p23800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec69b470f8b620c1c156470982421a8c383c00701211c160fa825c8dff074c0f182808ddf010c1b346ed8076191c6928d368ce7008433946e980ea3632370c0751b991b4e1a38dd08da301d46c84639868e18e2351c0791b311a761f787d886a30d1c1a84355868e0d521a7c347069d0d4e1a3835286cb0d241b2436986920da2069c07901a5025603b8094812f01dc04b409180ee02421b3c34906cd01f603a807c810301d4040408380ea020a34dc6a30d351a0e35186828d1f1c3c347409d8e1e027232ec69d0cb9196634e86588d231c4c34843fd8dda0ff2367c7190e0918de38c86368d831c6438b46bf8e321bba332c7190cc919ee391867a851f1ba414746bd8dfe1b4235dc7090d9d1ad638486b48d1b1c44346400f8e22003a34bc7110dc1157e383855e87fb1b4c1fe43938d820e4a34ac6bf07251a4635e83928d1b1aec1c9428f8d2a0a3a32ec697051d09ce34882728cb71a34139409d8cba027231bc65b0139003e31b800e9c1b03e40434d2b80ee34aa705c03106b90f5e1db83d6897313c425c4e0987761082373c6ff0dcd381e353863e9c0b131c2b64e03806e0f0c700c4af06c117ae0f181d30bd537fe1e8839306ce1af438986b29bfb0e341ae40a7866a37d2049c04300ee0d2431f86530d66016402d809101260d9c05382f9034a19ca31cc0290406123c31c4dfb80ee18fc3298059012202ec08981629beb011c6fa4df9864e08cc12d4df7897613e26fac049050119ce36e8059051619ca378c6f1039137ce0838dc49be30f8402c46458d3a19126f7c203179d01ce0f3807180e200440394ded807a1b726f5c0bd08aa053a6f4c03d1bb1068e0ef82808337068c00a819a9bcf00a431c4339867214420f4c1e905011a4e13986a30d25198638986609bcb13f427d847f09a916662cc86349bc700bc0f081a29bc3071c02f4ddf8c7e1926389864886330c645934ddd806e0d7236dc6db0dfe1aaa6edc6490e2618fc6ecc0bd00b1052633681489baf25fc07a8b469bab0ecc2b647058e0a157a6e9c019033919a637686689ba300a424486389b9f115420740618dae1b1a02fc0610002017a6e6c3bf1b2119be34e866e9b970cac140859b0c69372601780c103ba01ca6e3c5af0559371601680868887110c208464f8d3a193a336c6ff0cd91b5e38986d68d1f1a3c1394dc38b0e178a6e0c035094e0d726dfc107010d36f6010807e9b7704240b546dd8042016a331c6ff0cc50ce637e86dc86570cac19c8280977b114422e8bbc99d711445394ce98d9a0eb2673cce719d2111c2288cfc99d3339c674843f19d5339e224845b08a6339a6dcc013011936de0d38d148dfb1ba437e4db5806e0d7a1ebc0b507ad35c61838d709b670a541354db182120f1a6d7c0590ca31944388863c9b5b09e413a813a9b57118c2124da98076369e03f86490e2618fc02c46c38d860e4a6d2c6a70d8d368e0148da180fe0eb46cfc64f0d3a1b32320c7090c811bde38986f69b3b0a8c69c4d9b81a20a9a390c7230e410a86150859e9b330fec09080d29b2f05741a14d959b1601fa6c9c6530d4f1c4c3534d91868e36360148d8d00f9363e1a3807f1b1b0d446c5c64f0d3a1aba6c4c6b50e121952343c70f0d0d1a6639186989b0f03ac55442998b0a0a64174818f04d13616249856c9b070a846b7468b8ad21792339c1c904e61a2c3394d81894a067a344c0f5164118ee31d86889aff16b42fe4d7d822e28326bdc2e9052235e62c4826a8e07048454f46798e0619e2386c70f0e1935de2c285e48d0b0a4413541378d0a1c2a09ac13504fa04da553caa701d62c726bac583052e167a6b9c47f09a11a1638c86849ae316c430046778d421c3c33b4d6f8afa167a6b6c58d04d935ae6158203136130761028c1c8de31bc43918672847316b42ff4237846e09ec11c45eb8252049414045e78bd615842f34d698b5e0aba6b3c0b107660f5a25cc57f0fb9120e2c385e8836306c424184ce896715842b483c6868b12cc2b184b8819b0efc50f40c5819a09e40624343868a09d41a14d658baa18d420f8d63854216042d14d6184ea09ec0f74d5f820e357601a80869ab70c0430041f1853e07c2194c33706520a02413c2170066022237cc6f90d531c243544825853207c4411c27b067d169614e85a4904300d41ae47e3806a02221e5c2a10b490f161e2856507951f8610480888cff1c0c33f41f3835a134a0f6c1ed04ee07ca3eec2a10b451f6e3ed87dd0fc20f743f1481f8546169240ec2a30b451f7e3ef8825104e0f7441047df8fbe208c1ef881e8fbf0f8c1f4881c8fb71f643ef83df0fb51f661f183e90fb135660da8d5788fe133a6aac57f0b39354e1a38489004a0d4a31cc07f0c9618e435483529aa319346a7c6ff0db535361a3848f06a5352e1a3848f00560d4a6a4c023038a016a6a3c29903d5351635686718dd219c26a1c0431a83089469b407f80ea01fa69fc02b1a7b06f469dc03d00b534e62be85a09a6f01dc0494d3580320054699c1e700d91ac638886b08d171c8c3454d3185fa08ea697c22304ad34b60ec806c9a57010c0494d2983c201b2693c6471a4b1c443284d23817e0a0232fc7110cbd348633087130ca5347e0d682809a3b0a6c0ac80c69a3706d426a4d198a5206a4115482d89b213944164d17835a133a68ac47b0985) (q (ReplayFast.packedGroup 6 0x176421147098cbe349438447d180523aba270c4e10f4d1d8e2c7826c85e71d943b183e30ecd0a2601d809684870bcc12181a505110fbe1f787d10fa60f8c3ea47d187ce0f9444343ef90fe1f441f788829ecf010c04b4ee58aea3b9231dc63b0e3d3d9634c87149b1f13a426f888c9a4300a46c74897808600ec48a48938046224601d805a8fb73484351469d8fb61a7444883e507c22252448c89307d6225a34ec3ed0d3a0f9c448488b9eca1394274888a9ecb206c27188169ec735442074f618d8e3d5a7afc3f50d21373e1fc80e71b9d3d7632586490d521b1c1a883ad077610f42114f5b80860da27accf451b793d5e22883ac9e8719246928f4300f93d560148f2e9ea700b476f4f518bde10ca7a7c10b041a022a0f7c29f03dd3d3619782589e9703f406c4f498db6104a7a3c22d1a4538de71b80d89e8b008401d871101221b7402c82f9014a08fc0d286729e8700040484f41807a0d9a79fc451077e0eb46d28350863f00a403e428985120c7a79ec1b5099d19de13f84d0863f072c33b831e9e77004400c81a09e73041c2104f378972358c1af4de78c6618c42be87dc9a9b0d1c6f346018b5a1802221c3f508851b0e03b812107f61b0c04844918c9619243548d4d09220d4a6fec0371bf93c26013820300fd3c061a48f088fc33c3c69546f181e23c04785430d861a181233ac0330fc1124601e863f0d66016402d836905161bc20e4c1c90cea124235fc0fd084119d635f86749e6b3c3c1d6451f806a084424f851e9e673cc46cf8f0a9e630084797c0f100f93cb63208de89e57008478c4f2988ba3c9e6f48f259e0e0eb2791c1071d51147e0468361083a147a71cce390c793c861c98d4f08193c7e0ed820b04b93c6e07e8f1a9db738bc1fa8eda9e3b0cec098c13102cd3a7e2ea8e9e9e3704ac0b34f1980fe3c4e3248f131e2f1b1c1d64f15878215b2789c03d0c8e192c358864100b20f941b34f1186760972786cf0d07593c3e32c86cc9e1b1b1469287169e1711641d64f099b3213fc7764f078c8a1b32782c45919d1136e26d83689dfb175420f4dfd895a37f2749c0211d263bf2781c6b50d913c066cf807c9dfb00f431f86b31df9018603084149dff00f403e86470c961ac43208efd86d2137c6f64efb9b3e01fa26dc4db1a750f5e240847f003a0dbc1ce83d69df30a540634ef7804a3862361c6590d85364e6c983529deb008c7144d4587a210c20bfcd4502fd3bce0dd82569de300ac24783549ddf010c0484eed8d6a1a52775c6591d893b3605e8ecc9d4b0e047524ee9844a025275dc0dd1d760362773c101010d3b9614385969dc716c418385fe9dc3044c38b4edf8422022276ec499095215b276dcd4f07253b6672a8ec50cb21b7a76bc3dd06cd3b5608a87169d9b00ec7664dcf877e373a0f4c1d503d13b4e74b80829da30c0c15643d9876e0f6272ac4451ca938a66f4803d07a238a26dbc63f0c921f62378c1a70de236da6edc03b1bb5198e1fc81150cc6034a767c019033d3b3608e844b1d8a3b2e0a5866d0cad3b2631e8d251d893b1e02882809d8b04740484ec3860a0ab2760c0c50e593afe021811501c63af60488d2700f93aee1828dc69d7312b473a4eb7838a34ea75ac29501953ace05e8d909d6300a42448eaf9d2e01f2756c4c909f13aae10b803301193aa6108808a8997132c1b74ea783ee01fa73fc5831cfd3a9624f8e0a9d2b3a546954e3f805e38fa751c58304d53a861e884bd110105e603f877f02f21d2274fc46d08493a7601481f71d37123474cc07f1d2f362c1a94e958ca63a4e324807e9d2316341374e8f83320674255826a9d1b175428d4e8b8b6a1032744c3d106cd3a1e34886e29d0b06ec02d40579c4a194402b4e819d0215b2741c16f1d03131c2424e7f852e168273ec01b033939ee2568ddc9ce707dc0de8e731bd939e614b826a9cb3396402c4ddf9b7a377c36e4e7783ea01fa703c021038a393c70386dc9ceb082c28c4e739bbe36f2726ce4d1b7939c609080909cdf0f443cf4e6d9a4e34aa735c6b30c92020a71dc0311c7539a62ea85149ccf0dd42568e0a8e27082c3894e658526163c1354e6384221f8a730c6470105397e01b84ad06c1397631a86331cb716b43024d85860e16c4302449d893a361272cce0706a1395e2c78db28e2700bc0ec82571bf209741178d230e2539561fa840e9a4703046914e2f87ea38ba0bbc177001d394e72883509c9712347254e518d621a92727c48d06a539360148ded02f60d4a725c353097a1a9435883689c9310c437386b69c8f161c2f24e458d6218f2721c49f0a3139060198209010938fe0f080689c7b0ed40514e3b86ea012c03540b7816602dc00e4e399a4a0242331c6630cae024271bc12901ba38d61568dc71c6715a42b083c9084d38c600b806a9c5f10fc2074e2d86b612c62c584b09c57381c1a94e298c7a1ac41b34e279bea01a2712c03b1a81388e110825c898b05bc2624e218676058270fc33b02d138760f3825a9c3700a470cc3bf06a1385e19d825a9c2b0e442084e138bee18c2708c5f91c1f02fc37f4dd18062012c1ba806c9b9b197c1fc80d3001a1a326ccc4bd06d136360178d8c9b2300ec02c4d8d83b201a2053c327014d1f66010807c8e4700a41a8471987a21bba38bc03b01211c4e0538068898b125c26284848e23) (ReplayFast.packedGroup 6 0x427613f8277018d426e6a590158d52405284cc3d10861425e0568280a12b1a9c6a58ad4a127152c29c8ca0a123152c5874d118a8e155c688508f889e2ef20e8c3f901ce103a0d1c1d10345423604f80dea1171bf42884431822e0fec218506d80f241b2844c0ef158d421e0cd8d7b04b939f60098e7c8f7b1ef426e87bea10b07fc5ea4d519aa2020a841c0ef20f9420619782f0971f049c06d4b83970603a407a8b8e97072e0c0758caca0ff128428c507d959203d45604d8b8106362c1a85077a0ee2f7a097c231025e026a475c3f907ea23aa83dcd2300e141e6197833b164d41de0ff8c38a0eb0cd40f2825ca0e7083c5e5c5df0a2d2f0e5e5844d178541c61c2806ca0df083c7f24e5581e2395226dc03d09b5415682a8f7aa0db0fec346506b807a3662132c1d704c941a61df8d2083bb0774034426584ca066a134c58d04d1419e17680fb0561159e2b08567096941962ef81091b55406680c86c4a0c70d4c803cda5204905fe015817e8cc7039c3314dcd80f237323f4cd7f200d0ade3f482b69dff008477f4e4b8056392a699c0251bb10a1e1c18d32826f0a1c09b4c1d83fa30726f7c2051bdd41860158e4ea0bf008c7274d35870634d27dbc02f1f6d1f5623687d4a0bb18a46ce505b806a0d6a3b1c2950ec51f262f786198f8e1e6c30c87c8a0b30cbc12e471d84d6066a33cc6790e39415e02583791a5941566d28352a0a7128473a5051890e1472827c0fd084941366ce84fca0971b1c7bf504983c201c2295c52b08653ff60178ffc9ff30e0c03981e71ff20ec2823c129064e059a68bc47f09d6345a822c4a71b6938263918e09063d410e01a808ca0830dd4705503f86fe382a757c03d1d5d383e07d82a90252035a37fc6ff00d6383c03646ff8092011c69186ff00e140f609580fb01b140ee10c8088a073044439a4fdf80863f7c6a14d2d805e34b281bc5a10ac615fc26a84f8a06b0a8c2d0503380620e04699503180523cfa817c5050d1940b610e87e2a0570efc71750298d4a1abc69286451e8937ee01d8dfaa04f0294339502588820eb2811c03b1d893b2601d8ec91bb140860128f3ea03f16042ce501d86fa3772779c2231de537762538ddca03712f43d2501986923b9280bc6410d923d5a80ac6c91efd404e01e8e88a0230df424f835c8d97103c6a786caa01f1f647b0c6491ec14036018837506b5402e35286af1a4a191469b824500b505fe0bf83529e0301dc0218f00a0130f4444083b387660f52772c3f50d1915d61ce83a3099904de2ba81371dc9401e3018d7106020bba2cbc5ab0b8d15ce2b984e7051b0a342cb4c77840631da2bac57504c140162c48268a00718ac14e8d38a003080c5ea4fff82123fd27fec1d903393fee2be859c9ff3057c12e4ff78616180a7fac5d908493fce13f823a9b6f008401d8db700b509b6149858d031e09b27f8c4870fa10a5e2c182970b453fbe14b858304d13fb6347867d04553fae111825a9fd3163c3424fe78bae146a7f2c5df0a353f8e35486949fc3160440e4fdf9b1236627eec81f079601c2375c6590dd535161fa8d449fb703c40404fd9805a3ee27ebc10b1f9d3f56080808c9d4f009c7534fd38bba15b27e7c0331f9d3f460198213011137ae18980f31bd53f3e109808c9f9b0a541334fcb809601b27e4c0431b313f1e2b48561079100fe01f811901213f162c18db29c7338e402c4dd3822602ec0b240118022374a75bc0231d6d3f0e0218d990d72196469b4fc188fe13327ccc1130c923e640b04e459c8a01727dfc02d011134ee01e8d3b1c8a36626ddc32f1b753ef6082820d010919ae0808dc4829b04540a6866b1a4a02527ddc09f024a03627dcc10501093ede0e7816d03313ed60ec825c9f6712ac24d856c86bf00c41af4fb1871e0e541c54faf852a032226dc0250d8e1b1436486a70d62190426d83529f5b117405e8f84842f128410b85189f5708640454eeb8e32010c77586b89f5300f41e88e4906cd3e9e1fc80e701a53e9601283509f47116c1d64fa18702382a7cfc03b1e8a05ec36e4f9d807a0da27cdc3511c1303847044f9981c201f236dc3510db610327cbc0c5017a1cb27cac4a10a2d3e4e2c383c68db31b647c8c6a9069d3d8e2eb85169dfb0cb40eb825c9d8f118477e44cb9ec60202028c0510995013e0278ec69f1f04042104f8d806a0d827c5c0251d653bee1d681f51df51b2e36583ac9cef192473b4f8980761c5c3288eae9f0f038c18f434185360d02065c27d04ea032a7c2c03b1f073c9402c4ecf80223b3a6d3c03b0042369a7c0c73b07d21ce2761c0dd1d8603627bfc45d07593df600d819e9ef7113c1d64f799d9e01a27bbc2b50ef93dd621e83ac9ee707fc0414f71820e022a7b7c4170b0e1782521cf6f147a290c2448a449edf3dbc246848f15253dbe53c848b14ed1fb6085808c8fd700dc1b047e9859a0b4c1608846857b1fac15b87e905661fb215bc7eb056e0af44184837840a20da6c7cd8f1036137440c4f6d807638e402d483598de081461a482f888e0eb23f5c7eb105e0b2441a45998ba616627b5c10905dd20de0ff8bdc8d071a0c41c8833056620da341c683106a0afc418468385720b2c41740af8d061bd2055c0af015600727b4c3531b4a0eb2757c02500b136be014807e910700ec6d78d3690ff13a43a647d58212))) (q (ReplayFast.packedGroup 6 0x19e423786fd03ea0594468442b885605aa37ec02906a61abc3278dbd11a119e6004805d0b52171c244802906a61abc32286a51a4a0cec36981f5120a00a4338c03b00b606ec12a82231a6d0596244802906a61abc32286a51a4a00ec02c8eb100b602ec07081bb02ca0a26144825482ff05fc21145c78696100c5a445a9801201741a58403149d10ae056816688073ec42cd42858da60024511417f9fc218d202ec009067601042a5817f00ba080c71588f880bb0104004823d0c7201720e5cd250c823d120bfc00902fe01020c0c2cb0eb105fe2a5833b02fe38ac485417f82e608f402ec02900fe192c32086471a4a152c485803b0e22024402d81a505f200ec048902700b10106004854b14a9002602e842b0e0a1bf45298c491a8a123c526833b03ce09740fa8e1d0446135c303823d005201d41a38d4b0d5a1a9435786711a4a193c04180e108060ffc23681670226316c27f90bb0d1a025c2d48009008205fc0c082850af20b5c0e586790b8d100e19d81e704ba07d45268029068e2d3427f840318a931266a28a4d0676079c12e81f51c3a088c014839f1bf208bc6a586a50d5e34943278083189203847b38d23022638826a2ca4d15bd294e3828a4d0dfa293a526c3830b351bf619d870503ce09740fa8e1d044610ac01486fd00fe191c6928d2b0c72249429c8ae8924b0e7c5e946fd94761bf419d870503ce09740fa8e1d00520e7c6fc822f1a961a9435786970c9e020c52680e11a4638840b58113087a119c2368a531a8a294237ec42b1421100e03a86ad0d4a1abc37e868d0c9e144420180828e0b10ac02e8639119d166e23783b08857076c19d8705124a11b4509859b08560e0c1d8442b88563fac57a50b78caa1ad438c4feb8a722bfa215c33b1c3a088c0ed802f1f962bd40148075068e01fc6d18d4d0c8e1414692868d012a34ac21583a31899166e492846d00ba00a41a38feb216e0e5c874859b01c203f40418647121e13fc87150b99a56240a85bc05d1fd62414817c53911c93fae1cc890521ba24fe1d18908924b076c19d87051426076c02e833b127e11bc1d8825d04b60ddc1c18207044611bc0148907077e0d4435286af1a4a193c04180e101ea059c49281131ecd3e6e13b823a927f076c19d893f005e38741118fcb20d23e6c5a34fcb86f63f2a7cdc02900ea0d1c03f8d4d1a42368c32385051a4a1a346958401189524fe7cd893f005201d41a3807f1a9a348429c8da30c8e251c200902e9f373e6c49fd069127d3e6e0148075068e01fc6d18d4d1a42191c282868d080243741d189409b1700a41df80f51b1528fe103825c942f03d450b447f88fe161427e44b7840628da02ec4b700ba0cec5098e2b007600a46de864b0c82016432486c70d52348451f90b69ed70efc62a44a5894a16240cd44c9877e2a2a25bc4c9067612dc715c03b03ea00a46c9822304aa06ec02d8dcb8a1638aa6c9c0290e22142c6c944b78992081410181f51f3628dc236833b03b6292412a81090bb23dac11782330c6216c41588fbb1b9511fe27e84fb08fe12da264c4c9067611b4014807f0c8e349432586410076016405d805b037605a412d82898226088c1444e2382260592339c0a505f2089c3394a3f87d60eb2248c0290921132669083bb0faa18e4014807f0c96190419d850300f63e6c2648e23037637b41cf8a3e89933e6c2908d4d090e00a403f805d09ae08f40ed8feb09f213242488a4c9fd701541a5839f070d3e6e02e8a1d147714e451344f3a1721a9202ec33b08de01742798a3b1c1319243538e08947700ec31f86530dba1c440dd8fea89e7017423783b106763e6c0fa8203040a09740ed84f3217e28ea7cdc05d072e11bc1d883771f361acc50d803d1d1228822cdc5cb0676059c0b5830d015a18cc2cd80c89f3700a432486a71f36020a02ec39908de0ec419d805d03ea096412e84f30c6618d418585ad072e1812066c0e102cd0176237833b005201fc02e86470c9600ec69286410dba01640dd80bb04b605a41118113012d0176014805d019a0d4202ec46f07620ddc50d846f067600a4357864f010603840b580bb0c8a00f402e81bb08de0cec070816704b60c240b580ad00aa08ec875c277019143a6014841f084a0eec0708d8aa1cf0efc56450e582061092871c90920da23a26f8cf41007a37c284cc44b213143861d18b5ca1bf0ccc31850dd888e368a86dc45d1b45436607e80da85bf0bec16f8dc6a1af18e456f4c0998123532677c53b0a9a33ba604c48f09123022148c291050143561018bcca1a7087c3af50d1890e3532694c02f1a51433e0fb8bdc9f7300cc7dc50cd9c1a004c09380f901b1432e57e85510a7230b2864c3f91561431e7818e88a0f70e946344c859926321425e8c969f73084c7dc41e983d241ea862c3a10709430e2c6826aa183395c1358589084542fe2ec863483bb00bc06081dca17b42c457a50bb86a61be637c8510a1731ac480950b79dee2d1a85ac3010c0542ce1118532a16342a457650af9e7e3092793c45d004a3c9a856c6c70d4e3e9436486410d8a1ac47a083e11d5d42ae3538ef6800b001477250a98aa22bf2242c16f0909429e1df88dc9e5b3cb436450a58d4e3e920bfc48f02fd2e6e24784891735428e2a88aec813f027c00e50a180563cfa044c02d1b8a022484fc10b0439) (q (ReplayFast.packedGroup 6 0xcc46e5850d0f51372e69c847e9b3f23b457a80290a16364e80a83529aa73c2c6cf8f5498b734ac2948f5a979f03c446e4041808223425d0c0a10ad901060208ba10736354c3578645179e23b25f0c32d04b52e86020839b1741142624390870a121da25eac5090f512e860208ba111da0e54014807f0c96190405e8de91b52286a5cbc63900122e5a5d0cafb008216ec1cd88ed040a00a45d0807d0c9619045e7cf8b14252e860fa802901c2038c5098aef154600ec5d0848706a61abc3228d329743076c0cd8e7d01ba0b6c12e4a7d8c8a364251dc0bd17a501060208af4920b00245d3414580fe192436386471a4a36a438b81450759010602086fd8a962bea020c04115e908d63588646808323440208235120a0e9c014807f047a135c29c86fc846b01042dd8905046a3c9c579423583b608140fa8009046a2e8412a83310a9e2eb211ac009046a287629c8baa920b0e8402048ed80122af22ddc63915a9010657a88d10052284c0208da91a4212de1f58da2808307d402084b703b6095a25bc205142618e425b8e2b06622f3a25bc6390a9e2f82248c6c70d8a1b243248d250c821f6438b813f1b21010657a8041044600a424888b70b7628ec03f86471a4a42e2248c0410446135c11e80291b2623b425b853900fe124450d44b78446364c0fa8205120a12da476c2231b26010426b823d0052372c29c807f0922153c53e404191da236c4768223149e0104376c6ed1b79010602088ed0c722f540fa820518b60cc458d48ed8082002450e8a3b1b4611744764a3b8c7223bc0fa820518b60cc447f4a1d84460e7c6c98a3a920b316c1988a48808301044828a1d008316ec11180411b2700a46c986ed00fd372e1118dca943b088c50e4dcb9b26010250ec0090052287444180bd158d365619d8e1c850b0a1470e4d8b81f605826c0c3a71fd5002600483a71b022bfa3eece5d1bce1f742b0860486df14e41b74d8180120e6c6a2c53915e932a619d825898b7076c12e40cd819a020a132c20704c9315624790ba981301140978d23045a0e4e70e815301350dbe29a853719e10c3e1c98d4f08250a26025836e80bb04a4187400980121b4c02e4009840a2bbc02e8c090012284c02e802909120d4c35786450d4a349419781f505123ed44684c49897a312a02ec05d15f515262358424801301740048549180b30146a64c338cf22c9a344c68916a530162478c0498130384758454984062f6c2a48be0851300ec6c886dd017606ec1448160980b12245724bd3807638e2170c2e101b92d3635386c50d920d4c69286411f3d171e31f86531e8916ee2a7891080bb00240148a1300ba07d410185bb1ff2171c6f7832f04ba06ec477803b1b961b722e3c1f51ff2081428181db02fe095c59382230b8e179c61988ff0b723bdc3d486a506ee34946958c308b8f11ac1cc85c70e22294e70486528b8f14dc49445bb80ba080c50985bb0b8e079c102820303ea416456c45bb83b6017410280090b7605fc59345bb80ba08142dd4a3f9e7e2bda47ccf3f18c919ce1028aee8b77076c0bf854f16350176004805d0b7619cc580467981ea2d62339c3990c7214dc57445d39b7a233a2ddc67900ba002431c8aea80bb284c26b800900ba16ec2e98a3f02e608f401488e7007636f46d486470c962db469286410e2219cc04845d383b608f42e9852109ae239c6de8d4d0922121c5a283771d5916ee02e8009073228fc1cc81db02fe08f428188f90bce14dc2dd4a3f83b60e0c69a802f20ae34a451bcdc90092379473f8d810b4123e626b846b07620e541c1853711ca36f437ec491168516ee26b85bb11aa36f42488d4d0c96142435486fd06ee1ea237ecef7195116ee26b85bb0dfa36f42488d210f520ddc382c3bf16751bf66c588dc8ba7076c6fc83831a5201c40248d2280bb284c004805d0ba619e62a78af48ba700a46ca81db005e3f2c0148351169e00a403f86471b461ac41ee86ef168916a603f80430c8e368c69086b11dad017602e82030b52284c2e3cbd5040623bc102854f20f238aa2d4c05d1426076c46881f51a5e364a142c257065e088202ec05d15e905fe1978a3e80bb002402e854f005201fc32586411b4634841f58d9111cd05962438e9880bb0024020c54f1451002602e8009067600a4020846f0b360de40bf816503ea080c7da825d04b2019c111816b1c3e0384089828509120d4c3528d251ece2f4a142c0290b5201f20b2c33b08de166c1bc802902ca12241a986a50d5e3494327808301c205ac0b380670226096c1118f6715e505960b2859b06f211bc19d8029050a019c12d822300fe16a6323864b1a4a1aa46a58d2b18090a1619d802902d6387c07081130106191c3258d250d52352c7778c0482cb166c1bc846f067600a40ec8fb504b6081c1118165050a12241a986a50d5e3494327808301c203d40b381131ece2c62142cd8b1641059619d81d904b600a41cc8afb09120d4c357864f0106038457b846f02d6059c184816482ff017419d828503ea080c7da8a3682cb05fc1cb85d30b96181440e863280830024020816504062f54101854b17b50596604854b0c722b92020c05d00120cec0ec8fb504b607d40208af504460764014807f0c8e152c29c8d2518e234dc6fc822f0072348c6c640418082293a02ec00900ba16a42e384890676) (ReplayFast.packedGroup 6 0x11403480131aa20dec829812f074a049c7d38def1b8e15a42b0851b0a2a0f54137824f09de02e41528280954f01ec1d38aa701322c92553caa715fd2c967108e1f08da043a553c543160113b619d846d02d506e655380e901ea2aba096c1e7008a01a400a83a702f60e94056837b1aa204bc04d8d9504b604b4093833502ae0f6c14081b909da00a434e83bb06a21abc32780831b86150c59280e9156d370e83c80e9157105ee74c817b1b8607d41a580ad20fe43127aac0290d4e0bc20bdc3a515ea3fc42398dc3157a02b41a5908f218a00a40f3874b075a1b1c32486a71eaa0d4c0bd8ae09fe33fc46e181f5015a0d2c86285df03ce0cc423b8bf09fe312dc6e14feb84d2401428b4331841e0cc27e9c5d50c613e9e04c80de9f3f14fc2a98c1a9bdf037c06c80fb055902b605683a715f637bc57a4f478a7e2ba26f7c53f15fd2eae29f8acc85630c1415845d18a7e2eaa1c9c5df21c902b602281e700e202b40978f47015a079c0388045072502b60f38041074e02b41168afd074237942e881f51b872af486d8af48ba30974801851a815b079c056807085c717447e942dd81be036416e82e304b930de56280e3155520de2108dc308490a6e6f78836815b011404d825b015a0a6c06347338e66185439f4837906e30da7c5c0431c953d4621580c89dfb0efc5aa4eb1959e03bc59142e1833639f41704e398aa62c9a715c12116b9346e0eb81cd05011c1e08a87071f4d2d360ff8c348dd332bc22bc543164d05960b28afa85e341441a9417982120cbc10785df05e241cc136905882cb00a474c845703ce05e41c1839507320ec4038826703ea0594249c51520ba13f2133c2570a32146c249905d1a3613ea0bcc17904ce0d1c5a68b47158e03c47b586e8969b00a45a68e239aa62bda5a6cf3f1591099e74c905302f2099c57a802900fe192c3548353090e14542ea802900fe192436390db1f462b4a133d06f096d05e622b8e9902f235441338d21147e3daa133c1f520fe388c014826703fe3cfc58e42679e7e2b820bcce9908ae284c0bc8af5005201fc32586a906a6121c32486c70b5214542ea8b4d06f63e8c5a24179a0a635440f3802903ea241483a825704ba121c133822306760d4c35286af0d52349432786c902f1388e8428b1a82f334ac0bc8adf1f462baa0bcc02903fe05e41bd8b18969b079c8268072800f001c7444457969a115c71c8d21214e00a403f864b0c82191c3588d211c560e547114e3991a2284c0148e39090e3ac41a94ef3a0fa420c0788b1c9d6300a40fa86d29c73241474c4b4d88ae2d34468802900fe192c32086470d6234847158b59872a2bca5a6ce9903ea3f9448284a1096d24160fa8518896f2bbc0ff8ad488af2bd422b8e99142612dc48284b700523cfc46e4905805201fc32486c70c961aa41a984870a2a17547d188e691db23fc0ff88ee8ce709542e3c2771c71115e5098e990ce62bd422b88ed169a24146a9907d0b8d23b60fa802911a21b4c1a984870a2e17545808abd092223b222bd06f08ae2d364668d5311b9115e0fa906f00521b4c1a984871bce2d341d689051aa6115a482cac9120a171e01485c68ce73ac43398a3f16362d1c07a86e0947f00a451f46739d622bd419780291e7e23745a68fa316b2379c24383530fa203843394b4d80522d343634eb195ea07d475883ad1f4610f45f885d516012fc628b8bf108493ac60fa80290d8a1b2469286410a122342756c0bd159d19ce01d86a50d5e1aa469286450d9219ca74cc04115f939766ce900302d538e613a823a9c5700a46f84e239b7a192c3548ef7189535460f3820f20b1110e01480f51aa216f42214df7a0e6371c28a489987a211242f788989bcf083c7b14dd9890e37da2d4c0290b5136de17d825a9b530ec42348399206e379225bcd21005212dc6d44d2f89aa13da5f8c0e11fe12eb6243905488af115c5d645c78fa201f46db864902f6171a482c0290922050c1d648ed88be0eb20a3c6af0c8a37620a1c143028e2f4a369c6a50d5e349432285088ce736441d68091017610f471146399de61c42284c03b11223bcc69b432987f604847a84041805214246978041074e23b419484890a6a0d4c357864f010611fe0778b2486530ca457d40419a5e1b4c69780410ce60ca4284802908fe18e482b8b2101de020c323890517e234940218ec51b970e5c6334bf186522cfa482c329144518e623f8d2f06521424014863901de020c32586a91a962b9231cc63917e111fe48283298a12010400481e708fe00bc3398383050e01c40248047065207d41a090d109f90d0615180c68653095c12e82fd06520d02339caf50a1219cc86d88ec9b3f12ec8594d2f8a1219ca5cbc0dd01b20c1409c45bb87ba1bba23fcb97008216ec23f90d68b770e0c86b447f8b7601040f38503069611fa5ead08916352e5e5cb85bb9bde14262dd804117aa076410385091a99301603f864920952f562dd8c05008234bc2dd850306960e0c0f3847f876201c423f8bd51a9934be86b85bb172f436c5cb4331866209722ddc5bb0736367a2ddc1f5008200a46e5848906a61a946928d9f0b76076482b8a1315e634bc6954dcb83ea01040048d9f1b962bec0ec802f07060a1c77e8071008e031a23fd05d08fd372e02082031b3e0d2c5ed81f50a060e0c0f3825d065a)))) (q (q (ReplayFast.packedGroup 6 0x102c20487ac903327c474c8cc0902f14e467f44d989b2205c26f8888902f205c26cc4d909ca2062116c2fb05590136026822d013535ae14a82fb04d615841564d67880e1ce42028736880f1cf43d884070f712206019808689a70d8c25e83d109a602c44404289873a0a22248c02109211fbe0108dda888b047422283f50fdd1b8e0138da08a5704741fa84590ca61b8c295809498ab00047624bc5823a2f4a5dcc0251d2e36f25cec59d1aaa15f428a4b9b820208446dc8ebb0a352e6635286a91a4a1ac43648eef0dde10b41d648338baa3b1c21283bb1065018622c80611e15215e38c8e511a9505c624081709097215c159886e8feb0ce420a46f78dae1bdc3fa430386962e6c1818bc490573ec41d8482980563152368c4df1055122e27484dd09c620a2181c303173a12345dc43038912122c5cc42ab85560c0c6db41eb84f609d40f542d98da2192416c8f1690733cd4777483381c21b42418c03d1f050b662dd864685a30ed406e42cd912218fc353905e85930b2416682d905a6213a166c2c910720b5c41842c9859a0b441648832908f3d94153432185260a02185c30b1cb50c763128d7e84e30c84138831c85870b54161884686eb35ac5e642b5856a0b3c163884a8513012c1ba80311c7601b46b38d1705113b167bd8f0f1d890f5e01883d69a7b008c69e5093837a071c5724cef8aa233ba7cac1fd21a934462a88d109e7315448494f3188c63ce2069c02901a50f661058f94816b02d41ec4d99804636626edcddb1e6144a601091279e261f6221dc70f087516ee35885baa24b00f4863c447218d373622483fb204d0dde1bb83b088cb119458f466381d604546e686471e5e00040018662a247012c6945121904e43fa88fc03521e5224e0de8892a23b008c7d6511b9b8a0dfc018806b02b60ec288cc035202142ae71290ab0ca5445e2b58563078d22362c984bd111937863288de08293052432b4e31802638c2867c1fd219d362e07a8d8aa22b0fe421f81210fdd361e6c38b2c802f004c00b806ca22707dc0fe8c0c964b2c944bd4e5585fa0c240b448739dfa2cca30cc6190c1e185430588729a6734cc32a4875878a1e7236fce5501e23b6436f80010c9e3cba1ebd04106ea012c1eb8874a18f431c1d6511182023572887c1010422410a886c447075a3c0c38c510b890e3e32884cf8d0a2a0eec74550eb804a3eb20a6c22508ba05327a5c2190fd939266928d409c7b194c3598c5a9c2704ac7a5446788ce384a0a3cef7004a00ec0a34e1584323f9a43ad04109624032438c1151ddd1fd670a85108fe302b40b247ef87a23924377462d853a15fc31685a0857b12b481f42b7857a0adc3fa87ef056a1fc23fac2c705761fd213fc27f10e221b430a889c90e3184c311887484ff188430f860f10e1035613f90ea816702cc06a8e3c8dd32c9c2a986e8a20f2b345a980f113094416075807ca17f00ec08a866300062f4a0a2c021217e07d40a243b7876e02d405147478e8e091c3a251038c4204da880c20b03b612840cd4fab820a3eaa87fc0ad21791e063c58781057e1ee287ec0f91b8943ee3c3877f05661e4a3a7c4dd09d21d3a87cc23b04a543de87890e4a1eb114467450f3893e0dcc1ae50f18bae086a7aec0290fa201fc0708f5ca1df0efc0e850ed817a1cc2872c49f0a29378e10a84a11bc53b5e76b83aca1c700b481d477d8efa1e1415f87989e871b1c7a186c4a17f008424890bf075a050c3ec50d780420512868c20d02191c1e38386c51e151c1e692865f0e0d43163628f56a1830f941d650bf8042191c32590bb9a4a19042844e4d8c921a9c3228e4ca14f0dcc8254729838a1ca2847c45d0f2942263c5878105661e52842c21901190bae10781db09423e54175819a9c4303cc7104ddd86e637727b4c0270de13cb62438f689c6b07cc7e081b1033934ce3208d32860b0404773801301b203741828e349a8b2af46a28dc315e935168448af5210a02b48538d45211e3cb447190b39cc6235a796d0b3004642ec7968f0aa1772cb485cce6316a942ce56d8e6315cd423e056908f11a1429e05688d1210a2bd429c908f15fa147c578508f9e4e2bd2844c6752109421e14a90c0a10b2bd44ba80ad157a41fc46850838b6a105283fc0211e5141f62438514a0db175428b505188c2107c31883c10bea15b2826c0ad11a1412e24f8358a06f083c24f8bcaa04f0f4480985ef202b1adc373842e9f8f008c7e35005a02626ea7f8c537199d3f1e0e28d3a9f4f0d241fa8e459dda404a6ccc03d038a39146cc4e218b8610526f7c0ad11ad370e29f8afa969b000474440ad815a2d326c5c0271ee5148e20d851a86cb148c1b240ad873602b429f8af4815b02b457d4c099b9a1b525edc53f13091b9629f8ae48cc3009c60245e397a2080c4da44318ad2178a058c0b107b5045e61781ff17a1034e0138ada815b011481980ad15e1001e1e8811708620fec07286e30dca198435a800701a502b60568b4d874e2bfa056c39b1a8a02b457e42dda0da260a088c2dd02220362592c3bf13012a9e7a98974906f154c505468b88ee0fba277c9d301ca2662056cf5312ea0e6c05642a5906e3f1c21040ad815a3a620bdcb4d17b504be0938d8a825b159434540ad869602b4862817b20a6354425b8af502f630240bd80ad1aa204b4553822d03ce) (q (ReplayFast.packedGroup 6 0xf8c3d344ef80122c8a273cdd3012104e613c82750271119e0de802306c9108e41e8853058e219a205c3f51e410236108808c8813008c7944407807a016c26f8f9c880b11041fa86ca80d7079c6fc806a80df012c1bd806e876f00ec012900a86eb1b247ba436f88c220ca1b2c03b112219446a0433d88a23682195c0ab018d0b360e282cc864b1f8c8688d5c8643080c6de430986fa0d7214ec29d0b3d0c06184909684c315e4165826085ff160481a42f78b0639e2174c1e71f950b961dd910a83d31f8c84f8d5c83ab042c2ef842480db0f441c8844700da1b9c292842e80db0f4435b836480d701ac024804703d101ae035806d03aa348a16dc449204d0b1619d8466854f084428c429589c61e9a148c4d702c909b66928ed4849f3a64599421f8ee61ddc3088778832708943b74189843e1d5a0a9c0431c91030e0828d5c81471e0c159878e80cb1edc3dc86090f75018e7d780a300c60b9c174842500ca0a5477c8d6d032e09b403180c303260a44068c04900d9030e03182e71df2028c19782e901a2093c0618b0a81a30a5403182db05ce3be40a9832500ca35b40c4819701a2028c153826d0fbd0a9e6fa82a6849f018c17280a301a2093a153c01d01b60eda127c24b049d0a461ab83c4851b146c1a241f98c121d520dfc20318dd06d64dc8c2503ee2f5a032cfaf00c60b940328763052a06d40dcc02f037d026e1ba81f9133d0216016808480cb028c068806305ca093c03182e705d2030c068806500c60ba43d087a90136143c14687be813706e404d8b5481a3160c031829501a10196031829500ca160c068c2a70b41019e1ce838880cb019405180670372309414a80d0851b0fa43d7406780c60b9c17480c280cb0a5406480631df20c94172806700ca0a340998290851b018c1728ef91fb2057c0dc809b05ce0ba412780c322260a32153c333018d0a364f981f9134d093e3b2876707d21d820dcc0a30371073e867837483733ebc03182e705d2108c3b182e5005e06e40dfc1cf026506e603181931df106d60638193864a348a068c063065e031a061c1b91acd026e03182e905ca1472031c2950326018c7e681cf0191018e6bd82951d46030c04d8d6b0f1a0a54031819304f60cf40af8d6b07d21e2a04dc0c3052a018c0c9827b067a057c04d833f0c0e054c068840b0aee0b142d582ff0e361c54386869904d616340da81bf07d220242b9880e837f018c14a819304f60cf40a98740836b0bdc6cd40d1852a018c0c9827b067a057c3dc81b50187395c3d8829500c6064c13d833d02b2057c72b84230f5a026c14a8063032609ec19f8607067a054c6b58e570812030c406886105ee034416285ab054e1a6c38f826b0ade0bfa061c09b08120a54031819304f60cfc303833d02a6057c6b58e570ae2093c14684e706020b1458181bf038e2fbc4938df5005e030a180ce57052a430c42f428d8c0e10242b8828d0e161b043c482ff858a165a127c80710220bdc06882c50b56211c2cb409b9f8a018c0c9829504f60cf40ac815f1cae093c39c4045808a026a127c24f0e6d08be39e873f0c121cea0c9c19300c6395c117834302be056439b8e7f1f01093e1f4873a845f0a5419580c683270a540c9822e830b111c5de40c381c2421c7e680db0186038c0c2808c845f395c6bd81b901c2421c57b41b981c2222420341b587d21f120d9cb27163e113458d40c3852a1b42051c2950325018e14a80c903660a541358565014616340618fcd00ca018c0638327113e06160c2801c83670a540638d6b02a6056406d419382be031a099c16d0339038e0dc8db712f1032e3b382c10f19030e7e68db30b060bfc06181b51a3a3904065815f0265032e6d98583052a06d406182ff080a0c9c68d80cb002e0322065ce571ad60bfc6d985890b06163406181b5080a054c1938291009a346c19d83b11a3a39046da85610176035c0658d2d0366064c127822f0a2e038c190816506dd064e0b68257032600720d9c5ff045e095c1058300819735ac6d9858d0b12160c68e8e5705fe030c0da840502a6035c19382911a360cec1d88563017601240d980cb0022082c18087bc880b34747208133a20e1cd2071c60b16cd030e17f8d6b052a06d468e90871c82057c06180ad03b2005c09980d901c61cd2180ce410602346c026825703ea06546da84ef103226444e980ed08091ef60da85331c820dbc41a8d1b0522095c02681951b6a13be0b28a7712610dbe500836f140506d60ed84fd09f606540da825681c7038c277899081c7038c5c080ef16dd038e07480e317651d3e25084fc8c171d3c30d860b10011d3e402861f0ffd10163fb87fd080a1fe2190cb87198203b465242ff89ae0a5c19041b7836e13a426e87e4836f1f9c26f880282670bfc09940cb836e0a4426883270096032a180c30105210c863a78fcd0f7a095c190819510fe20b23a7c82d0f7a1d3c0dac2fd036a0a423e1c4df0f8504ce06e8132905b0c846d9858d0f7d1ef67e681d91d6a3f340c78321052a0c9c68f87bc86433f3441681cd1bb60c9c1904ddb905a3f340ec8eb4905b20b477c4db7837225bc0768980913f0a540648d2302da3ff2416c15902a60c9c2438fcd1ad60a542458291036a05b40db82570326007406d86d184d61594051448b891620b4368889e94ef369c74c8a769113) (ReplayFast.packedGroup 6 0x3c2c7838d3c8f1f2b6c36486411a7a24023c6c3a319ed1e2e50f878980863b143c1c3a318bd0d36243834d2106145228ec03103b2082c72f84ad078214742e6849886bf0e040f38031094e06741af819f040e395a371c4510dc51de63bc904903c2129c0238ef91d9d1de61c08d288eef177c3b3c76703ea41f47ae47679eaa1b1c1d6843d17e11d8e0ec80ad0416128478f8257037234c23b0c3bf069d1d5e10d85188eab12340ff85828e871f6c73847418786128c7c643758d520dd239ccd2521891cde1dd86cb88a21b2a275c0ff09d507960f28be08e4308343f6470d8d66393435c46a182ca2e8a343c51f159d19de21c86c48ccf3d5c23ec077004600f41a486c70d8a1b2469286b10c8234ac7778f9d1e82016c0d482f90152070434786930cce1bd4261847d0d223d7c1fc81228c7710e4862462f8422390a203c6c50d921ac432084068c5700f469286b11a6e367c7ce45f5a1823d022f9c4ad0a2d163e80b8d3c89d70fe454f4499833a066c0b7858f0ad9125e24b821a835b06b42758d72866f10f42ea84990952127c20f83c11dba0cdc22e844715960cec31885f318d614fc6334337a0a20cdc2fa85a30c5d189e2ea8bf103ea43a2312ce2d1c1503ae09080eb1d790a4e2c58dd484d314fc0b2418f8526063c13446119b1e3564445460786920fd46ff45ffa07e1c3418045fb807e3bbc695811b1fd9098616582608bf30ccc31a4433823a10ca2fbc3ad1e060da22e2caa5160603b45854579956a2c8c0768b5484c315e4130863b0b8917c607f90848bc708942e4c0291d2916ce2d98c8d19de33b22d9cd111e72327a2c1c0291da515d66118225149d159608485828abb083c7f342cf88c23ffa161c2cf058514c60148352892f125c74141978afa065a180c37f0601024e01080928a1f19a434044d1962e2aa4074897a899f178c599449d8b6612720e7ca4b039e307a141c277104509861418260889700846de8649012510e669286b118b510de6c4871088630084441442382ca334a1b6c1ad09a90c7679f89f685b30b6418f431b8aae0bd62a38d12838f071c1b2429d820a021a13cc5650861098e1e283b88143028476140078896001a0c8c02520c502860508fb2824b04948464067805e12b425081911056019a11cc5531629019e033802f095a12841c7419180ce00bc25684a1075e0e3a033c191063a019c11c8629056d08e6250831d03221d242748b9d0f4d019e0178033003e12b42508173090e019c11c88e1130a2d241cd8b3114460d4c8148bb88473019c11c8033003e004c25684a1090e098c5a982791e7e276213ccb5316621f4488380eb0d1240f4559426396a62cc41a9900716b5065e315829c80cf08e40cb84ad0942144c2c283c50636168c5ce900304f2175c2e48fb300ce098c58d82f51ed62caa17ac83b10a20b1c432426380260e5c1ca83db0771019e250831b173a175c0339003095a08e41e281970a260db41318b1d0846111c29f8b5107462d5a131c3bf1076214443b887d10ca155c22082f5058e098a1b6cb2d162e1144211431b895a08e41e281910942363c25d84d1086e0db421c83c5165a0c6c22884e9110d10e60178239003e121c1a986a50d620efc46e853f1f3a2d5c1cf8b3a886f0f1421b8b2a86db0db4409443786363dac1b6c4e910f50ade26787488473064415b82390872363c24d84a10aea0db421b44d1872a0e647e0443783220adc11c84391b1e10dc017849b094213441cf853089a3143c26845319aae143e06a83ee887308e421b82b70baa019c2508b670f421eac30887a6886f17542508b9d0942126c0c885d5056e0c7421b84170b9a10e46c744cf89d21e9a21cc013093612841b683b91f650db61b6867707b510de2ba8d551b1d0c762508afa861b2c9c0fd8b14856f1284256802f1f6108e62ea84a1173904de3a182450ead019e09b8197005e064424d84ad0942144c243806704720e7c1cc8388847316b40198013047235fc18686051b0a175c2ea862701be133c08780e3056e06dc652831d13a5019e1cb8066863b17542eb85ad0066004c1868d8501be038c3e84137863a065c0c8849b0942144c09b431d8b5a0c742fd85f70ab90c7621b84a1047210e428787a0847318946b78275047104de2d68033002605cc298831d1afe0c343028d850c0e175c2ea862701be133c08780e31b1e04da298c173073e17c430385d70bf2189429885fe826f1fec15b81370fe517fe6c781731b8e1dfc3c387a70ebe0aec09b45f18b5a15746b88d5b04f609d42688d6f1b1e1dfc3c387a70f261d7c15d91028abb18041d185fe87d306c46ab819e8637206c40983e91029098e30a828306361a8434f86870e42098c2ae85f0899f09ec2fc84ce8e3f404c53e86b883570a7c0d5471b98ee2702126c311049a1d1a04fc047013d1c567c8869485cf0b9c342470da22e12c2385c3b51d751b462c0829c8d831094259469b895a146234cc20d1f7d14ae01381ff00fd10ce1fa807708b214ac7af85270a4a025437584328c17194444845ab87f22df20e7c2251889026e04d81cf137d026e0e7809a860300c41ad41ab83560c022cbc2151795162623686348b0711b47fa4577870201aa2b9cd55203e0d822b8c07f0c921b1c417400b9a4a13fc346800b1a8115be0b3842b0ac736b4064450f8f3e))) (q (q (ReplayFast.packedGroup 6 0x2b447141e983d20f8624f90e51f1a10746ae405f87c23bd402f823d0bee0e9c345405f87c23bd42c883a7117e00b47a58a6b00be040431b43e1874e29d21e6cae507c2117433783f1079a3a943f643f187a200d405e90130d6e1af41f883bb06c2127c573466f874e29022fbc7df12651646044893285e32af417883a300863b1457c42f185e22af484d8664868702b450842f1957a19941d1802b07563c9c1a183a705e204045108f7b0d8e1a9c1a883bb1f1e109c23b85d514490d0e01585910bed0bc601583ab074e04d4510844f1ef6415436386c5090e1a9c34b866f05e239a423b8317068635f4405466fa13228ba2fbc3ab0bee2892332c3a7142118de6e288d68c5f1ec458245f7a1fe238a2c8c3a304220e9c7a98519175a230a23cc3a714450f861d38a3c879b0e9c45c414d87462f6208cc001023214e40a643bd8812234210cc62f116d053655e814d15d2102447282190cd62ada10cc3cd1efd053655e814d0a062ba420488e5166a289c0eac0ad03d1053629c909b15d1046657e800f8002086455e800f023207540a68f5311ae147c470414d877a053475285471851053601a8f4b010e3b9c07088ff11fa23a4189814c877b151c60f41d5957a05d40ea825f80461f6a0eacae50a3e2b6a0bacad50237119c576411982322cd42c888e48233015455e83ab018a117405e872d0e620e1c1c6849f1aba10647c6400f80020864403800f157a19dc7bf400f801e03de7a988e4801f2af40008ae9101200ac55e804300ee0ffc1a481d5005a3d2c18b845d10720eb42fb81150236046436386c50d9a20143538d250d6219bc1a88d2b0dde0ef40d483e107be34540a786f30dea199431b869301ee003c12f81750cb90c6608a8ab683ab0d2c55e83ab070e24840ea831906861e4a1e6cf0f10e10da61a1831710cd086610c83cd0f1e0eac1b48a24879b08645734369a1fe0da485e4219957a2b541e68e8d04220864406878f101e1e3433583a508f220445ad85471606001c5bf48119d4a2cbc2a38b03000e2dea23cc4791d4a341c5c98007195d11e623c8ca6901f084440788110a8e2472408c5d521ca235a407c5d5126a43944aa480d957a202640284871cd120160158d928fef127c836431786322c5418b8b028f1b29547528a4a879b0f34108821906862af41d5878d08ee1fdc58a8b0308be0c5c3ca47f78632423a3c6c3a514251a2e7a988c50a3e22fa1e6c3cd0d150dd653d8ea5152907560ea837505e11a2e7df88d0879b2af41d580551e4e1e3410887f7071a202401a8573018a201431e86b11e820f3452a83a50d151fde02a87f7093e3e340628d5d0832117487647f784221fda3c6cabd1e4e1e32404ccd30ab231fa3c6c055075620241c6880d0f1a288a406c7f7006a410c1ad841d0a3520261d588090a3e28646a28b3490131f8c3fb48079e4e2af2402cd3d161d1ffe22f844f1a1d1fde58285590e732c542a38b6c85e3177c10c8f4b003e0bc22ddc7391a55000600085bb12e91bde10085c301e61bda2ddc5bb15f51fce1d18c668b772af42dd8af715fa1fdc3ff87f286830d046f247ff8702416c1dd80431aba038476c85390ffd200e5868801874630b23ffcaff0ffb0e8c57c47f38fee2bf457b85bb0fe61fe23fdca55015a30a23fcca550a720e9c63847f3957a11641d587f314251fde57b8ad521422bc2042c20d01fe02123f9c3810f420e9423947ed948a02b41d38beb0a8e305a3efca79015a32023c7c40915790ce61dd8487067238822ddcabd0b762342317cd4511f916ee2048ad487e7231c1b4cd4512ad01867d28d3d0b7618f2000c0010c5e01841b48f5313790da61b48ea51ea626d21b4cf530fbd0186000862f00c21e3c55e4061957a0fcc1088abd06d21fb401a849f20860d8428b80e1077601823f6c90108122b6a1b4cabd07560d2c785838706d21ef685088ce86d31b24320803d004a3a141b4478d9a8a1f8c668462f800218bc7a989b886d31b1c36286a70d620d4c6ec83688c5f000455e83ab0c5e269c45780231c5237a44f7863d0f1a0e8c4fa478d9a8a10e44b2462f957a1fb43178ae51286008c714878c8c5f084428c84870c5e0e8c0c287bd17ee24b477a8cbe8f7b1ef401590550fe60eb23f6cb5304222af41d587f70fda287c46e821115c2008c7218cc50fb71f6c6f447f7957a3c9c46e47f38d8e1a9c1a983a30056302a3f6cd450fc633123edc4390c791ebe1d58d4516ad0d367758c4080bf28ac0038a748003000455e834d00be1e3c3d78ea513791ebe55e8001069a017c4da478f92e61024452405f80be1e2e57886bb9d4a2bea2c8cea516c911e666680071711017e55e805f07e72b94204890a80bf2af402f83f30812234a1f9cabd0f5e234202fcad7157a3c2c3c78035093e0d841dd88cf1e16116436486bb0c821b1435880bd1f3a017c1f984bb0376164427b434d869a30fc7528c60869b2f5c612845d075a1b243208d3d120d00063ed878b0fbe2af422c834b0756000470a90e308f20f141c383bf10ed000655e8f0b0d8a1ac436386a70dae116479f83bf00020d3c744834d01e61f9e1d18b1e8f171e2c3ed47e5874627ba3c5cabd074e1e2a3edc7db15ed1f7e85089728fb71f6c8508ad68fb742842a38ae886330c4c18c47bd9e4e23da3d8c559166d01862da80608f5f) (ReplayFast.packedGroup 6 0x416082821d0aae14fc589421d820a04f410e8407011e18dc2c844078a8e11e210ec105015e43f447e8547121d0416082821d0aae0e8c56b8043004635240e28f6d0c7a101c35883ad0dde10b4613421d815e43f446841058dea08743618b11006a148405780f9027a0e8c082858f16a62b943858c988d871bd43618afc8deb1bd410e470b88fa409237ac6f50f3a30fa37ac0550d2d087605780f9043a00d487e86f5123e2474082858e8deb02bc10e90fd11c61b0e05780f921fa00d409e81050b1e2d4c37a8ae48b1f00d424f90e506c2161c38583c6879b2d5481290e0843b023c05790fd079a2372057caa30b1e02bc10e8675000304f403d83630a960002057cabd0d8602bc2c78503075642f46af8a13074e2bc46f981071c82234484a863f1d5e14e405d854f09da2db2361c0af157a041c6f9858f1b7e357c00f88d10d862be42318f31074637ec1dd86a70a723e9459a46c38d862bc22c7c58f15f9201629f8a268b1f163c10e8211015e154c7468b00843b0874576478b960a2b5c015853f091a2c4c82a878c8b1f163c09e807b06c6017c33a858f027a0d8c03d805f043a209c5884737804a0b322c7c0af043a163c55e46cb961a3c8c5ae458f95da3c8c57e421d843a163a0a6c14d15d1171649f88e4843b087428190a8843b02bc6af80af020e08742bbceab15f9087610e83a7064908760578107043a2894280ce9f081f1564514421d843a0c962a38afe843b02bc6f983a300862bc44688ad50a02194469f40af95ee08740578325015e087420785c515fa14e401a8aff0a9615dc57d45c595fa152c29c8675027a2bfc56a88d1074e199c5094579966a04f42a583a70cce2862207c21d04221f8c057c0af15e104160829084843b2bb42ab821d015e15e45828aa5161e0fe425387eb08a23d5c1dd86c70dae103c0708fcf0b8915e655180af15e20fe439b855116c6129c3f583bb0d9603847e785788e6f2bc47558e5f01c21cda10ec21d15da163e03d83630aae075210ec783015e08743c5880515e10876057858f160a2a9458783f901861f8c2e2821d006a127c39b83608b1f1544057858f0a8e202c7ab86c90c8234f41d18ae890170e8c472458f8b1e2ac489288ca8b1f163c5998805818640b22c7c80511be163c571480587f2110481286c70dae431c01e88d711c2127c88447838aae2bb2383ce2b156916365828ea5161d14065518e7115f10d0e3338ad685e3091444840af80f60d8c05781d505e20d0c413854b16a9130e2ab8b0a868702bc1d582f1157a3c2c1a186c70dae1164261912121de2832261c07b06c602bc0ea8abd1e16136c36386d71b9e232a1a1c70715450bc603d8363015e07541788343143e14fc1d38b5686870bc403d8363015e075455e8aaf10e2194c353906115c10bc603d8363015e075455e83ab1e161b1c26d86a720c22a844678707005a284487f903b021a021a057c0af15ed0b9e57085391a962d5c08fc3a7143e03b65cc8782815f408407680af0066047c1048e4111a207641a583ab06c60bc48388019002206642c682e704b90bc60ec8fb520ea0c9c0ac8e26823f428c07640afa042428c05790a1154102be05790a10686233a057c53907f208f456a80790692352c2a586a51a4a1ac43468eef1a563d6c280811f0352346405784c283d3004483840ed81da0bc40f440ed83d2209c55a8fb916463bf407641e983d22bda3cec03d15c2201458541e9a0420d8c0f4880706960f141d5879d005a3d4c7de8efd164603b48508b7281db0fe407686ca8f3b0d2c1c383bf0f391d0e0218742900f2d547a988dc83d32bb440381e89013428457348078a8e201a0f4caf7214207a4571480787462bfa361c025007a0d245cc86c30a0a0d4a402cd3f0c7e18f432086a70d621b2476b8fa48fdb0e8c64c47bd8746252a3d8c3a318f91a5e57890210f790f3634b83cd117e29742c78a3c8d2f04f43d88bd11202307c233869718891ec64688aed15aa151c23e806107591e3e6a48c0e8f1b0e8c61346f58dea31c43b0c46712151bd6290890b08fa0e8c8128c668de70e8c67c46bda0c22e6429f855719220e8c64b43b789121d82030c3b700c107a681286c50d6207a234bc5210d2e4094345469788fa2f42349ca67118e34f45224401887a01dc0128fa506a637ec20085050d211a2e1d18c408cdf4064812463b887a37ea31bc63b1849164623c8bed192e199c534447997be34f432086c91eae31921f8c675104e432a1f0c5470ab2335a0eac05f12ea19d485181d4842f02b450f41d583aa085c57e43cda04222da1dec82715f90bc64138c6283d32d3479f41d5904e31ba08cc0ad11c90226662854718f5017e4ba800180022af408c83a300be02247758f7f08121b14692887111be19ac55840899dd62b8a02fc05f0a060e8c1788abd03d2022422e83ad0d8a1a5c1de81d5079a2a3484c866b14590f361c0905b076639bc51043bd957a0ef40f440898a06117420483ad0d8a1a5c1e68b2f213202243358a2a811337bc04443cd881224020f4c3a305e22af457281e9079a0e0482d83b31cde19ba1e6c45d075a1b1435888cf20262b8a0f4cbf908ba0eb436286b10d2e404c84c88f30cd62dc202fc3a305e22af402f834d1dd62d7455e8eeb07c22d6a02fc479157a0bc41d183cd00be10241f08a2503d2)) (q (ReplayFast.packedGroup 6 0x6f469e863d1a4a1ac469b82230746075424f90e50c5639a42e686011ab607ac3a341d59d1227ea02fc001133d003e02f8c6100be003c61f81d5221a0e8c64841d59d4a154488686f280bf075402f910d0fd9017e0ea805f001e0b345f1802708a23684101858d19010b367528b1101da2b5a0eac05f059a075457242cda21a017c00782cd03aa0ef61d18bf8859b3a942a882cc8687088c2dd42cd95ce07567b08ea680bf000402f80afa21a075202fc00f000215444de8001221a017c0008ea5137d017e1d189d6801f003c02f80af059a246448988f1123a247c721802703ea0cf2166c05f059a241a173cda107461bbc2168940859b02bc02f8f570d8e192475388ee815f017c00780011166000445888ab21ca390c453855921e222d202fc05f004202bc0709126815f017c010800f0a420b341738c9518f6324c72181f5015d0b9e0218e73181a2fdc5728e4303ea377c6de82451cd90b367ab8f330d8e1b14364847d0c9234943208f5882571b1c36486490c8236f412586dc80bf1484000836300be04f409589a1138e11f481281d587462722095c00f000204ac4d388930c7a1ac438c87e482570d8c02f813d0a42199c57280010a420d8c02f813d0cce268c2ac8001135626bc87b8e4281db3d8478440af9b7a435c6d086490c762af2007c00f015e154448c88f10406009c6d08441016b0e8c48d40af80022292007c363001e04f40ea8f3321ae15441018be6801f14842a88343161500060768001015e00cc00740af80020eac1f88dc5016a0ef405782cd02563aa41f9412b859a02bc095836300f60fc405a805f157a14fc26d88051ef60e945af42cd815e04ac1b1807b07e202d402f8dc50a7e239429f8025059a2ba2057c3f1077a000407683a705ce02bc1068fe5144902be17380ed00020fc405783a7077a2e6c52b42e7825603b41b1807b07e202d402f8abd077a00046e280431d8a100410687211fca007c17382cd07462532200c36300f60fc405a805f157a04ac0218ec5015e00040768dc5077a2e6c173802b059a238a095c0ed000204ac1f883bd015e10041068fe5166510065cd8b3287e303b408080ae877b01ec1b180b50a96017a05ac00101da04ac05780619b7e004c7a78e36801f08247ea80ae800303b4057866b016a03b4057810100f60d8c00090b11d560184866840080030ef405a80ed015e040403d83631abe00042818eab001e2c4c4698fc715ad00060768d5f157a0ef405a8b1107e20002030c061016a28521dec0b500c208761d38a14816b03b40578101110202d403080af00f60d8c10e855700bd08768668547144d02d607680af020202d475590b0816b0e9c03080ed015e040405a855701da01ec1b1850100bd02d603085511449018609583bd043a03b4057810100c23aac281807b06c602d455e878b001d02d61b180ed015e018410e8407161a040483280b4880f0ef404783ab06c610a41d443bd843a03b4057810100c23aac03d836302560ef4200cabd0f16017a1dec0ed015e04040308e9f0746087428183bd0d9603b40808e9f162a11341d643bd80861b1469286b1012234dc7ad8113044612ec06d8d710a6508762ab80ed015e04040308eab06c601ec02f8e9f0ab22c02030c0ed00c237cc55e80431d8a1ff410e42e78746304a030c0ed015e0404440812b05ce2b9c59988e3162234f40308f2485cf04ac2a88ad70a72101a095c0ed222202ba05ace1308c604ac06d80b5087508761928aec820b443457c40ed820a0ef4076410581da19d42a58104829b231c24f88c4820b428c07680af00f60d8c0ea80f90aed03b60a6810501da02bc50f90cd074e1eba0a6c1050986041407680af00f60d8c0ea90cd143d041607680af020a100410e814d09ae0b9c55e84591e161b1c36486a70c82418475b8def117e3d4c0428a4314f21bdc53542e7829a100407680af219a03e4754854b14490876200810501da02bc03d8363043a2af40ea8f0b142202b41734401820a03b4057814d0812100487e8abd1e161b1c35390610aae307a200c409015e10048668abd1e161b1c36486a70c82418475b88d688031004204c55715ad0b9e17388ce829b02bc03d836303aa43f40a643cd8746298a0a6c697020b03b4082814d079a102423c8f530af302b45124479815e03dc55e8f0b0d92190475b80351dbe2432204c7830209100645b853f0802155c40044019d6e19042ab86c9204a298a1e6c0ed020a19947a3421da19a28420a6c54b020b02bc03d836303aa03de07c8d5c81db041403d836301da075455e80431d8a14fc0a68409043a0f3407b8b68879b0d8c55e807b03aa053420490e11ea624fa10ec36300f6075429f8aff06c601ec0ea85570f19053629f814c820b01ec1b180ed0a960752076c0af01f2041475480ed0a7e152c5b480af01f2041475480ed0a96087457390610d521b241e642e789b62b6a076c0ed015e03e40828ea916aa03b405780f9020a3aa440480af043b03e46ae8ea9166503b605780f91aba0b9c0768ad5214214e405780f91aba2cd2076c0af01f2357456a8401043a11e40768d4a88f302bc07c8d5d21fa24b210ed0a1015e03e46ae821c88031004173c2e7165910060118521027a0d2423e83ad087a37ec35384010af1041657685510209101e58288031732352a10ed0fd1201) (ReplayFast.packedGroup 6 0x4be33b847c815f0004267406b80be009c00780af00d6284c0d4814d1e5607d40ff8f33157a3c4c2289105106202ec7218b23065e04bc5bc41a9829a318c0bdc49f120a3caa035d04d00d503b6056890680d701ac5128ea5117501ae076802711823a941c08a89040614e46028a8b00d62af2057c05f004e003c057845d075a1b1c3248f2f187d02be55e80af02f628640d483a7188906a62a18f2b03ea07fc6238fe7185d05ee6f7802714e622fc2288d511b4207fc53540af83aa009c11e85f7015e080c0568ceb1b4102be45f89330a7202ba02fcafb00be2af4007817b040606a40a28af115fa40dc75288ec8353003c02f817b040607d455e81a9037e390c83f81eb8af224320d4c00f00be05ec0ff8203157a08f41d581a903d63a9483f821915fd07ae55e83ab0af241fc1f941bf874e292a0d4c1a9149635148378ca6835333546a28a7882f7017c3308abc80bf009c02f81bf03d606a40ff8337221a05ea19bc1f5001e0cdc892817b98ce41940bd433788520cdc1ba44299fca0e9c536437586ea02b4485437594da41945464337888e0eb4363864900fa03844858e9f085202b4018837514da2a5c2b9832f0bbe1fa43e441a9837e140c013800f047a01fc6d086470c92349435883371c7a3d6c6958eef03520be422d855b0e0219ec1154337804e36840f581bf00be003c795833688772a5c2a18a94866f111c22d8337015a0e944a54337952e0b3619b8e6883d7017c62141bf80be06fc0078f2b037e009c03f8da10c8e349435881eb1dde1bbc21c842d059a1ef44aa42cd804e368403f86471a4a3bbc35886ef085a3d6c25d81131a56088c21c843d16ca0e8c2998d050a9e3424110ce171c22387a0f5c90b015a1fe4549405f801e009c02f822103d640dc1668f2b03fe2bba166cea5206e23b403f8da10c8e3494358843908763bbc377842d059a0e8c22d8950859b116c4ac41eb8442003c02f81eb1e5607d47f2811683d7009c0f581f503fe24040f38d51089a095c59382230fc23e8a0f5c07f1b42191c21c8d250d6234ac77786ef044610b40f58d9508b6335c1d18cce83d7368403f86471a4a3bbc35886ef085a10e40f589348443017c110802700fe36840da8f2b0c8e10e469286b11dde1bbc21685c4850b06d41018b32836b003c0f38027000201fc3238d251a56088c142406b806201aa02fc00f00be06d41d382cd206e116479581f503fe41dc3fb845688b340dc056802711da368421d845b122110ee24f8e68859b003c02f81b5074e02b41d58363059a00f41c38f2b03ea113422c843b075a1e8436286c90d6219047ce86dd097606ec27c84fb0c5a097222cd065022d10ee21d9125199d113619d85d508da41b478884b90c6910ee2a1844d19990b361d380ad075624d41c38543126e0cec74f85d508da16643c981090f5209bc49182cb0efd06d60138a4b206e06d479581ff149106d624f8ea511da368422d82cc80bf003c02f81b51e564494101907a8443080c57e41d58002133c79541b5874e02b447180ad205d02be1d3893480bf003c02f80af1e5505361018f2a80bf22ec000836303ce017c018838120660d6c039806b0092029c6f2825d05fe1594110405f847a009c3ef805f04060752057c20314ad017e53d853914f1003e0a680af029a2b5c00790b1036a05342d481ff160600a479f877700bd06d6858814d001e00a4000843b08b20e948188c91036a15c222ccf3f14c110ee3b385df0baa2c0c58a81ff0813116c6d144019e7e27ba0a6c14d077b00044ba414d8802003c1de8029029910060078547077a1002203ca9519fe0e942208d06880316a469083f1074e34841df90dd07462a121f8c4c9074a0efc86e8cfa877b151c00783bd07e21d9c2ef85d50ab2306c18683a70b52291a1f8c55117b90ef600781f71a9a42c4000800f090e1d9c2ef8756859f2a7486e81fd874a343a0a6cf3f00bf00040da400f95da151c02f800f1669017e2a3805f15aa003c5b28e7311ca3a942a88b6880db3a94573405f801e151c0008988800b01b422883ad0d8a0d2400290c6801f0e9c0a6805f001e297451c8a65004e07f42b883cc83fb07d41018e4314cd05361d3805f001e053451e802703ee07562b883a314e9053602f800f03fa0534508802703ee15c42a881d507462a320eacea507462a3a0a6c1d51ce63a9c32586410aa21564349814d059b39a446441d595ca22e401085511e2629140ea8dbc83fb28440138e731d4e07dc32486c703fa0b3419e8a86859b3a942a88da108a22a220fecf571181017e007805e815f00044bb405f874e00044af400f801e44343f9400f801e017c05780b5a21a1a2a057cea5070202bc5888001219e434a057caed07023a9400081fd21a5017e88683a3000226ea007c05f001e02bc05a910d0f6102d61668027059e3c6405a42cf83ea390c61542cd91e22fac22581d583ea390a057c0af004e3c2478980b5a21a02d2057c8f11f2a112a007c05f001e154405781d51ce644340f5c3a3125d075688683bc815f00040578e7303aa2432057c001015e075447d40af8042156483f910d1e262af46de81f503f6390c5918c19059e304a02fc05f015d075672190e50bbe086a057c001015d017e000804300be268c4558d3d0c7a0e8c3588e8913ad017e000800f00be228c2a880010086))))) (q (q (q (ReplayFast.packedGroup 6 0x204054c55716c9020673483a7142a155c0764045808a0874589404580023a941de80cf015204640918abd010203845c18045151603d453740459cbe049c0228b8f09663b42040c0810aae193c2038ce88247048c07880ef1959048e04085570c9e3c1467f411f81e22d5a067cea501520e9c067811f0aae2a1a08fca170779033e00083bd074e3a9434d81f50102155c32790f5150d02a600082150d3500460548b33015200440678001094239a431740a9875642f400880cf077a000425080a9077a1d9c2ea8001023e2c54250851903ea102208fc3bd0ece17543bb811f02321564167411f877a1d9c2ea83a7081d004657883ab217a0ef400080cf09420044054c9050b51004606780af16260ef400880a9023307ec61c40a987e23482008c001094207841de82151bc63d8c00880a9157a289c0f083ab1c7e0e9405f806319ce11c46d1874b04921e52067caf1016a033c57e83bd0eee1d9c2ea87830b520c342ac8c28819f02d48588783019e29941d38ca0819f0ef43b385d5019e03b62ac83a7152d033e2ac8d12816b2bc451f83bc815f0e9c50940a99c460ef204ed00511450136701803706c2121478a403fa0660e0400c835f00e5003e28e8dfc800b004c7be4001877a2b5400780011d6e19043648f57001e00040e28eb70c7a1ac47ce84dd097e190436483ad1e82154c01e8075004e0d2469286431dfe3a4c0ff855720fe44941e983e5000a3db469582f91a3219f4340867b0d1e19a434f812304e2033c0bb828e800b0d8c000800f0a963a4c0e28eb70c7a154c32086c9075a0eac02a84d7071a1ac47a08f9d09760014892803f009a0e9c0da8a50809b14fc01e8eb70aa6190436483ad20fe2af48928eff01c2381c6228c651d3e07f40d4403fa0f6295a002c4d703da363c26c857f103a0f943e64001801e155c01380010de200fc0028363001e009c00086f1157a0ffc26b83ab08a20cf41d681f50d8e192403e910514260384056838d11961e841d2812708e2013419d8f1103de0582002c00f004e00043788557000a00fe29f8f57221a1b1c36286491a4a1ac48828d2b1dde3d6c37780a905f212fc115850f0245001600780010aae08742ab8a150aae0e946168005184d00060078001007e027405783a3221a317a057c0ed14a1027629f8c64807f0004261800e800302bc000800f016a00fc04e906f221a04640ff87e6823344340138da10746154c1668c6c813b00fc8378027013a07fc1d38a48813b36842a982cd074e296a01fc557004e01d41a4811f157a0464021853f1d7e30147bf86c70d8a1b343248d250d6201f46958eef007e3d6c37782f9027e050425f83cf045617ec33e81c30b2a197404e8176823314fc08c8a58823f135c29f8553023e443409881f503fe3a3437490651a1d04c60138da1059a31e208fc5530a7e009c0df81ff0262047c0848e9e837f36842b881a9015a0e944a741a9859a2a72098c929015a29ba08fc11f015a14fc4ac411f8a7e2a7205ac783001d0006007854b18c602d4007854b0aa604c408f8043121a000455e8ec521c10006007854b004e00040d481f503fe2c8c084832f20b209640e982330e36348c27641a980fe36841d18647087a34943588d2b1dde3d6c3778223022610b425d8d0d044214ca08fc11f001d04c6007853f0a962da208fc54b03d502d600785570a9630aa057c027001e02bc2a98131035202d483086af0c9e01fc0da811e816b02d449680ad14e644341d18cbe816b009c05a8abd180a06d60fa81ff029902d68378b170a56192436380b5105e06d449b892f0baa0b120dac0ad143106a629f8c4520c21abc354864f0d9214ac1d6843d18ca135c3bb86270dd104c600785530a7e02bc2ab802703524184357864f0a562c0c3bb813083532c540df8c7b0d8e39dc74641458baa1d9a057d0b11d32009c007854b0aae14fc0da8145015e01fa0a2c6470c961ac435490610bee1c640d44131828a04c20dfcc83105e1ec20dacca31d3233520d4c3a319950536746906f164d051635e8c7a8263003c2ab8131074e155c5308a5d20c21aa43649025079904c65348c9719060e9483090071939003e00783bc825f14e42a18a0880bf183c3d5400f80be04bc793805f001e08f40208145025e05346d781f5063e03840148ae502ca1fc41a583ab06c62af483a8f3f215a44941c383ad1f4610f40d481b5034e302c83c8130836b07d407087771d3e3fac59382d30efd06a66098f1d1831069e07a8bd6829b191c32586b10c821aa47ce8ded1d5e1c8c29881a7051611ec2bd81c8828b017c014812f007a1c348568367075a0f941ee8e58825f003c02f87f100523cfc483805f001e05943f883ab06c60d2c1c3812f1b5e0104486877711d904be1b1864b0c921aa43638723075a0f741f5879f0e5a0e94058405f95aa017c57d406b841e3d3202fc05f004e003c035814d025e1bc4013814503523012097c00f157a06d4371812f03ea080c0ff88d11d4a079c591832f0686094a0dac1b503ea390c1018c62836b2af401381b51e5606fa0dacea5036906fe03f86471a4a3bbc35886491c7a0b9c4a341a98406241c7528c62829b01ac02f800f187e05340a2812f825e3d5a0a6c05f187e009c378800f00be053455e81a9022e354448041a980be01ac0a68203050a24ca0a6c6e3187d) (q (ReplayFast.packedGroup 6 0x121c19b833d0c322c9c1a181b7169d0d0e0708190838705740e1433d9f36167a19bc2150a350c5605f8e26861b18646c78b66852b0a543dd860f0f6d017e02f87a6834f07fc0d3406181f20182183c4d70c210be63ff8bc28577355415d42458a42134a005c0770015056e19d858882a3056c03840dd848a1db2002c2f7000a038c06e80df02a24224087c6230c261e6a071c0e3021e1cca09dc0b702750bb673f8d3903be066a173c16120ba059a171c9e502ca32da16cc7a709ba1e9216ac31518610b4e17b80a2859f03a455540d7800a035a0f4c02f03d10b2e1c2823281af035c07142c799b205dc67242618f521dfc3d587930b4e183413042c589421452161c28f162902fe05f80631f6e348a15fc2bf0c3a18843e242bf8f2e185c3cc42bb9aea0f2c0cd428f8eca09043b94137851e04da15cc73d0c2e1cea0e1c29503850ad63ca86150f75050619782ed060e16c40a042958c3e184c3e342918f6e13a43a54141865e0502147c24b04821d120e1c1c30f7106460c88b4e843b087431086150f8d0a2e6eb8b1a830308e43ae81810ed1013e027801c84572c6c5818559164d07be11581ee850b0a543d1427398f603d44e142718d122612124cb1b0ab22c0a11fc23f11361884437423f8c3a186c30b886c83f31d4c0fc875084730c344e042338f521e9c30487aa845708ac15d8f7684571dec16387848443088442588628443088416582bf10b1088642482b9109908763cb860f0f35011602284e909ca1efa051c77d01460ae4165877a842f0e3c6c74093812627a2102c2050d060b0c42782bb10b506460c887d1166d06de10c8217036d08662118a04842f19e40c8c9ff13b627dc0c888b4840b0c4415a868284070e3c3af877f05aa0aec3d48dc70f0d07f623981850f4107be3ac875b05661d720f5c0211e7d07566d086c50d9207d485d41c980762ee42728dde8387185c3db41bf807635220dcc1f721b506d64f4859313d906ae08a811d156106a662a9054834b117c2278ce2802300445834199972a06640748b2682f705ec74d4199972a1c24684417b83fe38e20bbc557047105361cf814c82df3cfc4f8414d80222bca0a1c1ff067905068339080827f03f471b4131891a160a067c59701fa033c28a40a181fa0282052c043000204c45c2892b014a32ea098c08f0521046626b81188257059465c412386ba0d64009841d1d75047e0138ade8233258c0b28a7080071d0c38480031cc103ae08e8702819f176c2e68ba11d7502d60748aac815f010c85b8e70814b0084075409382ca32f2040c4e90f8501163a684e30ea100460008af4801f152c40b4001816a0ef4040800f0aa2000401b81730022011426b84a706c20f04057809308961f6405281f5040a03841d685390a9e142c286843d019e076c577849915fe129c01b83610782131417186c0819f2c5460e85d90f8102be0078d811425011637e800e8023004457b400f823202d40008037023e129c1b083c1001e02041de80af01261f6401080a5075a050c55e8dbd019e07d40708045162236ac0ed8fa30932172c5b5411f801e04ac057800f0746011208cc00f00222d52057c00f0002048c057811901020ef41d58b69162228946a285431e56076c5b581f51e21003e00080b5015e003c1d58363023e2bb2091c119029902be0578afd000202d42538011077a02040008f2b03f62bdc2cb8aee8233046400080b5001e0eac09883631bf9046609f8130815f02d40078001047a0eac1b18dfd024500460408141077a0044057807514262bfc1d284ff0cde2be2008c0b5000200440b7811915f905be057814d86c602d40078001075637f4095cb69007b14fc5b14011877a004407a80af016a000401e8b1316222c0c25682151ec6150c58a403d877a020401e812a815f02040578141812602947ab413f816a02040bd83bc825704ac7ab401180220202098c3a71449049e2ab8afa82472d8c2ab8b10823f37f408cc20b1c85033e12582411bda19446954093877a00f400081730c8e192c3248d250d6219046958f9d0dba091426f8092814b0ef46de8021007a00040b986c50d9234943208d2b1dde1b7402c823f034a029417c8f45051609cc29f867f045502d65788081019e02041de80b51c1210f485683ac81db150c61640cf8c7e1acc36385f51d5d020600788d0807f0cec788816702d606ac12c4011a2520ef2007c00f0002004401f8080801f2bec2a5800e81030ef4007801100330104578401195da1544007cafd06c600040088521019e020400c83ab01da003c082c53f166103b61de853f0fe1033e008854715d9006600c80b48103082c05681d9005e128488083d9033a06e42528d7b02de095426a823b09ee09d417b8de70b410066008853f0d7500460088afd00023ae40768081019e2cd400090530416076401783bd07560d8c3bb87670bb641c400c81990d0a3ed2076c081019e000410583bd023e2af459a800103b20ef43f8855320b23c4461940cf819e00041058fe520a60ef43898abd01de05342a98b20819f00041de8713157a03c43c482168103020405683bd144e0b6459a4081800239d42438081015a0ef43e88a4a81031c4c55e83bd05b2010c762868a808b44345ae401180222bf40228aff07460412022c0011d4a12b402280811626000402284ad1d4a) (ReplayFast.packedGroup 6 0x4583413b873e2bfa09bcdf312fd04b60248de482570efc7298718825300045944125827605a208cc0011681043e00089b681db0004579405388da042419980ed0faa3f840b5401d80a60072052c5ad014903ee018905b222e1892076c46d0bb217e2049c1290552024a068cd73035a0342071c3f5087e170c20640dd89ea0db427e40db8db6141c38a40cf86f6448a065c001189902962f484831c01028610585f281034104144900c80eb05344c4406f83ea36ba033c14d1669018e57a8543029a2bfa02fc14d1625017609083290dd6025a022c0751a4a1a342938710802309dc13a823b04b500164138011008a0014017805d03c231740008c5306f601bc6ce874e80bb019c008804500ba177c11c8b15000a05340bb8e670302314a02ec01100ce0534002805f0472018c752805c80c700bc62e8177000207847e58c5280bf053411b8215162a339c238828e80bb399c0c54011800a00bc0a6801103c23f2c1d4401180ce0534040813718b10016033814d000a1ce462e4005808a00142ef8067029a35fc00882df20060a5420d8157045e436402e82490ab21514121405d81da2c22008c05f00ba0114033814d046e35fc10e801101ba077c69c4011829a01146bf8067043a128400285df0022125c067810f056a106c69c8dad05cd017e02e84a1008a00142ef8067029a35fc07d82df05da0a5420d8249045e032c307876b05821e4202ec045000a177c2e68067029a08dc6bf805d006e12b472f8195083a105c14a8b1500be35ec141882507d2013202fc0dd02d603540f8405d808a019c0a6805d162a0c6c62e405d829a35fc0508197071e017a002c04501b6085409681f500c61284033814d014a070c6bf8005052a08740ae822f0516156458182730a8606ca002c2371afe15f42f285af2006038c092805d0346037400240db80c6019c0a6823701b6011207dc2ed0439036e250814d1afe11c467382ed052a0b0a050cb9d0439018e033814d008a018c10a8513025a0284052cf931cbd028611b8d7f038608ac10e857d1b06179406e85af000b0014581406380ce053411b80451afe018c0ca8471052a2c54673828e80c7019c0a680451afe036c050819700c6029206dcb49026e2d3a050c0a1014b064458a40a19afe0aec10e409381f6036a033c045029a019c88080931af6082c25085df03b6129410b409380ce12840ed80450416053404980371cbe377409982ed222e34ba049c04500ce082c0ed9101029a35ec12a85c71af20534022820b00ce12848808d7b0142076c73e84a50ec6135c2e782eb05c2024c17182ed09ee1d3c263836b04c615b2049c001012627b2050c067041612840a680451afe0bb40f5409389ae0464052812a80cf082c28c804500ce07e475c80930bbe082c0a680a1032e06dc10c838f031e345c16c418f866a082c6c781b11d1d028602281f90142177c75c8093164e082c0a68205043207a40c781ee83d3082c7da8eb9029a09541c78306812701141058233032e080c0f4823f01260e3c1424203808a08cc0cb832703f2177c1058067036e08fc58d824d0532080a126c093071e0ada121c9eb01d22e2a11fc14d03b908ce022820b029a35fc102821c842f09542e3871c8143177c2e680a11ad107e6105869b042d07a60ec81f903d106de1938335036d085e10b814d18ba086429f8b6c845711c40cb8294842f011410b814d045508be39d860f0e7d08ae0cb8d7f00c5085e022814d1afe082c0f582059b0619cc6b741eb88e209fa0eec5530a86280c0b28cd083872c540c88c5c8367273464b84431939011616280448323151c5058d0319ae07ac4ac40dd8e8e093406e4045808a06440838eaa832306cc0c88045040a1b440a681c303ba42d416541c38322070c0a690b5008a169428d81f50456085c0bb422b809600bc115806902b2057c212422b831a145210bc38f0465081620f815d084d07e6193804b017e36320c8c1910386146c0fa817798ba05dc5028d0921ba334a0eecc53000231720c8c191057d070e105851a836f076418a406388e20a52022c04500c506ce256851483172c541638181800233d46788fdf150504de29e8555191d02062ac81770a863282031c14d075101164138337026e0114025851b041607746738471067e08ac13e82fb00c6062c3c04063805e01a40318780808b053419b81370b4a146c1058825030202040224181a16a31cc0e18271045d020628d820b026e0cdc4128283029a08dc2d290b5095a355c040838f1b1e1dbc3d285291a2502060fc81c3045e020413841378a2a053409b8181032201541058237027a06346738471047e1dcc3ca874b0522090a0c8cd550a29060609b820b03020f2c15f8b6702ee2d3a0c0c137041605340c88181057e011458a82f519e106060b9814d0a0606540c086030bfa09d42b0859e832b407c72f41819aea06020c8c1370416053419b81730a0612b40ca822b01463b8c0c0c38f04c104de0c8851709560cdc11581370542063c15f8180826f145c25581370b3a0afa09bc191029a2c5411b81368323145c25584ad066e05347da81b70542063c0c886191b0a08140d98471047d064628b8487164e0b240c841b79f6a145c255849b095a053412a8ff71e7a06dc13a859f0c32085c10c41b7829a145c24d82551e7a3fdc7da84ab095a))) (q (ReplayFast.packedGroup 6 0x3c0508209157a0d2c083814100c202343838d4b04322a8a050cf7115790146509800f01ee061402880a1001d048e012812280a33c8c0838f3108c60eec7d286a703920e8c0288a58839300946fd418581ee003c1d5818512ea3a640b2814d039607240ea8269146a3dec22786c71b4619240fa831f1eaa03bc2ef8a6e83ab0eac0a6853f152107261d5814d004a00ec0e481f50da60d4c243906d03aa3b142e841d58756053429f85531a1d072e1d58e99029a059426b8195051e05941d58e99029a1cdc0ca853f000a2ba20ccc4f31a95061607b800f12ea059426b8e9906de0eac0a6834b0a7e077463c408d9e1a3e24046871682870e840764141804a1aa435386c91eea37ea099c1cd0265028601280a081ef003c075d02115ed024672a823a811b0fac8528652807b000429c89e2801f2bb4468823901da0e84048803d001e04a40fc80011436357c55e80350e4202340808e4103d502360008aab163203940008aab08ba0232007c091007a003c578408d817a04547658ed4809f008c56d400f806a003c85c8dbf009e03140468233144d013e01a8dbf009e031433a808d15fa443c05e80eb030a0c645e940eba21e02f407580230dc903ae5e981150a7e2dda046c0350e4236fc28f83731b821d045918ead20b609bc1b987cf073a09fc3e9841708321f5c16b87ca809f00d46df804f011a00d46df81010cea0e7455d8023159a2b2c0e280eb1ed9023601a8dbf0d0d013e0468ba8801f00d41ce800f009e03dc29c814104123f540cc4141944e00ec7d68ec50046305207bc0351b7e050a027c3731b82013c29c8140809f00d46df8a1c801f003c1b98dc1009e14e407b4199944e3dfc362826d156d05060a0818580462ba20a1cbab0a962f1a0a0cfad144d03de545911d181d013e5d280f706e62084251849520b6370428180350186013c58e409184720242097c5c70b45024657880ed074203b41ce809082473eb45684091812203b2050cfad1579024601e8091142625d4050853916bd0286010882f088e0752048c091028241bc0a180a1025e048c22d84471a19048e0108122825f04bc5034143a0de261c2b28288824736840fa8122828305040a1412382460eb20a1c9f3004233e4544826103aa20ba0a0c24d041e05040a183ac8283083c1d5843d030a339c19785d70c6a18c414b814082870a4c091828a81432a642a18a9a8123050c05080911646066426b8ddd04e200846d083ad03fe1b1436481cb1489066601081991b4220d429f8c748333098c29f84471a15048e36486410d8a3494010850881233ae40488373214e127c87283c30782048c2e685d504de14646b48249050a094487d40919d720884147803b049200840d3852b03fe191c3258da11a4a190421e90d70122044c14d8299033203f486c82df05210a6e5d582f88533413c0cc428f887614fc2a98a9c833300ec6a481990a862d92110c021059a3bec74641a79f3e2b92050c9870142005687990a7093e439400a83c30782173474040a184aa1754050828f13660a640d3822085332f6c4d689fd133a008c7644221867611b431886351b0a3fbc110428f92d214fc4b6425584aa14fc41b42558756018c502414398c626e4010814304aa111c62f42559bba12dc6d0414393720a4c0a18185075a12445d24143852626e41d5828f19ce0cec12a87d91b7a07d40a1425580760084323864b1a4a19043888891044606ec12a820b18c214fc3c74293951614fc54342918c9619043238d250076139c6c8428f80420eb46d086c703ea19243ec81438d36050a145c9f50a7e27c2144c27f00423ab47c28a24850b381427c427f888e11745e041a7888e260a0a1c1a7028509c62238b5c84c7111c6824261888e33e20a1ccad0a7e32aa09dc0bd157d00f657688d115e204ec07683a10079028e13f8b00807b050c01e80a2846714fc51140a39cc6014629c8a24807b03b40a185391b86447c6ee803d17ba008c131403d806a0ffc07b80c30fc6398c1048b23007a0dcc410905b09461254027c26f09660a4c1e385e9055e01441da80a302e20c9c19a804e828714e44ba826101da050c119853f1869050e0a1837304e20e74139cbd91cf631a2138c37304e239ec8228b23077603d4202414382e609c41ce802102862c7a138c44107ea09cc85383bb04e212dc265427380420a6c6d0427181ea2bba130c53904c203b41388bdb04e609344b542739bba09344d5911d133509c6130827304e214fc7998a3084e3098413980210a8614fc1388f570d923eb43208891179206ec198427184c209c2139c24d04e23ccc51942718042098e7d68ba884c314e413089750a7e2954010832f18de083c7ab86c50d923494320867084c32bf4126c49f041e14620f5d11d03d509261d58063164d090e0a68b42847f289c11cc3ab029904ee09d80ec846703d4807422f8b86123c778822f0d5a0e44845422f9e923bc2115c00113b908660908bd8842f111c66642059b4a393a101cd271dd107e60008c4a83e3207c73f83cb1aaa3de20f7c001134907ae0008adc83d3000450d41df844a31920a9c1530d49070e1a383bf061d06de2a085b283672bb40a6832515e906b60008b4283473f04266911706c1065e0fd8b16832b11b431341919ca23f220c7c6b90cb23d9a0c5c0251d91060600089c482ef) (q (ReplayFast.packedGroup 6 0x5e4362400f801e02541bd803f002a01d422e83ab0196018c020813d029a014c5058477005a3d2c1b4405380a60054071802b019600fc22e85d51e5a1454065405f8756010400a805e812b00fc00a807508ba0eac0298041011e05341d686c70d8a1a9c69280ed0aae341c08e8145012903b65f690611941033e02990a1015b00540714075873a000600a80008083010401f8075011b03c4370803f002a0eac0a6803d1ed22ff203ac041075600fc029807500c6117401480cb1b420eb40fa86c71eaa175404640758082014c0148015007e023c1d5814d181e3dfc102816480a70eac0a6803d002a3112020c00f01963d4c03a80158a8e00540208053015a00ac85740ad802a05ea029c547015a005629f808f00a60eac020800f01963d4c2a1853f007e04f400a80cf068e04140768473022e00ac200816f063a079c1bd81a9102a121c0be8de709fa3fbc4294117808200fc4d38433135103b600780cb1ea60104067839d0209010608b817701da151c01f80cb0302010461341818a8e02b408bc177040605dc065803f08ba07ac013906f007a045c6d041778196151c2a18123162a1754076803f02ee145424381a9184d05ee2a38bcc82ef05ec091c123001d03b607685430a8e032c0bb8b1506de05ee2a380ac82ef03b429f808f02ca07f2076c0cb0a8e003c0768f5302ed03b62a185470a7e00fc00780ed162a272c0c0846108ba0dec3d040ed82f6150c01f80cb08ba033c01583ad0d8e1a9c076835082f7151c065800f02f63d4c56b417b873a07ba0bccd250756053467d811d03be0252000c0010756090a082c1dd0455033e00780cb1ea6069201fcabd019e023c1d581b3007e135c029c16503a900fe029810502f205ec01483ab0366023c0a6816520c2154c24686af0d521f4432786c901c201fc1d681f5087a00fc79f8d0282f70414047853f03f105e601483ab029a2b9429f8f3f181d041601e83ab029a0414622405380a6069c01483ab0366023c0658165032a05e40bd4203811e09a20d3c3ab019605340ca81a680a7032c01e83ab036605340828cd10aa6335c19d85d508da18d40298631194e1c3c1694105807a0412033c03d0756019a0fcc3ab025305940d94123954e032a076c3bb1d8e262a067c0cb001e0eac55381b281972bf42a8800f024603b406580cf2121032e0658e9903a903b61d581b301963a6409180cb03f204a407680271b420e7c01e8539042d03b6000853901d907e61ce81228253032c03d803d099d048e10180cb1d3204a2065c0cb2161038e00080e281db00f45f9839f17f9038e4928bde81b7073c04a40cb8dfa086c065800f005a0ba409140cb843619d410d86fd01da07e406580db157a0864000800f005a0ba456e40db80ee003c01682e91be63ef400080e301b6003c01682e91895038e60180e315b1032e007802d05d2032a10dc53900e9086624781a882830fec0a0420993f20edc4f740db87ea036a0bbc39d02ed080e1d581b283fb0e7409441f9801e00b4174812883d700f45e841e9876e27820eec001214226920eac03d15e102b601e8c1e80d307640178069018e081c0ec80ad04ee09d419690f8825300f409441cb84fa3fca0e4c4631e35069601e897a830b2cb45ab8a1f1f162cea091c0ad03d100f611c803c82331754236841e807b00045798081001d0056228845d132d003e01e800f0aa20052076c39d01d902a62e086ce802b03b457e83ab007a003c091814d0232005405441278856059c2b1816a82470464091911f024d051652a822518e1048e08c81231bba049e01e8127001d048e1d5814d007a003c054839d075604641b981fd02320eac01e800f047a0e840a6823706e60eac0a685590a8e08f43b78241048e1d7c3c9821b06662db2054c5470151046601e8af081d73e1c08a8202807b00f48548118807b234407683a1030a00f41d5814d024500f60a2818501d600f408383ab029a156474f8c788247048c5134145875605340c28145131106162a3803c80eb0eac03a414581da00f41d5814d0742151c0c280251b7a191c692864b0c8205142a3823e830b2964012815b8482092c3058710828b0bc4388414180ee13fc743832881b711441df83470056123c06d4119807a2342071c3f50882170c1a383bf01c63c8428286d8821f13bc45440f7847609f40648e54813305944584041823a113c6d18f7b03ea1b1c0208f4280a303141c7872c80833d5407785df160500f6576800f06960eac07b8051007a0e8404c8f230081026602883a1013200040878b4081330eac007805107420d2c02080f700a200f4083846d067613b421581670132032414f825a8083010455e410f8002153c6294041870e3e5a01ec05101ee003c012803d074a010400083a1023206941d686c70c921a9c1a98487021e0c7c077907316310466000814512f902867aa86490bbe11fc18f408d8c921a9c18f835301de121c8398b2680830e8455e8041000206541d5806318a501061d5814d074a0d2c1d08abd011a0e2412a83ab029a1754236833b00a618d43188d8505ee0102046c14d00c627042ea846d0676056c2cc86310a2a107c27883c904b615a411886048083000487d89d0807b003c02883a102320e841d3804100790146509818501ee003c01280511f5a3c8c55e4051801e43ac028818501ee) (ReplayFast.packedGroup 6 0xe5c7a78135000e02f40d58726800f232c46a88d9000e237a119c0bd019508ae0ca837d0141042e033813d0a4206541ca83831b8a011c08583b1046e11a46cb831715da08943b641498a762cca033c0670456284a072c313022a03940a4413b827a0454469802502762f4a115c675032a209c1ca822b01f62c3a115c2111fbe15345a042118a6a2c420a4c1491dd103ee29d8b6280cf019c57d854115d9038e56b80979fbe2b7204acfdf02dd019e04a8a131ea6398c04b8fb100cd025e7a98211022e032c0118097020236e406c81131475025604a8a110456038c1ca88b7017a286c6cc8a2281c7038c29a80fa845708f451285350ff5025604a822a84633d3c182422b832a0e5456a822b121a02f45a08d9916c508ae29a8afa812f060405e8023022a2f4a04ac02d0e4206541ca809515e208845728c6f189e025c61a42218a6a2bf20c7c18f1f91086601d8218843722c429e88b4843334cc712421786fa0ec424f8205082e1452102c37d209506666f282a31b51025e10084ff068e01dc02188571a9620a435285bf0b6e3494358868d0dde3d6c1e784c10a52157c04b811507f904fe71280bd1bc1049e23388dc820f119c496408780262bda03ccdc50706079c020c1510761004e020801300f20e54031407980f2283c0438062814302841d840b580860172043c397157e2b1404e8aca80f325c40318a0f072e021c1d880a100f2019e10880670115028682d84191ab9011e01681e7008e0a1a043c39707060df403c821101163a340808a9f158a23345658dcd15a501e6562867517522aec5618857159501861be81e72066011e0388049008e0d0202fc2251361004e020852100be01e4083819508d6021c4408395072e357c7b8801300c23c8c74f8fab027e10842a485870a2639741e4856b024e0a0c26a8d4709ed01866af8107072e0e544408061014202d40cc853b144906665338a5d1472297c0cc8a62816b22f429d88c68143041c44080a1016a119c0f2c53b15cd02d6050853b11c50286083839700c23dc40fa8d5f11022b5c60f8c2b09fe20a42da854880c3357c23581071e9e01841528107067615bc2764079808201e401f409da16e350a03cc05f00f2256c1cb88a3072a25f44bb809d1b12389203cc46b00be14841bb83b1072e0df40f280b520a6028410b895d114225844b3896b00f20fec1a48204842f228c4c1896f00ee25ec1fd834712fa261c102c4ff1c89028682980fd1f76028415240b58a42017c23581e512b602d445241e5865e04246dd842b01aa032413a823b03c902d623583b106ee0df405a839712e6008c4bd8205042e25f438c86b30d4e25bc07e9047209e1afc2ed83bb07920d5416884871bed085e1cb846b131e413c35f85db07920ed409f4205930625f41fd812107a21c6416d86b70dce10d42f6898b06763f4a05ac987072e11ac27f8973016a0814100897b1a9620a435285b50d62413c4c68719131d081658f89d110ae273a05ac4ff12f60d1c6a582dd0d49000600080b4823f000408f41b5800206d2101c0010ae907f60008bd483f3000480041ef80022c6a0f5c0011159077e0008cec83bb000467941d580022d2a0dcc00113cd06b6000892a8353000465841a7800232f20d2c001176906560008af4830300045ba417d800230f20bdc00118ad05e60008c5882ef000462e416f80022ce20a2c0011801050e0008916828300045fa41378002301a08bc00115bd041600089d481f7000453f40e380022a02050c1db067613b412d85c70191017e02f808d870601be23583b080bf000409b404180be2b2402f804100de26045a98395011a2cec08b8b0a811b19d4071838b0142084404685670a31038e73180a080df017c5a9804101c60e5402f80fb020a01bc59d4123846e1dc2037c05f00de045e7ef8a5080df017c63d806f0a6a3252082c0550a6a201a07dc521072a3124076d03f06fe3f043d240e39302017e02f8abc81b72b147ef8abe819f0c0420c80ce80bf01044ba839500bd033e180839706fe0ecc3d0879f07ca0f8c3968fe10f4d01060448063000200fc5a480410002150458440cb8002236a020c23d008102b62248140814314d45aa4041800201047918b08808300040208c58812b3714180837f08320ec202fcd5f00bd01be03789811616209c1a583c50a423d4c1c58089054e3f042b3808d177e439c25e8878811b0a9c108851b0b0a3eac2cd85e4811300045a3406f92ea0d2c037807500be2afa03ac001161101be7a982111e460e2c045806300cf148c1d8406380022b1a02fc46b1be60e2c1d840538a6a2b3a020c535169500fe000897e807b321463d8c9106020dfc0d19008802b0dfc07d400f9ac21f72000c1430002284a002c5930bde1f1a000c00f002a0eac0a68001007a354c5ab8001007a003c7bf86c70c9201bc00780150756032c0a680a0800300fc01e8001001e00a400a83ab029a23e2000c0150756053456880cb0002003c04783ab032a0e74002403f8756053400a81ac807b019c00ac54715da07541018122801f032c000882712e90006000803f011a000401f805f001e06e4056400f807e0054000805f011e01041d5814d007a2ff404483e11d4e11743238d25001e333408e80da801f0eac0a6803d08c208dc0e787728003033c03a8015007e000402f800f1efe)))) (q (q (ReplayFast.packedGroup 6 0x5867f88cca825f03d426b811b82ca2cb207ac0d3072e03d4118811b15e202340b283bf091a14c4357864f1b1604b41fa843f0db616d428d820f15dd04b61ca8b3c82372b941ca8adb077e1c8c35286b11f922b7207ac521072a2b8461f818502c900ee4ba8195000200ea066c93b0a6e24f205ac25b015304bc03fc633061618d2035c04300ee254c066894a808b2e446868d0907f23c0201dc52100d602d41be8395072e166c07a80a9023604b401d80270b361c940b083f5008a191c31e8d8b1e1201fc36e8b2303ea06ec82c416196ba14dc5b0412d80ee236447188df0086033627f8606816b02d457d8395025a03347e38af2819b0e540848397025a009c290846f0676003c12d8f11044607d406688d8825b2b9456e8fc90d661ae432486590ba607d446780210c7234ea08dcaeb0a6e2b9a066cfc9031e1acc0898649019902d60358395072e0dfc18080310b363f7425983b30dfe0c9c29085fd016a046c5a285ef111e1884435411b80ee010c1e886070a4a221205acb5b0a7a2d82035c06b016a0df41ca859b023603d61028e4301ea439208dc11b025a058466e853719bd058621c8b550c8e0c82096cc0d0a6e304208dc9450a6e252205ac39515c202d45a98fc7189502d6483806b8a4202a41ca839706fe3a9481f83010062166c7ee83b1034612a425983b3087a0f1c37f85fd076a0c9c08d812d0c3235dc29e806b1c1e336c11180b5171904b66808ea119bd046e67b853d19f903f67e483d1202903d6259820f1c8d038e1fa82da81530e541bf8301006217fc2cd8073050e079c17f812c80b7191c07181a880b3009c6c58647008619346a7864b0c821ac469281ff01ea1c447a08f9d00b637c402c822704520f3c1e983e50982070426584150cb60fdc054408d8086392c0b2406f80ee0d247768fc880273f8c778400187fe004c046806f032a00040ba88cf11ae234c11281f70b9202be1ca88d880030654037808d000202bc08d8ad71c4a19541cb83950d6a2b8c8098adc815f148446688d308d614ec471849f040a14541cb83c1072a17546bf88df07aa236444c88e680df023400084d707fe004c0ca806f0d42034c26b846b06ee0e5c0b288d7165e2ca4057871f20262aa405d86b901fa1964770816280df0df40378abc811b00040b081b3011a2af20b0c0010a420654081c1e707060e5403883b1033211ac84e40018002040c0b08ae50ec22c3a0b0c10300020ffc0098161004204ec57641618a82234a098c1310042084409dd09306c904c6471853b11a5046610184308207000456a810315f6065455e852108d60e5408c81091f8e14f45a241098a7a239a081c00115aa0ffc009810302f223845b183210c8e0e543588b3f2026372a081c1bd015a3f1c29a80c1872a2d02056c53511c5024e324832080a711ac415400187fe004c0008093015a014c0608b0f03ee2cfc074c5e31661038e3588fc8818303047ef8e9d1651030658380431c96307a056c001157a04ec0d9409395ca038c029c395036500060008053012602b42ef820f051a41ca056c09307fe004c1a280ad07fe08e400940ad820614841978fbb039202b40d3846b072a15242b28e99196a0f6c6bf8cd311323322056c32f0206148474c817d08d60e542a486bf02ce15942ee8ffb0bd60f242b584cd0915024e8378abd0062024c2b281ab0ae605e419781c90a42024c3018535043a0772029c00103160ffc0098053015a030409880e9072a2b0c7c58ac481d307bc0fe8755034903060ca80fd08d6152435f90470bb608aa056c3ff002608e429080ad1d3205f2056c0fd08d6152435f858707920ed416882791c26361419d84ed1fc218ca029c00100a62b34029852100c6027e018837f207e0c041ca83971f820ec4234901f0832363c0f181d302e2027c1958e31172d014e09d81948003000402980ad157a083c2ef832f021242041778e33056205840608d6d20e502b61ff82310025014e83780ad00a62b32056c3d701d22d8c0bc8b3f15660dfc1cb83490b362d6c0568b6681d30f5c0de846b06fe0e5c0d58dbb04f6000e29a8b41048a2d72000c18b07fe004c0008a9f00c6000c1ca80e9026305945db40e9847e03a4098423f975e3e2c5d8413183fe04c456142399d322b0a001c0630a420dfc81f8301072a0e5c7e083b3159a2b147508aca80031484000846b072a04ec11883970232000c11ac1651661000e11a81ff00061d547c582ce800713445548b2900062cba08cc5d5067604646b28e690c6a096c2c5812e846b14f4593423183be3a6459841df9d3214d45994001846205e40f781ff000204c40be41a7834e00240ef423183de14840408179000205bc0ff80271cd63f220dec53503a9062e1ff80131576062c0de41ab80620dfc37f418b81fa045c235813b0a921afc823818b0b0e06ac115c3c90ad60b4425a8df6837b2b9408b839502760e5c56d834700ee2a8456e8ae30e3204841fd83d10d6e1ad40c786950dce14b421a41ab9d322fea0c5c00915b5053611a8fc8827711ac1bf83b082170e640a640a187060282003c08712ea019c085822b000e0654118813b11a202f402b8135960a062c1cb8b0c800f042c0ca813d018a001c09d813511a104ee4678ad704322b6a09ac0bd026a015e011803b037a015a09acaa502762c12003c13d072a) (q (ReplayFast.packedGroup 6 0x1040228fa7027601662a08c4e808b14ec29a8c98808323ac29d89151e02247200ec521032a01b4047813d00f6021c1ca80351c1a13fc01c807300ee19d4020800f003a3e9c05a401d8a6e0112007c46f0676003c12d801d04f606bc06a81248083242c4758f0111b100e6036804100b22ccc0ca8a4d00f243f4047813d00f6021c88d8039016e10fc5888225156a01745b540b780e62d7202cc04100da2ccc0ca83951f7e37cc039903f22360dfc2ff818d009205cc02c8070808306540368041149a01e429b853b162902c658f85c30a221bec6a784150826114c1fc8b90808301b47df8dc51be602c40ca903f06fe17fc0c68040816b14d462740b383b2415c0178a4d07060a1c69a8a36816314d459840ab800602a60398c40814f01dc27f85c3038502962478ef104021be2051c00302f902668498744812f06b47318142812306bc11d407f805208940ad86ec80db04f4047806b80062bc2032c1d5022e0804117404f805e07c2012c025009d01360858266806f054c70d401b89ae04a2008c3bf068e1c5434684890d4a3bdc04c4003801625d40ca8003203a0e5c1ca801b057a2bb40088b5b013a2cfa00dc521046e00dc00d8aec806f0dfc0c98aec803740741ca80fb00233f7c46c8021038d000e0ca897500163ae480e852100060e5c026806500fe00dc1ff83950346006c1ad84b3076617f4008806a80cb407c6aa87ea8037000c1cb8521072a0134580801b06ae0ebc22987ad0f6e0f7c1f687b301621cc200dd01d00060e5c290839500fe0134580803707fe068c3f584b3076617f4032813300da3dbc30c832f064e0cd40ab815f1fd203241408f3b003602e2036c4530a4200743da87bb0a5e087a032c52107fe12cc2fe8b01040e01942f3861902ae05747f48251045a035c15c406587fe081c2f38b0108a60192026d01d072a11bc19d806d0fd601346b18581016901b680e84af00d901fe01b83ff0a4240741ca81a306fe40fc18082bd1a5a166c2578d550966029c2fe85e100fd01160228ce280ff166c0ec830c80d7033480d806a80db11bc03f40118f4a1e9c3cf87ab07ce14bc218400380da0e5c0088af7095a12bc290901d072a00dc235807f0ae6000c04880a3065e025c34e81590841025e1ea8279083d000e01b901d0a4212bc235807f0ae60e54256835707660fbc06a8002812335fc20f407f867602a4654818d04b500762e380f6802314840368af7002205b4290901d072a1fac1d9846b1c060f0406c8091203e007434d80fd0376075c07b8259216a01fc01082f3052a20d469d8b4480ff0424470401d8a4206c4105818309162d8c29b8b6680231fac1ca803708d6380c1e080d9019200440eb81cd04a202ac0b4816b016e02cc00e4011833e09ac7f48010809b407401b846f0676025c3198635009a082c10380a4809b01fc319863504b616b40f9804c81fb066c7f4825c81b30cbc1328db11ea236ea048c33b036205b4701804d0b9618d46b1881d0122096a064c19d1cca0682055c0ab0191025e237833b00fe32a2036d01d072a0e5c1bf82bd1a5a01240ec80710007000c57d405998a209cc1228c6e80270d1c03b84ff002500ee1bf83b10aba11d2005cabd00030654000803b001601cc02c80d912ea01b404b83bf044a1484093409795b63a9c3238d251a8601be1ca8b2880db025c0fb806d08ce178c0378a4d072a07dc2f1854519bd01b60368a4d0a8a331a04bcc0b013a0e54601405981fa016407e8975020e025c0fb854120d22cc2093c3c50245025e0838adb077e025c1bc8874820f041c57081f71d3a178c1ca8cda820f150466040fd92ea2c1461283950052386c35286b101ea04ac61040f599323f24643406f872a24e2036c10717ed01664ba805900da119c74e890a80db07dc11285410dda24c2005c195000201cc4ba806f01b208940368ad503ee03d407e83f5087e3a9c37686470c9a002c6a788e3040a0eec74590e481fb01b409340f583ee0894376890880db0e54752853b00da3a9c3238d251a862d0206cc03b15d901be0ca897501b201ba02cc05911dd03661ca80971d4e15043238d251a862cfa04bc09715c901be0008195007601cc4ba8c2501b207b4037837115ae23f461481c50e9101be07a812f07ea10fc0378c21087e0f4407e8fc92026247207ec3f50d661adc32486e71b1610bc58185ed0bde2c5423785d721bd01be57288f117ca01bc07e8fc90a5a10da097c91b190e2fa47e38c9881eb225c07a83f5025e04c4645813b8a6a3222098c0770e32181c35c84ff0c8a327c0df891e825f2b945f58f0117c903d60988c9881b330941ca837f207e0c0401880d10b16166c2ce8b1508a603642f78c2107ea03f461440d9990e223464c4073872e065202cc021027500ee0ca800112ea00ec07a84d7072e04bc0b2852102c20e5403980d91882240461d843f07ea009c02c90130e3e0b6c7d486b3017641e47cc40d997f223cc5f983f5087e008416d8fa90e3e2ffc08980bb08de387a039c39507063fe45268d5103ce01cc00b83c5076205440af8155092602c470e80d90a260ee47fb82ab093905860b08077165e235c0b18b2916660ddc29b846f166d058e7d384ff166505861c18ff9149a079c039801701a60ec40fa815102aa10f406c8d87010619346a7816107ea104459985b9166d) (ReplayFast.packedGroup 6 0xe00e8009032a23440018af0800b0e54002400d84b6171c0e580c680070ffc0008521000625d2004c001011e25d4003808911ba14840018c3e800b0e0c0234003872a3d4c0308014800300440028009077e00340148001027a023c03d800307fe14841e2802d025608dc1ca8771044a2c1a016c13d011e003403d8003000a0ffc1e28009077e00040398521006e048a008c0010365002609e808f001a01ec0354001801204f4047800d00f60004001801100aa06548298403005a059429e8b00805b003409e808f00f6000c598853d166d00462908009001a04f4047807b00020044468400d800a04f40478009005e209c001802d001a26c4855897a805f00b40068005005e2bb48558af0805f1484006808f0012065409e800b046e00b402a800500e6446401a839503da38340178b0d07ea10fc5528b0702423ea2017c225013100b6004802d104e01cc4c18005087e0ffc09e808f00060f145928195001a148411b805f10820ebc421402d805a2344290800d011e00240ca813d001608dc002843f1f560ffc6e2839501c200bc1e28033044a2bc41df902b10861b54237815d0d622c0441f871905a900ce0028b0520561b543588719184100be00485211f7e371400283ff00e63a9481f830106fe144c25983b10b362e742fe815d0c322c02016c07311be1484006808f046e002409e800b032a01cc00283ff005a0f1459783bf184e08940178383108100be2a08c66805b14847df8dc51d4a40fc180837f0a2612cc1d8859b173a05742fe861918d90036006801d8cea25d2006c009032a00340028073027a023c0058ea91cc6038407c8395003a3bdc3558d4f20562be200ecb2f16524454554400d8012023c290800d003a0d2c016867520a60044201821a805b001400e8009001a01cc09e808f00163d4c76f801f072a242409588d8803b002409e808f005a19d4001801d115500b6004813d011e002c7a990b2801b00141ff800900e604f40478521001a0d2c1df802d000206e40f5820b087e07643b18f11036a013c23883c5112900b67a980ca801b002409e808f001a000c082400d847a3d4c04b4005800a023c09e8087001a01fc0168aec800b0014468402d801204f4047808700f600040028003032a00bc57b4005800a00b41ca8033013a2bca019c009027a023c043807b00021484576808f002100b6002802d001204f4047808700f600040198073072a2c346268fdf16b500de1128c26805b002409e808f010e01ec00e80008037012411d4005805a06cc09e808f010e01ec0008521001a006c004820b03b23c440278073006e012c6c68165007201040af82531fee00140bb40418366082c0ec8f110a42010422485ef0b2622747fb8844808306cc10581d91e2205da01cc1b303b2082c1118253064e02fa01bc521075100b6039817a801b0034016813d011e021c03d80010006002401b8039027a023c03d85210006073c1ca88d70e22195435a9013165100e6829802f0806330429e8cc6806f04f4047808700f602aa017d05300a500b6004813d011e021c03d8001001a00cc001801d0a420e54017802d042a38d45828225046e1dd461d84bd188500ce5268383094207846e4874f1a721452016c08f001204f4043807b00060004006801d072a2c140cb8b291fbe03a200ec5210023082c0ec8fb502fe095c19a8327001f0764105802f01223a3a006c13d011e021c03d80a280132bf4007800d011e04f4004807b010e0efc0ca834700ee13fc00883f51db63b94009869101c21a9435988811dee1c641ca88f48023003c047813d001201ec043800d00e6004401988810cea3f4470680e1163e242405390ab0b55004629d8073184e003403984ff0012023c09e807b010e004407c808b03ea083458f85c310522b8a008c3bf15c64324009400f801a023c09e800900f6021c0ca8073005a371487e829d01c2003c5ae902b0daa1ac438c80c0801f371407083bf068e01dc27f8edb163e43240534009801200340ca8073001e004400e8029072a00dc0958b40806f326c01b8ce0803b00244c34011801e06540048011162202740604011811e04f40438195001a01cc64d8cf908d60e546708a531a85003e004800d1d32261a004c01d001e003427f813d011e00041a380770012021c1df801103b605fc01c843f1dca102c35285c31dee043a01cc00d001201cc4c14011811e04f40068009010e003c27f807300ee00441fa853513f1003e007801d8a762bb2007c00d09fe04f40478001068e065403980770a42415c00480b3010e0ffc00783f51dca1a5435286b50e3207a2007c9df13f20644104400d801a2ccc0068195007201cc007839511c62d745888e250caa1ad48098b40801f0034036819501862c8c01a8e0d1aba023c09e807b010e0ffc33a800f06fa0c2482d83b10b363a44259815d0bce0abc5b585bd10aa21741598868801f01b40ca8675001a00d4706808f027a01ec043803900e614841ca800f11c631445b580e316b900360368195007200341ca808f027a01ec04384ff00ee235c0548fa716510036047813d00da01ec043819500e600d40618d5d0fc6383407081f5003a0df4184905b090e0eec2cd84ff00ee02c476d8e2f001a1b5432f85370d462ae200ec19500da00d4706808f027a01ec04384ff007201cc03b8395003a))) (q (q (ReplayFast.packedGroup 6 0x6a006c08f0a42003200cc5211d4a003606282330019002e001800f0016006200dc09502f1002e0018005001e032c112808f000214841c087790015006629081b6801708dc04d8188801313fc004400580260014001821900ea001410c834b000604d2002c00100322b0c00c81950006000400280350016404400d400b8032065400180010016407400dc39501b62b32005c00b0032000455d80570a763ab2005c001000600645cf4005832a006400280030002023c0058993203a08944cc8fc3072a265200cc0bd0032006c00e8e250caa195c320866d1d66007c01180211d5600945968fd702022c5c0728aa8804b02f485f8deb162e17c45544023803a00640a44021803a02f402b801917a1007600c8003160900660ca801d00324464012801d0032209c0ca801d0032446402a800303da02f400080c5072a00843948ad6803300740ca8005003204fc71286550c823acc00f9011130900760ca801d203a008c012c13f15f5008e80e80030422000c587401d817a065400e805703c90076001801d072a0844010c00315ca097c644401d86fa02f400080551d81006e00289748033001400189b0802f023c1ff8006801f000c03a40058002003c00b80051585005e0078003011e008429080bd1d662f14218863d039e10c411280550002005c358839700060e5407a401786fa3b02007c00100c6000c04780bd0231003611b872a800b01ec047800b0042000c000901d174e071c57640038006001446840038002000c0098005017a003400784d70042005c028400f817a0084047816502fa2f141cb8c40801b004c05e800300420034759863d0d6241ac0108bc5032a0e5c096400d801a2bec80e8194801b003c001800d002602f40108017978a0062007c003001a004c05e800f0042045c0bc8fc7178a05bc1ce817a801f023c00184d702ca2bc400680130006000400b801b032a003c81b8afc801f0e5c10b800e80372bdc009800d0fde000a00bc013001a02f400180170032408c329809315a900661cb8af8802f07e46d3400f9d623b345ae400580aa0034000808f0a42003c00b801903b2082c12b825d000a072c191801b00d100661278002802f003c0ca905703b2148480e903f06fe0af42578071103a008c5b1400f8a42000c0ca801920ae076480e903f06fe12bc038881d00462bea006c195001e00944688003002600040478521005a03c422a8029003a079c1c180710176005c0138f2f0c9a19b40a783110019005e01680010006004c014801d0706079c03880bb07621154078801700560e541cb804d03ea3f6c326866d029604745ec402b8006023c0b28bfa802f0e0c0f380710176005c0018013000213fc331802a80531484180802907761b7c6e5402d80060004047811b0a4200a4630402b88aa03c403d80d31e5e1934336814b02260444550402983ce374403040258a420654012810311a100960078afa803b000c0478234801f003c1ca8194801f003c00e839715aa000c0478025011a2bca012cc3b069a004a00ec00f003a00ac0098003026e03c4012401d803a003c014802b82de010c725817c805300a40f785df041e000c0a081451eaa1acc7e440298006004c0778025004e07fc3aa805b010500960018141028a053418f400f804a0e54012801d0006004c000800f00522f3c477802700fa0534481402980f60dfc1cb803b1de640e2007c02511a2135c0018001011e148404f800e804b007401285210102032a012c003023e045c0b7800300023f243598649004a157429e8176804b07bc0fe8f72803b00740ef8002803b06f41ca81bd0002148405684d7006240fc180837f01a212c4240801d1fc2008c0f1832a80470dfc26b874909c203b200ec37f0062135c0388f3705b1003e1bf84d70a4203b406784bd186e1cd2001c9750cea003c0018013003a00943ed8023028e01ba011c0030026003c00e8025017a000402a80c50fb6023c00383c50e5e0e543828cb2803b003c0018013003a00a2007c9751cc6003a009c0011579003e0018055000225d40078675018a004c756802307fe21cc1e2872e8047023c0038cc3078a3bf439740138006003c0098023028e2bc2011c9750cea00ba009c4ff000225d4007808f010e008c33a800115862b0455d83bf041a004c275808a804719d42e18ac315760efc052401d828e05f2007c975000601540008195018a003c756802d0cea0e545738b631f8e2d02007c003003a008c05e800100aa031422a87311aba038476687e3041a19d400785370055003e0078ad48047000c00e80bd000201540628675011e001c011802d86fa1cb2011c53518c100763f1820d0002023c0438ac109fe1f8c0fa8d5d01c200d42e1801d06fa0c2482d83b1090e0eec21e87f4803b000429a8acc801f170c079845500463acc31f86d70dee0b9420a400585fa171c0074003803a00042908003005a25d400288d0805711945934003800600b44ba802f11a20efc1ca86991ea63714070803308aa0884572802b1c321aac6a7841518de170c61a403380020c0c56683bf00020d3c35286b10a6a3f245dd402f811e001c57b402d8006032c01f8f5300520efc016802f010a07bc0798064805f075422a83bf09fe00440c0402d8002018a014c08f000e0222008c0e7022a30240e840098b860e047d0833906b5) (ReplayFast.packedGroup 3 0x2c1c2228b0c800b002c01a9011000a0032000c19500360002002c00511c23f7c057400180160004047800d001200441ff806680230c0481f858b06fe37147df8035002a12cc1e38213030e06341da810d00e20e5c195827502720ab406f4009801a0c041dd800b1f7e07d46e280a1001600d40018b11161613fc22a800900222c0c07f8aa48017002c1cb85210002002c00e801f072a006402c8fdf15f5006600583950006006200fc37d040a127c1ca8515042e0ec488b84750c52037200ec00f003714ec57e4019961a3bac583400f80062bb2006c0050006234a005c00300021484047800f044a002c00c800d0102)) (q (ReplayFast.packedGroup 2 0x3c0018975000200740ca8af700122bbc1c984690a8a2c02004c19503f6178c5ac4007904e001a001c00f044a00041a583ff0005001657b8001001e08941a580038006148404783bf024d000657880030a42023c005807b006a06540009011000a0e541bf82bd002e08dc1cb8193001200f458340098006) (ReplayFast.packedGroup 1 0xca839b1426042c57f8013011e0074001800100f6001c0024001801e00044ba80eb1546))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23800 : (runProg 6 (evenMask 217) (s23800,get4 s23800 0) p23800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h56 h72 h74 h85 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s23800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5177,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1113,Z7031,Z1113,Z1113⟩,⟨Z2330,Z7531,Z2330,Z2330⟩,(R Z3260 u123 123)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5763 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7149,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u121 Z2523 121),Z7649,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3542⟩,⟨⟨Z706,(R (R Z6808 u21 21) u85 85),Z706,Z706⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2706 37),Z7839,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3826⟩,⟨⟨Z908,(R (R Z6911 u10 10) u74 74),Z908,Z908⟩,⟨Z1860,Z7349,Z1860,Z1860⟩,(R u121 Z2975 121),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5387,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1146 u85 85),(R (R Z7048 u10 10) u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7569 u21 21) u85 85),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u65 Z450 65),Z6713,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),(R (R Z7174 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,Z7683,Z2580,Z2580⟩,Z3616⟩,⟨⟨Z739,Z6827,Z739,Z739⟩,⟨Z1632,(R (R Z7244 u10 10) u74 74),Z1632,Z1632⟩,Z2806,Z3880⟩,⟨⟨Z934,Z6947,Z934,Z934⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7412 u21 21) u85 85),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R (R Z3101 u108 108) u123 123),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5542 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1205 56),Z7090,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2437,(R (R Z7592 u21 21) u85 85),Z2437,Z2437⟩,Z3353⟩,⟨⟨Z608,Z6742,Z608,Z608⟩,⟨Z1508,(R (R Z7191 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2606,Z7755,Z2606,Z2606⟩,Z3666⟩,⟨⟨Z780,Z6869,Z780,Z780⟩,⟨Z1655,(R (R Z7262 u10 10) u74 74),Z1655,Z1655⟩,(R u56 Z2866 56),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R Z6970 u21 21) u85 85),Z1003,Z1003⟩,⟨Z2148,Z7480,Z2148,Z2148⟩,Z3177,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5677,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1329 u25 25),Z7112,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2464,(R (R Z7619 u21 21) u85 85),Z2464,Z2464⟩,Z3443⟩,⟨⟨Z671,(R (R Z6760 u10 10) u74 74),Z671,Z671⟩,⟨Z1533,(R (R Z7209 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2656,Z7788,Z2656,Z2656⟩,Z3750⟩,⟨⟨(R Z824 u72 72),Z6892,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7286 u10 10) u74 74),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u121 Z2931 121),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1031,Z7005,Z1031,Z1031⟩,⟨(R u44 Z2227 44),(R (R Z7500 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3205,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5201,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1133,Z7035,Z1133,Z1133⟩,⟨Z2345,Z7542,Z2345,Z2345⟩,Z3265⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5774 u36 36),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1399 27),Z7160,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2553,Z7656,Z2553,Z2553⟩,Z3570⟩,⟨⟨Z713,(R (R Z6813 u21 21) u85 85),Z713,Z713⟩,⟨(R u91 Z1596 91),(R (R Z7230 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2764 56),Z7845,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3854⟩,⟨⟨Z918,(R (R Z6915 u10 10) u74 74),Z918,Z918⟩,⟨Z1867,Z7360,Z1867,Z1867⟩,(R u121 Z2979 121),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5403,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,(R (R Z7052 u10 10) u74 74),Z1168,Z1168⟩,⟨Z2382,(R (R Z7574 u21 21) u85 85),Z2382,Z2382⟩,Z3302⟩,⟨⟨(R u27 Z531 27),Z6720,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1476,(R (R Z7178 u10 10) u74 74),Z1476,Z1476⟩,⟨Z2584,Z7699,Z2584,Z2584⟩,Z3635⟩,⟨⟨Z753,Z6837,Z753,Z753⟩,⟨Z1641,(R (R Z7248 u10 10) u74 74),Z1641,Z1641⟩,(R u56 Z2813 56),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z6954,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 Z2009 103),(R (R Z7420 u21 21) u85 85),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z3111 57),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1212,(R (R Z7096 u21 21) u85 85),Z1212,Z1212⟩,⟨(R u44 Z2441 44),(R (R Z7597 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3373⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6747,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1512,(R (R Z7196 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2626,Z7759,Z2626,Z2626⟩,Z3691⟩,⟨⟨(R Z798 u8 8),Z6873,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7268 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2870 56),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z1011,Z6977,Z1011,Z1011⟩,⟨(R (R Z2167 u74 74) u108 108),Z7485,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3186,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5715 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1355 u89 89),Z7116,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2475,(R (R Z7624 u21 21) u85 85),Z2475,Z2475⟩,Z3465⟩,⟨⟨Z679,(R (R Z6766 u21 21) u85 85),Z679,Z679⟩,⟨Z1539,(R (R Z7213 u10 10) u74 74),Z1539,Z1539⟩,⟨(R u56 Z2665 56),Z7807,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3756⟩,⟨⟨(R Z828 u72 72),Z6897,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z7290 u10 10) u74 74),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u121 Z2940 121),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1035,Z7012,Z1035,Z1035⟩,⟨(R u44 Z2235 44),Z7507,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3209,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R Z7039 u10 10) u74 74),Z1137,Z1137⟩,⟨(R Z2353 u38 38),Z7556,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3270⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5789,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u91 Z1421 91),Z7165,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2563,Z7673,Z2563,Z2563⟩,Z3577⟩,⟨⟨(R Z723 u74 74),(R (R Z6817 u21 21) u85 85),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1606,(R (R Z7235 u10 10) u74 74),Z1606,Z1606⟩,⟨(R Z2778 u38 38),Z7849,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3866⟩,⟨⟨Z925,Z6928,Z925,Z925⟩,⟨(R u37 Z1885 37),Z7391,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3052,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z7078,Z1182,Z1182⟩,⟨(R Z2404 u39 39),(R (R Z7579 u21 21) u85 85),(R Z2404 u39 39),(R Z2404 u39 39)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z548 91),Z6727,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7183 u10 10) u74 74),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2589,Z7733,Z2589,Z2589⟩,Z3642⟩,⟨⟨Z759,Z6844,Z759,Z759⟩,⟨Z1647,(R (R Z7253 u10 10) u74 74),Z1647,Z1647⟩,(R u103 Z2849 103),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z6959 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z7435,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u121 Z3144 121),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5608 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R (R Z7101 u21 21) u85 85),Z1238,Z1238⟩,⟨(R u44 Z2446 44),(R (R Z7602 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3382⟩,⟨⟨Z621,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z621,Z621⟩,⟨Z1516,(R (R Z7200 u10 10) u74 74),Z1516,Z1516⟩,⟨(R Z2644 u123 123),Z7764,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3729⟩,⟨⟨Z807,Z6877,Z807,Z807⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7278 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 Z2875 56),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1019,Z6983,Z1019,Z1019⟩,⟨(R u44 Z2175 44),(R (R Z7491 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3194,(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5737,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1363 27),Z7129,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2482 u108 108),(R (R Z7628 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3495⟩,⟨⟨Z686,Z6794,Z686,Z686⟩,⟨Z1552,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z1552,Z1552⟩,⟨Z2688,Z7814,Z2688,Z2688⟩,Z3784⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6902 u10 10) u74 74),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1845,Z7310,Z1845,Z1845⟩,(R u57 Z2947 57),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1040,Z7023,Z1040,Z1040⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7518,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3234 u59 59),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5377 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R (R Z7043 u10 10) u74 74),Z1141,Z1141⟩,⟨Z2368,Z7565,Z2368,Z2368⟩,Z3277⟩,⟨⟨(R u103 Z346 103),Z5822,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1425 91),Z7170,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2573,Z7678,Z2573,Z2573⟩,Z3589⟩,⟨⟨Z729,Z6823,Z729,Z729⟩,⟨Z1626,(R (R Z7239 u10 10) u74 74),Z1626,Z1626⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3875⟩,⟨⟨Z930,Z6942,Z930,Z930⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7401,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z3089,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5462,Z88,Z88⟩,⟨(R Z1198 u85 85),Z7083,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u103 Z2425 103),(R (R Z7586 u21 21) u85 85),(R u103 Z2425 103),(R u103 Z2425 103)⟩,Z3322⟩,⟨⟨Z560,Z6734,Z560,Z560⟩,⟨Z1504,(R (R Z7187 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2593,Z7742,Z2593,Z2593⟩,Z3651⟩,⟨⟨Z775,Z6850,Z775,Z775⟩,⟨Z1651,(R (R Z7257 u10 10) u74 74),Z1651,Z1651⟩,(R u56 Z2862 56),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z6965 u21 21) u85 85),Z985,Z985⟩,⟨(R (R Z2112 u97 97) u109 109),Z7450,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3172,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5656,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7105 u21 21) u85 85),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2450,(R (R Z7608 u21 21) u85 85),Z2450,Z2450⟩,Z3390⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6755 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1520,(R (R Z7204 u10 10) u74 74),Z1520,Z1520⟩,⟨(R u56 Z2648 56),Z7775,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3745⟩,⟨⟨Z815,Z6883,Z815,Z815⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7282 u10 10) u74 74),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u56 Z2879 56),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z1027,Z6997,Z1027,Z1027⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7496 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3200,Z5021⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5756 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1381 91),Z7134,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2487 u108 108),(R (R Z7632 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3512⟩,⟨⟨Z699,Z6802,Z699,Z699⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2696 u120 120),Z7834,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3813⟩,⟨⟨Z894,(R (R Z6906 u10 10) u74 74),Z894,Z894⟩,⟨Z1851,(R (R Z7329 u21 21) u85 85),Z1851,Z1851⟩,(R u57 Z2953 57),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z1108,Z7027,Z1108,Z1108⟩,⟨(R u37 Z2285 37),Z7526,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3246,(R Z5150 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5184,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z7032,Z1114,Z1114⟩,⟨Z2339,Z7533,Z2339,Z2339⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z272 u38 38),(R Z5765 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1395 27),Z7151,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2529 121),Z7650,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3543⟩,⟨⟨Z707,(R (R Z6809 u21 21) u85 85),Z707,Z707⟩,⟨(R u91 Z1590 91),(R (R Z7227 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,Z7842,Z2753,Z2753⟩,Z3830⟩,⟨⟨Z910,(R (R Z6912 u10 10) u74 74),Z910,Z910⟩,⟨Z1863,Z7351,Z1863,Z1863⟩,(R u121 Z2976 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z7049 u10 10) u74 74),Z1148,Z1148⟩,⟨(R Z2378 u109 109),(R (R Z7570 u21 21) u85 85),(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R u56 Z3284 56)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6714 u10 10) u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2581,Z7685,Z2581,Z2581⟩,Z3620⟩,⟨⟨Z747,Z6829,Z747,Z747⟩,⟨Z1634,(R (R Z7245 u10 10) u74 74),Z1634,Z1634⟩,(R u56 Z2807 56),Z3881⟩,⟨⟨Z935,Z6949,Z935,Z935⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7413 u21 21) u85 85),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R (R Z3102 u108 108) u123 123),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5552,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,Z7091,Z1206,Z1206⟩,⟨Z2438,(R (R Z7593 u21 21) u85 85),Z2438,Z2438⟩,Z3357⟩,⟨⟨(R Z612 u74 74),Z6743,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1509,(R (R Z7192 u10 10) u74 74),Z1509,Z1509⟩,⟨(R Z2616 u59 59),Z7756,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3670⟩,⟨⟨Z781,Z6870,Z781,Z781⟩,⟨Z1656,(R (R Z7263 u10 10) u74 74),Z1656,Z1656⟩,(R u56 Z2867 56),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z1004,Z6972,Z1004,Z1004⟩,⟨Z2160,Z7481,Z2160,Z2160⟩,Z3178,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5691,Z176,Z176⟩,⟨(R (R Z1330 u10 10) u25 25),Z7113,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2465,(R (R Z7620 u21 21) u85 85),Z2465,Z2465⟩,Z3446⟩,⟨⟨Z673,(R (R Z6761 u10 10) u74 74),Z673,Z673⟩,⟨Z1534,(R (R Z7210 u10 10) u74 74),Z1534,Z1534⟩,⟨(R u56 Z2658 56),Z7790,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3752⟩,⟨⟨(R Z825 u72 72),Z6893,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,(R (R Z7287 u10 10) u74 74),Z1765,Z1765⟩,(R u121 Z2932 121),(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z1032,Z7007,Z1032,Z1032⟩,⟨(R u44 Z2229 44),Z7502,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3206,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5261,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,Z7036,Z1134,Z1134⟩,⟨Z2348,Z7552,Z2348,Z2348⟩,(R u56 Z3266 56)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5776 u36 36),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1402 27),Z7161,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2554,Z7657,Z2554,Z2554⟩,Z3572⟩,⟨⟨Z717,(R (R Z6814 u21 21) u85 85),Z717,Z717⟩,⟨(R u91 Z1597 91),(R (R Z7232 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2766 56),Z7846,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3859⟩,⟨⟨Z920,(R (R Z6916 u10 10) u74 74),Z920,Z920⟩,⟨(R Z1868 u108 108),Z7375,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z2980 121),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5405,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1170 u21 21),Z7058,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2386,(R (R Z7575 u21 21) u85 85),Z2386,Z2386⟩,Z3303⟩,⟨⟨(R u91 Z541 91),Z6721,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7179 u10 10) u74 74),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2585,Z7719,Z2585,Z2585⟩,Z3637⟩,⟨⟨Z754,Z6840,Z754,Z754⟩,⟨Z1642,(R (R Z7249 u10 10) u74 74),Z1642,Z1642⟩,(R u56 Z2815 56),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6956,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,(R (R Z7421 u21 21) u85 85),Z2011,Z2011⟩,(R u57 Z3112 57),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1214 56),(R (R Z7097 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2442 44),(R (R Z7599 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3375⟩,⟨⟨(R Z616 u108 108),(R (R Z6748 u10 10) u74 74),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,(R (R Z7197 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2630,Z7760,Z2630,Z2630⟩,Z3692⟩,⟨⟨(R Z799 u8 8),Z6874,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1712,(R (R Z7269 u10 10) u74 74),Z1712,Z1712⟩,(R u56 Z2871 56),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z1014,Z6978,Z1014,Z1014⟩,⟨(R (R Z2169 u74 74) u108 108),Z7488,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3187,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5716 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7118,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2476,(R (R Z7625 u21 21) u85 85),Z2476,Z2476⟩,Z3469⟩,⟨⟨Z680,Z6774,Z680,Z680⟩,⟨Z1545,(R (R Z7214 u10 10) u74 74),Z1545,Z1545⟩,⟨Z2677,Z7811,Z2677,Z2677⟩,Z3757⟩,⟨⟨(R Z829 u72 72),Z6898,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1799,(R (R Z7291 u10 10) u74 74),Z1799,Z1799⟩,(R u121 Z2942 121),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1036,Z7014,Z1036,Z1036⟩,⟨(R u44 Z2236 44),Z7509,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3210,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5373 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z1138,Z1138⟩,⟨(R Z2354 u38 38),Z7558,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u56 Z3272 56)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5793,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1422 91),Z7167,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2568,Z7674,Z2568,Z2568⟩,Z3579⟩,⟨⟨Z724,Z6819,Z724,Z724⟩,⟨Z1620,(R (R Z7236 u10 10) u74 74),Z1620,Z1620⟩,⟨Z2797,Z7851,Z2797,Z2797⟩,Z3868⟩,⟨⟨Z926,Z6934,Z926,Z926⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7393,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u44 Z3069 44),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5441,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1183,Z7079,Z1183,Z1183⟩,⟨(R Z2406 u39 39),(R (R Z7582 u21 21) u85 85),(R Z2406 u39 39),(R Z2406 u39 39)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z550 91),Z6728,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,(R (R Z7184 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2590,Z7735,Z2590,Z2590⟩,Z3644⟩,⟨⟨Z771,Z6845,Z771,Z771⟩,⟨Z1648,(R (R Z7254 u10 10) u74 74),Z1648,Z1648⟩,(R (R Z2854 u117 117) u120 120),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z6960 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2093 121),Z7440,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3155 u109 109) u117 117),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5610 u36 36),Z139,Z139⟩,⟨(R Z1248 u72 72),(R (R Z7102 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2447 44),(R (R Z7604 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3384⟩,⟨⟨Z640,(R (R Z6752 u10 10) u74 74),Z640,Z640⟩,⟨Z1517,(R (R Z7201 u10 10) u74 74),Z1517,Z1517⟩,⟨(R Z2645 u123 123),Z7765,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3739⟩,⟨⟨Z809,Z6878,Z809,Z809⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7279 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 Z2876 56),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1021,Z6988,Z1021,Z1021⟩,⟨(R u44 Z2179 44),(R (R Z7492 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3196,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5750,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7131,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2483 u108 108),(R (R Z7629 u21 21) u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3508⟩,⟨⟨Z687,Z6796,Z687,Z687⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2693,Z7816,Z2693,Z2693⟩,Z3786⟩,⟨⟨Z883,(R (R Z6903 u10 10) u74 74),Z883,Z883⟩,⟨Z1847,Z7317,Z1847,Z1847⟩,(R u57 Z2948 57),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1041,Z7024,Z1041,Z1041⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7522,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3239,(R Z5117 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5379 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u85 85),(R (R Z7044 u10 10) u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2371,Z7566,Z2371,Z2371⟩,(R u56 Z3278 56)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5850,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1426 91),Z7171,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2574,Z7679,Z2574,Z2574⟩,Z3596⟩,⟨⟨Z732,Z6824,Z732,Z732⟩,⟨Z1628,(R (R Z7240 u10 10) u74 74),Z1628,Z1628⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3876⟩,⟨⟨Z931,Z6943,Z931,Z931⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7407,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3096,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5464 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1200 u85 85),Z7084,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2431 u109 109),(R (R Z7588 u21 21) u85 85),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3339⟩,⟨⟨Z565,(R (R Z6735 u21 21) u85 85),Z565,Z565⟩,⟨Z1505,(R (R Z7188 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2594,Z7743,Z2594,Z2594⟩,Z3661⟩,⟨⟨Z776,Z6853,Z776,Z776⟩,⟨Z1652,(R (R Z7259 u10 10) u74 74),Z1652,Z1652⟩,(R u56 Z2863 56),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z6966 u21 21) u85 85),Z989,Z989⟩,⟨Z2117,Z7458,Z2117,Z2117⟩,Z3173,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5661,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7106 u21 21) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2452 44),(R (R Z7610 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3403⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6756 u10 10) u74 74),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1527,(R (R Z7205 u10 10) u74 74),Z1527,Z1527⟩,⟨Z2651,Z7783,Z2651,Z2651⟩,Z3746⟩,⟨⟨Z816,(R (R Z6884 u10 10) u74 74),Z816,Z816⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7283 u10 10) u74 74),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u56 Z2881 56),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z1028,Z7000,Z1028,Z1028⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7497 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3201,Z5022⟩⟩,⟨⟨⟨Z247,(R Z5758 u36 36),Z247,Z247⟩,⟨(R u91 Z1387 91),Z7135,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2490 57),Z7646,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3536⟩,⟨⟨Z700,Z6803,Z700,Z700⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2698 u120 120),Z7835,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3814⟩,⟨⟨Z896,(R (R Z6907 u10 10) u74 74),Z896,Z896⟩,⟨Z1854,Z7333,Z1854,Z1854⟩,(R u57 Z2954 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1109,Z7028,Z1109,Z1109⟩,⟨(R u37 Z2291 37),Z7528,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3257,(R Z5154 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5190,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1115,Z7033,Z1115,Z1115⟩,⟨Z2341,Z7535,Z2341,Z2341⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5767 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1396 27),Z7158,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7654,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3564⟩,⟨⟨Z711,(R (R Z6810 u21 21) u85 85),Z711,Z711⟩,⟨(R u91 Z1591 91),(R (R Z7228 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2754 56),Z7843,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3835⟩,⟨⟨Z914,(R (R Z6913 u10 10) u74 74),Z914,Z914⟩,⟨(R Z1865 u108 108),Z7354,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z2977 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5394,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z7050 u10 10) u74 74),Z1158,Z1158⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7572 u21 21) u85 85),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3291⟩,⟨⟨(R u27 Z518 27),(R (R Z6718 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,(R (R Z7176 u10 10) u74 74),Z1446,Z1446⟩,⟨Z2582,Z7693,Z2582,Z2582⟩,Z3632⟩,⟨⟨Z751,Z6830,Z751,Z751⟩,⟨Z1635,(R (R Z7246 u10 10) u74 74),Z1635,Z1635⟩,(R u56 Z2808 56),(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z941 27),Z6950,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7417 u21 21) u85 85),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R (R Z3103 u108 108) u123 123),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1208 56),Z7092,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2439,(R (R Z7595 u21 21) u85 85),Z2439,Z2439⟩,Z3359⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6744,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1510,(R (R Z7193 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2621,Z7757,Z2621,Z2621⟩,Z3689⟩,⟨⟨Z784,Z6871,Z784,Z784⟩,⟨Z1658,(R (R Z7264 u10 10) u74 74),Z1658,Z1658⟩,(R u56 Z2868 56),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z1005,Z6973,Z1005,Z1005⟩,⟨(R (R Z2165 u74 74) u108 108),Z7483,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3180,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z5708 u36 36),Z182,Z182⟩,⟨Z1344,Z7114,Z1344,Z1344⟩,⟨Z2469,(R (R Z7621 u21 21) u85 85),Z2469,Z2469⟩,Z3452⟩,⟨⟨Z674,(R (R Z6762 u10 10) u74 74),Z674,Z674⟩,⟨Z1537,(R (R Z7211 u10 10) u74 74),Z1537,Z1537⟩,⟨(R u56 Z2660 56),Z7793,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3753⟩,⟨⟨Z826,Z6895,Z826,Z826⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7288 u10 10) u74 74),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R u121 Z2933 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1033,Z7008,Z1033,Z1033⟩,⟨(R u44 Z2230 44),Z7503,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3207,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5282,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1135,(R (R Z7037 u10 10) u74 74),Z1135,Z1135⟩,⟨(R Z2350 u38 38),Z7554,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3268⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5780 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z1403 27),Z7163,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2557,Z7663,Z2557,Z2557⟩,Z3574⟩,⟨⟨(R Z720 u74 74),(R (R Z6815 u21 21) u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1598 91),(R (R Z7233 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2768 56),Z7847,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3860⟩,⟨⟨Z922,Z6923,Z922,Z922⟩,⟨(R Z1869 u108 108),Z7384,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 Z2981 121),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5409,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1180,Z7064,Z1180,Z1180⟩,⟨Z2389,(R (R Z7576 u21 21) u85 85),Z2389,Z2389⟩,Z3309⟩,⟨⟨(R u91 Z544 91),Z6723,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7180 u10 10) u74 74),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2586,Z7721,Z2586,Z2586⟩,Z3639⟩,⟨⟨Z755,Z6842,Z755,Z755⟩,⟨Z1643,(R (R Z7251 u10 10) u74 74),Z1643,Z1643⟩,Z2821,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6957,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z7422 u21 21) u85 85),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 Z3132 121),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1219 56),(R (R Z7098 u21 21) u85 85),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2443,(R (R Z7600 u21 21) u85 85),Z2443,Z2443⟩,Z3376⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6749 u10 10) u74 74),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1514,(R (R Z7198 u10 10) u74 74),Z1514,Z1514⟩,⟨(R Z2641 u123 123),Z7761,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3696⟩,⟨⟨(R Z801 u8 8),Z6875,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1732,(R (R Z7270 u10 10) u74 74),Z1732,Z1732⟩,(R u56 Z2872 56),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z1016,Z6980,Z1016,Z1016⟩,⟨Z2170,(R (R Z7489 u21 21) u85 85),Z2170,Z2170⟩,Z3192,(R Z4942 u36 36)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5735,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7124,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2477,(R (R Z7626 u21 21) u85 85),Z2477,Z2477⟩,Z3472⟩,⟨⟨Z681,(R (R Z6780 u21 21) u85 85),Z681,Z681⟩,⟨Z1548,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),Z1548,Z1548⟩,⟨Z2681,Z7812,Z2681,Z2681⟩,Z3763⟩,⟨⟨(R u65 Z859 65),Z6899,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u103 Z1808 103),(R (R Z7292 u10 10) u74 74),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1038,Z7015,Z1038,Z1038⟩,⟨(R u44 Z2239 44),Z7510,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3211,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5375 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R (R Z7041 u10 10) u74 74),Z1139,Z1139⟩,⟨(R Z2355 u38 38),Z7559,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3273 56)⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5799,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1423 91),Z7168,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2570,Z7675,Z2570,Z2570⟩,Z3586⟩,⟨⟨Z726,Z6820,Z726,Z726⟩,⟨Z1621,(R (R Z7237 u10 10) u74 74),Z1621,Z1621⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3873⟩,⟨⟨Z927,Z6937,Z927,Z927⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7394,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u44 Z3072 44),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z7080,Z1184,Z1184⟩,⟨(R Z2408 u39 39),(R (R Z7584 u21 21) u85 85),(R Z2408 u39 39),(R Z2408 u39 39)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z554 91),Z6730,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R (R Z7185 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2591,Z7737,Z2591,Z2591⟩,Z3645⟩,⟨⟨Z772,Z6846,Z772,Z772⟩,⟨Z1649,(R (R Z7255 u10 10) u74 74),Z1649,Z1649⟩,(R u56 Z2860 56),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z6961 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2100 121),Z7445,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3158,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5615 u36 36),Z141,Z141⟩,⟨(R Z1249 u120 120),(R (R Z7103 u21 21) u85 85),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2448 44),(R (R Z7606 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3385⟩,⟨⟨Z645,(R (R Z6753 u10 10) u74 74),Z645,Z645⟩,⟨Z1518,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z1518,Z1518⟩,⟨(R Z2646 u123 123),Z7766,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3742⟩,⟨⟨Z810,Z6879,Z810,Z810⟩,⟨(R Z1737 u38 38),(R (R Z7280 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 Z2877 56),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z1025,Z6993,Z1025,Z1025⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7493 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3198,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5751,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1379 91),Z7132,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2484 u108 108),(R (R Z7630 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3509⟩,⟨⟨Z691,Z6797,Z691,Z691⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2694 u120 120),Z7817,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3792⟩,⟨⟨Z887,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z887,Z887⟩,⟨Z1848,(R (R Z7324 u21 21) u85 85),Z1848,Z1848⟩,(R u57 Z2950 57),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z1095,Z7025,Z1095,Z1095⟩,⟨(R u37 Z2278 37),Z7523,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3240,Z5127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5382,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1143 u85 85),(R (R Z7045 u10 10) u74 74),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2374,(R (R Z7567 u21 21) u85 85),Z2374,Z2374⟩,(R u56 Z3279 56)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5851,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1427 91),Z7172,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2578,Z7680,Z2578,Z2578⟩,Z3613⟩,⟨⟨Z733,Z6825,Z733,Z733⟩,⟨Z1630,(R (R Z7242 u10 10) u74 74),Z1630,Z1630⟩,(R (R Z2804 u102 102) u117 117),Z3877⟩,⟨⟨Z932,Z6944,Z932,Z932⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7408,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R (R Z3099 u108 108) u123 123),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5466 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z7085,Z1201,Z1201⟩,⟨Z2435,(R (R Z7589 u21 21) u85 85),Z2435,Z2435⟩,Z3351⟩,⟨⟨(R u44 Z583 44),Z6736,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1506,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z1506,Z1506⟩,⟨Z2600,Z7744,Z2600,Z2600⟩,Z3663⟩,⟨⟨Z777,Z6855,Z777,Z777⟩,⟨Z1653,(R (R Z7260 u10 10) u74 74),Z1653,Z1653⟩,(R u56 Z2864 56),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z6967 u21 21) u85 85),Z1001,Z1001⟩,⟨(R u44 Z2119 44),Z7474,(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3174,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5670 u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7108,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2453 44),(R (R Z7611 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3405⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6758 u10 10) u74 74),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1529,(R (R Z7206 u10 10) u74 74),Z1529,Z1529⟩,⟨(R u56 Z2652 56),Z7784,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3747⟩,⟨⟨Z819,Z6885,Z819,Z819⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7284 u10 10) u74 74),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u57 Z2915 57),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1029,Z7003,Z1029,Z1029⟩,⟨(R u44 Z2224 44),(R (R Z7498 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3203,Z5026⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5760 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1388 91),Z7144,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2499 57),Z7647,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3539⟩,⟨⟨Z701,(R (R Z6806 u21 21) u85 85),Z701,Z701⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2699 u120 120),Z7836,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3816⟩,⟨⟨Z898,(R (R Z6908 u10 10) u74 74),Z898,Z898⟩,⟨Z1856,Z7338,Z1856,Z1856⟩,(R u121 Z2973 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1111,Z7029,Z1111,Z1111⟩,⟨Z2299,Z7529,Z2299,Z2299⟩,(R Z3258 u123 123),(R Z5155 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5199,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1132,Z7034,Z1132,Z1132⟩,⟨Z2342,Z7540,Z2342,Z2342⟩,Z3264⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5771 u36 36),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1398 27),Z7159,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2541,Z7655,Z2541,Z2541⟩,Z3566⟩,⟨⟨Z712,(R (R Z6812 u21 21) u85 85),Z712,Z712⟩,⟨(R u91 Z1592 91),(R (R Z7229 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2755 56),Z7844,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3840⟩,⟨⟨Z916,(R (R Z6914 u10 10) u74 74),Z916,Z916⟩,⟨(R Z1866 u108 108),Z7358,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2978 121),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5400,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z7051 u10 10) u74 74),Z1167,Z1167⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7573 u21 21) u85 85),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3294⟩,⟨⟨(R u27 Z522 27),Z6719,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1470 u25 25),(R (R Z7177 u10 10) u74 74),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2583,Z7695,Z2583,Z2583⟩,Z3633⟩,⟨⟨Z752,Z6833,Z752,Z752⟩,⟨Z1640,(R (R Z7247 u10 10) u74 74),Z1640,Z1640⟩,(R u56 Z2810 56),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z6953,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7419 u21 21) u85 85),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u57 Z3106 57),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5587,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1210 56),Z7094,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2440 44),(R (R Z7596 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3372⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6745,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1511,(R (R Z7194 u10 10) u74 74),Z1511,Z1511⟩,⟨Z2623,Z7758,Z2623,Z2623⟩,Z3690⟩,⟨⟨Z790,Z6872,Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7266 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 Z2869 56),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1008,Z6976,Z1008,Z1008⟩,⟨(R (R Z2166 u74 74) u108 108),Z7484,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3181,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5710 u36 36),Z187,Z187⟩,⟨(R (R Z1354 u74 74) u89 89),Z7115,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2471,(R (R Z7623 u21 21) u85 85),Z2471,Z2471⟩,Z3463⟩,⟨⟨Z675,(R (R Z6763 u10 10) u74 74),Z675,Z675⟩,⟨Z1538,(R (R Z7212 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2662,Z7803,Z2662,Z2662⟩,Z3754⟩,⟨⟨(R Z827 u72 72),Z6896,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7289 u10 10) u74 74),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u121 Z2939 121),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z1034,Z7011,Z1034,Z1034⟩,⟨(R u44 Z2233 44),Z7506,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3208,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1136,(R (R Z7038 u10 10) u74 74),Z1136,Z1136⟩,⟨(R Z2351 u38 38),Z7555,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3269 56)⟩,⟨⟨Z300,(R Z5787 u36 36),Z300,Z300⟩,⟨Z1420,Z7164,Z1420,Z1420⟩,⟨Z2560,Z7665,Z2560,Z2560⟩,Z3575⟩,⟨⟨(R Z722 u74 74),(R (R Z6816 u21 21) u85 85),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1603,(R (R Z7234 u10 10) u74 74),Z1603,Z1603⟩,⟨Z2771,Z7848,Z2771,Z2771⟩,Z3861⟩,⟨⟨Z924,Z6927,Z924,Z924⟩,⟨(R Z1870 u108 108),Z7386,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2982 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5431,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,Z7065,Z1181,Z1181⟩,⟨(R Z2403 u39 39),(R (R Z7578 u21 21) u85 85),(R Z2403 u39 39),(R Z2403 u39 39)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u91 Z546 91),Z6725,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7182 u10 10) u74 74),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2587,Z7728,Z2587,Z2587⟩,Z3641⟩,⟨⟨Z758,Z6843,Z758,Z758⟩,⟨Z1646,(R (R Z7252 u10 10) u74 74),Z1646,Z1646⟩,Z2824,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z6958,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u103 Z2042 103),Z7434,(R u103 Z2042 103),(R u103 Z2042 103)⟩,(R u121 Z3138 121),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5606,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,(R (R Z7099 u21 21) u85 85),Z1229,Z1229⟩,⟨Z2444,(R (R Z7601 u21 21) u85 85),Z2444,Z2444⟩,Z3380⟩,⟨⟨Z619,(R (R Z6750 u10 10) u74 74),Z619,Z619⟩,⟨Z1515,(R (R Z7199 u10 10) u74 74),Z1515,Z1515⟩,⟨(R Z2642 u123 123),Z7762,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3727⟩,⟨⟨(R Z803 u8 8),Z6876,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7271 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u56 Z2873 56),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z1018,Z6982,Z1018,Z1018⟩,⟨(R u44 Z2172 44),(R (R Z7490 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3193,(R Z4981 u36 36)⟩⟩,⟨⟨⟨Z191,Z5736,Z191,Z191⟩,⟨(R (R Z1358 u74 74) u89 89),Z7126,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2481,(R (R Z7627 u21 21) u85 85),Z2481,Z2481⟩,Z3475⟩,⟨⟨Z685,(R (R Z6793 u21 21) u85 85),Z685,Z685⟩,⟨Z1550,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z1550,Z1550⟩,⟨Z2687,Z7813,Z2687,Z2687⟩,Z3776⟩,⟨⟨(R u65 Z866 65),(R (R Z6901 u10 10) u74 74),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1815 u97 97),Z7303,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2946,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z1039,Z7022,Z1039,Z1039⟩,⟨(R u44 Z2242 44),Z7516,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3219,Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5376 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z7042 u10 10) u74 74),Z1140,Z1140⟩,⟨Z2367,Z7564,Z2367,Z2367⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z326 u39 39),Z5820,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u91 Z1424 91),Z7169,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2571,Z7676,Z2571,Z2571⟩,Z3587⟩,⟨⟨Z728,Z6821,Z728,Z728⟩,⟨Z1622,(R (R Z7238 u10 10) u74 74),Z1622,Z1622⟩,(R (R Z2801 u117 117) u120 120),Z3874⟩,⟨⟨Z929,Z6940,Z929,Z929⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7398 u21 21) u85 85),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R Z3074 u59 59),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u85 85),(R (R Z7082 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u103 Z2416 103),(R (R Z7585 u21 21) u85 85),(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3317⟩,⟨⟨(R u91 Z555 91),(R (R Z6731 u10 10) u74 74),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,(R (R Z7186 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2592,Z7740,Z2592,Z2592⟩,Z3647⟩,⟨⟨Z774,Z6847,Z774,Z774⟩,⟨Z1650,(R (R Z7256 u10 10) u74 74),Z1650,Z1650⟩,(R u56 Z2861 56),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z6962 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),Z7449,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3167,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5636,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7104 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2449,(R (R Z7607 u21 21) u85 85),Z2449,Z2449⟩,Z3386⟩,⟨⟨(R Z665 u69 69),(R (R Z6754 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1519,(R (R Z7203 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2647,Z7768,Z2647,Z2647⟩,Z3743⟩,⟨⟨Z813,Z6881,Z813,Z813⟩,⟨Z1752,(R (R Z7281 u10 10) u74 74),Z1752,Z1752⟩,(R u56 Z2878 56),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1026,Z6996,Z1026,Z1026⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7495 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3199,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5754 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1380 91),Z7133,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2486 u108 108),(R (R Z7631 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3510⟩,⟨⟨(R Z696 u10 10),Z6800,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u27 Z1565 27),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2695 u120 120),Z7833,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3811⟩,⟨⟨Z888,(R (R Z6905 u10 10) u74 74),Z888,Z888⟩,⟨Z1850,(R (R Z7328 u21 21) u85 85),Z1850,Z1850⟩,(R u57 Z2952 57),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z1107,Z7026,Z1107,Z1107⟩,⟨(R u37 Z2284 37),Z7525,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3245,(R Z5148 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5383,Z35,Z35⟩,⟨(R Z1144 u85 85),(R (R Z7047 u10 10) u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7568 u21 21) u85 85),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u65 Z443 65),Z5854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),(R (R Z7173 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2579,Z7682,Z2579,Z2579⟩,Z3614⟩,⟨⟨Z738,Z6826,Z738,Z738⟩,⟨Z1631,(R (R Z7243 u10 10) u74 74),Z1631,Z1631⟩,(R (R Z2805 u102 102) u120 120),Z3879⟩,⟨⟨Z933,(R (R Z6946 u21 21) u85 85),Z933,Z933⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7411 u21 21) u85 85),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R Z3100 u123 123),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5533,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1202,Z7086,Z1202,Z1202⟩,⟨(R u44 Z2436 44),(R (R Z7591 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3352⟩,⟨⟨Z596,Z6738,Z596,Z596⟩,⟨Z1507,(R (R Z7190 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2604,Z7754,Z2604,Z2604⟩,Z3665⟩,⟨⟨Z778,Z6857,Z778,Z778⟩,⟨Z1654,(R (R Z7261 u10 10) u74 74),Z1654,Z1654⟩,(R u56 Z2865 56),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R Z6968 u21 21) u85 85),Z1002,Z1002⟩,⟨(R u44 Z2128 44),Z7475,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3176,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5674,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1318,Z7109,Z1318,Z1318⟩,⟨Z2455,(R (R Z7618 u21 21) u85 85),Z2455,Z2455⟩,Z3441⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6759 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1530,(R (R Z7207 u10 10) u74 74),Z1530,Z1530⟩,⟨(R u56 Z2654 56),Z7786,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3749⟩,⟨⟨Z822,(R (R Z6888 u21 21) u85 85),Z822,Z822⟩,⟨(R Z1762 u97 97),(R (R Z7285 u10 10) u74 74),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z1030,Z7004,Z1030,Z1030⟩,⟨(R u44 Z2226 44),(R (R Z7499 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3204,Z5029⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5761 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1390 91),Z7148,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),Z7648,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3540⟩,⟨⟨Z705,(R (R Z6807 u21 21) u85 85),Z705,Z705⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2703 37),Z7838,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3823⟩,⟨⟨Z906,(R (R Z6909 u10 10) u74 74),Z906,Z906⟩,⟨Z1857,Z7339,Z1857,Z1857⟩,(R u121 Z2974 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z1112,Z7030,Z1112,Z1112⟩,⟨Z2329,Z7530,Z2329,Z2329⟩,(R Z3259 u123 123),Z5176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23800 ok23800)
