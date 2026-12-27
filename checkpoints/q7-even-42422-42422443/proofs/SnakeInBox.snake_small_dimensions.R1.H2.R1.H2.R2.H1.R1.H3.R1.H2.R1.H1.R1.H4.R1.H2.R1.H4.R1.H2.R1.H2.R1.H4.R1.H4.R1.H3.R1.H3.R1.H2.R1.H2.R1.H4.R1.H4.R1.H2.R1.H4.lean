import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s31459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 8486421107193269551156) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 1022435875957178438) (lf 121510062301381) (lf 121510062301381)) (node (lf 17181769936) (lf 1153040265150922822) (lf 17181769936) (lf 17181769936))) (node (node (lf 1646761) (lf 1026916381478387758) (lf 1646761) (lf 1646761)) (node (lf 1466531) (lf 9150621000632472748108) (lf 1466531) (lf 1466531)) (node (lf 1098999269854691476) (lf 6125057700878335901710) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 66527500640313)) (node (node (lf 12147925139) (lf 1026940570734198874) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 1022431474152505358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 8191201127926667378710) (lf 122610245066955) (lf 122610245066955)) (lf 141304291885304)) (node (node (lf 122606218043535) (lf 1026938373388664918) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495683) (lf 1022418281623388198) (lf 13490495683) (lf 13490495683)) (node (lf 1099005867797004484) (lf 1153024870511509552) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3391803))) (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 12684927117) (lf 9371972909123995729972) (lf 12684927117) (lf 12684927117)) (node (lf 14966939791) (lf 1022439175700070488) (lf 14966939791) (lf 14966939791)) (lf 2007251)) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 9371981935014948159574) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511405016791359471638) (lf 1153030365788028942) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141303956185273)) (node (node (lf 14563877015) (lf 1135032459483644004) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 1022431474555158548) (lf 8389107771) (lf 8389107771)) (node (lf 1810651) (lf 1153024869035114522) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 10773132748219717271556) (lf 1144050655398183032) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023044291) (lf 1022431476434206768) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 8117423177522647384120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260743))) (node (node (node (lf 1155205) (lf 95668115922990) (lf 1155205) (lf 1155205)) (node (lf 105015240155307) (lf 8486466146488078221370) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 8121131061)) (node (node (lf 10671480971) (lf 1116994971229945914) (lf 10671480971) (lf 10671480971)) (node (lf 12416606359) (lf 9372081021903331885156) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061571222) (lf 6936714443421567451156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056411)) (node (node (lf 12550627467) (lf 837765198806204462) (lf 12550627467) (lf 12550627467)) (node (lf 12819325103) (lf 1022438071759241238) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 7231979450987862016036) (lf 17114587355) (lf 17114587355)) (lf 3293461)) (node (node (lf 11745435815) (lf 8043699246124900122670) (lf 11745435815) (lf 11745435815)) (node (lf 14564270279) (lf 1130525564609478712) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 1153029269363392572) (lf 136904835899593) (lf 136904835899593)) (lf 3293529))) (node (node (node (lf 598057) (lf 138549069316103) (lf 598057) (lf 598057)) (node (lf 1450159) (lf 9372062984415078187066) (lf 1450159) (lf 1450159)) (node (lf 14564352149) (lf 8117504218126684389388) (lf 14564352149) (lf 14564352149)) (lf 8121147495)) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 1022431474018287628) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117012018962432152) (lf 1153030366190682132) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2089087)) (node (node (lf 14832279693) (lf 1144013272002838580) (lf 14832279693) (lf 14832279693)) (node (lf 466993) (lf 140752723329050) (lf 466993) (lf 466993)) (node (lf 1585318752055656528) (lf 1153025969352065062) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3162407)) (node (node (lf 7046897705) (lf 9298194936729743179822) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 1022424880303865918) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 1153049060572987452) (lf 1859787) (lf 1859787)) (lf 3424613)))) (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 8043744285419708792884) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 140752723689542) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974965) (lf 8191327260602071187536) (lf 974965) (lf 974965))) (node (node (lf 1812045835) (lf 1135002772535476270) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9372062994310682837068) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1153011674090078222) (lf 1761367) (lf 1761367)) (lf 13872496543862660726840)) (node (node (lf 1237015) (lf 1135026961791287386) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 1044959917650018318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1153029266813255702) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260675)) (node (node (lf 999886538786652302) (lf 1144031963700510806) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369576645) (lf 1022425978204897318) (lf 15369576645) (lf 15369576645)) (node (lf 1099004218327990436) (lf 1153030368069730352) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 103365502861452) (lf 9298276004821570879540) (lf 103365502861452) (lf 103365502861452)) (node (lf 122059750981774) (lf 140754334449752) (lf 122059750981774) (lf 122059750981774)) (lf 2023635)) (node (node (lf 9731940491) (lf 1144013270325116980) (lf 9731940491) (lf 9731940491)) (node (lf 103916265447589) (lf 8486529214475047567450) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 8117540248023215046670) (lf 135804653084887) (lf 135804653084887)) (lf 9445854497302812360888)) (node (node (lf 972878684850667668) (lf 1135033558861054054) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685107381) (lf 1022439171136667668) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1153042461221421082) (lf 16980353229) (lf 16980353229)) (lf 3260685)) (node (node (lf 15369281699) (lf 8043591159733843034158) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 1044959919931719728) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 7969930289725995352120) (lf 66527500738633) (lf 66527500738633)) (lf 3490125))) (node (node (node (lf 1105927) (lf 102265185673274) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 8412697184591615311930) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 7010501415318493364236) (lf 6107586579) (lf 6107586579)) (lf 16980582645)) (node (node (lf 9731956877) (lf 1144016568994218042) (lf 9731956877) (lf 9731956877)) (node (lf 12416508055) (lf 9372081032898448162936) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 6936804515414115024916) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 120407194820755) (lf 1035923582410866734) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 140752723296278) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967038111) (lf 1153029267752779812) (lf 14967038111) (lf 14967038111)) (lf 3227927)) (node (node (lf 15503581351) (lf 8043744282121173909550) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 1022421581634715708) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1153030368875036732) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440987))) (node (node (node (lf 1253511) (lf 139648580960263) (lf 1253511) (lf 1253511)) (node (lf 1450129) (lf 8486466156383682871372) (lf 1450129) (lf 1450129)) (node (lf 14832836805) (lf 1153042460281896972) (lf 14832836805) (lf 14832836805)) (lf 7986798679)) (node (node (lf 14161207443) (lf 1144026464464650316) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 1022439170599796748) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 1153042460818767892) (lf 52232909840411) (lf 52232909840411)) (lf 14093884496544365527102)) (node (node (lf 120956615032972) (lf 1026922980225876026) (lf 120956615032972) (lf 120956615032972)) (node (lf 5570617411) (lf 1022418281489170468) (lf 5570617411) (lf 5570617411)) (node (lf 1876195) (lf 1153040263003439142) (lf 1876195) (lf 1876195)) (lf 3359023)) (node (node (lf 15637749927) (lf 9372080992216517935150) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 140752723623998) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 8117459209618201296958) (lf 1663147) (lf 1663147)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 11879669925) (lf 9371909858729212428340) (lf 11879669925) (lf 11879669925)) (node (lf 14027415751) (lf 1022438075651555408) (lf 14027415751) (lf 14027415751)) (node (lf 974931) (lf 1153043564356943952) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 837768495663366196) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 9150566962934502342742) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 8191183109130111352846) (lf 52232775720983) (lf 52232775720983)) (lf 141303956299961)) (node (node (lf 10671562903) (lf 1144034160575987719) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 140754333843470) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1153042460952985622) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 1335331) (lf 1135026963469008986) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 1044959919260631078) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798886) (lf 8191345257408394657840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522881))) (node (node (node (lf 1597587) (lf 98965106622469) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 8043699252721969889338) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 140752723869788) (lf 5436448841) (lf 5436448841)) (lf 2056371)) (node (node (lf 13758505101) (lf 963872583764852794) (lf 13758505101) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 9298194960918998990938) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 1153043559927758862) (lf 122609976631495) (lf 122609976631495)) (lf 9445854496202495295672)) (node (node (lf 1270046982567772170) (lf 1135043454465704056) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091061) (lf 140754333892628) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 7674638258362913259556) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 15369412773) (lf 7896044228741662457902) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 1022421581366280248) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 8560280143281303289912) (lf 15638257893) (lf 15638257893)) (lf 3260753))) (node (node (node (lf 581639) (lf 119857371734106) (lf 581639) (lf 581639)) (node (lf 855780697969082534) (lf 9371927876426256826426) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1728659) (lf 7674674273965792755724) (lf 1728659) (lf 1728659)) (lf 16980549861)) (node (node (lf 14026940557) (lf 981896878013235276) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 1022399588180606988) (lf 12819161239) (lf 12819161239)) (node (lf 1549304248486510664) (lf 1153022669609173012) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 14020088513050138345532)) (node (node (lf 8043618172539877081226) (lf 837768497341087796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019321196232862) (lf 1022425977399590938) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 778333) (lf 6789194543922755797030) (lf 778333) (lf 778333)) (lf 3162395)) (node (node (lf 3288670247) (lf 8412697177994545545262) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1130517868296405052) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1153035866433257532) (lf 892971) (lf 892971)) (lf 3318163))) (node (node (node (lf 1253509) (lf 837765197128482862) (lf 1253509) (lf 1253509)) (node (lf 3557187603) (lf 8412697194487219961932) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 1153002877996924942) (lf 14564237461) (lf 14564237461)) (lf 2040055)) (node (node (lf 1220629) (lf 1026938371710943318) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 140754333827084) (lf 12416622745) (lf 12416622745)) (node (lf 104576584816600607743361050) (lf 7969741119849947774998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141304358756543)) (node (node (lf 120958896734348) (lf 1144016570537721914) (lf 120958896734348) (lf 120958896734348)) (node (lf 14161633475) (lf 1022425978070679588) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1153049059096592422) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 12416589993) (lf 8412553066105004310580) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 1022435875822960708) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 1153035866567475262) (lf 8389501005) (lf 8389501005)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 12684976269) (lf 9298140896832749518900) (lf 12684976269) (lf 12684976269)) (node (lf 14027382927) (lf 1044959922079203408) (lf 14027382927) (lf 14027382927)) (node (lf 111830139851395718072385586) (lf 1153049062452035672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 963869285364187188) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 9298185951520720978006) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 1153024868229808142) (lf 52232641372183) (lf 52232641372183)) (lf 141303956283609)) (node (node (lf 14429708439) (lf 1117018060839911524) (lf 14429708439) (lf 14429708439)) (node (lf 9224218816401005428890) (lf 1022418280415428628) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605901) (lf 7674638252865355120666) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 12013838499) (lf 1144039660281905252) (lf 12013838499) (lf 12013838499)) (node (lf 14430052551) (lf 1022420481317765168) (lf 14430052551) (lf 14430052551)) (node (lf 135805189808295) (lf 8117414170323392626744) (lf 135805189808295) (lf 135805189808295)) (lf 3342661))) (node (node (node (lf 106501) (lf 139647037456389) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 9298077849736501100602) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712329) (lf 140754334498910) (lf 1712329) (lf 1712329)) (lf 9224480056518695862450)) (node (node (lf 1215997189164187654) (lf 1026922978682372154) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857884217955877012) (lf 9372081016405773746266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 7231817312605183361044) (lf 122609976533143) (lf 122609976533143)) (lf 1007707)) (node (node (lf 12550660251) (lf 1144050653854679160) (lf 12550660251) (lf 12550660251)) (node (lf 4228341807) (lf 1022425977131155478) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 8560118002699601379364) (lf 69825364451415) (lf 69825364451415)) (lf 3178773)) (node (node (lf 56628003266595) (lf 9150422825756193669166) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 1130517868027969592) (lf 7047094345) (lf 7047094345)) (node (lf 15638257833) (lf 7969849227131725791292) (lf 15638257833) (lf 15638257833)) (lf 3424599))) (node (node (node (lf 1630343) (lf 126454441500774) (lf 1630343) (lf 1630343)) (node (lf 855780147877691534) (lf 9150620990736868098106) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14698569923) (lf 1153024868095590412) (lf 14698569923) (lf 14698569923)) (lf 16443547829)) (node (node (lf 1812111379) (lf 1035940073541779532) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 1022413881831981068) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136903762043081) (lf 7231979442191768993812) (lf 136903762043081) (lf 136903762043081)) (lf 1153060609606975708)) (node (node (lf 12684845197) (lf 1026919681690992692) (lf 12684845197) (lf 12684845197)) (node (lf 516145) (lf 1022438072027676698) (lf 516145) (lf 516145)) (node (lf 6241853521) (lf 8560118003799113007142) (lf 6241853521) (lf 6241853521)) (lf 3178789)) (node (node (lf 3825541157) (lf 9371927869829187059758) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 1044959920737026108) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 8191345264005464424508) (lf 811083) (lf 811083)) (lf 3490145))) (node (node (node (lf 1384593) (lf 963865986695086126) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 9371927886321861476428) (lf 12550840499) (lf 12550840499)) (node (lf 16443482261) (lf 1153003977508569102) (lf 16443482261) (lf 16443482261)) (lf 16577781975)) (node (node (lf 99516071190675) (lf 1135024762768031830) (lf 99516071190675) (lf 99516071190675)) (node (lf 136901614280857) (lf 1022418280012775438) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610379350171) (lf 1153022669743390742) (lf 122610379350171) (lf 122610379350171)) (lf 141304359002361)) (node (node (lf 105014032031887) (lf 1117004868378099788) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953832472922519257092) (lf 1044959919126413348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280644) (lf 8560118009296671146032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522869)) (node (node (lf 3959808043) (lf 9371783757939645825076) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 1044959921273897028) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248886993) (lf 1153042463637340222) (lf 17248886993) (lf 17248886993)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 1532075) (lf 9150503893848021368884) (lf 1532075) (lf 1532075)) (node (lf 114912724033677) (lf 1022438074980466758) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181769904) (lf 1153042464174211142) (lf 17181769904) (lf 17181769904))) (node (node (lf 7379454317793767374980) (lf 1035923580733145134) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466515) (lf 9298194953222417596492) (lf 1466515) (lf 1466515)) (node (lf 1098997070428668052) (lf 6789140487533087719438) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 13872496543863466164312)) (node (node (lf 12147957909) (lf 1026940570868416602) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 1022435872199081998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 1153024868766679062) (lf 122610245066907) (lf 122610245066907)) (lf 3162371)) (node (node (lf 122608365592727) (lf 1035945572643422294) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758931139) (lf 1022420480646676518) (lf 13758931139) (lf 13758931139)) (node (lf 1099005867797004452) (lf 8117423173124600873008) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3440955))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 103365905563812) (lf 9150620987438333214772) (lf 103365905563812) (lf 103365905563812)) (node (lf 14966907023) (lf 1130525566756962392) (lf 14966907023) (lf 14966907023)) (lf 2007219)) (node (node (lf 147335430619140) (lf 1116991671687872519) (lf 147335430619140) (lf 147335430619140)) (node (lf 103916265447603) (lf 9298276023513268551766) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 7969930266636251168782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141303956054201)) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 1130517865612050452) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 1153025968546758682) (lf 139103053766861) (lf 139103053766861)) (lf 3178765)) (node (node (lf 10773348921001831055364) (lf 1144052854421438588) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503909063) (lf 1022435874480783408) (lf 15503909063) (lf 15503909063)) (node (lf 1108012517094375590) (lf 1153025970560024632) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342663))) (node (node (node (lf 1220741) (lf 98966650789940) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 9150548933142830039098) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 8559955859918876213260) (lf 6107619411) (lf 6107619411)) (lf 8389566565)) (node (node (lf 11745222795) (lf 1135009369605242938) (lf 11745222795) (lf 11745222795)) (node (lf 12819308711) (lf 9298276032309361573990) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 7969741118750436147220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056379)) (node (node (lf 14698111115) (lf 918829992099020846) (lf 14698111115) (lf 14698111115)) (node (lf 12819325087) (lf 1022439171270885398) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 7674701308757696561188) (lf 14967070879) (lf 14967070879)) (lf 3326229)) (node (node (lf 15503532199) (lf 9150503890549486485550) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1044959920468590648) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 7969885255928744820796) (lf 136904835899561) (lf 136904835899561)) (lf 3342681))) (node (node (node (lf 1188989886728814596) (lf 138549069406332) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 11879702697) (lf 9372080998813587701818) (lf 11879702697) (lf 11879702697)) (node (lf 14832787653) (lf 1153035863212032012) (lf 14832787653) (lf 14832787653)) (lf 8121147479)) (node (node (lf 10403094675) (lf 1135019264605519879) (lf 10403094675) (lf 10403094675)) (node (lf 1107989973884518550) (lf 1130517865075179532) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 1153035863748902932) (lf 1794139) (lf 1794139)) (lf 14093884496544902529118)) (node (node (lf 14832607381) (lf 918836589168787514) (lf 14832607381) (lf 14832607381)) (node (lf 1441185969646010416) (lf 140754333941786) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859683) (lf 7969930279830390702118) (lf 1859683) (lf 1859683)) (lf 3211559)) (node (node (lf 11342766245) (lf 9371981913024715604014) (lf 11342766245) (lf 11342766245)) (node (lf 1794251) (lf 1130524465500487742) (lf 1794251) (lf 1794251)) (node (lf 1859755) (lf 7674728344649111994430) (lf 1859755) (lf 1859755)) (lf 3457381)))) (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 11745452171) (lf 8412679166894570913844) (lf 11745452171) (lf 11745452171)) (node (lf 990906280989769868) (lf 140754334302278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958547) (lf 1153040265822011472) (lf 958547) (lf 958547))) (node (node (lf 1812062219) (lf 1135002772669693998) (lf 1812062219) (lf 1812062219)) (node (lf 31339638579237) (lf 9372081008709192351820) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 1153012773601722382) (lf 48934106587207) (lf 48934106587207)) (lf 13872496542763149099064)) (node (node (lf 152833659912198) (lf 1135026961925505114) (lf 152833659912198) (lf 152833659912198)) (node (lf 105016045559987) (lf 140747018625038) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956933029675162) (lf 1153030366324899862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293443)) (node (node (lf 999903581552459926) (lf 1026940572411920474) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369609413) (lf 1022431475763118118) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1153035865627951152) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 103365905514636) (lf 9372062981116543303732) (lf 103365905514636) (lf 103365905514636)) (node (lf 122059750949006) (lf 1022439175968505948) (lf 122059750949006) (lf 122059750949006)) (lf 2023603)) (node (node (lf 1155211) (lf 1144013270459334708) (lf 1155211) (lf 1155211)) (node (lf 103916265447573) (lf 9150612001129799385178) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1153040261392826382) (lf 122610110881943) (lf 122610110881943)) (lf 9445854497302812229816)) (node (node (lf 1269787) (lf 1135033558995271782) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 1130525562193559572) (lf 1548475) (lf 1548475)) (node (lf 1810637) (lf 1153043560733065242) (lf 1810637) (lf 1810637)) (lf 3293453)) (node (node (lf 125906229436579) (lf 8412526041208705155118) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 140752723509296) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 8191291218610912624696) (lf 66527500738601) (lf 66527500738601)) (lf 3178833))) (node (node (node (lf 122887) (lf 102265185689658) (lf 122887) (lf 122887)) (node (lf 105015105904807) (lf 8486484160886587736122) (lf 105015105904807) (lf 105015105904807)) (node (lf 1761491) (lf 1153011673955860492) (lf 1761491) (lf 1761491)) (lf 16712114405)) (node (node (lf 11879456911) (lf 963882479369502796) (lf 11879456911) (lf 11879456911)) (node (lf 16577405079) (lf 138004279394403) (lf 16577405079) (lf 16577405079)) (node (lf 8120901719) (lf 7674674278363839266836) (lf 8120901719) (lf 8120901719)) (lf 14020088513050675347548)) (node (node (lf 102815008776331) (lf 1116988375703683118) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 140754333909014) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 8560280132286187012132) (lf 140202699579551) (lf 140202699579551)) (lf 3277079)) (node (node (lf 8486285992611741450374) (lf 9150548926545760272430) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1022424880169648188) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 7969930291925018607676) (lf 909421) (lf 909421)) (lf 3473755))) (node (node (node (lf 1384583) (lf 139648581034110) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 9150548943038434689100) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1153043559793541132) (lf 16443482329) (lf 16443482329)) (lf 17114800375)) (node (node (lf 12013756563) (lf 1144026463994478599) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1130525561656688652) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961290) (lf 1153043560330412052) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 115457101795695841518534718)) (node (node (lf 120958896783508) (lf 1035930179480633402) (lf 120958896783508) (lf 120958896783508)) (node (lf 13356277955) (lf 1022420480512458788) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 8191345251910836518950) (lf 1892579) (lf 1892579)) (lf 3408175)) (node (node (lf 11879653541) (lf 7527109350565335220276) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 140754334236734) (lf 1679437) (lf 1679437)) (node (lf 137454121730218) (lf 1153030369009254462) (lf 137454121730218) (lf 137454121730218)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 12685025451) (lf 8412697181293080428596) (lf 12685025451) (lf 12685025451)) (node (lf 14966989003) (lf 1130524466708447312) (lf 14966989003) (lf 14966989003)) (node (lf 974899) (lf 8191345279398627213400) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 837768495797583924) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 9298140915524447191126) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 8560117990604973473806) (lf 48934106488855) (lf 48934106488855)) (lf 136905775456473)) (node (node (lf 14429659287) (lf 1144034161180262490) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 1022407285298987028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1153043560464629782) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 2617548835) (lf 1144034162723766362) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 140752723427366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563297027211302) (lf 1153042462697816112) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))) (node (node (node (lf 1597603) (lf 117656670355463) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 8412634134196832010298) (lf 34637770711055) (lf 34637770711055)) (node (lf 184723389907016) (lf 140754334482524) (lf 184723389907016) (lf 184723389907016)) (lf 1859795)) (node (node (lf 1679501) (lf 963872583899070522) (lf 1679501) (lf 1679501)) (node (lf 9002857885867424759972) (lf 9371981937213971415130) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1153049057485979662) (lf 122609976631447) (lf 122609976631447)) (lf 2056315)) (node (node (lf 1270064574753816586) (lf 1135043454599921784) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091061) (lf 1022401787874983958) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 8560081973902582349860) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 8043618181331607306286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1022424879901212728) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 1153043562746331192) (lf 136904835916005) (lf 136904835916005)) (lf 3293521))) (node (node (node (lf 1171591) (lf 125354929856612) (lf 1171591) (lf 1171591)) (node (lf 792729753094504590) (lf 8486529196882861523002) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698602707) (lf 8560117989505461846028) (lf 14698602707) (lf 14698602707)) (lf 2072821)) (node (node (lf 14027202705) (lf 1026932874152804428) (lf 14027202705) (lf 14027202705)) (node (lf 16577454247) (lf 1022401787203895308) (lf 16577454247) (lf 16577454247)) (node (lf 14564384969) (lf 7231970434992514236436) (lf 14564384969) (lf 14564384969)) (lf 114852565098911132447113276)) (node (node (lf 10403094669) (lf 918833290633904180) (lf 10403094669) (lf 10403094669)) (node (lf 4228358193) (lf 1022431474957811738) (lf 4228358193) (lf 4228358193)) (node (lf 6376071249) (lf 8560081975002093977638) (lf 6376071249) (lf 6376071249)) (lf 3195163)) (node (node (lf 3825541159) (lf 8486484154289517969454) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022435875286089788) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 8117540273311982485564) (lf 909411) (lf 909411)) (lf 3375457))) (node (node (node (lf 1384581) (lf 837765197262700590) (lf 1384581) (lf 1384581)) (node (lf 3959840803) (lf 8486484170782192386124) (lf 3959840803) (lf 3959840803)) (node (lf 16443449493) (lf 6493929531958414721038) (lf 16443449493) (lf 16443449493)) (lf 17114783975)) (node (node (lf 151734014066692) (lf 1026938371845161046) (lf 151734014066692) (lf 151734014066692)) (node (lf 16711622837) (lf 1022398488803180558) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 8117315072439892623382) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1153061709118619870)) (node (node (lf 87421577519247) (lf 963882481047224396) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 1022431475628900388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 7969822198936891752496) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 15637815465) (lf 8486340042399976734772) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140421) (lf 1022438074846249028) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 8117540274411494113342) (lf 8523735143) (lf 8523735143)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 12685025445) (lf 9371927873127721943092) (lf 12685025445) (lf 12685025445)) (node (lf 14966988943) (lf 140752723771472) (lf 14966988943) (lf 14966988943)) (node (lf 2023669) (lf 1153043565162250332) (lf 2023669) (lf 2023669))) (node (node (lf 11476885643) (lf 981883683873701940) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 9371972927815693402198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 8117423154432903200782) (lf 65426780905495) (lf 65426780905495)) (lf 141303956283577)) (node (node (lf 7895918115861830975622) (lf 1117018059967332359) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 1022420479438716948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 1153018271965249562) (lf 8389369933) (lf 8389369933)) (lf 3227913)) (node (node (lf 8338730055520019054755) (lf 1135033560538775654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 1022421580829409328) (lf 15503794375) (lf 15503794375)) (node (lf 1108013067185963206) (lf 8191201146618365050936) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3162439))) (node (node (node (lf 172037) (lf 95668115193861) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 9371864826031473524794) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712273) (lf 140753059471464) (lf 1712273) (lf 1712273)) (lf 2007157)) (node (node (lf 148437156880390) (lf 1035930177802911802) (lf 148437156880390) (lf 148437156880390)) (node (lf 9002857885867424645268) (lf 9150621013826612281444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 8559982885914686996500) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 14698143899) (lf 1144052852743716988) (lf 14698143899) (lf 14698143899)) (node (lf 8523341883) (lf 1022431474689376278) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 7010609514903689986084) (lf 14967070935) (lf 14967070935)) (lf 3195157)) (node (node (lf 10846892702916925472774) (lf 9297996778346138517550) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 1022435875017654328) (lf 7047159881) (lf 7047159881)) (node (lf 16712016101) (lf 8117423179721670639676) (lf 16712016101) (lf 16712016101)) (lf 3490135))) (node (node (node (lf 335879) (lf 136350046150776) (lf 335879) (lf 335879)) (node (lf 1450033) (lf 9298194943326812946490) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7231979437793722482700) (lf 14698569875) (lf 14698569875)) (lf 2007221)) (node (node (lf 1812127763) (lf 1117004866700378188) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 1022418279878557708) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136903762043033) (lf 1153025968144105492) (lf 136903762043033) (lf 136903762043033)) (lf 1153060609606975676)) (node (node (lf 14832328845) (lf 1035926880945750068) (lf 14832328845) (lf 14832328845)) (node (lf 4094107697) (lf 1022439171539320858) (lf 4094107697) (lf 4094107697)) (node (lf 761945) (lf 1153022670817132582) (lf 761945) (lf 761945)) (lf 3195173)) (node (node (lf 7046766629) (lf 9150611976940543574062) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1130531062436134972) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 8560280145480326545468) (lf 811051) (lf 811051)) (lf 3514795))) (node (node (node (lf 1646737) (lf 963865986829303854) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 6493947546356924235790) (lf 16443285653) (lf 16443285653)) (lf 2023655)) (node (node (lf 10268876947) (lf 1135024762902249558) (lf 10268876947) (lf 10268876947)) (node (lf 1116994424494424216) (lf 1022420479036063758) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 121510733439179) (lf 7305757412386998288406) (lf 121510733439179) (lf 121510733439179)) (lf 17249067261)) (node (node (lf 122606218076303) (lf 1135019266887614540) (lf 122606218076303) (lf 122606218076303)) (node (lf 97926681079912863791333380) (lf 140752723410980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1153022671488221232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113)) (node (node (lf 3959775267) (lf 7896125296833490157620) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114947140) (lf 140752723673156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248886961) (lf 1153043563148984382) (lf 17248886961) (lf 17248886961)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (node (lf 1400971) (lf 9298077846437966217268) (lf 1400971) (lf 1400971)) (node (lf 121509793800333) (lf 1022439174492110918) (lf 121509793800333) (lf 121509793800333)) (node (lf 15570960560) (lf 1153043563685855302) (lf 15570960560) (lf 15570960560))) (node (node (lf 1138699) (lf 1116988374025961518) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 9371981929517390020684) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269451923604) (lf 7231862345302922264590) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 13872496543863466164280)) (node (node (lf 1253525) (lf 1035947770123173978) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550600218) (lf 1022438071222370318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 8117423158830949711894) (lf 122610245001371) (lf 122610245001371)) (lf 3195139)) (node (node (lf 122608365592719) (lf 1117010365936238678) (lf 122608365592719) (lf 122608365592719)) (node (lf 15369543875) (lf 1130506871703568422) (lf 15369543875) (lf 15369543875)) (node (lf 1044961022799544484) (lf 1153025970023153712) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473723))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 96768433094796) (lf 9298194940028278063156) (lf 96768433094796) (lf 96768433094796)) (node (lf 122059750981830) (lf 1044959922616074328) (lf 122059750981830) (lf 122059750981830)) (lf 2056439)) (node (node (lf 1207006482449645572) (lf 1135006071070359604) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101716973740197) (lf 9372062999808240975958) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 8117504219226196017166) (lf 119311441748119) (lf 119311441748119)) (lf 136904835801273)) (node (node (lf 14563877013) (lf 1144039658738401380) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 1022435872601735188) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1153035864151556122) (lf 14832853197) (lf 14832853197)) (lf 3195149)) (node (node (lf 88255274414891845003001860) (lf 6862999539014284247086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1022438073504071728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8560172056890246201400) (lf 1908841) (lf 1908841)) (lf 3375437))) (node (node (node (lf 1351813) (lf 98966650806324) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 9298122885732774887482) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151171) (lf 1153002877862707212) (lf 5839151171) (lf 5839151171)) (lf 8389566517)) (node (node (lf 11745353871) (lf 1135009369739460666) (lf 11745353871) (lf 11745353871)) (node (lf 12819308695) (lf 9372063008604333998182) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061472918) (lf 1153012774004375572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 14698373275) (lf 963865988372807726) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 1130525562327777302) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 7969849213937586257956) (lf 140202699612319) (lf 140202699612319)) (lf 3162391)) (node (node (lf 11745419427) (lf 9298077843139431333934) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 140752723574840) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 8117459208518689669180) (lf 16712016073) (lf 16712016073)) (lf 3359067))) (node (node (node (lf 1106053) (lf 139648580960261) (lf 1106053) (lf 1106053)) (node (lf 11879702673) (lf 8043744298613848326220) (lf 11879702673) (lf 11879702673)) (node (lf 14832787605) (lf 8117540246923703418892) (lf 14832787605) (lf 14832787605)) (lf 8523800679)) (node (node (lf 10403111059) (lf 1135019265344110668) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1022435872064864268) (lf 1515577) (lf 1515577)) (node (lf 52233044189211) (lf 1153040261795479572) (lf 52233044189211) (lf 52233044189211)) (lf 14093884496544902529086)) (node (node (lf 14832607373) (lf 963872585442574394) (lf 14832607373) (lf 14832607373)) (node (lf 4765294659) (lf 1022408385884373028) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 8117504232420335550502) (lf 827491) (lf 827491)) (lf 3227943)) (node (node (lf 11879653543) (lf 9298276001523035996206) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 1044959920871243838) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 7969876249829001691198) (lf 2056395) (lf 2056395)) (lf 3506533)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 9150548929844295155764) (lf 12550758563) (lf 12550758563)) (node (lf 990904631520952460) (lf 1022435876628267088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958515) (lf 8191345275000580702288) (lf 958515) (lf 958515))) (node (node (lf 2885902347) (lf 1144009971790233646) (lf 2885902347) (lf 2885902347)) (node (lf 33538661834789) (lf 8412697199984778100822) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587159) (lf 1153018271159943182) (lf 48934106587159) (lf 48934106587159)) (lf 141303956300009)) (node (node (lf 1252047976952643590) (lf 1144034160575987717) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105016045559979) (lf 140752723230734) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029609626) (lf 1153040261929697302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326211)) (node (node (lf 999903581552427150) (lf 1035947771666677850) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 1022435873809694758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 8117540266714912718896) (lf 57731273252903) (lf 57731273252903)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9372080995515052818484) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 1130525567025397852) (lf 122059348295822) (lf 122059348295822)) (lf 2056419)) (node (node (lf 13758472331) (lf 918836587491065914) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 9298185953719744233562) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 8191345238716696985614) (lf 119311441649815) (lf 119311441649815)) (lf 9187586568371679461560)) (node (node (lf 50031738707987) (lf 1144040758115811430) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 1044959918052671508) (lf 16980091067) (lf 16980091067)) (node (lf 2072797) (lf 7010510435711887654948) (lf 2072797) (lf 2072797)) (lf 3326221)) (node (node (lf 12148088997) (lf 9297969756748374245422) (lf 12148088997) (lf 12148088997)) (node (lf 5973286983) (lf 140754334122032) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757367775272) (lf 8191327247407931654200) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3211601))) (node (node (node (lf 188423) (lf 112160790339660) (lf 188423) (lf 188423)) (node (lf 105015105904783) (lf 9150566947541339553850) (lf 105015105904783) (lf 105015105904783)) (node (lf 1794259) (lf 1153018271025725452) (lf 1794259) (lf 1794259)) (lf 2040053)) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 1022395190134030348) (lf 12819259543) (lf 12819259543)) (node (lf 66526426882121) (lf 7969822183543728963604) (lf 66526426882121) (lf 66526426882121)) (lf 14020088513050675347516)) (node (node (lf 120407194820747) (lf 1135002774213197870) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 1022408385213284378) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 1153043561404153892) (lf 17114587295) (lf 17114587295)) (lf 3293463)) (node (node (lf 1384489) (lf 9298122879135705120814) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1130512370738184252) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 8117504244514963456060) (lf 893027) (lf 893027)) (lf 3490139))) (node (node (node (lf 1646727) (lf 810743599364210734) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 9298122895628379537484) (lf 3959857203) (lf 3959857203)) (node (lf 14832836757) (lf 7969660050658608447502) (lf 14832836757) (lf 14832836757)) (lf 16712130791)) (node (node (lf 14161240211) (lf 1144026464598868044) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262892584) (lf 1044959917515800588) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 104576584825608357357961242) (lf 1153049057888632852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304358953183)) (node (node (lf 120958896783500) (lf 1116994972773449786) (lf 120958896783500) (lf 120958896783500)) (node (lf 13624713411) (lf 1022421580024102948) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1153042462026727462) (lf 1859779) (lf 1859779)) (lf 3457327)) (node (node (lf 12416524453) (lf 7896044232040197341236) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1022425980218163268) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 7969930293024530235454) (lf 8389501029) (lf 8389501029)) (lf 3211625)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 11879669901) (lf 8486484157588052852788) (lf 11879669901) (lf 11879669901)) (node (lf 14027415695) (lf 1022439175163199568) (lf 14027415695) (lf 14027415695)) (node (lf 811059) (lf 1153042465382170712) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 918833288956182580) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 9371927891819419615318) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641470535) (lf 1153022669206519822) (lf 52232641470535) (lf 52232641470535)) (lf 136905775325369)) (node (node (lf 10671546515) (lf 1035953267547095140) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 1022408384810631188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 1153049058022850582) (lf 6241869901) (lf 6241869901)) (lf 3383707)) (node (node (lf 11208532131) (lf 1117018062517633124) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 140754334040102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 1153043562209460272) (lf 135805324288199) (lf 135805324288199)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 126452897726469) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 8486421110491804434490) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712333) (lf 1044959923018727518) (lf 1712333) (lf 1712333)) (lf 1859763)) (node (node (lf 1171471) (lf 981886982408585274) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 9298276025712291807322) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 6493929535256949604372) (lf 118211661586583) (lf 118211661586583)) (lf 1024123)) (node (node (lf 10671579283) (lf 1144050653720461432) (lf 10671579283) (lf 10671579283)) (node (lf 2072765) (lf 1022420479572934678) (lf 2072765) (lf 2072765)) (node (lf 8523604059) (lf 1153018272636338212) (lf 8523604059) (lf 8523604059)) (lf 3260687)) (node (node (lf 1368103) (lf 8412553062806469427246) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1022425979412856888) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 7231979464182001549372) (lf 16712016103) (lf 16712016103)) (lf 3342673))) (node (node (node (lf 1237127) (lf 125354929872996) (lf 1237127) (lf 1237127)) (node (lf 855780697969082510) (lf 9298185936127558189114) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14430134467) (lf 1153022669072302092) (lf 14430134467) (lf 14430134467)) (lf 16980549813)) (node (node (lf 1204243) (lf 1026932874287022156) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 1022407284762116108) (lf 16577454231) (lf 16577454231)) (node (lf 16711885015) (lf 8560136008302017871892) (lf 16711885015) (lf 16711885015)) (lf 141304224719069)) (node (node (lf 12684845205) (lf 963869286907691060) (lf 12684845205) (lf 12684845205)) (node (lf 516157) (lf 1130517866014703642) (lf 516157) (lf 516157)) (node (lf 778329) (lf 1153018272770555942) (lf 778329) (lf 778329)) (lf 3244315)) (node (node (lf 7046766631) (lf 9150566940944269787182) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 1022439173821022268) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 8191327249606954909756) (lf 909387) (lf 909387)) (lf 3408225))) (node (node (node (lf 1646725) (lf 918829990421299246) (lf 1646725) (lf 1646725)) (node (lf 3959840787) (lf 9150566957436944203852) (lf 3959840787) (lf 3959840787)) (node (lf 16443482309) (lf 7674521152677973508110) (lf 16443482309) (lf 16443482309)) (lf 17114783959)) (node (node (lf 1243022085866012676) (lf 1035945571099918422) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16711622825) (lf 1022399588314824718) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350227) (lf 1153012774138593302) (lf 122610379350227) (lf 122610379350227)) (lf 1153061709118619838)) (node (node (lf 105014032031895) (lf 981896879556739148) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 1022435873675477028) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 8117396151526836600880) (lf 59930162274341) (lf 59930162274341)) (lf 3375413)) (node (node (lf 15637881001) (lf 9150422829054728552500) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1022439174357893188) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1153040264614051902) (lf 7449927727) (lf 7449927727)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 11879620749) (lf 9150611980239078457396) (lf 11879620749) (lf 11879620749)) (node (lf 14966939847) (lf 140754334384208) (lf 14966939847) (lf 14966939847)) (node (lf 2056437) (lf 1153049062720471132) (lf 2056437) (lf 2056437))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 9150621006130030886998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1153025967741452302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905641238713)) (node (node (lf 10268893333) (lf 1117018060974129252) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 1022424877485293588) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 1153022670011826202) (lf 14832853197) (lf 14832853197)) (lf 3260681)) (node (node (lf 1351717) (lf 1144040759793533030) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 1022424879364341808) (lf 14430036163) (lf 14430036163)) (node (lf 1108013067185963174) (lf 1153024871048380472) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3211591))) (node (node (node (lf 303109) (lf 95668115906606) (lf 303109) (lf 303109)) (node (lf 91277957943850287122137102) (lf 8043744288718243676218) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 140754334580840) (lf 14027432137) (lf 14027432137)) (lf 8389599349)) (node (node (lf 10671497359) (lf 1035930177937129530) (lf 10671497359) (lf 10671497359)) (node (lf 12819308723) (lf 9371981942711529554020) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061571270) (lf 1153006176934510612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 12550627475) (lf 1144052852877934716) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 1130517865746268182) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 8117414159328276348964) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 10847144904496058220550) (lf 9371783754641110941742) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 1022438074040942648) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 8560145037491505184828) (lf 15638241481) (lf 15638241481)) (lf 3211609))) (node (node (node (lf 598023) (lf 138549069316101) (lf 598023) (lf 598023)) (node (lf 167129056133160) (lf 9371981919621785370682) (lf 167129056133160) (lf 167129056133160)) (node (lf 14832836819) (lf 8117423153333391573004) (lf 14832836819) (lf 14832836819)) (lf 2023543)) (node (node (lf 3422740499) (lf 1117004866834595916) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287270038) (lf 1022424876948422668) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16711885001) (lf 7969876226739257507860) (lf 16711885001) (lf 16711885001)) (lf 1153060609606779068)) (node (node (lf 14832607387) (lf 1116991674238566452) (lf 14832607387) (lf 14832607387)) (node (lf 499769) (lf 1130525562596212762) (lf 499769) (lf 499769)) (node (lf 761937) (lf 8117414160427787976742) (lf 761937) (lf 761937)) (lf 3260709)) (node (node (lf 3825606697) (lf 9298185929530488422446) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 140752723607612) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 1153042463503122492) (lf 614443) (lf 614443)) (lf 3375461))) (node (node (node (lf 1384601) (lf 981880385204600878) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 9298185946023162839116) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 7674539167076483022862) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2023639)) (node (node (lf 12147925139) (lf 1144031962022789206) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 1022424877082640398) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 7969840199041750106134) (lf 121510733439131) (lf 121510733439131)) (lf 17249067257)) (node (node (lf 122608365592731) (lf 1144026466142371916) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940559313576148996) (lf 140754334023716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 8117414165925346115632) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881)) (node (node (lf 3959775243) (lf 8043699249423435006004) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 140754334285892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638077617) (lf 1153049060707205182) (lf 15638077617) (lf 15638077617)) (lf 3359091))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 11745452195) (lf 9371864822732938641460) (lf 11745452195) (lf 11745452195)) (node (lf 990906280989769924) (lf 1044959921408114758) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17181573296) (lf 8117540284307098763344) (lf 17181573296) (lf 17181573296))) (node (node (lf 1006739467) (lf 1116988373152940039) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 9298276018015710412876) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854576788) (lf 8191093037137563779086) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 13872496543863466033208)) (node (node (lf 1482901) (lf 1117012563415990362) (lf 1482901) (lf 1482901)) (node (lf 94905178115550791936065562) (lf 1022439170734014478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120410684874907) (lf 1153025968278323222) (lf 120410684874907) (lf 120410684874907)) (lf 3227907)) (node (node (lf 855771350710796430) (lf 1135024764445753430) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758963909) (lf 1022424878693253158) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 1153029268558086192) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 103365905563788) (lf 9371981916323250487348) (lf 103365905563788) (lf 103365905563788)) (node (lf 114362766901390) (lf 140752723837016) (lf 114362766901390) (lf 114362766901390)) (lf 2023651)) (node (node (lf 147339658502148) (lf 1135006071204577332) (lf 147339658502148) (lf 147339658502148)) (node (lf 101716973740181) (lf 9372081014206750490710) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1153035863346249742) (lf 122610110881991) (lf 122610110881991)) (lf 9445854497302812360920)) (node (node (lf 14564139161) (lf 1117019160485757030) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 1022438071625023508) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1153040262198132762) (lf 16980353243) (lf 16980353243)) (lf 3244301)) (node (node (lf 12148056227) (lf 7527082325669036064814) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 1022439173015715888) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1153030368606601272) (lf 66527500755045) (lf 66527500755045)) (lf 3457357))) (node (node (node (lf 1613957) (lf 102265185058821) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 9371909862027747311674) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 1153003977374351372) (lf 6107586627) (lf 6107586627)) (lf 7852564533)) (node (node (lf 6420178585566483398790) (lf 1144016568860000314) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577454265) (lf 9372081023002843512934) (lf 16577454265) (lf 16577454265)) (node (lf 9076798001593970114710) (lf 1153018271562596372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109)) (node (node (lf 102815008776339) (lf 981880386882322478) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911243935) (lf 1044959918186889238) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114587351) (lf 1153025969217847332) (lf 17114587351) (lf 17114587351)) (lf 3211543)) (node (node (lf 15503515811) (lf 9371864819434403758126) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 140754334187576) (lf 14564270277) (lf 14564270277)) (node (lf 16712016041) (lf 8191246184813662093372) (lf 16712016041) (lf 16712016041)) (lf 3391835))) (node (node (node (lf 1187975) (lf 139648581017726) (lf 1187975) (lf 1187975)) (node (lf 1450153) (lf 8412679180088710447180) (lf 1450153) (lf 1450153)) (node (lf 14161584277) (lf 1153040261258608652) (lf 14161584277) (lf 14161584277)) (lf 8523800663)) (node (node (lf 12013723795) (lf 1144026463994478597) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 1022438071088152588) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905947) (lf 8191345242015231868948) (lf 52232909905947) (lf 52232909905947)) (lf 14093884496544902398014)) (node (node (lf 103364428988556) (lf 981886983952089146) (lf 103364428988556) (lf 103364428988556)) (node (lf 5033746499) (lf 1022413883442593828) (lf 5033746499) (lf 5033746499)) (node (lf 843875) (lf 8117540261217354580006) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 12416524455) (lf 9372062977818008420398) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 140750239850558) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 1153029269497610302) (lf 2056363) (lf 2056363)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 9298122882434240004148) (lf 12550758539) (lf 12550758539)) (node (lf 990906280989720716) (lf 1130522267685158992) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974947) (lf 1153042464845299792) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 1144009971924451374) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 8486484176279750525014) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 7231952417295469838350) (lf 52232775721031) (lf 52232775721031)) (lf 141303956299993)) (node (node (lf 10268893331) (lf 1144034161046044762) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 140747018821646) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 8191345243114743496726) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 1117012564959494234) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1022438072832983078) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1153040263674527792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 7896125300132025040954) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1044959922884509788) (lf 1712209) (lf 1712209)) (lf 2056403)) (node (node (lf 1187981) (lf 918836587625283642) (lf 1187981) (lf 1187981)) (node (lf 103915996881045) (lf 9371972930014716657754) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1153042460416114702) (lf 135804250415255) (lf 135804250415255)) (lf 9445854497302006923448)) (node (node (lf 50031738707979) (lf 1144040758250029158) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548469) (lf 140752723279892) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 6789194542823244169252) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 15369314469) (lf 7527109347266800336942) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 1022420481854636088) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757233557544) (lf 1153040264211398712) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3244369))) (node (node (node (lf 319495) (lf 117658348478550) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 9298140900131284402234) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 7231952416195958210572) (lf 1728707) (lf 1728707)) (lf 16712114357)) (node (node (lf 11879456909) (lf 981896877879017548) (lf 11879456909) (lf 11879456909)) (node (lf 12013854871) (lf 1022398488668962828) (lf 12013854871) (lf 12013854871)) (node (lf 8120901705) (lf 8560117993903508357140) (lf 8120901705) (lf 8120901705)) (lf 14020088513050675216444)) (node (node (lf 120409073868947) (lf 1144009973467955246) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325151) (lf 1022424877887946778) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530088606) (lf 1153049058962374692) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326231)) (node (node (lf 2751782949) (lf 9371909855430677545006) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022431477239513148) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 8191291220809935880252) (lf 893003) (lf 893003)) (lf 3539291))) (node (node (node (lf 1187973) (lf 810743599498428462) (lf 1187973) (lf 1187973)) (node (lf 3557187619) (lf 9371909871923351961676) (lf 3557187619) (lf 3557187619)) (node (lf 16443449541) (lf 8191020979543525720078) (lf 16443449541) (lf 16443449541)) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 981902375571374166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 140752723214348) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 1153006177068728342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304358953151)) (node (node (lf 990895282450497676) (lf 1135009371282964538) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161600707) (lf 1022424878559035428) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 1153043561538371622) (lf 1859747) (lf 1859747)) (lf 3522863)) (node (node (lf 15637749925) (lf 8043618184630142189620) (lf 15637749925) (lf 15637749925)) (node (lf 51132458688581) (lf 1022431477776384068) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 8117504245614475083838) (lf 7315693645) (lf 7315693645)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967565) (lf 9150566944242804670516) (lf 11476967565) (lf 11476967565)) (node (lf 14966988999) (lf 1130525566220091472) (lf 14966988999) (lf 14966988999)) (node (lf 679987) (lf 1153043564893814872) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 918833289090400308) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 9150611998930776129622) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 8117414147233648443406) (lf 47834326425623) (lf 47834326425623)) (lf 141303956283625)) (node (node (lf 14429642899) (lf 1035953267681312868) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 1022413882368851988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 6125057707475405668378) (lf 8389369947) (lf 8389369947)) (lf 3178761)) (node (node (lf 11476967587) (lf 1135032461027147876) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 1022418282294476848) (lf 13490512067) (lf 13490512067)) (node (lf 128108608413863) (lf 1153049059767681072) (lf 128108608413863) (lf 128108608413863)) (lf 3227973))) (node (node (node (lf 1089541) (lf 138547391594503) (lf 1089541) (lf 1089541)) (node (lf 91276186993368266130636814) (lf 9150503897146556252218) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432081) (lf 140752723886174) (lf 14027432081) (lf 14027432081)) (lf 1728691)) (node (node (lf 148435076464646) (lf 1026922978548154426) (lf 148435076464646) (lf 148435076464646)) (node (lf 9002839869819446395028) (lf 9372063002007264231514) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1153003977911222292) (lf 135804653068487) (lf 135804653068487)) (lf 1040507)) (node (node (lf 10671579275) (lf 1144050653250650119) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1022424877619511318) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 8117396144929766834212) (lf 8523604055) (lf 8523604055)) (lf 3326223)) (node (node (lf 56628003282983) (lf 8486340039101441851438) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 1022431476971077688) (lf 5973352521) (lf 5973352521)) (node (lf 15638257865) (lf 7674701321951836094524) (lf 15638257865) (lf 15638257865)) (lf 3359063))) (node (node (node (lf 1368199) (lf 126454441484390) (lf 1368199) (lf 1368199)) (node (lf 855780697969049742) (lf 9371972912422530613306) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 7674692288364302270476) (lf 14430134419) (lf 14430134419)) (lf 2007269)) (node (node (lf 1543675923) (lf 1035940073407561804) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 1022408384273760268) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1153024868632461332) (lf 14564384921) (lf 14564384921)) (lf 141304224522429)) (node (node (lf 14832328853) (lf 981883685417205812) (lf 14832328853) (lf 14832328853)) (node (lf 516153) (lf 1022435873004388378) (lf 516153) (lf 516153)) (node (lf 778321) (lf 8191183122324250886182) (lf 778321) (lf 778321)) (lf 3277083)) (node (node (lf 3288670245) (lf 9298140893534214635566) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1130525564877914172) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 1153040264479834172) (lf 909355) (lf 909355)) (lf 3440993))) (node (node (node (lf 1253521) (lf 918829990555516974) (lf 1253521) (lf 1253521)) (node (lf 1482931) (lf 9298140910026889052236) (lf 1482931) (lf 1482931)) (node (lf 14832672917) (lf 7969669057857863204878) (lf 14832672917) (lf 14832672917)) (lf 2089207)) (node (node (lf 151736094466052) (lf 1117010364392734806) (lf 151736094466052) (lf 151736094466052)) (node (lf 16711622809) (lf 1022408384407977998) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350219) (lf 1153018271696814102) (lf 122610379350219) (lf 122610379350219)) (lf 1148555360443547838)) (node (node (lf 122606218076311) (lf 1026932875830526028) (lf 122606218076311) (lf 122606218076311)) (node (lf 55530505183301) (lf 1022438072698765348) (lf 55530505183301) (lf 55530505183301)) (node (lf 64328208785445) (lf 8191183127821809025072) (lf 64328208785445) (lf 64328208785445)) (lf 3424565)) (node (node (lf 1400875) (lf 9297996781644673400884) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1130525565414785092) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 8191345265104976052286) (lf 8523735087) (lf 8523735087)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 12685025421) (lf 9298185932829023305780) (lf 12685025421) (lf 12685025421)) (node (lf 13624729743) (lf 1022438076188426328) (lf 13624729743) (lf 13624729743)) (node (lf 2007267) (lf 1153049062854688862) (lf 2007267) (lf 2007267))) (node (node (lf 7453250302387237781643) (lf 1026919677798285319) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 9298194958719975735382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 1153029266276384782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956185305)) (node (node (lf 12416393367) (lf 1135032459349426276) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 1022425976996937748) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 8117414153830718210074) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 55528894308389) (lf 1135043456143425656) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 1022425978875985968) (lf 15503777987) (lf 15503777987)) (node (lf 1044962122311188646) (lf 7231979461982978293816) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227975))) (node (node (node (lf 565253) (lf 95668115193863) (lf 565253) (lf 565253)) (node (lf 91277957943849737030778894) (lf 8412679170193105797178) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432081) (lf 1152999579327774732) (lf 14027432081) (lf 14027432081)) (lf 8121131109)) (node (node (lf 11745239183) (lf 1116994971095728186) (lf 11745239183) (lf 11745239183)) (node (lf 12416606375) (lf 9372063007504822370404) (lf 12416606375) (lf 12416606375)) (node (lf 8191327264458147414166) (lf 6789140490831622602772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 14698111123) (lf 810743601041932334) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 1022435872735952918) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099679) (lf 1153024869706203172) (lf 122610245099679) (lf 122610245099679)) (lf 3277077)) (node (node (lf 11342766243) (lf 7896125293534955274286) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 1022439173552586808) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 1153025970828460092) (lf 15638241449) (lf 15638241449)) (lf 3277145))) (node (node (node (lf 335877) (lf 138549069389948) (lf 335877) (lf 335877)) (node (lf 11879702673) (lf 9298276008120105762874) (lf 11879702673) (lf 11879702673)) (node (lf 14564352197) (lf 1153025967607234572) (lf 14564352197) (lf 14564352197)) (lf 8523817079)) (node (node (lf 5570256915) (lf 1135019264605519877) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675349635222) (lf 1022425976460066828) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711884953) (lf 1153029266679037972) (lf 16711884953) (lf 16711884953)) (lf 1139548161054572732)) (node (node (lf 12684796045) (lf 1135006072748081204) (lf 12684796045) (lf 12684796045)) (node (lf 499761) (lf 1044959918455324698) (lf 499761) (lf 499761)) (node (lf 729169) (lf 1153024869840420902) (lf 729169) (lf 729169)) (lf 3309861)) (node (node (lf 7046832169) (lf 9371972905825460846638) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 140754334220348) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1153043563014766652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391845))) (node (node (node (lf 1646745) (lf 981880385338818606) (lf 1646745) (lf 1646745)) (node (lf 1532083) (lf 9371972922318135263308) (lf 1532083) (lf 1532083)) (node (lf 990910679371776148) (lf 1153006176531857422) (lf 990910679371776148) (lf 990910679371776148)) (lf 2039929)) (node (node (lf 1220755) (lf 1144031962157006934) (lf 1220755) (lf 1220755)) (node (lf 33539064487979) (lf 1022425976594284558) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 8117414151631694954518) (lf 121510733373595) (lf 121510733373595)) (lf 17249050873)) (node (node (lf 105014031999119) (lf 981902377114878038) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940561512800755716) (lf 1022413883576811558) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 8191201142220318539824) (lf 128108474179749) (lf 128108474179749)) (lf 3359035)) (node (node (lf 1433771) (lf 8412634130898297126964) (lf 1433771) (lf 1433771)) (node (lf 100344827939107644646129676) (lf 1022431477910601798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248690353) (lf 1153042464039993412) (lf 17248690353) (lf 17248690353)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p31459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe62dd82f91ea6295418f8a1e9ea70be42dd8f49864a0c844f8475b8c4a187435381270d51068e30e862503461aa47a48bc71ea63d64303875b1ebb187431286a90b8a171c7adc5e504d2020c7438053084d3d662fe8f5786c22eb27aac53515193d4e30e862503463d4626f86aa9203240c48080829e9f3a1438c41a3834617147a48f4f1ea22eb42fe875b04d2086c5be81cf172a0bdc7454f5183a2075c5ca8b7d05520aea7a7c1a30d4a17140fa8f491e9e181c7a88163166200ec614862f0c3a120c0238401071a0dac605815d00a20eb45b1806301b21c7638e80f30ff21cfa7a8c6070c5e179c30e847d09020aac091804702be08940d98033004a0e3421f80829d6705947594f4f834617f43528f4d9852157c60e47ed8e36201c3d7475b983a1794023804108122ff457883f511a5068e7a486bf0c4a187433f86030c021a9c0f880d30796049c7a58c3d04c2087c10d8af116fa00e40ed8f4d0b5e1fb4409875b0346064c5ca82c31d162fac19e88809e9b0ebc1da8c0b17fa016402380829e97248c49280829e9318b430e85bb0c06086c2c14f47819a020a7a2c26901053d0e21d80829c6338c41b14f41824e020a79fc26104a93cf635e852d1c55121e17182db01ca047c08d447f88fe18842434f3b9e46143c2f5845b08b2081410080349c8704e41958e429e731afc33986f49d6b1b0428f8eb49c9b1af43298e4c8f73203c3dc4f37824e07c479ac0d301053cce3c987889e631fec3f54ebb8bbe3aec3c24f2f8746166a796c8230efe1b9635b86e50c260c02795ce7f10293ca6221853309d53c9e33285f30dc53c960e482529e471784319850e9db71f1c76d4f218c460a1423e838300693c7e0f882fa9e3b10d42134f1b816605b276fc3c9010538a61ee844d0a3a143a713c6c31c4e0c647148285050e3b7a3a8c8110ea13a8675080629c4f1b0c2f4820d041e389a3bec7d10ef93c66221849e9e2f1fdc2ef4f1587c617aa789c6750de53c4635a86670dcd1c3e38788169e1f09fc7624e3d8d8638f2768c6b907a617c476847158e2a20543664f0d818a10a2785c1391ded3c26101832b1e0f02cc1134f05904a1f1276dc6b909de13b42ea8eda8dd31adc3744f038746388a780c81710321e3a3eccef50bd51f1e35a8823104e1c5438788150f8e3c02388c7110fb13c0627784ed0b9e182c3654eff8896130277ec20f02963b7277dc1391dbb0d0c3618edc9d731b0c13f8eb89df314bc2054ef78d8609fc1a183149dab113c2288034898b080c2624ead8cfa046417144c592ba1b0c76a8eac897f131431484be9deb0f941f080349de71adc3658ef19d823bbe35b86650be61b922c9c5670b253bb62b583a30cf2168a775c3d91d193ba61a686f49dcf15ac2b781ca8fe71c543f985de9dcb177c40a88250fe53b8e749822304c2072a3e6c7110f993b8640c87c69dbf0fa41f3803487b70f7c1ed80349cfb39f43e347e98fd220a276ec27f06353b6e30886e29db315b42b780349daf20743d3c7fb0f4d3b561a1895c9da7112c2614ed1904e1c3c3e388230e2a205428c86cb0c1613aa767c6b70dc93aae13f86c3068608247554ecd8ad219442c14ecb86863b1a764c32b04453b1e101827f0d863aaa762c67d02320b72761c0b304493b0675388228fd3203c3f44ebf83f208e275ec32b06253aee3fd87f69d730d0c1894eb788a619f429f8119098d1b8e35b86e29d6b194c36c4eb382be1202758c4eb07fa1f1441287a49d5f049c17d4ead84fe3aae09c831a9d531f14753c82510293a963fd876c9d471adc0fc833f047e1bac3b687fb10553a863fc871c857701140f1819503650ac6158862305753a7e229850a80bf017c04480a29d3b09e41894e9b84ee0b72711c67b1c453a66021812301053a5e2b585ea9d2b196c15a4e9383ca078c1114e91883a3a3c1d2841706d6101a747c3bd077e101a746c6c3040617aa745c05703ce020a744c4b7096218e2743c0590786020a742c8130eb51e6e408879a9d07080c114815b06313a061e680828b9b173436988150e2a1dfc3fe83010bb618622e6c5cd0ba2053630c83011002203c3c141498292053401a4e7f904a1dfa73ec70f104d389671285109cf704642604e718d8214847384e7984f20ae273bc6531c971af419a8e4a9ce304ec2a18e709ceb15a42c04e738cfa18e2738c44d0a1539be36083dd0a1d39b6083816a9c7704ec71d4e6b8d8238ea3c8c6bd07ba1b7c310850e8e271c4c3c84e69878e1a9a733c6d10ba20c020d6c1ad0105399636084530a760f8c2844e638d82114c29d83e30a2139860d88e5f8ad20e2c2c44e5d8d86080c18c4e5b84063966361827f0625395e35b8e569ca31adc7288715102a391c3c0870f104e395e37386e90c12172c3664e47860618347234e55904e394e40c87809ca31adc3bf88230606184c3734e4f84da0c02726c52d0db1392e29686de9c9302cc08381709c8f0c142e886cc9c8b1adc3e287c70e2a1c3c40a88270d96172c3714e4384060c5a720c5a50d0938fe361812b1c7b080c195827f063138ee1f184530a2138e62ef882710321fd271bc63d0be21b3271ac4cb0cc638ce32082e90d0d38c63c68e2f904a208a716c107056938ae32986de9c53143c31b83189c4f143c712c45908b600d2711c56b0392168a710c6770ded) (ReplayFast.packedGroup 6 0x14c424a838f098e23e23b4ceef1e9a24ea34ec1a311123e240398065104616d400e81cb1252011c467891f0ed21a747bf88891f0a316c32388a498b716942b28f85114a067c62d8f85114a19c402180470d563e3c66c82951b3d3e3e45285650082011c6f2826b04fe230c35d81f9063e0c043bf88250fba15e47c5c5ef1f153796038801b00ca18e416f8441094a3e3408d4c5b9f0a229433888370d4a316c6f1c2bd0c7211047c6885e98b7010401b80471bc6316c6f2808701460edc7b54f8d86863e040fc88c29f030d0c1a788c312761aec18f826d0cca05327bfc69d008e233c48f8f85114a191c7bf88888d3b02d40398065104616d400e81cb1112186c311863b0c9e1a7445282db05be3dfc42f8065003e01d408c8183074a10aa7bfc1a31f12208c2d28047119e247c2b28041008a17f47c04769834622247c488230b6a011c467891f0c9a3e1445286471efe181c12d864d0aca169449488891f0a229432385f50ed23e327c2c043008a09dc7c24f8d8082011c7c5c8e11f070f6420447698bde15e43ee88250ed23dcc11d4f7f834622247c488230b4a011c467891f0bfa3e0c7bf8f869f130cf47ae866b12753e1e0218041008a089411581f704060c7446186bb060209ac13688a51f0b0bcc15b4f7f8aca3dfa7c1c8230bfa22242d28047119e247c2b28041008a068c30d864f1eba22947c0c225045607dc101831d11861aec13683011eff1dfc41287dd0af217bc21a88e09efb073c5c84f6b9ed6018a411c64d10453dd60318f6b014d3dce020804503ee07e47b182289ee301140238d489ec70cac46142f984060be27aec337067a1bd449d48238346208c49d866b1e9b1bd41a7885e9c7739fc3c648238c0210bc71d86290cba19b4337892911f217cc29b86e3104620943e98043008e120c24284c90a26158271dc1a3008e180421784350d4e135447c8e3b099223840218f4d1212113429084849e9b1adc1e984430a2a13ac3e2c7c5104a1f4c2b04e3b8a6214d429b885f121238ec47c48cf8ad2233a5fec6b703ee080c461833f0dd609b44138e530601235e13f82da919f192c2dd85808d67011417cc32b0451068e2f382f90d66011402081a31e9a010402385e508122ff447041a38d66010402382f90b6a068c2f285ed0c863d742048041008e1afc4678bfd11d1233e02080470d821b0c5fe88d7115a233c19d85171de53d763598041008a0be42f38f4d8bfa0892614c4d50979302e3fd87e297fb30745fe83f515e11cbe02588110e5e02da5e3c6bf0d8609241a84b7d8be6163a38dc8070e36018a3f6c7ed00c51ace7b182f90b8e1acc3038c290b6a30747a686a51eba020c26d8121024a2cc47ba8c0b075600ec5a5804d178e181c1308f7303223dc45be81d9052a3d3e0318f4f03413dc65e3821b1ee13dee32185ed0aca0adc15a819d063a3de62bd86cd1eef1f84407881a9eeb0e9401982611ee718c431281cb05bd3d7603b8f5c9ee30d745ef4f6f86a22faa7abc11f0105091612281ca9e870bdc041474590221d12614c5e5172b014c3ffc059084d1d6e40c87ff0c311ace0d1875b05f2171c2d28f630bfa3d0c7ab887b0c4a187435586430bda1594359862f1d32120c24083750a2615e43f0880f10361b2a38ec71d00c521ee6148bad0c5e18942f3805500a6015c02c8b4b16222e541298c0b098608bc249887a8e77204c39d4f5783460be43ad8f430bfa169406880cd0c8617b42b286b3175a30a45788b110072021c0258f570d9620743fd87e30af615e40eb83b31edb018c0518f6b8e4a1c627abc6430bda1594359862f0c3a144c23e83750af21f84407881b06be1b327a1c6a50bfa3d5c5e3492181ae04323adc2f90b8e3d8c31886250c3a24843038f430d561d6c21d84df01053da65ca8b11045e2eb27a1c9210c0e0be42e38f630bce3d0c19b8f6905ee020c06682550d7e1b0c5c28a63067a26ea5c2c33b17093da619b86310c4a3d9e02a805705c53d0e17c89210c0e16d42e381a30ae23d8c2f382f71ece03441138f4304493d9e35285650d821afc359862f0c4a1b0c0418e8700aa242c49e88c51256130c2f9866511f614e422182f30dd6229c414826d1ecb191c7adc80f100218627a1c2a9036600947a14bdb90221cba490c2f91ec6189430e89210d560bdc5ed4f538cca17cc26184c10a620e3c37587e90b1d2f6e2e385fd1eb52e1619c89e88e4b204c392492185f21a942fe84df1eb922f60c182de8eb7015402b82de85f3068c7b1862d0c4a187430186010d521d6c0f880d3117a24840418e8b00b2167417c892a917b22f4490c045008e30f45be857317f922f6069861d0c4a1aa40f8825b0eb6020c745862d0c4a167402c86430bda187435482e50d7e1acc36182f9117a24bc190833b06c63c0436642f9987a2e542c68c0a83473d8c31686250c3a068c17c89210b76180c30085810d52160c0f880d3008e020c7458b850d862f7c5e6c325064206c44494b858c5a18942ce80590d8624ac4628b85063e06c44534b8597b62e142c68bcc92433d8c7a9892103e2171c3014f638c4a18742e28f618c023d7e1e586a69243068c4908bdf06be2eb2490c2f903461b0c4908bdf064222e445b8f4492430be448f89211e893d4e0d18f5317bd3d66057822685f3068c361875b17be0be47a9c35d178d)) (q (ReplayFast.packedGroup 6 0x68c1f88bfd05f208ec48fc8490d6a227443688910bda190c2fb8321123d2ff6338823b122b22a437a834f10851b3e35a86ce904707e472747e38b6a19b42ce476d842617aa1f8c671003e1ad402388cf03460fc444083250fc6248c19e876d05f222da3b6c5f7008e233c0fc826d06021e143c487fb0f261db44178eef122a16d42ce877f047306d412d82388fc71bd41a788528eff16d430145df868a1bd21f8c01f0cfe177c17c83f1109217b42b286450d6a010401b8045008e0c944708d4918961b3440e88170ff620643f1878f0af616941da860304b60d8c17385ad0fde1fc440387d10e4e1c7c051800700c50fc60d1801f0bbe0be433883f10dea2234463832506721dfa1f8c3370346007c2ef82f90ce20c943bf86f3069e0c942f685650c8a1ad41f885a51ef10fc61f886030c02084c20985ea8eff17b42b286450d6a223446381f904da0c043bf88250fba1dd42bd829b0b4a0b9438ac64d0d51177e00f81a30e2a177a3fac4430a7213b22efc6710dea17b432286b5064a177c41187f50b6a24b444188bb067a17dc48fc1f912131b347538f2c8feb0c9402387f5109224223fac6030dea011c44688c706721fd41098837906e36f2484cdfd0ae6379a2efc3250ce21bd42f686451046238444688c70bbe0ce430185a507dd23863f58849867a0cec43845df864a17b42b286b5008e223446383390bbe0fbc10988378ae636d2411c27f04063af2400c5390dc51c5600f85ed0c8a1ad419b88010b6a208c441832505f21c5445d482380e6019400e88010b6a072c2d28337003e17b433886450d6a01bc02180410032068c19287eb05f20fbc379834f018e0fc441181f7042620dc0b485130da62054412877f1092331c6388cc5045e20f2424c3250d6a0a3c1808848906f006c00c854102a1208e00c806f00ca031c19285a5066e067c2f685650c8a1ad40218041006e011411285eb04b617f441181690a261b4c40e88170ff620643f1878f0af220dc6228c7119c60fd402583b11ee920de192829506c5208e00d80190a0a05421f8c0430082006c00c817102ce13e40a843ef8bda159432286b50082011c46383f1111a07e4136830107a21dfc41287dd102a15e4369851307de10344744801803e208c2b9860304b60cdc2f68043064a191435a880119d91c560fc826d06021c543bf48238c06096c19b85ed0086011c19286450d6a337c400c6cd052a1fde410871306c51fd6496859b1d2e104430047eb8d6a3bc436645df87e20f442f543f1918e22340fc826d060217d475d401f8aee007a1f6c6a50905007e00f8627104616d44948047119e247c0d188891eba08ec45288890bea17842f185a5008201140238225045217f418e840911c23d8c2f786470aca1aec0fc826d06021dfc3c288250ff61f743fb85790bbe0fc41f68ae08edf09b414d4769905e3bba17cc041008a0be234ec27906520ae200fc01f0aef0104022857584c207fc112401f803e1256452823b8c9e3e1200fc047119e247c44484950c8e068c7c48045003e193411d83611a6908ee0208045044a08ac7c38203063a1dfc461882504da1dd414d401f808e233c48f8647034622247c4849500e6019441185b5003a072c494804104b617f4326823b1ee23e2c00f423b8ce2191c44485f50aca20dc0208037008a08ec3fa86a50aea217c66c8d2d189235146a181b707660fd47ba4575911201bc00c8065008a011c6a08c8519b2031a24ac769008e233c48f869d0aee15d432684950c0e007e32684951f0a22940d188891f12208c2da89290bea01cc032801d0396011c467891f0aca010400f87f504d609fc46186bb03f20c7c18087850ff61fdc2ef83d1081217ac470821307e20fb462b401f9f0a229433889290aca010c02386a50ede007c31b8482803f1bd449d80b500e6019400e81cb00e2006c31c82e3003e046c25984b50855007e49486b7016a22242fa807300ca00740e5801f00ea3ab41d287eb0bd2109a3f5c041008a17ac11483d1063a390c46181f904da3aec180476f9f0a229433888890aca378a24acf85114a19c405a81a311123e2441185b5125217d40398065003a072c2d28047119e247c2b28041008a17f47c3822504561e143c181f70bd2080c18e87fb101e230c3f587f710021aec2ef84950fea1dbc37a893b0cca2ff45be8531071e10b23b7c637040622241668c5b06a21bcc21a854111c20f4c48444959f0a229410188c304da1aec33888891f1216d449485f50b4a1a943b786f5127619945fe8b7d0c3214c424a838f088212f447c476f918609b435d8889057a336431c835108821bcc30c86690a8e23e23b4c7690c0e1da402388cf123e1a743268f85114a15dc2ba81a311123e2441185b5125217d40398065003a072c2b2825b04761dbc3facf85114a19c43558de505b508ee135827f11861aec0fc831f060208ec75287848edf3e144528671111224a42d2856500ca007c03a86a510be336437a893b0d6e1fd431b82c104fe3d4c46183a503f21dba3fac6f5127601cc032801d03962224494801f00ea3ab41d28f730edf199435b85f504761dac3b788190f261fd441785df0dd60f44298842499b30af47c684410c711da63268671034622247c488230b6a24a42fe8f870f121e4c417876898b707dc2fa834f1f0224ec3088bfd16fa) (ReplayFast.packedGroup 6 0x1fb42194fcd8f9a20b43734fcb8cbe18f47dc4fc98bda190c3654fc78a5e1b7a7e2c2031d393f0e1068fc1841e3b527dfc3a308493cbe1ee8f2e9f7b19cc3794fbb8166102a7dcce4509d6173c2ea86cb1d821b8a7dbc7d50fa61c3c7178fb58d963ece2e586e29f6338bc2758faf8baa1b8a7d6c7cd09d93eae26486829f53113423e4fa79d820fc27d2c0cd04a93e8e28e844d1eba3ac41c583cf09c204942424fa187e23e7e79583029f3b1e541bd4f9b889618e27cccee109d53e5e1bc878b00c53e5631f85789f2714ac20345818b8216023adc75b104d0a36146857a9f231f343904f8f812a031a7c6c64d09ba1aaa7c5c70f10153e2609384e09f0f18fc2d386849f0b1f843e44f8186520c627bfc1d50e353dee10483129ef309b41814f7583620aca7b9c79506f13dc675486d29ec30f8c22685210a113d76226851d071611f27a9c64f05693d460868f4d8e8a1c3279fc6571ce93cee28a83d30fbd3cbe28e8f2d889a1422794c5151dcd3c8e28d8f218be21b2a78bcea90d9d3c4e31e8ef38be214647748ef19d521b2a774c4430a323b9e1e984ea9dc7195c758c38b1ce93a8e2f8851b1de53a462658682861307e41844e838cd61bca733cd690b1a3802723c36b074908c611887f09c4b169c3414c4b850e3c825bec0391ee9248635a8f7a904b1b0479d48238d723ac240cc6c31d05173635a85cc90271ad4733409980a60262243cf67090d204602b8ee2901f1b04712480d8d6a391a2c0c5690b01201e2fb8ea2900b016474845918ace16423c0c6290f01200e3608c4a8bbf1afc2ef47fd8d7e3ba23fdc6bb10451fe602689208feb159c5be424580ae09123f7c6b70fe91f7e35c8f28860b1aec18245798aca15e22c7c5670b1d069601e81a4834300f40d0437b807e0dea1bcc03f06f10df601f837c814700e405140a580720292053c039014d0436026810c8217013408540b9809602e205bc04b016d02ee02580ba837b013c0de41bb809e06ea07bc03b01ed0dfe01f837e81eb00ec07a40f3807603ca1c9c05107250e560288394872301441c846e78d6e1b9a3edc8190fbd1c7e412871e8f6f20943db47098ff21c223aec7f90eb91ca63fc87288e6b1fe439a47b18ff21ec23d0c7f90f411c1e40387068f3f201c3f74797900e1e5a3b2c8070ec91d2640387488e7b201c39e4793900e1e7a3bcc7930ef11eee3ed87ba8f531f6c3d447f18ff63c5a3f0c80f10191dde40787768f33203c3f0478b8f161e623e1c78b0f851ed63c587b48f471e2c3d147d18fa21fc23b9c7d10ee51d9e3e887668ebf1f443af470590261c123cac8130f291d4e40987528e072044381476190221d8230cc8050c311c8640186188e3f1ff430c40638e42018a38cc71f00c51c5e38c80628e1b1c5c03140178e1a005a384c709002d1c2e38580168e0f1c1c00b47058e0a005a3c4c7890f2620bc37543018d760c02184c6bb06110c0e35d8302860f1aec18346cb8d6a1b2a369c6b50da51b4635a86d09c6f1ad471b46eb8d6e1baa277c6b909dd13ce35c84f289d71ae427544ed8d7213b2278c6b909e115ee2b2857a8afb15942be41a38d7e068a62bc43518ad3af60ff8f3e9d771afc7894e2b8d7a38aa74fc6c11d3d3a763618e9c8397015c0e543a580b20e9237ac6bf0de91bce35f86f28def1afc37b4e218d7e3882286c6c10a19142e360850a86371b0c18d45118d821442284c6c10a11143e360850e8f23148c3c8419b8ade066a1b9c56d06e5168e2b585a28237015408d40c780a6031a2c1c5690b05161e2b485868b4315ac2d0459f8ad6167a2cec56b0b39166e2b5859a836701140d9438d808e0e32189c6c306250c563618314862f1b0c18b43198d860c622c2c5690b0916262b485888dbf1af436f46dd8d7a1b7236dc6bd0db51b6635e86d89a931ad46a44e298d8238a25b6c04516d93ab63608f229d4f015c77347038e06005a04cc0c7012e02642f54e97874a15b41b786389cd318e40778e4288af178c107820d0c72115622a84570069393e6e8855f1bad390e2f185e1013e3b6245ec8bd05b537f66ce83611b0137966e2858d1ab916462f985909bc7014c02b82528fc715ac0e487e29b7b192c2dd86a69b6b09fc1a18eac9b3f14d44c84d498d721adc55c4d458cde15ac2da8f2e9a8719347a84d4184d22422696c6650cce2a7a624c2f7189116063258e690b0133b6337864d19b3135435546b18bee17cc4f046af8d5e186c3584c8587ca030404f4c5b8242047c3554c5787b210a2625c64d089a18e2624c2f501052fa633885c705ea1aa25b6c06b004a06ca48fc4350c0d24563268f60921310ec30348e18ce20bdc08882dc907b171421c86008ed31e243c98768902f1ad448447818c42129435546cd8c8617b41f8c6b50d990fbe2b587e2834719ac37a401f8aee007c02388cf03460fc462483ef0c4e08ec48f891487df007c3228c4907e2189c2b58047119e068c19283ef1102220c2f688e1111a1bd41a7883c87df007c1928c4907e2189c2b58047119e01140d187810dea205c49688c706722db45f089230ae60fba40bc33d17d11e061f885e3008a0104624801f064a089412d86450d6a011c4678043066e2cbc5bd829506c61e3c40c88170f021b3441185ed116d31261f8832b0bc62ff6020804504510fc600f8047119e))) (q (q (ReplayFast.packedGroup 6 0x1d943b387330e9a31ec63a8c7d1903036c0854c7b98ee02ec1178d1898e707440e78d3098db35942ad8d628f6b048c15582fa8f5f024c2408ed50322065c6398c6d0f6a1ebc0e881d718f6345c63bc08b016d1ebe63b83b708661ebc3a48765021606f42ad8cf298ef1ed463b810b0e9a1d9c0de855d1acd31de63b8cf1045e02ea3dac7330e6e1d243b287b5021610cc03083b7037a33c2636c00f18da02dc39987370eca1ed42198061076e06f466180d719e131b6001800918f61fb41db8c6d01ae31da63dc1d103ae3202639cd8d0f5e1eac63987490e7a03cc65a4c7397b6003c05b8c7301b631ea6c6c433076e15746c64cb5821632d277cc6a120bd3a3e3a4810a8f230f6437887c106a21b0c2f5830d06221c043c8854e8f8307fc12944578846115c161879f8cf6168a22bc6a10de2148c21a83d908ad148e1ec84350ad615a431986270a461a840fa85c90786109c212818520e1148e313856b0ade14bc21a83d9208e1814291879f00a60614060817f084a41a437747bf8bee07e440b479f886a14bc30285230ad60b0c31383d9084e10a482286f1077a3a3c204821d0f3e19fc82f479f886a0f64213856b0c4e41141de83a707d64132291c56b05860f641f58ff720de10a437890730a46102477c8e470e02122433f879f07761ece1db8c188f3f13443e087bf0fa21ec43cf84331716075460c479f8b5a10cc60c452387b20b0c7fb906f08521bc483983eb043a148c33f87b3009e1e7c60c8b79076e00f482b479f809e0eec0ea85ad0f3e1f443d7843316e600f438c47b396ca2e2c5c881db076e16b421987d10f65148e10e906f05860fac2918b6517162e4457b803d03b60edc02587ec8a47187c1ec906f08521bc43809053080a08741f5804f0a462fe460c8b79007e0ecc82bc1cf0fd9148e02783d9208e07c402c80cf08521bc4380852301060eec0ea90568a470f641cc85231d1d415e1ec84290de215a410e87010586187c1f5812305e2414c20286d720ae00ec3f68bef16e62f3c2b9829912b141ce1f58c0d171a30940ea83b908661ebc3b2879f0b5a19fc3808ef9043a2dd40c981bca0df189c2b583d90846032c124905d018e391c04784089fef0f6421384250196092437883511f1e3fda297c43507b2162c2978427084a061483785690c66189c83882c320e641d483b858d20f3157c5ff50778abe2e2a83ac55f183141ce6008b8d0b1a3092838c6f10d4207d42e482c50792130c20387010a47148c2a7506f886a0f642978427084a0614378858b178e1814350845788ae1af4380445783ea1a840c286f100a6411c2f58097049a031c1a8807b00ee032416382bd061a0c442e482fb0816196422b863909ea153a5e3c0cb04922f1c04c50638d822f1c2a78428a09b41342af8b8b17de2dcc60c804f03aa00fc2b985af8e321f442d7504d960630345f88b8d184a012c01f81d50fd91bbe7238f928dab418c2e446518daa1a6c380452f80b2162c1ec8435209a14bc30281f5078617242b490630852194435f86ef0bd6025c12690510cb23bfc7238e97054a162277fc2c51dfd41b62e586caa0a30bec1a78077018d194621a852f0c0a0f642c5904d078607d42e48569058e0af438086bd0ca23e6c828506b9f161b3a834c4550981419e3328eef0fd21fd2832c0ef0069418e2b483d90de21c0432890618d7a0b1c15e8e8920a114be826843507b214bc06580cf0852102c378905f8a521c02297c58b086a14bc1ec86f10dde10a4124905d1c8e1024047834f018d391e1de8e46a0bb07c402c83d9208e0e64041811f1dfd416e3f088288a5f4134297505983260682599c0b701162cca297c701086a194c2979052a0af2c5458e8b21009e00fc3f65055965a0a645bc505387b2102c10f86dea0a31af402c8e971c8e1b54203504d8d424132827c6451425413621a860500b20f648238269209731241de8f929eab3d5454d50498a561202823c04700821022822c56d0c660e942a4842902fe1302821c6c304fe39ca819c27f206541060e385a2a07f03d481ec73b0e8d40ee2fb86ea9ff708247fd50398c7a1b3a81bc7290e7d40d6136831f060540ce1a08209063540b6750902ca063197c373502f82560c62816c7bf09a13fae3388feaa05709fc1a08ff4a053199c373502783920b8a812c5f10da1408e072811aa04318442ea84ea9feb08247fa8f7aa03f09fc80e4f5385e63d4a80ec20306560c4a80dc82d103e406637486e70b96405e30486caa02b0dd42648fe8a02709fc31c4feb8c9e3faa808c65f1d81403e32d8638a01b19e41d1859aa0170c8c3fd50098bee1ba27a9c2771ea51ff633b87fca00f19847ad50058502072a7f5c2f30d550c1e7f58306a00709dc17982b2a00307fc1134fff83fe17aa7fec1b105713fee1948e9c9ff3041c74a4ff78656080c746863506313fd60ae831a9eeb19647ba4ec18d963b04373445788ae0c627f9c5d909d53fc618d815d06253dc633685a29db717c47b84e459c8a3b6a7f7c1b10b053fb63e386e69fd717742774fe98cb6041c2414e618cae39827f3c6450d9d3f9638f88149fc718f47914fe18cb6041c2404fdf889612027eec38308f93f6e1cf80349fb309e415a4e5d865639727ebc1b10b11389e0a28e269fab1f843c14fd384060c4a7e8c2790c713f3e1dc81e10fdb) (ReplayFast.packedGroup 6 0x322c1648c9505ae0b4464e8f39110d016e02d804f19160b2464a8b0d1622014465082d70b320a9c2cb8cb3057632242378cab09761a04451829518e2119c6b2446f809e322c02d82bb19122c34588805119420b5c2cc82a70b2e32cc167863908be118423742a780a232840278c8b05ae165c659859900b62c4458686230cae0b2415d8c9519120a9c655845f08e611be64f90c118e10b5e02d804f19160144650805516222c3416b82cf059232543a084ad096a33b46558657057611bc64482a719651d0664a804f191601446508e47193e1d043268657057632242378cb3054e15cc655889f08e60172237c1e908dd1d060288ca11c8e32540278c8b16223a5c1e083c31f1a32ac25d85879cea0aea25dccb3193e32242c3891a88df0f0c2e442a78cae193448d8681193e228c23d805d852a31c202dc04f191601446508b11161a196c02d82cf0969016e32d804f191601446508b11161a0a9c02d811f024242f464a8cab0b2e1a04659405b854e017402d865b009e322c0288ca100aa2c4416b82cf05923a5c64a859719661a042708caa854f017402d865b009e322c0288ca100aa2c4416882d7059e327474b81c91e7212ea02ec05b0cb60a240278c8b00a232840048b11161a19fc1538c7101ea1d0c3e1893700a2328402e8489095a134465542a78cb624dc32d84b5054e33b202dc10700a232841e18cb3078232ac144804f1916002402d8c7101ea1d043be82c908de325248dc6810ae6246a860c2950ae6227a49bc05505ae0b3c16486a90b2e3a5a443c04f191601446508597039232cc34084bb926e0cf444344b5896a12ec31c50bf991a0d8464a50bd80fe0e941b782d71ac91b5622186d49357191432189aaa1771a4434d8638831f0154029818ea17317a4106820f101d42de22184f2a16b0d1471050b38906101424050b18e6a1d5a807c44b201d42be333844321513b6e77485191db542b67d386e2a1570d5c34350a98a2e3ee2853cea909e1429633185170996428e3658f8b0d0542861d18679097920063338800a02719c4809509f8a3e38aa809c6c3202542767178f26998708041028cc29cbf195c72f509b8a92046425f50999d9e175c180476f85d21dba84bc5b10c011f9682d8ece8f5315e41fd87a90fc942563e6881f0da138ee71d8362a1271afc33b909184ee18e2847c38b119d423633d86389f8318dc8378fc10631422e0d882229d6314ac1c58eb108fe12141e79089889613823edc7db10151706203840d1cea03442e185c1010536361158227034e3632843c44d0a423f82842c6290d59420e0838f52a103191419183f09c3b163470e507f8b8e007c041507d846606ea83dc295034141d6352869505921672073c0e901ce18e239bc3910f461cda839c121095a046a838c0d701e941be142820d063141a60d48582a0c7001c05250618072013406b871ca0bf1a941e785890b9141763ca873b00c203cc07b8015033e0df23b9c7190ee6097282bc55f1c2d414e1bc872d8f161cb2733c07d09c138667338e18a0a3042c00981baa09b1cc4825c7250145411e30d86290901411624c8d0c9fef1004240472f81161cba77fc3af0e35195633d81c90b390b8632a86de85b30b8431582d888df1a04176445f88be11bc31c4ef981d618e276fc0d701e5363610280348d271a4c2e4867909c11dc639e87708ebf06640d9472b80c206843af87410e56359e07a800f01450b0616582c10c71359616786389ac7028c698d03701e5346606c80f29a2f1fe43a387618e7603ca3acc7610eb133ce3af874098e7021c6394cf181ea40f40864cc384fa00d265ac087017131f606b80b718f73a3c3994c73816e31cc3984c7581b604cc08687490ea931ce39280a498db022405181330ea21c8a372ce2f1cfe1b92625c6350c4e0b7a30ac60f0c2a2f1e76788059caa0c023d7c3e30a861442377c1eb0365165633882da896f31dc06d87330e92043222bc0471dbd0a8e75080630e961e8c0868191802a0e42049c435032218143508457086a0f64049842505460b1c25b86ee8a4729041908a9e896f024c77f42a3886a0f6404984290a4617ac21281910c0a07d43508595054612dc7c947918a723f2a3a6c53513911b5633184cb0a661272328cdd50aae372a297c65b1daa120a25bc097049a03240638405069e1c0410c8e2a88eb172c76744098c260c02151c24d012e1024205852908c611d4380863920a20a94151822a832310d41ec80930a4617ec0c885eb042a102421a83d90852032c21282c70962417472341918322115e35e86bf0e01064621a83d9012610a4065842500b2411c82540938a4610d40c88605012606145e34093886a064430286f10a460f64823842700b2024c34d86910962115c36184b720c60d441cc8265189112de1ec84270a921bba22bc05907b217ac22b82bd1d123a5a049c43503221814291809309630b1c161859c81271bc41ec87010d7a17ac0498457877a0854204409387b21bc438086bd0bd60904049865120c1024e35e80590de20f648238805081612dc2a484b10126194c1a88c4b0c7106461ec84350d4207d422b842707861b5421a83d908ae109c02c81f50d420b142fd86f10a4614bc82383eb0746165c3c8817d0e021af432985eb1df2102c36f80930f6a12043d78ed50322065c6368c73037a)) (q (ReplayFast.packedGroup 6 0x7fc13082510576088a8b8c8150bae45c28d6c3e31d191bbe11486ef044d3e9e7d38ecea2434204795900a88931124890507f8b8a41fa2e0c64b0b8138e635b8e38800b0eb40024f9787523e5a0dec1d503793ac632b8eb08d270f1c3494e9780b23a5a411c3d3104538ee18f8e3aa11b3a9c846518b8cbe462a8bcc0db22f10a9e29a82a6a0bf07d482f46158ba618527d1c6571f4546a61e291a8a1f7073c87d511b85ca446a83dc1d920f53e1e3308f8688f707bc23d452f83de46b2080c1010a5d453e08e914ea2730f2489c5059839e4162820c67b20813d7632b8f5c8b2319942c847f58cca1fd2122c1e50489177e33b85de80b7012c02d42d7869e0b5a8d8c6730ded3f5e32c8fd6a35f031412c4e398ace38e477751a3868a396213ec27d23451dbe320876e9c770ce471d912ea003098480046dd866a1b728cfcf3310421b3a8cec66b233945c673f83009e83172c2e88bc68e5b07c47a045a1863e467a23dc3c922e1119e233847b0c710a8e33c85a0800b014424982a3000a000c86e437b8c96160a030c061014e1cb41bd51ad8afe06ca006c03f0f2e1c6c0068378a35717a421651a9808e03442018083234f009c1c64e8183e63a0204ec09d013617aa8d2c6570b05468e13d8034a3430f642f5519f84da44bc3ba829c829f053c01a43fb8be20f4c28c83faa33b1bf43794fd18d863f428cdc32505d21b347c58f86a33339747469197828204f476c519587b2315c121c2430196026263dcc7701b631ea8c9cbdb0e8a02dc007810a8b6716cc32a5191905e1ba28c7c81d181615f27bdc27f1ef54636229853d0a11462e31e90aca31304cc3a88738a30f1c948b14ef98b3a0e92076c0ed1df1461604380a4a3070a0c0774217842e17aa8c0c193037545fe1b283a906f145f61e58082a2f70f0404151798072436602690d90e1945de34c868f01cd44d60448f6b2269414e1fa9053226910fe21f838c98fb021c63e517580a21c728b9c04b0e3914be0148023003600bc297508d805e072c141908c8f7b13443b087bca2e315fc2e4516f824e451a8b6c365072145ae1e183a4a2d30f3c27051679cea06ca165c61b05960ad268bc0d70912345a8b2c0d70e7a03ca8b1c089014945861d58390a2bf07d4041515d8a42456e226850ea2b30fe46395157810e02da8aac5bb0c05454e073811a85ab049c74542cd859a0b5431c515181ae03cc39c87452201068e37e81a2a29f03840bf811aa29b0b1c15e8638a2971134285514990d6219c041514783ea0bea8a2c3cb09c1450e230847305813bfe0288efea283006c0118082a27f00640108082a27705dc89d4d678e4a359a1b6c36d07193e5e02883651f2d44f60fa85c8a27712ac81151398afe0e3289bc23301711c7601d871c9f1f05e47c7513587ea0292811c121204544ce20a85eaa2630ea41b2839106f21e543ce512f863e0ce43fd512d8c7a0fc275dc5471d750b8619882e0a257107c2f54243848617aa894c1772045449e06c829501e91c6609084ab023506f602783af0b1a1c643b381bc81d312cc074811a834b073c0c981a4a24b07d40f68582a247112c26a864d090500163d08ea1000a0e42890c0db01ba3e442784e8181a63a0288fc03f07663a8288ec08b0171446e5d8835717912e661ac835517314466749824505b9445e88b8b9906c22eba88bc35d06be2e5a5d8c35d06aa2ec288ac03f1d41444e61285551869444604a8ed8a21f124c25b510d96ae157c5a951058bc64412885c2f3110d442602a80571895441e8798b69175e0a6458c5105845243d41134e4b8c3e392a881c3f5014d440606b810aa1ff189c31a82e31ece045472150ef86ba2c62875d0eb17f20ec460c4f7da1de3df45bc50fd8026068287dc29920b143e6064808f018d43de04480a2a1eb15a42b786ee8a5314a41c650f3a1e62c6c1488b12a1e70a4c14a8b6aa1e32f3c2af8bd2a1df076c0ea8b64a1db00fc01e8b6ea1d70ee41da8beea1d3064c7a750e7a1ce1c5a6b3c73b1acd439e39d80f6a1cb0ab444350e39832157c61250e1a1c22ea40e88b90a1c3077c0ea8b7e9fdf0f047f74c21984230342aa8c149843157c2ab8c20a1bf2c942af8b20a1bb1d2c08650db80fe020417d50d98e8a042a86bc5690ad607d42e4807f05f5221e2b4856f110d1dd673f8774a1ab01440268b38a1a7047c868c6270c66130c20b84c0a19f30ec866cc270d022f12865c3cf0b91432605e8428a18f189c31a856b0ade072c1a682dca18b43142af855d183d4316608855b1819430e2b4856f03de06ca860c533217b110c276507584d2181a3e8c7d10e313fbe2b5856d094e0e927c6c0d10c0d3d7e11787729e73309c2af8c1a880310041e2838c9acb099c0fa8602896b010c25a478b96f22cb414a8bc286ff018c3c5837e99db209c72983028ed30cfc3b487fa926f2f0c1b08ba892372da42b98bb291472ef41b08ba48187030c76c489f8c4e187c1e68f5e910f07b40d9477d83aa41823a1c6470ae60a6a3a0cbc506c22eaa2cccc051842124c5a144bb84c2180a25ac0e301223b62237c143027e00d216bc54d1c410b3e32c8fee854f14dc51e405b809a31e4028804f1942322c16b85970b320a9c02d86a720ea1aa202dcb0d1622013c645805119420b5c2cc82a70b2e016c2378cab059e117c73a446f809e) (ReplayFast.packedGroup 6 0x145430886091de23ca28fec6ff1c993cde28a8ed120361b9c3e6861124d926de3ea87d31dc238bc93686110dcd16062dd91551b7a16043008f370d5103b604e80ec92d726dc4b5515fa06e3b7a52ec4cb1c29296e072809502a129661e6915e94a70ba43208684949715841c7921c948315347414a35899638ca4f9c6710d5926de73b8a5b258a27cc51a85f1136e20547e486cb1fc6294c3228a590b7647f24dbc9f3146a26dc5208f051e7639c452549f394b60b5c52e89b714824b0c52590af0c8a190c4f98e6114a54b1628d8517146a292c961c13b1c514b0609d87ae9f5714ac7d54f9387b20e2c21a8f92a57f145c7e449b78a920b5c33e811914ba06344db92bf146a112c26084d514b2197c91b88270e1e3f8c96052bf85ae046433e85490a563994525844b0982135452e8535257e145c960ce7714b54afe70d92bd9cee1c020c6c1190a9203141a5818ca1d3112c26a84c0a0a3073c87447658e921d9482846d98c921b6295dc3c7008e014c065872c9b470d646d152b98e02180a8ddc3d923753e4635c8f3b08863e423abc7090eae04c218bc20902720c5a95bc65b05714ad61948fd9820e196c7ec52b3886a1802958c2090bd54abe2d28f77a3923ddc7e452ad87660edc1fd52ab81e2121294dcf6b21ed330e19781071fae4a6c7fe838519854aa606b871ca11707fc130832f21154a9e1e987f086670ccc79e52a5859e2a6a951cf8b0d994a863608f14a15f14d485745938cca164a0a5c5e302954a7e743808300a610aa94ec5a50b4e166c563529b865e041c7eb81b104523ff41c280ab04f94a6619a8e2aa52f16c47715295816609840ff8225081e11ec30252938fb63e1a948c43508494a3e0f782b0a51b3b843ef44a180a20134250528b8b621612944c0c508594a1e3ea856099e3035c678528583f20c027cfc3211f3e1b3a934c67924d14a0e7bb86caa5030984302527f863e0a6a1b5c36b071911d640588090e1e38bc23a51bd871646f27d5c6571dc60e2c2d28fab08f949f6290914aa4f714d428b8ec0a4f315942f786bb0bee07e43f845a38b461e0a93bc3c7090949d60958188a4e718fc2f7857aa4e3148474f526f83fe0984128526d8a6a3ca2935c0c504a549a61d184c6842308442f55267a01a25aa1efc0ad07be102a932cf411f4d498e0fc83011e561b4a2d1c77705350e861d085a29fcb15947f28fc8a4c3015402981869fe7206c40a8f5b1e0a3fca92fc5131d3d39f63f78e7d1001497633d859a978f0cfc2fb81f9178d496e2d88602a4b319dc37a52578bee462a288c63723ea0f9c288447588ea1b2a8e0d1bf2382142292ace2f1cfe4262929c14307d214422c9c5f30b251c16382879d072146361ee918ca33f0c8c8cf525184da3f94840524f82d605c40488150a49b051472e524b8cfa114c08c853f098147d614091f4a493392c360924783fe3c5274fc13b1d3d491619d8e50a39f07fc8e752439bae37843408d9ca48317a41f383e917fa00d2293c52705c148fe33a86388a1b0f8c2a1850c9d3f14fc74f523d8a120574288523b808a010c15c52398a821bda8e8c11d23a148de19e922c9c7317cc71c52358b624032919c34b236548c621a86048bb71adc2ed522f8a723f343f7522d8bee3b3a30cc67b0b3918563c186148bb7176c30c8f5b1e66185641490988bb7176c30a522b86523dea8cfd19f0ff548a609a80eea44f150437952258cee488e1a786f4a44316c4302521f865e3c1a8f2c43523c93e0e21a8f829e0f09840ff8f069f7710d41ec8fba9c430d3c710454b869e152c710503f81ae40fa081c27702060bc415a521d885e10aa1a4c3491d8d486e19c894ea43309dc7ba52178b621952803c567200d052e313827f06863b740a58f67028e3b6290ac11f1e3d484e16785fb0cb148464ec81c915653dd61978f74a41f1c0c391464f8ce2193c17986aca41b1e543d64d759b0635d2842c041008605a27c0c62121090d1e13c8f80862f0d1c18b466d8cda166a905c6230c561ab2904c05700b2168a903c5e9044948161e983fc9b070d5c6c15203832a0b7a900c195039540fe81f810aa3ff036407a51fd94a60b3c4f951ed936240344db47678ace47b2385c7670e15473614091cca007193c80151fb8696409a8fcc33903f20c128fbc1110251449622986388cb30cbc32c8fd7059e06c47fe8f75224a0f2411580af1d3147d61418034a3e71a143308aa0a3e313c42ee83048edf0c7c3b751ef858609528f6c6691eb546e613d8201237147ae2f48228a3d30114020822aa3cf0d3471051e587b2102a8f1c96f06722532018c03102a103b607681509ffb19647fe4ffb868e3fea8f0c1a704513f161938fc4a3bf1c7c3ee4f7b86823dea1d0c059074200d2762c27f1d8a36d40f381caa04f19ec81351dd80aa014c0c651db822a00d28ecc209068e0c6a7ccc801088614e47cc88268473181411c859ca3af047c08d51d5839219ec32a82db0b4a0b9434251d3817a10aa8e8c0e10235473e1308603044616940ce91c8a39b081c0e2819aa3971b3440a8e7f1c5e190c2f68fa1060a184c2eb8ecea39317b4321857aa38f197c31e878f0f1a1c3c717847507e147168df846f2387142c286845b23830fa401a51bf88b20f9c28451bd87ba46ee059840ca373069c0cd51b7827246d613c8e5ca367)))) (q (q (q (ReplayFast.packedGroup 6 0x18d42f6864323323d0e12d86270c6a43fc4fc832507e22084389836321e243146108337043e25c40ae8f4305c543fe130825b0c4e18d419083f110421c4c1b190f1218a308419b8339043e0574171894f1e87060487f489f8c02227c0698c488ac7169431385690ad6187c560893d12762b1c2d38ac90ac618043018be90d52227c0698f429d67189c31a856b0ade0b741228c4a8ac716942b48ac10ad62b1c2d38ac90ac628b449e893b065e2f5632782f30c3e189c31a856b0ade0ad41598125222e07ac10e8261264a09a40e580e101060b6c26c914f267247422b1c569158215ac56385a71592178c144856317aa221c35182230bfe4d4c531831f21e12f5688b85ff0c4e18d42b5856f26a6298c18f8baf179e155c88d8bd51346091445e45638ad22b0432382890ad62b1c2d38ac90c3e169449d893d0c4e178431a85631d661ab48ed90f50c0a4664531826d26b614ac2908a8b15721354553935d8cd23e429adc93b127a4cfc4518ab90a2a10d454551dba3b624ec49e9353265e087c059816511462a2c99f93598a2a2ae2997c6270bc618d4112935104c2099c16f8351265e4d5e08a817f1c85476e14486270c6a15a416d82bb23b64d462f1822504c2099c75351db8c6a189c16e893b127a15bc2b689a30156476a759c569158215ac56385a71592187c31986a326a63acc9a8535582ca12029a9c93b127a4c9a9a8c289110e0b942f18a63044a096c1308e3b13d14d3e2898517267e2aba9a6c5170a3629e299fc56f0ada4cfa9a5c1810e314a0e9418578a69346644b553478192020a9a2c26d06460a6a9a1cb7b178a0a54597534187861092972d2e504454cfe2378eaca67b14cc557533b82aa03fc0af8e42a67305d4721533784464cd60af8224a66718d430f82b70ad215ac61d8b7b178a2cbc14a8f46a66346641a853178c6a189c16d830f012a4bfc98b8350a65f189c31a856b0ade072c16d92ff06a14c9631385e30c6a15ac2b79324a65b0384721532b865e445a994cbdd06ba2f12993c5e10c6a4662992d11918954c8e1e38480a5372b7494d8b4ea6431c6c98fcea10e4e1cfc051931d801e03ca98dc2c304a54c660558ed8a223039488853178bc607041295315879a48127a3ca2b1442169c513420f9b6a083a2c9c4c1098614c41c785928fd30f2c7a345939e4e1fa42c953139c2a157c707531186b237e2821c44b20853c3e2ae855b1c1536d60388043008e36d41a18f0f03ce46dc89182fa841f0d0c33e827f1ece04e48ec820ea43b13543534eb586421b42739d1f51ce51e4622187908a7717142e380828953169473a4023804612a41d088c8895312a4462802300d201b426493111166138429d88af0dfe14dc02c80551a26381475a8497116a3ca428a8f050fa64872988c02300b20154943c44b250d487602c8053243a1582943c67d098d12a625488b5004601640298bcd87c610b2254c4a9115e14ee011805900a60f6421643a180d201b48ce83a109c112a6011805900a610ac01184c9085e01942998535116623241d0c67508964c3a032c517213a4a1a011ce77118a14ec45a8f1d115e14c402b8023004201940128ed1179a20547828ee91166151c25483a111924a26793896a979b17c428b8fe326023f2436888c10c762f3445c509d9dc21c3c794860b260114ee73b88c50a6201a403684c90a760f8c2a084e111923c7402c805700a622bc28d8427085e15841f787d3213a25aa78ec05900a60f6478e4bcd8b762f342c14e258cc238928e1c673241146fe20986009d8b3c3497c9288829346fc0a491c28cdb16d4336420f823215241a18edd25e6083c762845524d14c3e02a8059098d4c3633e82810c71410e3269042a6170f5427953098ce2200a983c48f0926344a982c35f06b236fa8bdc05922f54c0e08f9128a347080c19591a28baf110c3b3423d8a5605c211bc23d0bae08da402c5f710094c0628c8f20a5ff0b6c0ba82de8a1311342908508a5fb3bbc3f48590a5f71ddc30a52f9877e0e92375c6650dd54bde1f280c1085902b62288ed507b602b42064ee58aca17b477286cca40b15ac2b485c8902f17c428c9204900b205c97b860d10094bde7678609102d42661369098a5eb1f3441687cf1e664b622d1c26d20160c8c32285a2a5e70a14106831aa5e313bc27685d50c221baa11ac665215908c611a8230827b46d40a0813d1db20c9c7e282790cb61b0c95a81070572069c76a914ca5df024401a4fcd9f9a13ba892c6c122491e2630b8611067e1e2418452ed8c2e1844305832124cb0cec8b8cf4124ca45c41f852eb8cb6011402182b6886f10dc864529187b24a42828c04f20a13a463318e908b1f17d42c752e983ee3b72973c33f12994b9618e86cca5c70c8419d87ea9f633c147d852e1839249ba266c4cd0726128a96fc65513994b7632f833b0dcd4b6e71792d98676102296bc5f7067a1ba269dc4350c02247c2d282151a7615e296ac33f0dd14b4e93483a31f7e410408b8ef4a0371f3480d44098dd21b9c2eb84089a770dd47c14837906e34ea968c75d0ef5472e19d91ca9fb7071c214842501823f6a3dfc3210f7d4b3e19091f91e5644b2966c2e505bd4b2e32686aa8fa3192c33585808b5b1f442d652c9884a4b1e1e083a48a130f8c2a08508a58b19bc356450f889a0f8c2874ef18be2) (ReplayFast.packedGroup 6 0x4d441728aed23b62de47be889f0d4617fc0d68c2518320edc5c8804f007202a4172905116fa19142f883f51e86011c5fc489f803e227a5bfc26915f51ace2f186b3015206b42f1856916fe0c9c8da8229033a0ab45ea91969b1b4a4c8e44bd5924a24f40b885131eed2dfe19591048ac70f3c24143bf85ee1a8483f410f8552089a054c3bf0152445c88486350c3e24dc15b8b7f0082059499f88a3021e28b450d80b30a32281a087c1ad01520efc88b8741221224dc5bf80410ade15b43c58563015e02ac01a810f0a761c025dac66123352dfe05483bf15f7178c1124937a22e24b62f193348ac718cc2f186350ade15b4112815f0156056483243bf835a158c1df491b815608a21dfc3bf06ba2f0c2fd8bc48ac70cac2b145ad879e48122b1c6350c4e02a410f935105b60cdc1308eb30bc218cc2b58e9706a24bac49d88a9125a223446388bd02321ad4322900b04da48f447e87830bae243a1dfcbd90bf62f72054c0a9077e43d486192b8877f011488486270bc218d49958eb303d6098475382db0b5a046499841bd95f20d7457d40a98c4e187c0de86ad218602a4197861f020502a6313861f037a1aac35685fb0b8a430c02291090c6a0cbc15a80fd015106f60de804522120efc30290f504362f521dfc0452212189c30f85c50b8e1a7c83a86070106316c75941bd835a189c30f81bd0d5217fc49b41bd8bfa17e43a041ad877e06b40de85630c4e169430f86ad07961aa42ff86350ad215bc48d81b305760b7c55e86270c6a0b7c16d8045221215ac88b8b7f044236349ab899c9237189c2d2861f0d5217fc31a891b173f0cbc15a4b7f976a0d845cf858d16fd2ed65c0858d17693636313863505be44242b7856d262e039401a491b855e445a2b1c6270b4a0efc30f81ad037a1aa42ff85e3266e189c30f85a5077e06b435481bd0bfe158c3568d8d08d2246c1b08b670ae62e726c6c6270b4a0efc30f81ad0d5a06f41e586a90bfe178c2b4856d044a1f5c201c40307191f5e319861f090906f62b181ad0c4e187c2d283bf0d5a19fc88485e10ad215b43028eb302421f5c55e8ac5037a011c1c684690816033c133808297a7300c2ae8bfe958b01140f58f44837b1694302856b0ade06f40f28261039506f648d85a521d606f255ec56b0ada12b41d247d78c4e16941df861f035a137435645ad8ad615bc1228eb32212189c31a861f21ea086c10e82b501c247448a792ff1c8506f60f090ed0fae013c0de8b710b1a16b20dec573032606f45f647d796ca15cc5c34563835a189c30f85a5077e1ab426e83bf0ad206b4313861f0b4a1ab42b186051d6604841338ac48ac7158c1df8569035a189c30f85a50d52248c356842f0bfe2f4c0a58a5706421f5c29885690bc218cc88b923d155e14cc26a8a9a8faf442455e84c90fae158255ec56912464d3a3ebc4c90ad21f5c3ea87b91ca61c3c26a8a9b157a1b3c791851714fe4b0c5574abd8ad615a455e86691246052c52b86270c6a182c306849f02120b7419b834b250a277a5e9c56913312afe2f8843f8a361b420d6c5a5257206b42b19353087e15a40d683bf12462afc88485e10c6a2f4c3408baf0436466474b4bd38ad215ac5dd8bd305d2086c74b83271e8d10fe2b481ad0b4a0efc759812104ce10fc562c2691e9510fe1e587010c0106b621f82670ad6363456285a5077e06b421f856322123acc71687010c024ccc86680d3023a45f2716c56b035a178431a821b1c5a0c849a44e2d8e022f726c6c3bf087e18d430f8d8d21ea086c7164d8d9b1a15ac2b183bf0c6a15a430f8ec905662dac1928f469d930efc21f856b035a3a5c1df856b035a44249934d8d877e44246c6856b035a4c9a6c6c19d0ac60efc21f85a70ad63acc0d6910914c20c846c68e97a212189c31a826104ce087c753932f05b536360ce856b035a178c31a85690c3e0acc5d78f4721e6038498c8228835b24b42d3893481533b642b68d8d015206b221fc5a525710efe2d283bf0c061c042d283bf0c061a8c179910b0ac63a5c30286330c3e43c440a8e7f1d9210fc7fb8043090510fe023843ea1e3178c9724ff7877e0bcc88588151cfe3fdc764c5e31156378c447912f1d9223227fbcff70b4a0efc30186a30c0a312406880cd0c66187c241847d02ae03fc72150d38a264cfc9a64ff78b4a0efc21c86049d2f16941df86030c0a158c2b48923124a3a5c17986a31fee10fe2b4856d078a10fc6244ff78ad22884322832512460b94319861f090611f407885130d9e206c3bb829d04da43fa74bc5a525720efe878856326b60efc2b593390b4a180406981f11fee3a5c5ee4ff781a607c431985690ada187c10d87b516f615cc5fd8047078a0e343968ff69d2f169430086330c6a15a42b5861f063a0c947a382f12476020c1e583c51fd10efe2d2935b0c0207c42b4856b0ade2af41df8c090b1a2e4c25d81ca877f15a4492892301a607c431386350c5a15ac30f83bf1e961cb48698e96a6b743c438053538ad2249449185e10c6a0c848cc8a56a67324bc2d38938a1e3096c17285630c66187c17991db21e2011c021801f264b1a8c24151db8c4e18d42b488ab124a3d9c19283370fef1fdc36650f185e6096c172856904c243c451089df1c7643fe52b814b133143c60f885630b4a0bcc44f86a30bfe098475382e50bc2)) (q (ReplayFast.packedGroup 6 0x3d0c0c88b4f01b201ec5d9872b01ea1cfc3ae80f11e8e2dbc2b5856f06ae2f841229059170d1cae0c88b4f00f62ecc05d80f10076189c31986350c5a15a430f829505262dbc5e5804521862db415d822117f22e1c56e804f21ee1c9c38d8eff0f6a2fb420c8e68832301ec5d9803b0ad615bc1ae835706c22f2c5f08b9d043605641228b6f15ba2e1c14a81930e56414205dc1e103ba2fe42fe8b9c80f72fec07886330c3e120c01d8761173a02ec2fc8bf903be402c7168b370f6a018c3d1811f00f61cec1e586a3157a13845f68489032203ca716c07b0e763b7a3b0ce2d00f61cec3b08add0082024410e815916de2f2c14c80f501aa035c76c8055166d1d8603d87250146003c3b0424984923e3a3b0c76100f538b65a7807b0ec71cec68c40bb81e200ec31986350ade15b405d8b87009e3fdc5ce81d106b22f84832822d045e2bf402990750ec60104064808f006a38b40634763a0ea02ec5c38ff7173a0744027876300764a6a83acff7173a02ec5c3803b009e01ec0e8835917c241941178afd00a608b439d856f0ada3e3c04a806f006a035407950658ec61dca825c08701453fde8328afd1fee2b74043904b00f53fde10f821d16de02ec5c3807b1d0a3fda832c07b0e76014c8328b6f20ea01040478ed901aa087c5e5829901e941d601d80bb170e01ec742906516de073c3b1804f0e4a2b7487d8bcb2536029c0d6c1ad02ba2fca832c07b110e08741448d6715b93fde87d8bca817702ec3b1c3a70ec502ee05d82c9166e402c95440bb83ce3a9c1168ff70e961cd48328b9d048e02ec57e506585862f842b481d716de0aec1548353179501ee3a3807b1fef0b248324ac583ea1a9498a47638ad215ac5f783b721d62fc4352913c83771bc45fd407b970e1d8c3139075058a01ec37b8bfb158a2fe40ea8ff70376064c5b7910b1c961c027fbcbe10c4e1bdc19e80a8958b2fec2f085690ad61a842fc9341227901ee01d8ac500f62fe43da905480f701ec1628be1023e0154027876303ea41fc5b7819320fa06ec57e822d0302031c7fb913ea0ff07d402280831fef0e9c38b4ac583a207545ce8ff717f101ee08f805500f641fc0e781d116de2b145ce507f80f60b145f0804f0ec615a42b587170f6a2fe489e910b0d4a2dbc5f88193076e41f45f780cd15f941d63a39065a2022cda82ac04f03aa1c5a805c04f009a2e1c1648b369fef17ec5fd41a185da4b440d0476581761d9439947b5874e1ed41d78f8d957a2fb27a3c6350c3e086c15a90f49e8b0e9c15690ea9e870d845ce4bb1826e3b6248dc5e312352ebe5d8911b175d3b26021933a9d2f010c2b7856d012a038c01a4e2d82fe03ba6c6c6350c3e4bac15982b5043a4cb25f2d2af0c092f665948ae920c22d0a5c5cb8b17fd1ece351870087731ecc1dd83b918191ece3d98c2497ab0ebc1d68c24880315a42b68400971730642c68b8a8d671acc61d489f8bda190c8c78fc88f6b0ed41dd8bf08d672e4c2c68c08896b0fe45be443d98762fec2b98b7a87ef05f418c43ed879e0ab21dfc6030c0e1d0415cc1f526290ab60f992048153392c05441ad95ba0fdc5f740fd85d238ea054c0fd0e0202a40d68c3a815303f405481f50ad615a42e483cf16fe38b486b40fd81fa24f415680a905721a841df80cf1f190ae607e80a905e628b417b82f522160ab40d686330ad2187c15c905517b2087c302860323524c9215cc0fd01520bcc516893d055a06b425a815f0bc618d45ec831902470c7c53140fd855a02a40d685e30c6a0ae407e82f302a60fb4091843d0d66087c5ec83190b8b0c9419089f8887b01b4020843d21a60584617412385ea048c31985690c3e05842e286050c0646a4351847c8b8b0bcc02082e504b6033c8ed8c4887db02a40d682ad057203f417a8123008218cc2b4856d0c3e1714352816108fa46a41c686b3019e3c7429d40fd8ad215ac1f681f521ae172403680fc87db363409185e30c6a1ed417d8bd9064203f44648153063103f602080ab01fa3b6215cc2ad01520fb444f8b7f05722f945ea8d8d83e24ae25f2c6330c3e0f1c9aa4bd581520fb444f8b7f05720c74156804105ca189c31986350ad215b430f838d21664ae4093825b019e1cb47a587f7066e3d9a5bfc5690ad607d474b489f87da0ab405486330ad215b430f82f505ee46a4359821f05720f2435290b307191ace30286a10c0d0fb61f682b9055a18cc30f816509090ae61568041015206b431a861f17b20c9419086b305e60ae410e92b88d67178431a89f9115646622b1c6330c3e120a1f6c0a903ea18cc2b4856b0c3e158c05486330c3e0fb2156c0a90ad6227c5bf82ef17aa0ab4359847b1d911ace5f280a90d66227c5bf8bd50552067417281ad0ad62f64190935312d636345304ec98c6615a42b5861f0ac7158c2e44be581521acc44f8b7f17aa0aa480082ad051206b42b58a6313d20ce45f2847b1d912f965968be5058a40fc5a34ec98152227c5bf8bd50552178c11382f1127a2b1415686330c3e158a74bc3c90b9138b63198fe897ab227c5bf85e3065e08a25bfc0a9035a178c44390d7045208940f88f1f0f6a047c5969151168d227e05486b322160bcc5bf82e50bc6089412d826117aa227c53189e91c7628b25eac0a90bc20efc2fe8b94913f1acc05482f30bc6442c0d6822504b6) (ReplayFast.packedGroup 6 0x44625bcc1cd0ad215bc5e181dd03a607645d48b9116f2015c12381b304363d1c7598b0382ae36323dac5690ada0ef43da4403802602e420083b90ad630848718b0321be100c5dd81e11762300472384b920c22cfa5d8c1e10072014477f931e8807004c05c840121c62c0c86f8c2100720ee4023855f176e07842018bb117fe014438b873b0bc23b7c59d80552222109a5d8c0130ad6391c25c90611675100e00980b908023084050910d173e2ffc2118402973f03648ba4b03802611dc05c46ef83be075c0ee8b7921ca2f0a1ddc1f508ad079e2f1856b0ade079c0e58e8b0586034c7d241bd95aa439456d419183c2076c5db90e516e502e600980b90786431205cc0b90c663f848618013079215a42b6838d0bc2102c2fe8afa81734314319861f0902041407f80b90dde3f840de83bb03222c0a1ddc56d0ade004c0238055006a02142b483c5071a0fac319861f09020f0c3138e43019a106404183bb039a2e7c5d891d0973f15a40c08bcb05762e7c5d980511802156c6014bcb8c4e18d416d90e5173e2e245d9c7170e4a0294572855515d106f602a801301fe0f0c02386270c660b140de8e430832453c5d8c41b097906f60c8815503791bbe00990c50c66187c24080b900aa3f841e180b51d92441205cc013218a18cc30f84811fc215a41e180470bc615bc5d980b501722db499d86ee817315ac00990d11c8e0eec86a83c31762004c1e18b9f0ad215b41e2838d07d6021c8c287270e461c6c5ed8b9d045a02e25d9d0c50c66187c24080ff020a004c1e1856b21a2391c1dd8bb1160600e42b58013078a434472390d50ad215b41c683eb0786011c2b78053019a00d40418085039a1c5c39280a517632b942ad8ae687772f5460083bb180d2c0e581855b16092e26028804f17111d4e3a98c02973f00f401c8ad4973b07347538f7c962700ec01e8b12970f0d845db4b7f968e0ebc59c4b6f8d422dfa5a7c33b12d52cde02980470bc215a42b683c708d2049c1c6934708152c760fa8e98855f0abc86147618ad6014c02b8aff16122c1457b858d0ec12bf609a8bb089cb139424c8c7495bb0eb438d48358ad215b41e487b58a560e323a9cc1f09262d02395c6330ad215b430f9323071916662f686430fd5100e20080470bc218cc31a856b00b2391c721842908ee12e407743c38ad215b41e28402876f190c2f69282835b16640d6848f09222ce20d6cc0109322cfa070c05501ca0f0a061c5e1085102ee1e08abc8027004c58e81ad018603845f883b709722fb402883ad0e56055c0b08b4f15ba00e487b87270e36157c5f78bfb01762ecc87282c90bf23df2395c0e10aa50ede070872a823b189c31980e380aa016426140e1818612240d6856b1fde12ac5f690d5166e038402b8b87023a2fe41d7858d03aa20d442c870d01c61d145a781bb81b6043208ec0e100d601b42b4856b0b921a7c5fd40e180262c7402180ff1db2021408380c3035a12ac59b811d17e612240708b4f01b631d408687470e4a06ec56e8515014906ee06181ad09562cdc2448013163a041c02180ff1db203845a7808f096e2bf2070c013163a05540a99104818706b40098b1d0c4e18d407091d1166e030c1718753076e06ec2a74753835a1d4c7f78bed01862e1c30f8013163a03848e88c4b21ca15ac82f8bf90b1a21623b0c9050a2e24aa061c013163a03848e88b37035a015c1db8753024a030a3a9c013163a03848e8872b966e04742a9c6330c3e11f208ec013163a055c08e43b780262c74021856f0ada4cfc237811d876e2d3a061cfef00ae474402186270bc2153c08e81e705863a9c37a86a3074e109c07f80c2823b189c31a861f05ba431c378808103d21aa427040e1835a004c58e80430bc2178c2a98055023a0384894818303023b645f0809f02be0d545e54553966e038c2a98b4e81c706b40098b1d0086189c31a80e3026e05f47b38ed88aa7004c58e855302be2f2c1db8bf300262c742ae855b06ba2fbc5f88bfb17661a8c1d34553876e2fcc06d8add0112042c3a387250ea6029428a8132876f036c0098b1d02c22b7487b8e8f0e4d0e9e0929144874b03849a541ad97ea06b42a88bf2848b041c88241ad80262c742368bf50aaa2fc20c8c0531d2d01ee2b5856d25f1004e009807b176603c40ee81d9173a3d1c5b7401380262cdc06b819100f62ecc2b481ad01ea0a2414a8b6f0576312a0d6c0d7009a2fbc01d856b0ada1ce439f87451d420e9c1d58bed074a1224086401383222fbc03d8bb3007609141db873f00262bf402587171d0a06b45b7829521fa03d21e1c56f0ada010497741ad83222fbc01d824500f6004c57e804b0e2e1c941db873f00aa03c431a856f0ada187c02283c305120ad407a80d501b200d45a7809115ba06b48c243c380f603c47a38b9d009600ec2b482bb1ebe2e1a009c19117de0edc39f824500aa01ec5d9803b0ad2004c5b7804522222d3c06c80f505120a4c15d90c317962e1c5fc822120aa2b7439290f680270edc39f819117de091403d8bb300760a5407a800900263d3a123c1e5048e3a9a1dbc19117de091401d8ea100a2013c0258bed170e2bf41db808107863a9c1238604876f00ec0c88bef048a3a840258afd00a22fb455e842317e2154c5fa4245874e0edc1d58f8d17e1064603d80f10c6a187c5cf807b1766))) (q (q (ReplayFast.packedGroup 6 0x4c007846908e21cac1f5808f04922ba47f78ade811f004c007847108d203540de87470e561784205807f07d615ac04783b901ae3b7c39f810d0e5212248c28e4715bd0ee6009800f078e0ee46028abd16850ee67f78b3922762d4216ac5510026003c238846901aa06f439585e1081601fc01d83eb00a20e3c38b83af01c2092405387270e7a3b7c15a85f916be30d489d8b7e856b30dc5a4913b16c1029e009800f08d211c439583eb0bc2102c05380e195de17e457640d580fe0054009800f08d20f1c1e182d5157a03845e982b500a2346439f83b90aba2e8406a8c1a8773004c007807f07860b5407082b51a321cfc0de873108d20f1c55e8bd300a2048402a803b008e30441d58c771d422c140e6934685ab004c1e1807f00760054007846905aa1cfc1dc8c11174a2d042ab804d185630c47f78bd307563a840ef81dd185e2dbc5de43b980260f0c16a873f002a003c234855d0aa22e8459d8c15183601347f78bd301ab2e1c03f803b00262dbc60c80d501710b5603f82d50aba3b7c59d42d580fe004c00784691dbe2d020dec013001e01fc39d8d1908d211c439583eb02b23b7c0de83c3056a038459d855d16810ad6009800f08d22d4c2ae8b58837b004c007846915ce2b4c568855122762ba20acc7250e762c0a06ac015001e004c2f1856b0ade07348708b3723de072a03fc013001e01fc2348471164e3fbc2a88b2880ff004c007846908e22c9c58f807f002a004c0078471162e03545968ac506c22c6206ac3af002a004c0078471162e077c1e18acf08d2014439583eb16f9023e007808f15fe3fbc583408f8832106c6024015802a004c007846908e21cac1f5808f01aa2b9c0de8c0302b209245ac41bd8026003c234801515ce11c439585e108160fac20c8c7316090566009800f08d2005406a8ae708e21cac2f0840b0bfa30bc047803b07d60ebc0ac8b05230a1c9c392873d1dfe415476f81e1171e2d041648bbc82b3004c007846908e21cac2f08015081617f406a8c2f15ce023c0238053048e44445c7877d16810356009800f08d211c439585e1002a102c2fe80470aa203540298419048e4aec7a38f7d02b2106c8888c35180a0ebc5ec41598026003c23484710e56178400a840b0bfa035412392bb1e8e3df420c8551011e106c61a8b5b180a0ebc5cf40d582b203540de42499a3240dc8b141bd8026003c2348471002a05a20acc551011e004c007846908e21cac2f0801507d60f1c5838ae9230a1c9c216873d157a3b7c5a140d5811e004c00783c708d211c439585e1002a102c2fe80d3008e3fbc89d80d5159a2c2457f8af5075e41840f081d515f20b5457b40d5811e004c007846908e21cac00a83eb18e64544568408f8026003c23484710e56178400a840b07d62c9c56785511652106c6398af2802b004c007846908e20f0c00a8b2700ff15745904015802a0564009800f08d201fc047855d160a2d6468c80cf8e5e1ce2047c013078601fc00a8159043a003c2348c1116e62c045a985510096305460d8fef0bf62f4c60c81db075e2da203fc01502b2033c00983c3001e11a41e38471008e18cc31a8053011e091c76c80d501de048455e808317122f4c0e681f30e3a0eac1d78c18802b033c00983c3001e0f1c02385e1002a4aec3ff872c802b0054009800f08e208745898469220e03dc39f807f0aba155c5bb8bbd185607647f78c0301e701441d58ea080ff004c1e1807e81730ebc750407f976e0d745e740158026003c23883c3164211a42ae8b26801f02e400988350ad615bc15a800f039a01fc612801503be07544438ba3171a0aa410e9001039501fe00782b5002602e4200807f03be076c079810f058606f4443821d05522e645cd41bd8abe2dca087d0e1043a3df2079c00f00fe075400980b9080241dc007807f03b60ad40e681df014a004c05c84010ad615bc0e5855f16e6086c80040a58bc62d9c087888680ff004c05c840121c5018e0658248802b30940ed8b74801f03cc00980b908020ee42b58c2108062b940078e47097211dc59f906121bd003e15a82e5080606f40798ae5002602e420083b90f6a300400a83eb002602e4200847721be1c5c39280a5001e1c7200ac013017210046108c0d0ad215b41c6847700fe437c031906116d21e8c38e8b3f221a0054894848922c1100e00980b908020ad41dc85690ada11dc20290df071a0ef43da8b6902b64432079c55f056a004c05c84010772100c3da8b5700761c5c031873b0f461a045b4910d01e6056c57040f397fe03cc830801516760e541648b8a96af004c05c840108ee437a592d1870e2d2c0e98e80a4837b00ec01e8039037a2b3a3dacb8905924352340c489002610045ff8051091e124c60a8b3b023e44a45a98b6908ee2c82201c0130f6a02e215ac0130172100487180130172100415a8bbb0abe2eda15ac0b9002611dc58184030c4e187c3568401077218cc2b4856d0a4241241c683bd16f20ad45928ae502b61c7406c8b56856b144c31a85690c3e1a042aa855f21be2b845ff815b02ca44345e782b501b20a4c5018a1d142e1ef42f7848b10452de600985690ada18cc30f80b908ee41241c683bd0802014483c8c0096d3036438e4b038c4e178c31a85690ad615bc0e68b7903be07840ed81d5172e2da45c081b304363d1c02b82471606) (ReplayFast.packedGroup 6 0x441c8437d86ca0ea41be4553876200fc38b454b80721c3220ed2590a9d102e225866f18510be616c900505b90946326848084770d3497042099cee27a20cbc66f0c9a487203ac22b033a2f92039c3611b4501c63c38f330f9a2084278806f8b9e1b42023c34104120942022c22b044e065c0d940438012020c39681f30d5100de00480d31d021cb4354401f8b760dea00ec00900aa3d5a004c7ff0011006e322832324c500660ae8d928013002411d88a905ae210a004c01b047615dc038806f00e601d400f8009111a24ec192801d0b4a00647a586cd102a39fc89782f9118d007611d8935003a248c3c586f90031007600d823b12760c9417486450aee2234366881b102a1f8473f8685225e198c46388fd041e219a00cc045008e1612004c045008e00642c2801f00e601c417d85530012006401b801d0aee072c44289190bda010445f83392241010633b834511ad00de2bb8885064a15ac3c586730b36246436688151cfe44bc45f8e8d083a42d200cc01f0aee01cc03882fb0aa6002444283250082011420589190d9a205473f912f117e080c2ef85fb04490026192864500e601d4174854b0ae217b4366881d1036302c3bb87e1003216942e48685239215e434586130cc6067c1d9829d008617e401b80090082157c6284009a642001c0048d628087010401b8c551f7a41849908cf900a220cc25c8da680330ba42a583250d9a206c3f087770c8a15dc0378043008200dc00c8045008e0b5c06385ab1a72314c6d28ccf19261a2c0cf804b07664c822d5c2e9008200dc02385ab0b521d0c6278c8f00961dd60438f6c8e8716a42d582e9008601142b98743197e320c13891728a970114023854b0b0a0b5c429454b8c8a0c942d2807100ea152c270840b0086011c478847f1d22144c835454b8a961be43c588528df301cc03a840b0b91192612d8e3a8aa7006c16b885e880309b4897877524fd007e00d823b0802007c49d44018036100400f8047047601047c188e88803006c11d85770802007c44644018036100400fc6fd003d10060238043224608ec47e823b064a02a4322851b0d9e20547828e7f1e7644bc48791ad118d0ad61f785b50ce21bf40d182c30d51006e00d82b5066b194c36d42b58df60ad200dc52d066a0cb415a866b0df2488c00d80190802054429690848a3f198c7c843358ca6147a15ac23b0aee22340548041008a0cd48f491eb04b63a3432482b5118e24d407e88a8892b09b45e3423b906a154c11d84951cee24c48f4825b17fa0ad410188a501fa230a24ac23b0aa619248f4801f17fa17ec2ff84950406230a24ac6490aa6125441a81f9067e17dc2a9826d063e44bc5e387850cba19947528239125119263248848847720d42a9831d066a215c498886d047622941368bc70cce199447c8d45125121b62a98f6290af0c7441a85530082011432f88571186080c1938225114a0cf491b825b05d238c242bc65f063a20d42a98bc704da0cbc45248498dfe1b6a41ac5770aa639dc444480586461df23dfc3210efb0cfc44e469d8cbe1a1a2a9c043008a1efc32d869d0f7e011c7eb85530be215dc41a877d10e222dc2fb833d0c863e9c32f823b117d1df62a985f10aee212419780471fae15dc5fe877d03ee20144404835863a0ad23dfc5530be221d443688570f7e20d418e8bfd04060c94448483590ae21b42fb88750aa617c41f88fa7102a197c17c8835117d215e321864510ad21b643a85530be215dc43686450816220419286cd0fd620544418e2f1cfe15ac43c909910e246b493d887c90f315dc02180470cbe199c442912310f121d619d8577067a0be443847d78cce14dc85645538aee1ffc2a98875112a0cf420588d30bda19142bb88750bee448445683250d9a3e9c40a865f0cce38bc44387d7119522760fc8804910f01040238f8311b5215e205889c906b38bc2bb88491dde17dc91b8667106a07e419086e4906b22ec6a288b08fff0cbc15a47d78fae199491b47d79b6a351442b478b808a011c945477d808601148f482b104b60b943fb472f9c621ba2395c04d25511a061e985191f31158e0268f50890f0824819827f1e06072433d91af090d154e02080471f05147e0388043008e01d423f90890909102e02280470cae1622200c44d0086011c3298400880b15947b244038996198c34344018a3e12121e3c63d21490386070857701050f0e1a581ff235d0ef67c5868a87731bfc36c436b8cfa196c13b912485ab14c47b042b58cb609dc91d40e18a62479c029805901c210b40de834b2291092602b80550c6e18a417141bd80ae014c2f4825881c3016402b805300aa14c421683e3235609641a59287109e14e442840d5877a0daa053d07b19e6449a047c547214101fe00783750fad005600783750aa5004e00783750ac5003e03f803b002a004c007846908e21cac1e380470bc2035420581bd0e8e023c0538c2f114630c409381e70d4613845c7848920aa1fe41d78b41157a300a053c08f0026003c23484710e5603542f0840b0bf230c2047c013001e11c423480d50e561784205807f002a0fac2b4856f0aa2023c16a81cd01c2092405280a70e4e1cf407b8edf05120ad40d985f91efa1e2c1648b46814b077c0f081db014a2e5a070c013001e11a4238872b0bc2102c00a8ad903be0382047c0d500fe)) (q (ReplayFast.packedGroup 6 0x1b3a00fc5290a6a14cc298801e8127455c043904c803f02a411686491312024c054822d0c92007c4c440778876432200fc22d0152192407d839b00ee066c5378515017a0e7c33d9209003e181c301925b121210642cb8a9b01063da405485eb040a248c0f4401f815208b432480fb14de145403b819b1d1a291c19a8aa5017a1c0435e85eb0402081400f40bd838616e430c401f8cf6482407d839f006a248c35e822d015219241cd80770336007c2149221017a0404041401f8d7a10ec04180f9142244bc32082e90f06007c08040f985e20cc407c8e94866b0e6c33d92090b6a0fbc3bf860503861bfc20c843b154e020c2f88eb50642044440a8e7f24ea47e203bc25b015208b4324819b00ee071c1f78aa523723a3450880fd148d01de33d80fb073e482403b8035046f08140558137190901de11b867b066a02a41168649033603ec1cd9209022a0a0c1f28083083e3a3403b8a46883f18bc49d43e5817a0f9219ac1f303ca167203bc283022a02a4116864901f60e6c03b83e5016a106489587f704260cd4553423784b602a41168649033603ec1cd867b241217ec2ff859d085224d40da81c3016a02f414180831d1a291c19c87f7046e2a9c3b586bd1ca617ac8978213020628420cdc0fb0cf6482420f819b0b3a071c46b811507cb04d40c4410194de145454d80d50bde0f9455288e10dfe0cdc1a18aa7148e006c50884df02010f96054867f0e02194c4698638833719ec90480fb073e0f9449180a9045a192453785150736165c2da85b1153603540f484e1154a16942f485e507a61454054870b022a235c0cd819d1eee49cc55387dd0ca63c1473f8639088213c40958edd148e44bc1998a108e170b7c8a381012372235a0f4c5ef02220b8c16f833706860bc45238a110036051e73b8aa681f702a411686490cf6482492e90410f3e4bdc0f4870b0b6a16c42db8aa515364a44537851507a617bc3d485e507c2235c8468923022a278c8e9892901f6194c0778aa70256051c9678a4693c7045421d893b01051ea69488a6f0bde18fc2d292f7085a109405e842f01061ea4088837506e600d4491893b81f648a2385d2f7208219ec90488d28c9319ec9048eed0746071c32484bd0c5e11541f28fbf085a033404c44bda01a3bb40f481c7074619ec904893b097a49a408b812111ae1fa4216464982321c2a294c5350a6614c4294867b241219244e7894f1dda0e8c08c81c70e174bdc22a84c68c93072478183c3131114a64f18aa1031a267221bc04f0e16224200fc7e10eee21e40ce801f1d9a2a942d285b123e5024e1ec84351e1a273c62b80c1016a109421b88ff01520e7c1cd867b12463a3452387f7154e1af48d08201006a045429485970b720b8c16f808305ca049c17880931422192430345298d7a468421a83d90c0a194c10882150b0647942948f828fef0ce419087f7036a165c302825b046e1dac387829f0d9a4a9450847f78d8a19ec47f83ef0b3a1c042d885b90c0e2a6c041825b0fee044496646b98d724a9a57bcde51bb52bd62dd860095e71914980457d807a00fc2f6857c95cb17cc4004adf8b760b3a56ec32106763b3c4138e530e1e204e367860d10252b662898fba8afb190c2be4ad1864a0c844f541e7a1f60a643ae873f20e1002600481e6959b002457e47e980121fa2562c009267d14ee004853a957b00248bd4a59801239ca0a4c009029126de0048e269277002496947d180121f4249ac0091fb51606004858092630024661492980124a7a3ecc0090fb1248e00491f4924300248e04511801214420a5c0090295246600491c484fb002413e472d80121cb2487c009217111be004846e91fb002474048f980123f0a478c0091f81170600485c088ab002422a48e9801239a246dc00918912096004882491af002477a43db80120f6a469c0091da9232e0048ed8901f002440748c780123a1a01ac0090069020e004808291871afc91f4285801218c4143828504061f6209ec009027922fe00483cb1e69006e136801a9177014456e48b78d6a3b92458c03d20a122b629a89b6910714d479b414f8c86220a04dc09b029d22a636192b0914b19149a2489d8ade4c323c4c5f70f1110de1ec84368a7f14fc7354895875245b2243c341090d22460e79180911b111c98548898a822f32081c65b0205221e32d8fd0910b196c84942b38cb60aca441c6b51fc9220635c8ff288931ae4224487d8cb6248243cc26d24fd21d6322919e90e30d846c1486d807e3e5a433c5352151217e29291bc90af0fd48b1485381ae126400890dc864f0d5c6ce429f8e1e394c13690810ba20c020d4c009236a0c9c32d8107028239e40d38ed4815b195c1c58e5f033a06a414f92ab00120e2c05648498cce4992421c0090c9a052c77e813920264bcc76a483580a6016421588350a9e0164029884187c6109a41ac86b00a6016421585311cca20d4428884d10824a6443148419da23c9c42c86798cf2482241ac3d9172920ce22584d504a11ffe02c80550cde135476947a18772216a3c5c61b0c42130a3a1c33d10811cd6428851710c5053e004820d029d101e21a83d9080e0dd40078eea8df3064c05346738306046a15bc65b056d16ae4b1851b12dd161608f80e9058115de13b85768af3002452c45778cfa403a1c8c0391649004639a87a1016e) (q (ReplayFast.packedGroup 6 0x38bc29b8f270bda19140a7826d10ce206c3dc8777063a05940ae827105421f5c2fb828d0b360e3c8a884a2851b274c815896a8517242451e427184e20a3c1458573188231b465c428b988631b465d426f8a26053c138826f1f922074605857d103617b432285a51eee0edc146828f05161c7c0b2815d0b6a45ac3ab8ce1188a32f4028836521ee022490747578d4217e4666855f19951c7e66b86a119910a3614684048d9717cc56e462f8b6a193a2c4c5351de10f56084809707aa11942c444a98c12199c54884a18a6a12a21eac4630896110429585210a263f5c250853507aa190c254cfb9215e3bc453543d58a4214ac2318fd707a912865488a751556199c29b85f10c863b0419d898f236e29321eacaab14f6247429a88831da20cf4793899513b6081c55d4367a412249a084c52d0a561484225845d012e165c2548a7714da144c1b387cd0fde1f7c1eb83d5021220a42318a87119e29f433384a10c5e193c5024649865223c2317c52b0a5a237c47185211a921104202826f04da09c43ab44a18a5a14ac290844b0c42110431b862908ba352404b8597095229dc536851306ce1f343f7812b0fbe0f44084882b1e6220a42318a87119e29f4333844f0b4a16d4541916b0b2206d472e88e5147225ec2508a050b7309b420244a19fd60bcc25088bd0849165e29b8535152512a6290852d088218dc225809708c611941b387cd24da2a4c55a8667119e042441484a90b130cbc7a944a9955a352450c840504da293c80e8343132112862fc843b0872236c3564367889614b4290882d06ce04263338faf02110d9e4168f2715462a4c54f85b90b6a0cf496f41099e4e14b429086670dc617dc0848ab515621f8c4eb41098cce1b9c3718f270a5a144c3ef87c90f72042433386e30bee3c9c4998ac313ca081c4cf4109866e17dc31b852d02121ac47fa8b4e82130cdc33386290c6e1104296866d24120e3c251810906ce23e47f84367866e409c19d89ba81bb16c473a40978a4214b406e852b0882112c25485370cbe117423184650c52144c3248829104e20b43dc87e11dc21c442658561093a1284217838f06ce025c79488df11ca0e4c31f864114fa24c450243938996165a04bc621012e3a442d285a71cea2ab204bc90b08a218cc31786210c7e19045568a190b1206ac46b87d911a6025c21343678cbe19fc2658561093a127c1c783ab06ce2ac42cd85a50b621a0c31f8aac86cf1f7c1b383930f3a1c0439d8edf19c9192632f85130a6e3c9c37185f70c92242c55889d7040e2642324c65f0a6e1b8c2ea84cb0cfe3ec427588090f921ee424f8e330e0240fc67244a991f62a4c536853524da1f3441686491e4e17dc54f89cd040e261a06ec65f0a4214b46a4844b0c6e14ac31e88e101ba299447785f11fc620547178909147a48dc190833b13921fac547820712fd037622e846308ca1104310852b0a42144c254863d0cbe0372254c63d1052209c3f0870f1f923c8453884a91d21037629b80dd0dc6205483642078392081a06ec7b70c7a197c26585370942127c7db849d0dc615842e585d307561b2c38f881b01ba1f848a8810b1d221a1c66e874b03c24452484c97f0272476491b89c891c318f432f844110cd1fde1978ff88fbb49dc24047a986763b3c72a90348ecb0224098470b83e207b411546498cbe14d43714287863241bc31a82870fb10a7e191829e8b2f1a1c7e786828a53036c09944bd87ca14d47d644298a6a0f9437386e90f9a408212cc1d10ec9081e3cf839f018a0d2c12c820b040e248c01a811523f5107e19f903a87cb0f94416881f0a6a145c80c43e588520f9420f882d0a6a12f2214c429083e14d4416839d13c21b9c2cb8d2c897b1b9c37486670a5110a629a882d20110f9620f8535105a40c4214839d1586192437485f707c910a629a882d2062207c28b84bc883f16e4715882d0a6a1b9c33386e920620e743c3831d08120cb44b58429083d1bae30b83028b7314b42dc44bd8dce199c25e45b98a6a20b48148535105a40c42dc8513103e12f61ce86e70dd218242e585f70d9612f22dcc5130a6a20b440f85b90c921b9c37486090b961b2c29446498a6a20b481445b98a6a20b48148535105a1ba4289882d103e14d42e585b9202e1b9a2dcc535105a0e7454f8535105a0e743588597831a266a294c5f70b6a351496f44bd87ca2b0a214c7e31e06290a20fc5f7136235144dc43e595463c0c4f2439d8be61baa19ac10710650cc662b90f923c903ee1e993010a32429a054c44b0979007e00f80a90a6238842b591e70a66192407d81e99cee261a07dc5330a62479c710856b0c92251485a896523620cdc7de8517064221d44aa82770dfa261431e86cf103620543f08e7f250a184c19781071d2a0b9472084b0815314c400f91e70cee1afc29986f30dee0b5c85a8337129225ac37d899b0a2e0c8443a895b065e256c4c182770aee041c58d8e9519e20b1459a401f803e14cc29a8aa1133a083c4b585290a620ce407d8ac70a2e21d451381c30e02267408c80a90aee041c0f1cb4b22a22cc20e1c119020319f487440fb8a6214d400f85331542267408c86bd0202194c33e80fa8337078c90041018cfa24bc054863705060a0426387d9073a081449140fb8a6a1af42998aa101523e6a07cc32123f23ccc03888210c16) (ReplayFast.packedGroup 6 0x24a63788700923b247449481df03a23562494c91d1aa207546bc491d83a607840ee8d529213356c0e88d7a877b18f419282e9077a44b212cc22f04b123c68af80a291c30e0c01a45818c9616023e8c6fd0fa121ae32d856b0cf64242424c6451d45210e0ff85690bd520de22584d3090520b633385370dcd1fa602987e88fe7179421347ef8bc2109a3e0c21322551ede0148115018d00060269193016e00043864757819a014c09385788e3f03948eb46d38d6a4942363c26d063e19144244649948e14cc528462f80aa015c16c440ba2460354205460f8a6a14dc50445d3943614cc50845cda0ae38422d9c5b3132614cc4c445b38a6e14d44bf45898aae1554705457d8ae60ed42d7424d849a44ca28cc3d324f113c62e7860b0d8e13aa276c3e50f9a49b2258c5a50953197c52944a38b4a294a182c3e707d200d202ec05d19110a8668982c51b650a360fc833f06090a2e136831f0601053e28c814e83930bcc95a41c58c7211f41ba800e82130d140d140fb83de07d415b40dd887609943034097821203742968097051614ac5458f3b0f9203ec23181c503923f5c51641c98fc2233c0e441c5821203742968097051614ac5458f3b0f92071453180fb0a4235242208ac1051a16e4516428d8a5a025c145828d13450a3e17287f6851b14b404b828b127a1194150428b81ba071408480fb012e118c220852b0a260a3c29984a1064209c4145828d12f9128651d8a5707ab190c779428d8c6e1194289852b012e042406e832f256e09c4476828c854318dc197828d256d0a3e2998fd705161714138428b94762b44503864504da0a2a0a7c32104e1037629080970a2614b46a480fb02122ae40e28a510a5629e42f88eb51036205473f814f14360c8422e846308ca18dc7eb8aaf01ba1c0455b84cb065e375a0a7c7e1064218dc220864504da44bc0a785cd0ece27645578337156647542d98ab6851b069c11b88d28517220436742718be2425479d41c5812e14ac13881c511da23e477d897c84e3025c290891311f23bec4c941c5812e18a431b81c51ece0d0c43541c582123cec3e487e101f6025c29681c5035228b40e489a304df0d0c42141c9946a2b220e2c1091e761f3440f80970be23f8c57981c5035228aa0e2c8f9012e119428986d1063a3ae47a98960821303ec04b85210a5a352422584410a56144c5378a95154e23fc2f88109142219140e28a4711f207243e6881f260107261e984f102563b744c441c58c8a09b419186d3103622047ad8567003d042622580970a422a542958a6f07a614b455385f111fe352422784510882144c08488151e0a3ca42788531003e04ac4c4858b0ace19240e28a47139e17d40fc87f2821317c422588ff1d6a06a452340fb8392112c04b844108a2113c084852b14de148454a852d154e17c447f860f0c123bc479180fb0a62007c40e8815025626242c58e7f038a09bc4e741c59d8a0d2c2f488d7038a46ba137c5f5225e1ae49748a4684bf198400f8ef08393025c295852d0a42198c0e48ab7151209bc56441c98cd2042404b845d0c5218dc310852b0a5a14840e48a8b15722b1c79d87cf1e6616d43f186ad096227a4897901d14c50726084809708ba118c31486370882188429585210a26072205fc0bf04be1f02137c5331de107263348609119e07242998ef1150a29fc3f18fc9138e20547828e7f09da44bc0958e5d1475072653c8ab31e4616d41f788150d5a12c49088e7f225e40745284109812e1174225852d0a4207240848a951436198c3348ab70c5e2aca0e4caa7145a198c3348ac90c5e2b1a084c52b0896117404b8109140e29bc3318669151218bc5424109812e1174231844b08ca3bc42998a1102122a94330801e821304247eb8a9a821318dc06ec64f05e6169443e4097889614ac290810907aa09bc04b866713f61624504409784de04241ea809708c6112c22086210a56148428980dd04e2282429b88cf14263f2440a8e2f1e4e1b8c50a85f707de07244d442718a26148429586210882112c231809702120f5413780dd10ce190c1458271119e282a145c4630a56233c4ff42718882144c08485351f62205443385210a5618842258463012e0f5413780dd0be21a0476886d10bee1b9c18e8337119e46cc4d540dd941a285c50184a10d02190c2f98a1d01ba288a137c109012e14842968d49089618dc220852b0a26191413784a909422a4453a85370be23c8c760881b102a0cdc71786e30ba617dc7ad89d504da3fd4526426f821214842968d4908c6112c220852b04de0a2c33382710a6a3bc44678a6685171914433828b0a6e0a3c791881b102a38bc79386e30ba617dc7ad826d051a233c2da865513a10a3e4678a70851719144338271919e2a32137c1090a263f2440a8e7f1c5e3c1440d87770c8a0f54290852d1a921174231844b089e1194314863708821884295826f0c26199c19282710b6a1ab4172829b05160a3c936842906760cac517428f8caa0cac4e48a3d067a4a12145c325033a0a2c32a84b113920cf441b428b9f9220547178f0524da10a419b833b1cb628ba138c6670cca2a3c9368a6884df144c7e488151c5e206c3dc85710c8a219c0a7826d04de1ab4172828b0a6e3c9c13886e30bee0a342cd859d071e0aec2519151064a334c66a8573198109c62898fc9102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7c7dd8b04826f3f840838e6d0c6e2bf495b8137129106563808b70806300c40d581951ba637742aa855f0e0237646e684170bf217fc3368d7d12d60d641b08af71b760b0c6cc4195806206ac19284b70e02065451e8a5113de14dc3338adf1492190c2f683551d81065601881ab096e1c041928195148e19244fc8adf1f7612820cac325054e06544f68adf147e3f2440a8e2f08523c9c19e85230fc626c20cac3250cce110c8578fb10c861b243d283ff1fc2041c736845115fa113c09581370f8e065457283ef12d50ffe4f88f93119e27ac1ba868107a60ffc2fb80a12002269225bce1506aa157c2aa8df91c1e386c20b854f1c0605f40c181851a22124c25b41ab80620c846ee8dd30abe15546e68dd90bfe153c20b841b1afa371464b83591b7605f40c18d1f221e33fa018c517035628f40188a51100a2dc4380908f1492190c2f687d70be617dc4b587e3136520161928e4913dd06ae28d8517035629e41908b710e02423c55786cd100a420c50d4805902a39fc8978f0713b106ae5d08321067620140d5886c900b4bb419d83210a36145c5d18a0914ca09b4322908f0bb62a3433285ed151e20143f189c897470cec190851b0a2e14dc3638f11160a209c847870f0d9a284a5d0c70106422dc62ad8dd6835716cc73681071fc204ac09b863714b6234c95b81ab166921b6728812b1cd91ece0b588cf035e02bc08287b286ff003c1bf886d16e12e7e00783f907e62b825cbc00f06ea02cc4704b9586960b625c8c1271e3d2c8e6858d150b1a33d2575ce051c3e16346b740319462146c527402f805e00c40728aea93832c8c4e0851713892e361e783cb0c092e2e6ff91311c052e1e00783b50752301a5bfcba706c22efa5bccf3323212dde029805908552dd60e380348d97199436542659c0638746b6426384c609940414b6f9a8a25aa5b3c26704d2020a037c51700dd2d7e19d833d128113c636884f10d9d1d6e35b86650eb63c9a037d2ed067614d421492f5104e13ac387806e95b70ce494242358be608d256bc8270851107e72a841e8087010c3f746f995b62b4c5678ad50df22b5a5aec6b3122d010e0298042896f32bc68884b71a51090612085ea96b7106458d43958f360e525abc32f057500463fc80110e952d561ec8424969f494c2884b4588a639ba142c6350509296e19091ca82e705cc52d47ef8fde030a2e1c6a522dd06be2e181ae806f0f2c01b41a183b206823b0c0590ec106fe0df82de8bcb2cc46788b4a881b17942064b3d99d62cf46d94b43967e364a51ac17d00e527a60ba807380e627a22c3c58714692d062a4842a8a53022c2944b3f8aa2365259ec2951a992cee2cb8ab89673143c2a74b37867a0cec4d74b359eaa14dc99e4b2d8ada15ac2f092c8965704e4594c1450a9d0c16182915a835f06bc1bd424d82be289a04cc24d01312c9e0ae8a26964b43941144b238a3614544eb4b2199ee2c7e8a88cc69637187c31a863311d110de0c984369633239428a890a944f26545134af980da01a427040cb95f225ec28b89748087032c0214b1786c23342138c51704e123862f0840c87b70f6c4708b0281df18d431980ee85633a541588635042d2b8e0d3803490e335d443883591b4128d65718a351a5e076c6bc40818102399a3f7cfef0fdd08a62f1822896270aec16f4b07842a17aa345c5e3044d1a2634486090d1505468a0913f02a12c16502851713f92c0e01a88d306e500be015802e923b459c3af891c95c728d45714b0187f20032018c02d00612b0e56181d903c2352a017c02f02a12bf6228844d249d2be628a851b132103be07788ca95e7255c174898e801b003457984b4946b077c0eb81dd14692bce393906295c7161c5714aeb813a00d248ec56f0c71161e2c3891c95c707640f08d32946b24742c38d3886ff00f42b983b506fd152e51a854a958734dc0ed8db083cb015c0f280829577108c6c445cd892212da2c4c5890b992aae01d90e695432eb45d58638953f318c8258ca6953709dc95b40a3a206028c0438c9e90af346c62688571b0d28d65ed8cb4944f36041ae8d7a944712143ee91a701051c8e13b8722943b0e1c04141eb83d607c415b4723820e1c8c7fc4a0b9dae0fea4f4cd7b06ae36124d5cd93133b15746c5499584b60d7c6fe4949834e234a3d9c38901051c8e0f692b68d7b015c0ca4631875e1caa0cac27d006a065495b40b980a202e208dd1770235154e39d85528c1f09dc3fb41318262183c2aa855713562674607460f8262305c595855f0aba308c2368c2c826326544a486bf0d7a04c43078c170abe1ecc611460f8aaa155c60783c10d46049c4ed89e9167904c60988bc10aae2ee2098c6c10d7e17943078a0b0aae26ac2d98f0d0c6205940ae81308c6303c436086bf0c622f4474a82930ba504c62ab8ae30d7e1af45aa808921ee03642a887270e461cf43a891ff026204cc29a853306ae273c43a8aa69417305c2af855d184630b4505816502ba2bac5ae80d91a62215c2348bf68c1f2654244860f182e157c61184ad13c62d12505c35d17ad183e24485550aae303c25689e31679174e30785d293d3345c27049e38ff240f476f49db878212b44e8c12109c126ae2ab8551182526762368b22932b1794212495b892623d24a4cc1d0aae30e249dc3b1226924d635f86c10a9d) (ReplayFast.packedGroup 6 0x181a015c02b004200a410287d8839744ec0e546498c9237d2094c4d7025116de30d85b68fcb197c3f28686976f15546724bb383aa02e25d8c1d903c2353a5d3c03b007e337a59dc18300e50fde1fb83128ca319442aa8b3a974b08642f544d989b613640414ba3889a12025d0cdd5092634025bcc06b00d20bec3174b759ca60a2a59dc55f1b9d2ce674883c71016173c9464115822a460a595c33f16f24a12440c4430a6622023f6c3ab0fd9147e31f851e9627124c2b04afd91b62fa46a18082891f123c24c8cfc885b014c02c842c8d73159c2fa86b895ef18f43228a0c95cb19ec92e859d073e2dd23adc5670eb516de314848285f316dc17c4ae38c7a1a0a406c65f0cce290a038d2ed067601c44068ea90d552a9e2fb8adc8b1f16942c748058cbe48b2375cdc71b86124467d46ab8dd647c2315c33f10090c6e31586aa82970d0c13f814b063619c47b342078cf6482410341c58c4e0712546c657070a0dcc73a838f0b4a1fd2369c6c1089a21aa1cdc6450da50be61cd925c83970be40e58eaf147f09dc1714a1d8b4a1a22504d1690c0127e61308606883f0cfc20f87fa93db0cec67686e88b830e2c2e049499caa0c22436c339003520961938dbe900b48b472a828c8a97012c2a5407b80f610b23d9c8d716051e968df84268c3b18746cd83611afd1c2e0e981dd1aa90c6e326901304fe23e418d41c58c3e18d431981c484df09bc190832512a116fe2df85bd01051b26044808b187d1a462aa8d2a8c9f18a431b81be8c9337c42ac8df88c4b19c4283462184ee3a52120c24106a118761af835d1aed16e606c918923fd165e348869b023e454a1aad3051b020d546c245299bbe0d7c6ca40038a5242c463b4001a3260004386873300063a3a291c523195115f670a8d110926380a291c55f1949142e15386488a0b187431286ac86130cfc18445018a0a156c28045078cb64242282c5010aba37b2280cdf30abe37ba279d2e712dd12de31e9010894318fc34241499406169c5004031802a00c209bc137029106ae35d85b8812302440d540319c5600c2207cddf07bf105c6e4426f92de0c7c4af422b9e1e4c4a0d9c26f045506ae6e9855f1b99065631086290d4d05260d985550aae381a09bc551035502462ad855d1b9500c601889b700621b040ca80911ba604dc2af85551b9a37646ee85ff1afa0d841ac8d991b761a6c0a4817d104a14048a641498d82491c1a84091812200c41ef814904024a82203c1db0af90fbe2af8c6087bf0fbc0484381840200d20d9ce0d0abe384a048c195012206cc115ce150aaa386a0d9c031050e1b042828fff06a20d546fc4091832a00c4380809107c63cb2048c44d0c9a11f414382510d8214142f58fff04020d44048810502a611bc1c0838516ce21c4115870b03650a1e22681999672142a0cac1990aa21284018854303321544250819500621134326847d04a247443608b3907c617ac100846f012204140a98381070a2d9c11581b30a5e1c2c1ef419980621b047dd840707c63ffc1a88199050e16ac19091e2850f156c6fa4199806206641f188250d8217ac100846f0a061c0404882510c9a054c082847d07020e145b3822b03661c2c143440783320fbe2a1803087bf482c338864f16250e2616089f2870719347ee42878ab60d7c1ae8d72833300c413787011e5a452c283891904a2054c8f58199261109be2a883de8357156c2ae8e08826f1c046ee4031826e00c40d58dd30aaa3764143854e835700c40d5813700620e241378e1a850f1b0c1018285050e05f47e9426f9c26157c1af8e0d041b17fc6c841ab9e1616ca09bc031041a06540d585170a3604dc9a68a650a6e1284137854e826f193409b420d806206ac106855107be0c941c183ee841b06ac192820d07df146c28b809113f906ae01881ab152614542038a6c835706ac01882030d860a1c09c89908713153c5958ef687072cac78d43178ab6363a0d5c4430a2a00c40d58317080e2a2a18bc515071200c41ef854f080e0c5c4e2833d07050f7e2ad8e168357145401883df03562a2a1efc389006208341ef83371d8e032a1efc44307070f943e682030d860a1c2f5812b07a213ca106c03103573c2405985ff04ce09a40b8840f020a287209bc6c3086a46ec8d083df0706083447c803501fe1202018c031035604dc5278a63148a0fbc6e98ddd0abe37342ff84351afa28e41ac83ff9e761f341f243ef806204dc5278a4514c606ac25b87011f7628e41e98f990be617dc4b587e3137504de0188389035604dc6e98dd90abe153c6ee8dcd0bfe17e420b8d7d1bb637140ef83ef000a33fa1f7c18306b236ea1c4c59707fe2a9a09bc137063e0fba09bc31f026e02445074137863e04dc0488a2c826f110c18f833b07ca12f43e6812b1e7605b409b80b3140906ae01881ab149e14547dd8a38835715440d5819500620e2454985151f7629b21c4c4a10a9e148c55c833b0cce1b9c4138e53210628641368495206a0c044eb812b03ee0984800926b015e05ac1118e93020a0aec0418389119d148e6a48515088604dc2918fbb1515148e19d86670dce20a44138e531f7628141368495206a10144e0812b14fa1ecc80044a18ab637521ffc533167506ae018831f03560fbe50c80919fc2041c736863708a2113c0b892b701222b8a0d5c1370a2a)) (q (ReplayFast.packedGroup 6 0x2c5d5807903ca004a03cc00b023a00245e6805900ae01542b58c2716921acc4ad8c088087002c79c80130012189c31a89291ecd004e0048bcd00b2015431386330ad215ac9878af9035a23dc47988f50b4e444a005c00b02c60912005c52d0086072c009800b0ade15b40b3846f159a01e400486270bfe1c0437b8063018501e603c86270de60dfc007803f186e2cbc61d8aef0b660ed4244822921ea0a246b3874720aa1fe45c982c91691002e0e5821b0026003c05d837f001617fc9a88c3b26860ed4458400b8396004c10d80bb02ba0dfc004800f007e0dd47a2826126a22e7400580a68177072c004832f05b5004e31a815b039615bc10e816506fe4adc00485e30ad6246c07780130176091c5c3826110222e445ce9107155643bc5b541cb8bc6072c11381cb222e056c0ec81ed015602bc0778013171a00720ecc5e30446072e0e5816502ba18cc0ec86050012003c1ba86270bc618b42b4861f065e089448e82bb0b0e004c0408489053202ec5ad4299970e2e24171800f007e1c6c38687270f3643dc44a8b508397010c0e586d70012189c38086f7058a05740b281d90086181400486270c6618b458d8419098e004c1e58f8883b300242b4856b03b207bc2e483cf002507660ec91170c6a4adc00490d683b3178c0b28bd50449072e02181cb03b2180c30f80090c4e18cc31a82b915422f741ad8bc483b30a640b281d90e810a6602181cb00120a6498a41cb986e155c60d4043855a010c0e585ff055e058c99442af855a010c0e585fd082e2e1c12380091d660abc2558a08855f3d1c867800f007e0dd45e28c3b087a2ec42d742ad855e2c9402182ad03950abe0e5804302c60ab61548012839714b40e582af0012010c156860112522eba156c00907da17ec79c41cb80860abc5928009055a180449481f10c4e15ac2b78391043a059c80081cb00250e460048635256e0b6e5c88012855b00241f682ad0012003c1ba86331fd2436a157c52d00860abc0b1821b02ca0dfc31a80090c4e1804494935105b5029e7b580a686ff00241f68012855f05740b2804302c60cbc15742e395a62da456742af97a60024313863521ae485417189290c010aa606983cb0e59010e02182a90bc6058411341e5801224a40f242a982c6010e00980090552242434580ab00850aa6154815d02ca004c00486270c6618d4316861f0c0a242420d88e88553002400983cf240a0a660f7893a83cb2e645c18b9a814f2ccc37c400b809e002c5c08b65162a029c5a641d985522bea025cb190a2e146c46840098012442402540a581fe01ee055803480f33d1c114404b802a012c26e84df16cd010e0ad80ee8013012c00a86270c3e1a8c09386a503e201e487280430796034c0048037157a003c1ba85690ad610f45ae4043808600543518c1b0aba30c2021c07900862c9203cc2f300fe005402586a50d46010c87a86351032187c36d800f06ea15a45ee8b2f16f610f47a48299143d012e00a804b00861a8c88b404b96a6010e00a8079014a01ec021821b0ad615b426a92c7048e057c351869f0bfe2e1c025867f001e00fc2ae8b73080e3062025c155001e30445618ae716b20fd41c84043814a01ec00a8125043601e42b5856d09aa4b1c313861f0db2010c1e585fd01a600dc5c381e500aa05547be8ead00961d82021c0a500f6005409286270c3e137402140a580f2003c1ba807b0aa60abc00a84d500f615ac2b692c70d3e2e1c35181d9001e057c0528bc315da2ea40ee8b00814b01e40ec807b055e1bfc0af801509aa15ac2b692c70ad202940aa81071d5a16540248b6d1632146c1bf459581fe05542f188cb190a032a157c2af0c05154e0af88e0855f01ec157892c83b301e400a81d90d46228a0ecc079186101ee03f807982c6189c30f87b503b201e42fe85ff0d5101e62a986fd0bc216540ae801503b213542a9869f0f6a24ec3f7806b00f201ec2f08633247a15bc2b68b7f0b66030406280ef0f6e00d23f7c00f06ea189c319862d0ad2187c197891c8b2b154c00a84d50f6a1bf40b285210a9e189c31a856915f62d5c45e45538f6a1d020ecc1d90c4e187c3da86a90dfa1ed42a9801509aa05942ca8b2d0a42153c0c287ee8b2b18d47a393510b2924ee0b28afa8aa718140ecc7b5002a1a7c2a9815d03b1154e7a3860683b31ed400a869f127615ac2b684d5258e091c0078c1b16f62cbc5b08bc503b2154c893493b8f6a005434f87408f6b057400a86a50552049c351856b0ada24ec1e5800909aa3df496387b5170e2cbc5b48b609277005435282a90d4615ac2b684d5258e1ed40b28afb17a63df4007803f18362d8449d8aee802b2f2400a424795fe091c5c44bc980262eac122c16104892c960b08b249757058c00942a9801e0dd431386330c5a15a430f81ed055224725a9cb5317552e0e5cc835f17912d4e1af8bdc9667003c87b910316a5012e025800f007e1c345ed8001166522c65bd88b117252dae5b588b117052bfe028804b15fd2f5619790c297a7189c3168057048e0b2458d4bd19856155c6084bcf8b1a23d25e6c06d00d648125e5c18323a12cde59b89c7067228ea504c121228a28225e0c3d31f992ef66f8855f1be92eee49a8bbc921312ac5dd448191a61202385c70b12112efe21184c2977b3c542a74bbb971a27425dcc5eb0826) (ReplayFast.packedGroup 6 0x1dc61d6876d8752363c3b5c4691b0d1d86626876b1b2a05f43b0476b99ee12643b08179191a455c39987490ff2055c66347618e160b9403947538e160b944f447418aa22cec6ca472f82fe01ca396c70b05ca18e451a8d948e1735946bd46f9839a1dd2377ccf70e56331a375d0f718991b7e0b18cc68db708cc6aa82c900e502e60f080b88db3056c68d46d78ab6364a18bc3171b251af60ea82c31aa91ace1d58aba8d170b443854659858a0d5231cc5511b2518d687c841505d907d60fa88c6849b106c6ca41f383e607bc69a81f51af604ac05a824d191a346c0458cc7052a14542dc424d83e6093462683f91b0e11c418b424d83e607d412640a381462a7a319c1130cfa135c260462d8c9a19c441e8afc8c4f099c45f45598ab2385a312c55f1b59187e2ab85551b51178e635855518cd178619d88dd0bc229ac73b86670a6e2a1c37386c70642209c501870f0d9a24c453d45e18676178c2f088271ca6187c1b58a03225e0a7c4e19249150d187e53a800d0bd739dc54345e38a6a29d493889788bc30cec3748eef0bee2a0478189c28b5f135496245ad879e020c0fa928e82530414094459798b610f2246cfd514a5122e24b848b1a190976700848d1a15075e0eb825d0ee234621e4c66f06fd08e608c81af877e2d2c6788107166103f692e805915c900b64b981af14de08e4016833314d900b607e8ffb145e00340168a6481fb1b148db80fc847308e44fd8e7714da191419283c9145e03f4136833b22e2199432f8a690fc629aa1e4cecb12e50dee28b87c681fb28bc4df8a6d01fa299c2f683210efa08e653781af85ae25ca07eca6d137e28bc0d78a6b04720dec07e89fa86f70b3c7eb83c904ee23347ba865905e22d9a11cca6d145e06bc53589bf04b608e42d285b114d219841bd82e505d248644fd437b8c7a0c8419c88cd0d0a202c729829f15b627ec135865884730ce416789fb05d2168c0ce91a4835f0c844df833903f22334338864b0b7606bc1bd82cf0fa206744fd8a6f092a168c14f85f70cca0b943b58a6913e619b411c84df08762af22cac27703c900b62a183e30d82233409d87af005a116c10281c48b1f19bc326844b035909ee28b83211e2e13aa0d3c27b034d1636320838185d21f92102c2050701161e31e90a28b0b40fc6754577879e18020cdc19b05bd15ce2fb833d0e5d15be2f885ed14e115b64fc82b385da105475e41a7834e0aca247c6eb091e2e82015c20303890006000802a8ad700045dd456980022ee22a9c0011749090600082408a0f00042cb44c78002189225ac001160d119e000850688bf000485d402f800200ba21ec00122a502660008098886f00043b642178002085a08dc0010235101e00087c087db00042c243bf800215da1dac0011151084600082108583000416043958002230a1b5c00106d50e4600091428713000498442438002090a1c1c00114b10dfe000912481db0004076437980021f621adc0011dd50276000809c8637000495042ed80023ffa171c00108cd0b6e00091a0859b00048ca42b98002221a157c00122650ab6000914c8533000480740e78002039a123c0011109091600090128453000422f41e58002200a0ecc0011d11072e0008e8c838b00042f541ad800218e20c8c001208500ce1c7858e805b00b401983e7101d04764c385391321043e13b82de81df263424389468187191432189fe81771af48dc40a78676259a052c65512d50216000838880ff197c342407b80020b3203cc623063501c62fb8b2a80df1e942154043864201c200ac637169d004e2278382801f0c84922400d864201ba005c1d305d9002601e84368003002c5cb8015001a00242b480010026002c007862d008614541fc81c500fe041c57c8b6d00f22b5473285490ae6262a03cc00b001a005403f81531c963ab40254015801a002403c801509122be2000c00d00122f3402a8b4700a62c2402b800b185e01645c38049001e4564576810f000100560048bcd00b22e1c02b80490016003c01f8b8f180630bc0ea83650b1a0e54386400d814a00340058ac5010a01ec03f800f0c3e154400a83f9014e2ba436f841b1d9100560428551014a0034005807f020e00548828009001601fc1d38489001e3b2420d841922623012053c0090ad215ac28d8515156a029c558400d810a01ec005807f014a2e7c00783b50aba06440068ae0814b15bc2b6800b014a01fa03dc085002a002c004800f00fe02ec1d380c301fe01ec5768551187630d42ff8fef09562ea45c390d50dde12d203dc56f0ada01ea061c009002a02ec1f685f9077d02ee00a80850176157460c40bb801601fc00485690ad60fb41e780bb227a07bc49b4085801601fc2b7856d010a03bc05280c281df002c2ff8c308187002c03f8afb21ca228a042c00f0016005403f80c3185e0ed42b7856d182203fc01a808517a23fbc601836520a602ac57340c3801600242b4856b07da0f3c89e88a2817700242d640a78b4e2ab203cc11d00122f3402c805700aa002c2b58c2f171e300c3a98bce808700242b4856b11ba23642d388d4802348341bc400b8a5a002c009806d0012010c236806909c20044313863500f21bc47b340798012002c021806900da11b42708701002312240048bcd00b22e1c02a805316922c346048011165d010e02180790bfe))) (q (q (ReplayFast.packedGroup 6 0x41c439f875d00ae4164645400b80aa31e4005802500ba33c4638407387520eb464f84711955017608380250016015c02a8c8b03a6016465088990cfa112c261847108da327c65783a900ba2c0461f405d82be0172012c02500bb0d7464c4025804a3224172821b217d0096005805518f20a541488c711932057c0aa8163187e31fc65786c9037631d43a38515230d002e039800b0512015463c80591942124c655848905ca009457c867f0ce21c540458c9f08e214bc02e407380aa31e402c8ca1092632ac244806900e5002e02a8c7900b232842498cab091201a40058073a28a19fc039400b80aa31e402c8ca1092632ac244806900da329c27080591942015402b82e51916074c33f867100160b7c3bd8277106203ca045cca700ae01646508c8b03a600fc045800b01e61dea045c0591942329c02a8c79092632ac172805705be09fc0118277063e01646508365007e0eac02b8c8b03a601ac02d8c99011632243af82210ae230fc38b83f51f39022e02a8c7900b232842498cab052a31c4236855d195d01ce02a8c7900b232842498cab05ca015c33882df04fe008c31186a904ee09ac16c8337093232c424b849b19162c445858b0f082617f40e2915503ee2db4644819303420a5c148814c808f074c2b140198bfa329a003c04f1efd000e00c899d1b2601cc6c780031a36055c66380191b16001c62684691b0e0ec41fa81590f5a10ca00cc0731b1e000c68d808b02ae331c1e58007189a00e405a8c8d00a6033420d84191b2a362400c8cf701ae1264086874b09ca020c0938b26803300640018d1b016a323404a841b1b2a01cc6c780cd018e022c1e5812101c20704023852102e502d60458007189a000c68d80731b1e006405a8cf72046039483984891b12455c3998793112a1daa05ac007189a021c0018d1b0116055c4788cc6811701cc6c780031a36364c2a88d95227633dc58f80031a3601cc6c78bad02aa0d54513847308c20ab2003c0071b262cfc0018d1b02a601cc6c7913b1641001e36c800380e6363c00380c91b26267404583a70772001c0648d93016a323400c808b23a233dc00184e3123e032a045c0c91b2615446ca80731b1e001c2388d87016a323404584890956129c67b8d8901b6043463a836507521d1c28a8f72819301cc6c7846d000d02d600380731b1e11b44d580731b1e106c6ca846d0c71001e0398d8f00322eb4663803b01b2346439c873f17b61d4405a8d93000e36540678557191a362c02980cd079610646c48635189a0224099853309ca278c041812119ed001e66380d91a321ce45ed87450ea202d46c9873f007601cc6c7817b1b1605fc0c380070112022c6268c8d0192014c359816516d20d5451381cd024e1af404183cf1b2d061e00c813309c602dc64684231b1203cc6408cf7083a0b14345417f80e6363c24484ab052502d64ce855102f63652039c55f1b1601cc68d81f302fe331a039c1870abe362c03981f3198e093405a829393c633da05ac0b50cb1093600c84890e3e33dc20b84931b1107ce0f9824d1a3507ce36b810702c231340f980b5144e0b1467b80db05260bf43b28e8f0ea90a4e6c080190a5a09ba126c1570dad07ce05a8354830f02d4513417f82fe01ca05ac0b51a3601cc36b8163198e157c6c5817f9a321ce45ed817b883631dc64641798e6e31da05ac15d0dad01ce2aa8d948033006464680b51b1601cc6c78555049902d6039855f1b1d01ce05a8cf7003232340398d8b0aae36540bd8d1b01b605e43a3810a82f301cc4ce8d9302f205840bc8725003232340398d8b0aae36540bd847110ad05e639d8019191a01cc6c585571b2a05ec37c8d1a80e7006464681f30fd204940938d7b00e6331c00c8c8d02f2061468d8d95083202d467b8d8909321fe4678874705260a543928d810dbe34d205ac019191a06046ca817f03e601cc2aa8557023e363c3f48d8a803302d468d801902ea33dc0c3815702b6331c63e8c4c830f02d468d801902fa2d0a00cc0b51a36061c67b81771b2a154400c8354830f02d468d843106a902d605a8c7b19ed02d605a81831b2a1bac31c8bad08f2119403d40b5862e04ac05a8d850db6061a375c0cf0df11b7e11086ea862f44743998749190233dc39e86df066e01cc1aa86f9175a0e440b183168dbf44743998749190233dc6c281831b2a0b146bd835d1b02447439887250aa2364c0b286ea83e707cc36f8cf683e707cc3a98d1a8dbf1c2c17281f31a36289c218c155163d07ce0f9870b05ca1d0462684311b2a1b7c37746f99a32331a377cc8d22ae1cc42a88a271b26058c3b18cc6886310c43a08c4d03e6073420c81811b1633dc359917888631d04626803903e6016c64686f9191a105c63984311b151b7e20c85571b15139602881cd0ee23a820f9c1cd0e1636243968d1b0e8231340f984e5191a01443778d9703de34d43b8803905ca3a84513873f224e1b7a377c70b05ca07341d78a2700e6058c0bf86ee89cb00e40288c770e661c6c45d876c83e71d0462680390e5a346c6c481cd1b2613946468c7318ee1ccc77f81f31b2d13963a08c4d0e5a346c044870b1b121cbc67b84e506ae36540c28d848e5f1c2c172872e8e831dd46c9876119ee1c2c17287408eeb1c2c1728165144d1d8638582e5144e057c58f472d8e5a1d4c6c4815b0ec1) (ReplayFast.packedGroup 6 0x17c46fc8f77096e13e40f38af5120100460ea817d1be201646f583ab00a6002c02b8d61000a01240089097007a336c01d81b708661fb43d681d1039e1c940018d47230a087462f41b780b237ac02a8d070756014c00588531bf606dc3998c771a46146c4418df909f22414424889a836f01548b28d06807b07540be8df100b237ac1d58053001600f40f98de708e211dc324403d88661eac3d68bdb0e4a31dc8c28d2302a6317a008c0591bd6015c6b08049004e01b45b68d47007a073c0088de7071a0fac3f6401180ae35840e780591bd60eac02a8d0706ca06dc66d81f3002210ca0f9c3f307ea37e40b08c5e836f0eac395400583aa05f4726805300b2109c0de81f300a6016421381bd00de01646f580571ac20154683888b00d605cc317892b036e00146fa86a50b86432c7eb832f04ee11c47fe41f391160cf40f9893c85570cec4624297911e0cec4394291827606f48ae427d8aca159c48b410f80ae015408741d580b2014c0ea8531085507ce912886283ab07540be805900a62ddc78e842707c607cc13e82910a8e1534149884e85233c74034806700d601b449c88ed12263c4c47f8549229109f60be81d503e6014c02c842707c601bc78e85bb04fa23b448989250ffe190c77988fe84fb014c02c817d00de16ec0ea81f3084e0f8c5bb8547148207060e0884f10a20f5442a41f396ee393413e893c83ab05f4029833700b207545bb8f1d084e0f441f18e4d03e624cc81888271dc2242c02587df11f6152443141f3866e3c74029805900de169421383e31c9a1fcc010802700aa079c818865f0c7a20a43f086830d0a13240f988d100961e447e5802d08821e2c02e41f385ca209c3878ed11c6e0ba4190889b256a22d20f3c90711ba3b4479386e70cba0d9a0d2c1a50eb222420eacf1d00b219b4370833702fa01a4033805300d601b403784270b760f442f483e31c9a1ffc0f381f3104e3b8438781d500963b4410dcfc9120107ce79386e70cce23d20f3c8e511b2234446a802d0cca17cc79386430bda110c4138fa70eb638e4770831d04d60bfc85b902f115d07560f988e482fb01645bb853103aa1b1414b87010cda0aac19b838303ce3c7410d817d05220164029842716820f442f483a7120a234418b8849068e226a1d3c3a7203613aa1d3c61108861b9c768802c85230164336853100a624bc48988ed0ffe23fc0a7842704e217a4192829087071b14289837b0a8620d2155c1d5052e0aac5bb437b9e3a012a1aec27f1ecd053e18b8913119223b40a788fe862f19942f98f2715ba22d476888ae85571b1438082ab106a144c02c866d00d2019c035806d2292216433285f315ba0b6680f884a8557016436287010cda14c4930812b027604e4155892f001e25aa155c12b0a62016402982a51226232428b80f9111e06f421342a5801e3c9c1bd88b4852f1bf45bb86ed0de21afc317806900d60bec12484668527216c4268f1310a10a461a388aa81c7112c07141d596ee075433f8e770e0209f62a68862849b244c45a833f10fd08863788b7884371ffc2a741f38ffe23ec79d890b03cf148422692c1106907565bb853100b2014c73b89330dfa19b449e892b1e4e209c77087ff11f63c744728f3b1082242a0e0cf1d1099068673b893c8327016402b8f71125d061e29588ec82ff0c84247410f85e6043a0bdceed0a9d05ce02c80570f3d05665438aa31e762ad20a6c3631e0238da091c4cb0a663cec28a87c91e0a1ee43e98a4b0da90436246912e81e70a7c4058e3481af035c25040e58b4e3e1c06bc2e510f9033e32d827d0359032628b8880818f39c413740b58b8a048a051c5c5145902565688a048117229c190889280e714947dd405f80be01cc7268a2880e7257426289f50642025450b813b01164b0c5019025102a38bc73f80731456151493e4073898a01cc4fa408b812a285c28d808a80e701cc96c409580be0254515922512b90256262800d13e9022e9618a0280e714dc7318a0c80c31e14415840880bf017c73b8a2880bf257416b86c50e01017633e80e3070500e622684c6804b14ac7dd40198a42143a005c0191932002c64a80591942015c645805518f2016c0128c710556057c0aa8c3f18fe01cc640803900be1d2c64481cf1d41009602a915118f1006602c8ca100ae322c012805d19122db42b880a3187e017c638808b193e0d9404a81d503a20184659800307ea006204ac0591942327c1d4805520c231e2045c057191615fc65981d50129017e5b6857100be022c64f405f80b23284039803900b60d941be87950f2e1c5c393805f00c231fc1fc8157195d028e02e8c89043a0d7c001409580b2328402a8c790afe18c4659405d80ba327c02b8c8b00aa31e40f38c71011711dc2388caf0ab632aa02ec0571916073c01e805518f20164650805b0752017461f8b7d0e2e079c1fc872518e232bc87b815718fd017602a805d18e2054c63f805919420ea402b8c8b039e00f463c805b1e9a320202ec057191601540f38c78804b0a2402a8c79020e31c4838873f0e521cec01d831d0016325402c8ca100ae322c013805b176632cc0128c89054a017438b81d10006022c02b8c8b03a2000c10e8c3f0bfa028a045d139043a08f202ec059194201a40358b1107520eb464f8cab0afe1a4c11440258512015463c810718e2)) (q (ReplayFast.packedGroup 6 0x3c1ce8863104e394c81a82e11089043e27f842c8193016402a8df71a0a37a424c8e65109d022e013812b002201a4033806b00da138c0a8808b02ba0c3c29a8df68117004425e85350c223fb479e8862804f04ac008805900aa477409d8139066e009c01188b5097e00844594027a3ba04ec09580270a5a0044064833712160c841a5887f0c5618243098f9e804f477419b80271e6620bc0088005021e3bbc48281230116386a091c0570a6e3bb4477410f8a6a3ccc41787870f9a4bc2013d1dd066e0044002805700a6015401380c90dba043c6b58d0f195a0964106410f8a6a0042064c043066e12f429a834b0f12222a013c01100ae40d444d82e1065e242c1908a5b051a357448181a5036234f2010c667245d0046008802700420324476842d0a2a0f8c48940c98042004406489130a2e0682064c0271e5d0086002843500b2009c0298011004224e402a88ed085a0f8c4898123250e23fa010c02700220084002842f00b2014c8d580c912263c7447685ff0dfe24f408787ff11fd043e2f88533088609c4411831d0142089a064cf61004f00440108005004e064c37f893d0a6201a4033806b00da3c7420988ed0a3645242a185490396053a045c05900ae17e42cf402780224af40104011802200840138e210dfa022c110402781161bf401382210741009e37e808b0df601640298027111201748e1886310b2212c422885b10a2213c39a863d2072198413680c88117022c02b80550cee0d3c51f408b865e1bec02c8055048e092437883a1097e218c425817f109d0176045805d063e231202ec3250115011e338810e804f19d407140218042011c16b8005086a016402988891d76009c289842f1c9a05f403691c300d61724427806909c2016402b805d120a241c2658e1880bb213c299805d0526052a0bece830a623aec16b886300b2014c44481c080bb01a4033806b00da01742b087d51dc21c3c0be8f3b0436242a0bec8e51f92235202ec8fb11de01940164047800a3aec0138069008e451423488ce808f009c02c80531112001421a8e4d23860b5c75d85130d7e002c217818702fa17f42d28003036e14c42b4804703ee017447d88ef005a23dc03285f1213a3bc431e84cf1fc6202c40e86850f4e1ae40ee854b102d0176334805d1216241c46885f10996161a02ec1bd11ca2374265805c837b3cec78287d30ac2052c1af8270836f0014013805900a639340be91c3030e17f432b86f3085a46ac31481b70446059490341b7800a17f423d848302c2058c113417d830e0b5c21a805900a6222475d8603234a05f4427853310a1061e3358dbc82fb470c35f805900ae011c57584130421052e47d84cb1265011e48288d9125623d47898926804f009c16b8e4d10c5009e75d802705ae213a013c00500b2014c023888900aa344402c8e03093210bc24985610faa1c3c7e48e1b091201a401391452386019c02b806b00da10d42a6805d120a24042dd826480bb019442640478d8a12240028069008e451402e8e82808f0154023855b1a19011e36280470932124c70b805d8a820dea023c0590ab63802013c05900aa15f2010c14b1226393449e8517008e30cc002842f0042009c0be8657030e23fc22581bd036e132402e41bd80b201542989286836f145c02c806511da0e2c5c54187800a052c4898e4d127a011c0be851700b2380c02a8d11085e14cc24980651f2623b20bec51700b2380c02a8d11085e24947e4881f0e2205f43ff88ff0a662c4a0bec06900da24e40be88ff09c229720bec06b00da05f433c85c882fb016402b82a304ca24ba023ce4d127a052c002852b11da05f44928643008d05f60be88ab1c9a24f40a58913030e18f456f8938830f14ac47685f1012e145c002842f1e46061c0de881d125e16942dd87a712720fec33090150b0d05f6726893d0c8a05f40a58913036e06f6002842f0a563cfc476837514163c8a0dbc14b1226393449e864502fa061c4978517000a008401385a50bfa16ec49c86610a56025c32b88ed0be20f1c2c388ff099221ec02e418780b2015c2d8859e82fb052c7268005030e011e49e89130a2e24947e488151e0a206c3f0881d0f4e159441c842f00b2015c02a806b00da0f4c1fd8f3b06ee23fc3ff8eed127224bc2e486610b4e1a145918449008e35c20a5cf6100d201ac033806d0a86452201ec1390295004633b834506b900160be81d5000a00440db925900d2019c02c805300d601b421381bd007a3b1c3a19148807b014c02c8427037a0f8c126803d119221cc2fb884b16821a04459403d80a601645bb853100d2019c035806d067600f48a4893916823c4c47f41b7802207540db805900a63c7421388ed037a0cf443b41b783aa05f492c401182fa075492c80050d6a07540be805900ae014c0088f1d084e23b41e883e3037a17c4489888f007a24e431e930100162f9c6b08231103900f60298059084e06f444783e312263c7447685f10bd20f445bb85310d6a19b457a819304fa24942fa86430ffe23fc3348edb08863ba418e87cb0f921fc47ad81f904d60c4c464401183aa05f4008803d0093041c66d403d80220a240ea817d1be201646f583ab00a6002c02b8d6100aa341c002806900ce0124035806d0076214c8388dfb0e721cfc5ed87b117663a8463b8433039e348c28d888307d6) (q (ReplayFast.packedGroup 6 0xa1406b829184fa26f206bc28d0c7a197c14889b30a6a219c22080d7136a0a5c4148ed10fc23eac4d740d781ae2694146865f052226cc29a8489257e206c40a87e11c5e3c9c25191ec852f3c9c91a896a81af0a444d9810701ae01b44da40d78a6a0a3432f8489257e206c40a87e11c5e3c9c8f685a504ee035a149c6c5018d0a4622992c112810a364a0829113620a4c4dc8291136247f44dd828d102a38bc13e89bd0a6a0a5a146c9b9054626d484789af051a3c8a151c2911362250495f8fc924be26ca14bcf2716dd0a4e93889b2852326e413e89bd1cee26ec4a0828d215e39c44d9428d8c8a190c4d28adf13690a1673b89ba84c7112c131427d85ae2502132c6fd03ab35040ea42638c9a01ec080425d888614e43ad420d9292083212cc531015216ca100c20123c1076e0ed8b6884af081c0c68a8e849b09dc32d91d1059610f2124c67d08cd03360ff82610696031412a4099819a02620cfc63f0cbe0cec18f826d05d2125492a82170f1a20240cf836314a616a43b94231a3720152110c19d0edd086e19292a31c69085e136833b063e4bec43c42118a6e3a4482d8f2682371354090811a841b17dc96a407184da0c7c03842058a2e18f459c40cf9e763e1471a4005800a033a0f9c0050b59079e002862683ab001431641d1800a08120e7c0050551072e00284808383001426c41bd800a1eca0dbc0050b8106c600285be80630014018402f800a00ba0d4c00504c506960028b66802b001400a41a1800a0c120c9c0051605063e00283da830f00142c0417f800a0eea0bec005035104f6002813c82f70014142409b800a026a056c005015900de002803682e700142bc4151800a2c720a7c0050a75052e00289b6824700143e8410f800a0de2071c00512450386002924081930014490408b800a1442041c005242501b6002893080d7001448c4069800a243a033c00508dd017600288fc80b3001447c4057800a115a02ac00508a9014e00288da8097001446b4049800a234a023c0051d3100d600280348087001404140278c3e18946d5402399ca33c468640218c8a3bcc28b83250d9e206c40a87e11e0a39fc71a87df12f217740d18337051604244b14011a18213bc1e9802c8017385c9838e04800b39dc013800502e624ac010800b00210086002886280171994453808b111648dc4138e53225e231402583430ce22de2002c0270042010c0028e3d11250016322800b0ce200140b98043008e004401086e100b2015c02980550092012c011805d066e0cf41248f67031e0a5c261826b0a62095c459875b0bfe122c12e405d864a21242cc88af211e22e2025c34306b9012602180210095011e0108e3d12d5010e0b9802700420044024804700861b1c00688f50a7e2412021c0110042009c0b9804704da191417e805d0085011e02386cb1141012601382fd00ba0044422864504da2164021c66524c9002e013801100421b84034806b0e020bec5bc833700ce0c8400588450092216a005c01100ae01545ca800b00be011c437865f154d002e029800b0022016402a86c7053e202c413804311ee003475b890680cf009c5bc833700420044035806905f6015c02a804b172a0d0c4398893118217dc40286450702209c387805d0ab640e2025ce3d10950126322826d0cbe45c2023c5170a36226c71488968087197c17490311c6634742e68cf8804f009c00886e1008e1c0413b80430cfa01b40714043800a008400886e1008e1c044998069228a052c47d80671a4d009e00880470096009c32f8667118223dc006836b120d009e0218047009600440348027001a14d428b8883118212dc45785ed020e3ac445c4027802209dc02386e10e020124036805700aa0b7c172804300960324013406d851201a402a806d09c2122408385e505310326023801101c2216c483924b019223da070c32100a6002c02b8055238e0d8c070855b1a1a09646b440e18c7a2b7423a85cb0d0e155425b40278046009a024c04904ee0b1c3fb40c9808e01a40029145002214dc0078067210e241a033c053001601542658c7b1a19012602180110dc2011c380828900aa341c81f804880870044370804704ee012c19b82ab1ece19f419e833b052e010c42588c111661e4414888b4809700848da4043918a008c28b8027a10e22d2010c0270042144c021804b00463c744578515116a427c32981551745012e021832d1e79010e01380211e3a012c0a288c50a3622ba013c0210256004419d802700ce032481a8f33105e3bbc0b980428193229c28b88450276226a045c1ff04c2378a021c92b0a2e010a033c0210a264a62021c90502762162013c0210a260b840138f6106f5009e010832f0a260b8432d800500d2019c035810702e202cc02584131cca1b0428190870562085c8a28a230d4a4692010c08b027204ec01385310256004473b8021116a003c48540218a62008446282a502e625aa010c33b008600842a488fa8117009c298812b00221b84034806700ae01ac036808b02a221440bd88591e4e209c3e38ee110c613bc196865307a63f1c426408b8a6204ac00884f9028a212c19d800f10c6022c799882f20621e82045d0350a4e2112013c011004e022c19b833b05b1022e013812b00221b84034806700b201ac036808b10a20514425810f01920d4471180e110b2) (ReplayFast.packedGroup 6 0x1c5448a8052856b169492e42b18276068205cc60d04ea3a44343810b01721d2a154ca37054b178454442a188be3a5214acdf50aaa37ea0c0cb5f0301089e1138960843b0c84729870f15b61834367401b8be2146c00d40e78a3a039a0cdc6770dea489435f865b048e09dc1798feb056a0874230819a834314841c48283050206820cdc19b056d0a362b3935c850b04ec8ae427d81c60e22126c3c9168a050c071423d831a0a9a119c33b067a0a12113c33b12a1087633882c50b2e1e0403d4215865e001a075ce77133d032631b828101d603220f8c03b04a107b60838fe9012e11fa0f0c67d06fd077e13686411eb50766083832f02dd05de059823c82e31afc1df415782aa055a0b3c2591319049e1b5824c81a33cec29987c4810f32446378295190d01be1f4803480c7018c015860680c7041c2ef8279256e018c10e816680c73f1413c92b71d2a00ac32d86c30622018c16280d1010e049c0ec82db084e01bc0b883e1227205da0b8c6c30cb609e40ec8ed2824f00ac2c4808784f2021a068c27901a2021e95b8087043a05c2043c6c308ba021a068c31104f200ac2c483f7165100ae13c86c301a207840f68127236e080c0158e9d0632055c74a82e5058a0a24018856b09fe16cc1508ceb19e21044005412783da049c0ef41ed8cee09e432d86c3055206b20f0c6c3077d077e79e8700839f196c7f585f913e5056e0ad85370e9905de08385b6824f0bcc7ec40d1879609e40838e95024e4adc0f6804301a2073c0bb41db85de0bc402141cd834a181a0ddc44b072906de33586fd244d060e40d88291f69060690d897082af055c01841778406089a0b0d34d26b22a2a08ec11d1345056e4ec8533139d054e0d28602824309f4291411f8a9202a207bc66708863ec440a86d10b96173c7cc40f58a9e386a074ce910fb63e52073c3dd036e137c7ae40878cb60ab431040798c861f5a02ed21f0519016e31f8e2480a3112c31940418cc20e4a01fc44f151900ee26e84df008500de5028a39083e2712017c4d50d7e163c37e81a3057a01e200ec66f19b1001e0038d03003a454466b401d803a00dc6eb847108da37046ee855d1ba200bc1d483de805f00dc6eb8125005e11b46ee855d1ba203441e58043039a11c46e0803f000e340c026871b0e6600dc6eb846d1bba15746e8802f042a054c64c8c771a4100de0b0802f806e119423c802f00060d846ce8bdf055a0d52017c03708da393c6eb801d000e340c017803b1a42001c681803708da375c23b8dc1076601340dd874b0e9e447c3e184d10cfe0bac6ce8107020a3c7a01dc157006f37745b8801d08e237046ee855d1ba231641fc841b19324614393879722fe0f7a017c49307bd007600e8dde800f00dc0038ddf17be155c2a885551ba237746eb83cb02422744326845d054a0b040178d9c806f00dc6eb80070aaa377a01bc037095a372402884a5095e12240038ddf17be15446ee846d08d211ac66b8dc1174e06b444a879d0f361cec3ca870d01ee0df40e6905d051215c43af8d3e806f12b46e480071bbe0ea46e084690aa23772017c121006e05ca00ec5510aaa37742368dd6800f021c01d8dd71c9e0ac40179303058a34846df841b023e32641ac8d81003a01746e08de1007e076c88e8733000e07c2017c2c7005e34846ce803b1c9e375c158808723a2335c20d805b06c236042fe8de103c22da2017c03b1bae156c6ee808717be05dc27c841d0a9e0b44020802e807744ec01d83a501ce36745ef816708420d8425a8d8081cf00ec0c083a522762f7c0ef83ec807744ec6908c9901ce37240ad8cd70076036407482c51b7e0d646c081cf1ba20eac63b87330e7a03d414485c3059237840038d5e81d3056c89d812117be0c9c6df818301d201ec0efc46b02d5039e0438bdf13b619340ef86710c9a04840438bdf01ce19cc41241df87821a9434a82c905820dbc77c41db846607c20b9c3610005056e0438bdf179636fc1c88326810f122425584b91b920b2c0438dd7075a01447278a271b3a335c01d8dd70bfa378492181e12059021e043811f0596335c2558dd7097237241d680511c9e156c0688ddd02e6056c6f08d2101b2076c00181df0e39076e08f80d102e6378466b821d03b634fa043cc590956393c08f82cb19ae00ec2558dd7097237241d682c5083636fc1648c991abe021c89b83590e663604003805d1bc10b2e2558dd717be0b2c08c83ed08f20b620b0c16105b3156c6ee42cb8956375c2598bdf0ab63774193847900f636fa163c18310490ac61d68555081d0abe06d90d8842b0854001841b1bbe180c2aa8dd70eae265210acbdf042a0aba0f8c2c91abd00760f883c501a60072155c4d524950aa61a280591cb10a96257867122890a8e22d803485230c945298f8b1c6d0a36059926f057615d205ac26103fe0d2c11282bb24dd028e05a80a284fb156c2ae8ca281af0f641da40bd8b76181203bc0d713620a34331828504fa26f429b8291134a38d44048e2f0dce3c9c19b8b5f12d60f8c2a182f9017a01dc021813b0222062a148c0d7136209f44de82850d820a342268291137618f4435896b042216942d382cf13690a462938285851a035c4d889b30a660a444d28e3510163b843878285064a0a5e28b84f08523035c4d889b308860a343318333137618f4433829081af))))) (q (q (q (ReplayFast.packedGroup 6 0xc7404e824702d9027605982010a56041c04e804882db0c8419281fd063a0e1405185170a6a089c4f580b31e0e01dc96b87c7025614ac0b64227870a028c190832503fa031c4418233019a089a1c2c321064a0b5c4a843498c9a0912191c6571e7e118c0d64315820a47da07bc53901ed0bee31f85a704210aae19085f7059e2b7440a86090d9d0a4e14f8827064610247958e5683eb14d429b8380827307d409c8a4305262a941ce805f15ee0bec1558a970bda1df44e581ff04c20cec3f58a9d1c463c9420c92bd0c0d0aae09c8a4305262a941ce82fb055600b42f8877d1396485c9718a9c85570a4c552813914860cec09c8a4305262a941ce826d05f645c43329297153907d61498aa505f604e4521839d03ea272c3be85ed055507d609c8a4305262a9419d832f05f60e748459001152e02bc2cc8a9d04ee040c32a8e2303ea3fe217dc13914860c841ce42ab8be22a5c730802c85270b5c4c24139930a0aac548839d02720d248da82928557468c0a282ab0a6249f2155c2ab102a38bc55292d72066272a167c1f9067e17dc37242ab873a46d457b8f2306b600b2149caf700be145c14988151e461b3c016832306b6290a149caa50a6a38bc7938a9d040e4b5c4e540638652018a0a5c521029507f614989ee8307191432189f08073258c0c19271007207f41c28a3a8073060c18a8039063a2b4409d82fb030500e601c81fd1476060c16786670cbe00b41558a368073060c36083150c7a191451b803913d50b3e18a81fd14760fb437188270e1e1b3451981830d9e144c16782b1146d0b3e1f681fd14761b8c41487e103060fdc1b582cf005a16942d883f512d50fde0c189eb1d3e38d401643f583fa28ec18a863d04210e1629b802c830728c40c1838487db07f41f68a3a87e7197c40d88291f6644b21c2c38503fa14d451d43e9865e0a8a1c2c96303fa28ec18a8385146e18f432f83e9215a0fb62fb80cd00ed0fa60fe8a3b062a0e1451b865f0b961b8c41383e79dc21c3c14b4183946207f451d83e70a6a060a1f3c3e71461060e18a81fd147628c41c28a370cbe18f40c18799063a2b4403692bd1466473c2f682331d810e161c2802d07c2258a1c2c3e703fa28ec18a8539070a03da1f3c51706290e1618e908315a10d8e176807683fb0b5c4b141d78d5a00a4353414d9f520e1403340ad815a286c1ef835d0266294419080ad042a286a099c0ad027a286a056c13306ba02b41ad832502c20534326832b1d9609142d9854f012e37620a6c0ad032204ce056832b06ba0c9415140ad94a202b40fc89d907ce053452880ad03f227642e881f704da0d74192864507e23e8440e8c0b03ae0b943f18ab302660c0c0e58aae82670d741928645015a17441f8881b029a29440fd81fd04da243448883c109aa2a543b380df088a1c1c3aa81328397193413089f30b4a47240ce857504464734055816502be072a181c64b0b7627ca0ebc35d064a191405685d107e2206c3bb8a51053e1e3c1368fa103f20d8c45281d70539053652880ad03f227642e8826d06ba0c943228ab705d244b440d88150eee39fc3b7829d033a15d40598a7907d20c0c0eb814c87d3294405681f913b20f9e19b8ebd018a264a056ca5104da0d74192864507ce0a2c3c18f3310420fc436686cf0be22abc2898a790eee02b21f3ca510672264c06689d887c315240e143df85fe4af2151d2bd000d05be32290ae813b02740b740058d820a8c002402980521a8c84340959cee025208ece77023900de73b8036814739dc05141599cee0562063ce77018d0f7673b8b8487b739dc279426f9cee09ba1eace771381058673b8160879f39dc58240cb9cee032a1e5ce770b550f2673b929c878f39dc6cf43c59cee1ac21e0ce771a910eee73b8860877339dc42e43b59cee2b021d9ce7711c50ec673b89d6875739dc4f043a79cee26b21d2ce7713990e8673b894c873b39dc55143979cee297a1cace7714890e4e73b89f6872339dc55a438d9cee26421c1ce77149d0e0673b8a9286fb39dc558437b9cee268a1bcce7712dd0dde73b899a86e339dc4f2436f9cee2b221b3ce7714c50d9673b8ac686bf39dc545435d9cee2ae21acce7714590d5673b895e869f39dc50743479cee28621a2ce7714490cce73b89c4865b39dc4bd43279cee29da18cce7714090c5673b8a38857b39dc541427d9cee237a121ce771559090673b8996841739dc4ee41e19cee29f204dce77143d024673b8a98811739dc52a406b867601da014c0290d361a8c2908ba302aa0682034c281247a494c03584ff011500a618b82f7064e01a401483e7034a150c1cb8424805309f4360802907d207440e240699cee0c9c17b83170dfa1b0434d86a300d2026c06380910ca213dc27a81c50486117c0f080e30416060418c41e1834a0e5c213409b84fe091472c831508b2026a034c6c1057a0ab40f0803109f613f427a81c500d20902193c3170d42181218ccdb70abe36e218bc439062710ec029431187ce0fa413e430f86a207fc98d43058b0a344a17fc2f30c1d01be1b8845b00dd0bee083852102d50bc61409202858319c46a1814f05810bbe1c58ee30a5617e4467929485a319f416884c085c3386c2ac8e1083371ff40cd42d9888e00242bd42cb86720d8a163c5490b1104d62b2851e822b04d407f81148583) (ReplayFast.packedGroup 6 0x46c0f482dd0cce01a424a856b03fe0e8204fc07b000a01bc1aa80b906760c742d285b506ee199497e8495036a0a72037c6710b2a0182002c07b05fa01843608671004e03841aa82f304ee119c093900305be116474d82f100ce00140378351049e092c055809e8133113404c40e180c219c40f2807b05fa0a2413780b905020a0c07083a100e2125429b866503d235141bb40e180c21b0407082ec80f70de433881fd00c30b0c16682ff01720cec17e82c3078e19c41aa826f00e201841d08f3104c207fc3f183770c9a112c26a808524de094c03d82c5177e040203dc2fd01720b0c1e3833b04de0184798835500e20e843f183770cca0e3413686150c9a112c26a808524de01ec2f989ed025a04bc7a08c0b060627cc12085a503560b2632382d880f70b0c33880b90b22164c2d282c50a0a01ea042c671036a16442c985a50592141404242d181720cdc19d901f06f10b360c8837885870e3405c81e9058617742ea83d310020cb44138e5301720bfc1ad835506f20cec14542c3858607a41c680b91f3217dc2f983a10fc60dda161c0cb05860d6c1bc42c3871a07a422180b90cce009c08e833b0dce20a416182ff06a90b0e05c81e90cce1adc13684051f260902156c3eb01720e3406583c717810a7693783a0852f18f4322805e831f00d41cf818e839314d40e4428f86560a8a143c3ef18c909a604e857284cb02743f5413582da04d205dc32f0175095604e83f2839f0bcc0e74251813a1662064c6bf05b5005606480148463027489640e781ce3e8a0e4c517039108be04e82a2844f19f473d4215813a09c20bdc14502f5040e1978102840311448c141398cbe199c09c41fd84fe07920ccc09d0429055604e9038826b0c6428a834680d318dc03440f1887215dc2c440ed87ba01dc19e8366812b025418f80388173009c1bd40998a4209440cc81550061021e81687bd05ce0a72013c02704ca021c0f480eb0996198c29891a306f214241c683b9004a0cb479d80cf0f920d543dc87e10daa3c6405c81350401021e2a38027a3460de435f919d01d603b426484cb03d219d422584c10dee479c1df82d100f60b141d083550c760ba42d085551aae38ec20080f1004e08bc0ce8099010d03b60fe919d01d603b431f820180da0902076d19d01d607f435f83bf03d214241c691a3020e08044058ee11e760cb4295832f01d908061df81e90cc609dc147868683fb08048ce80eb23460de41aa864103fa09048f382e9074244bc2008783033a1f8450e858283fb4674075835523460de48f381fd074108068ce80eb23460de430d865b0cae1bdc1aa824103fa0d341d041fda25e1e0c3f08e3500b607a4054837680671afc5aa82cd006648c20f9c26d05d23de468c829c81df3c9c96b80ee83cf027429a83e7001a209c94441cd8dc2096478186e1030207244b382ab128d072604e83e715ad066e4a28487130505ee290828682d720844178e5682971f3c41082968283197c31e809d0be210fc40a8e2f10361f8429b8f11099642aa099c6fd033502760bd814b013a0c940998141027a0f3a0a0c325013a052c0a0817b039a04cc0b5805f13fa281c31e865f0a6a38fc72241c18cb60ab416182308267027409e81cd02f6052c192816d02820c9402f863d1e422054717814b013a0c740e081330cbe48dc7bd89a883830504192805f0c7a3c8440a8e2f013a0c740e48e5b066e10a44b0417b86b602720b6c51b079d03d62d980f4828305b404e831d1e1607cc0bd86990d1e1a8c18e809d0406079c0e6814b0d860c9471e8141040206b40fe81c1094a193c02a41fd8d46174c2a781fd0c39080613f809c83fb099c01d417b813a073418e817b0062025c1a4417b863a02740e6817b0d86098c72d417b84061b0c2b5817b0b1d07ce18e809d039a07cc10181e7007619340c88031012e09120f9c2671aca289a0f3c2691eb107368d1809c8393027418e8f0a82db072404e416b827a02720a5c09d063a052a04ec31d02da0274081c1070a42196c22687dd210e09dc081836b0712138204ec32102da01b40f38107013a0c740e685310a16259c012816a839b079c190816d00da292432181cd1e463f2456c8038839b0c840b6806d03ce29240e68107013a0c7440e8815181638bc96b80771ea64af48e741e7839a079c0f9853503f905ae20592bd02d507f60e683210a5600e404e831d1da23c9c96b896b00ee07fc13087e3257a181c513852908361524187825483e70c840f3852b007207340b6809d054e3b4479392d712d601dc13083df0efe000c40683530dcd079e0b6809d07be145c19081cd03ce0a9c0b6806d020e196c18e8c33004a000401c80bb1da212143ee92d706da0d8a0f3c16d013a041c41992bd0a2e30cc1df41cd813a0c840b6831d039a02b47388970839b01b452b80250072146c3218f21102a3c1440e87a7020e3cec52381cd085e10ec1fd837503da448c26b81e7257a07cc30141cd80da295c083865b039a227c0ce8a9a839b0dd40f69123106e135c95e81cc82d73504081872300860e6421c85772135049e3608103024d03b635f865b0cee03b40b5409d83fa05b416b832105fe02744b640bb820e113c22880bb009102760b682d70642027401c831d0c7a3f8c40d87e1020e259433184cb0d0e0b9431041fd82e205b204ec6bf02da)) (q (ReplayFast.packedGroup 6 0x21d410e80f90bea1f9c27486fd052e017c3678661103a1fc42f88953086a00ca02ac6770dee14cc00f91e7000a145c35f809d04ee0cbc123806103f203e42fa84e90106000445b89810382069c02a40618a661afc14c8944803b0074002809d000e0054197806124b20cdc034807312ae25fc079898e80e701a400e806124b20cdc3fe8005013e01cc4a280f3129501ce19b8072813f01a400e8061000a0274003832f0cee1afc4aa805f0de614c4789895300f70f6421b891e80d3007400a806124b20cdc002809d000e0cbc3fe86770d7e01a403d8955030e256410a85ed0c861b344a9881d05b6302c69d407b802a007433b87fd000a0274003832f00c2496419b806900e6001404e8007004e0324109891e80e7001428b887480d300144ab8947224217b40c3898a80c33aec00ec015000a018400e806f1326145c07a801500c201bc4b0899300d20074039826d000a027428b8fe7102a39fc56d894f03fe386c130856880e70054030806f12c209b4002809d1326145c7f388151cfe2b6c4a78f0510361914034801d003e01cc19b856c80e714c4002809d0d6a1aac6fc84e704c6401c4d0406f800a027419d800d12ae1914136829322e219940b34069803a001403080151866032c28b80b3081a02b44ab838b06760a4c4c5825102cd0076002809d000e05740b28163003a2cc45b1806915e10076002809d000e058c0b2801502ba00742d9854f1a5631ac675806981b234c487b401d800a0274003806102ca144c00a852b00de25844be801d1fce17c42c7881b10da1ddc034894e80df001419d800d12ae25d432282931d46059a00ec623000a027400380610a56058c0b2851312c225f47f385f1103621b43bb894f00d200740cb912305ee0afc05f817e80d325844d0876f033a15d2030c1990009006e33b867125790056030801b0cee005419b9238802b00a433b86c1000a01cc226852100d2146c4a191210bda25dc091865712f206b407980150a7a00b2034c005053e202c1368645051221d47cf812b034249f429e8056803701cc030800505fa00a40c0801b05aa0a4a00dc00512fa006c4a74061800a040c284807312a6146c0028961055600a449f4057927e252c71a8944804f00144a2894304e2251a00bd1a50cae06740dd826b0535001605c800501d6197c030801705a23b3a00bc027074202e400b8379067a09fc00280eb0cbe0d6c9268e5d065a04ac1564027802e0de436188290fc2001407580b90682009c1aa82b309624a02013c01724560de200bc017004e018405c800501d6197c3d4833b06aa015c1d080b9000a03ac32f82ad243e0cb202bc0270172005c1c6882b00c201bc1208519004a0cb200bc02700c2005c05c800501d6197c1b587a906a900a60ff831a804f00140758829005216940138777002e40341bb85a7048208848d24027802e112c2448005004e0d5413b8249020e4af430185e50c0207ac089843901a6010a014c8290fc202e400280eb005201a42b383770aca090400b844b049216c45654029802e112c2448005004e02e401483a100f6027c1aa82770492041c95e83c7187230f42f280fb022612ac06e805703d9027e05c88290fc2001425480ea80f720a43f08017000a03ac05c836b00d312a41aa4029817220ac798802906ee1fd42c88829045a0cfc0dc8017089604ac17e848901720014075865f0d6e009c1dd83b91cc60e34097812d00d20d5412492bd1edd01a63f0864103be1a0c22383ad0e0900a609588290fc220ac7528061002e02e400280eb0cbe009c034833f1cc63bb412c81b51d7e201c63b8733002e0e8c05c800501d6197c1dd83b9246a00a412084cf0942077438d4069802e3c0c1d04061802e02e42fb85f307423c0c1bb40178172001407581e9002e17dc2f983a106ee485c32a82410b4a18fc03488290fc23a42014c67b01720014075865f0b3616942d886830c7e090200bc1e900c20cb405c800501d6197c0138017025600a437188271dc2006479d838c80c3005c09580b9000a03ac32f802700521b8c41487b9002e04ac714838d03d2001407580270a9e1b541c79290802f07a400280eb004e01a44158829104e3a947708061013e0e3408e90bd216e223428985dd0baa17641e983d7065a005c31f8241071646ea00bc0b90d6e0014075865f06f20e3422187e10f720eec1dc8f5b04ea09cc3838709002e1ccc3a587a300f6162c33d80ab0b4a19542ce83a107b606d405b823e81571a0c08584cc80f702e400280eb06ee08441bb800501d6169c03d409f80c207a404f80ab0da60d52055c1e900d2018404f8379104e394c41487e101720014075826d06120e842588654813f0ddc05c85f306f2001407582fb00f70904037c0b9000a03ac32f87a900da0d52030c02702f607a4034806f00c202e41bb85f3104e3b84013838d1cfa42dc28983d3065a035c2a7833080df1b0c037817d10d501be03488290fc207a400280eb1c6a0d52034c0b9000a03ac32f806906f2018479386e306ee17dc24383a080d3018405c800525ba03aa030c1e90a6e02e2014c53124fa0472002c07b05fa009c002835100c21b0418882ec800b01ec037835500c21b0400282e50052027c2b683a11c76096c30140058ce2027c38a864d013e01ec002806f06aa009c18e80610d8219c405c89f30b5e) (ReplayFast.packedGroup 6 0xe414980550c1a030c02b816d001627f202bc0390d820f8c0d08843025608344d34055806e00e41498667007e19c485789fd03ca09ac0639170807f00dc01c82930cce1b9c41487e110563cc402a805f052e3a4485785a513fa0f8c00c813f028603f40a48a0113fe00fc32b906900cd015637080370072199c37388290fc2041c152863d08060b941978620809f145c5384037800200dc026cecb007100de027802d0cce14dc026831905fa0c7c0668036809f1b84107804f055201543328d45057901561078039009a025418c8495031a0cca027c04d063200e4136833b012a0ecc13e865f0c820ba40cf9255042e07844048657033a12c42c1404d809a122437082ff257a0a2411c8000809b040c19382ff027a00e413b802d065e14d42f5833b206220a43f0806d1ff20784172863f0805011e62289e3188d00ce95e86008017027407b4005800a002c68584911c0100be14b86ce8057080c77d8000804f000416b8a20802b005421d843903b6014c6b28eaf008e00848a88bb719d5008668985551a190076027804d19e9005e2e98304802b0c5c95e8e210001004e0c58000800f0b5c0004005871e4c1c822800a8003001404e800700020a3c8d180018002001c4b6801512a2001400b85a5003a004c4b2821b040a25a40738966802700040098971002a2544003896d05d20014225802102aa206c3f0868914a61324330808f12d5007600b85a50002004c4b8801512a2001c4b68005007217c414883bd0cc61984264896512d6112c04740178002004c4b8801512a2001c4b682e9000a0a5c04e801d10361ddc3f08e3512ca005c4b48bb524cd008600285130a2e46344b3401d8002001c4b68005013a1b3481c89691dc60f2a009c01500022544003896d000a007412a87e10952169432f8e330026259437082e9257a12ec015807706a209a42ad9310803b000429885351ec2259a009c001000e25b400a8951000a38d429b87e104a9001e00280150002027400986bf0dfa068c3358007003a2544186830b0b1e07944aa895705b609c44a9401d80260424009919d0a62001404e86fd000e1afc000802f12ca06dc4b3807b0041004e00e864d000a000402b805512ca135401385130796145c009824d12cd009e002800100ae007402c89690bda01544b284d5089600cc40e8f310ce200544a886450c9a009c0eb85b512d60994042833724de0602013c00100aa2594013800480b3000402a896509aa19c432680050b76423c0eb83cb004d015e32686c300ae16ec467908f04fe19c40c88389048a0c8c11482e30b66153c06581951f02339c28391511a1d015e00e8005002a09fc0c883890b66015c4ac898b02de260202bc005013a190c36688151c5e3c9c96b80ef215e066a00ec64d000a000404e89710d8609fc0c88389048a2624056805904e20b6c4be4015800a000409e805712da18f400e8971257a09dc00a8965028214dc857803904aa259c42f87e1020e1b4c4b480e512d5005609e8015000200141b583bf12ce145c6194057800204f400e8971002a015419a896480ab00cc40a8e2f000214dc33392371e4e01dc3f1896a80670014000809d0d9a2afc4b4908f0071007609e8001003a04cc4b6401d82e200740028231102a3c1440d87e10f7218f4000813d108e259433184031d22132c1758247088211344b385170daa14cc86083af055e127a00ec13d000200142f685f112d2398401c4015800a027400a801d02e200ae2898001000a25c4290802792ce07340f3401d8a420004002809d002a25944b382710a5600e200ac329000e0ca413c86c3020e00ac00a82a30cee0ae402c845d1d3a1bc432840158dfa025c15040018002007400a92bd0066015401380ac80ab015402b8531026210e421d85f900a61354282405780aa1224002800d10ca21a428b85e70cfe02740a587791e66015c1e99025103a205460587a71e0a13542778ee7025a182c30b8adb129e018421781cf00ca2584956808680c309840029281017a1a840e5899880af0014006802512f901560028517001a24d44c485b3042a30b4295897c8067007400092bd002a001404e8033132601542c783df131216cc4b0844302961914136827b1e660f4456d82ed129d015600289930a2e02741358281050609dc4b08fe7102a39fc56d894f03fe043a019c01d00020054013c3df00dd000635f8001004e02ec1234027800a009c00a801d0dfa263c35f895715e600cc4a3834d04760acc4c69281176a19842d2898b05220bbc4ba4033800a0ce443a91210b46032c2f6819d1cbe262a013c01d004e00cc02a86f10a8e015c221894500c2108475e406180ae110c01385470d7e00cc02a82ed1289015e0138547003a00cc02a8531000a02741f3880b0d7e1bf414b805704f60f441764055800a0274298814b1e66145c02a4027804e00ce12386bf000202ea013c01d000a0274019814b1e66145c0138055867221d456d86170c1a09ec1e9802512a5009e8f3893f003a001428b809d006609b40a58f331fce20547828307025a04bc32291e7107e20ec3bc8677002a1bdc19b828b03ee17740fd80c904f6009c2238703005e1ce40f9894a8067479c00285170cee027435a801f0dee0cdc02a8033127e19141368fe71f3e206c27390070dfa252a019c567000a145c04e86b503f2))) (q (q (ReplayFast.packedGroup 6 0xb477782510ba2209c5098b75149100fe04e8a15155225ac2f686c700ae095c00040359d560002016c6650be602747d38251209d003601680d5005a00e403980bb0056009401f84c909ba137c34f800d034a10bc302402d805a075405f402d805a027c3208073017600e4055802b017209b401a80b7004a0a340054035805a027c32080730176198c01c80ab088600ac05c826d0d7600d430c879f0b620e3c06985650e421eec36a4035800208dc00081c7009204540e38035005a027c32080730176198c01c80ab088600ac05c826d0d76063c02580fd073e002c2d285b10326034c1ba85650bde477c7ca402d80e602ec0008e7101e60094016842f087610e40ed82c1017e132c006402d81e6180403980f3004a00ac03b80bd00fa02dc2da9097005901f601580b903f2000473880ab00e602ec012800b1e761f2c35c85ef00da034a03bc0cd000101ce0398289077e041c244800107c2046406a85e480e7112c01580b9013e00041f0818d0a92047c03480bf01aa02f402880b709a619840a985a5021901a62a48226809f10e42de80328077190c3228026804714540054021865e041c0bb400f8e1e0f9c36680ad157e002c7718a4906760a4c0078a13025602cc0ec401d98ba024c64d401b801603941ea807700e204d200bc2f705ea14ac00b8043070e46ea00bc52b0162479200ac6a105ee35040a74013802603b402a809d015a052c03982711e66185c0688adb019d004e074833901cd001621c801d00360054002846d009e04140a94005803a006c21c843b000a010c0c491f7082a106400940058ce219ec33e801b0c36025c93e80810906391c00280170512008c2aa8304802f19f433880810036005c03e81a502a607bc59e855500d100760c480970876030420a8419002a007406a85f90c9a27cc2368469007608041b981bd01c606fa00ec419082a10e400a801300420c548a881a502a6000c0278b168027025c0c480c1002611b4235846906e6038c00e82d303c606b200ec01d01b633e465b8cef1a16342467a80d90752074c38e40db974e45446688ce119d632f466f8cc50932036c1d481d31ea1013e0d9816308760f340a885fd144d001e003804e8067001c019402d800e00b201fc007007d0036003800c802f001c00b40ed800e03b2079c00707bd03be00382a2815b001c05640eb800e0602074c00702b5039e003850a8147001c0514031800e00c2072c00702c1038600385b2812f001c04b40dd800e2cd206bc0070781035600392bc81a7001c1da40d1800e291a067c007139d032e0038a108193001c1a840c7800e279a061c00714c102fe003836e817b001c10440bb800e051a05cc00706cd02de00383648157001c1ae409f800e0d6204cc00714ad025600389de811f34446788ce8810f04644e8408598d61544634405580aa0002041cd41107a053c0a9407b9f76002a03bc51b0a2a0e0a039d0251d523b9a037c5f10a36161a034c1731b5d019e02f831f072d01860fa83a500e20d3a02cc2a70f7e272202bc9d30efa25aa02acecb0465013e35a864504da21b42eb89ce809b1a44693404181260a1a016c14706de198c01f84c900160ed431f80011ce20d742998f3b08861f243dc87e1093a3a4402d802c807f051c005803f00820dbc00c90870a42055c1ac847f1746411c32083750cae0ed406a85ef079203a2020c03f1ce2026201fc367028e002c1ae8f3b0f9e3ccc000803f00820bfc1ac4041a25e0334104403f80160d7479d87c90f72110c299836f0996198c24f92bd019e40fc1ac810719c900e67388000805b0d941c782b4801b002c1ae816101a1002e005800d000e0d7a006c001009a001c005800d05fa00b459b89c70072058443a803e80730004158800c805b00040168007001600341588a7902c2110c01c88151e0a1f7c2e785d9040e2a14334839b007f0bfc503402d805a00041f0800c8073001c005809d1fce1b3401c8a06801b00340004037800e015a006c00700162a2404e800d067200dc01680f307d2281a01bc00b000e003401b927114f100de003809d0546002c19c851710ea00da006c007001600344e3403980da29fa006c007001606340068a79027600e4289850c8073001c0058a89005a0274151815510361f8471a8037865e281a006c00700162a240c6802d099618f447388eb013a145c29983e7040e1f544058a8500821582005c02b00720cec005802d00aa013c00682f309aa0c0a006c037007200fc149804f00aa002c0168059001a27f202cc64b08a61b0444e84d50a4205340d0404f807e002c016803900b20dac01b809d02d63ccc96c88270e1e1b34027881280b300dc01c829313fe02740b586cd1e664b6c40a4055806e00e401f829300b20154500806104a227fa030c0550072002c016867d006e00fc149805f2062209c3878657012a017c32f8037052e00bc8b883cf04d60dfa02ac2770cb600dc01c803f0526002c01686e100aa0efc08382a5257a40c45f58b3100c2209c3878cf11696045c16287191ff23f7c18e85132071018608c85e480b3002c01680590a92000202cc00b015200b202ac3bf257a30e201fc0550a62002c0168039006e1b8429a8001015200fc7778827053e49c44fe8057865e08ba02ac531001600b40e18000807f49c4539400b8a6e00fc17f803f006e) (ReplayFast.packedGroup 6 0x3c413882c8033000c06a908f000e00e400285ed1492037401082931425005600180d50072002432689f309ba137c0028055035248c2003c00301aa00e400480050392001c02a4011a5ae3c9c4e487e3151d003601c80050006035419d87e301ce4a22003c6550069001600180d5001a00940058039015a08540008005000e00f40684007801a0854001851b007200242f88007001a0bfc94080cb10da033a003c003001a146c04e9025042a00e4004881b0be21934217843b0872014c4f984c900ca007c00682ff019a001c06540058002000c1f080d48007000c29080150022000c00283e300320a140a280eb019237e200ac02900050016289851b00f5000e0ea8015000200ac0018011013a00ec06681c9000a275452682cf10290056000802b0022027400180ad0a2e07540cc802f1e56030c02f80cd225e031a002c09d157e0122001c02b0002004400a891f001618f479180051ce202b430185a510361f84001836104be1a1200ac67f000a008c05180ef0022350412d821304c2099c18d80ad0a2e40e44108713000200dc021804f08720be401990cb002a231c84d80cb05d2009a01bc0050046028c008867f01de084c18d80ad0a2e40e44108713102a3c14130825b022200dc21a800b1e7600fc013854900a100de08880050046028c008867f01de084c18d80ad0a2e40e4410871310361f84130825b0c7a00cc2d28e91006e00fe172812905d2032a01bc689004e13241634027819e0b2c06840238cfe00dc0084015813a145c81c881b0fc218f410a8e9100161694959400580220274008863d0cfe008c959800b1e4620743d385f10a36005429880ef000a30cc2ab8027010a0ff410c83d10389009e008863d00464acc0058f2310361f8400a851b000a155434e85310366197c0788537004e04940a94027814200040b48e3306ae023c0ba8df8800b004431e867f00464acc0058f2310361f8400a85350a6203bc0ae816302ca155434e8005009a178c672808905d216e2002c67f01de05940b180150a6203c40008537000a021c0234005802218f433f80232566002c791881b0fc2197c00a800101de14d40ae81630aaa155c29880f1010e00146928ce3011238cc2dc4023802a14c433f80ef0cbe00442d28023001615540374023923e10d462b92910262101a00ac65f002200542e585f10dc6002c4148827256610d43f0870f0b4a40e45718513099208aa00ac011002a18f41f8881b0fc2169403f88151c5e0d5c818401580020044765918b0be6005405280110c7a0fc440a8e2f25b9005600892570c7a0fc440a8e2f20623b2c0354011807200340228015004600042a4804b00760f943e68011004a0562008c039008a005401180010a92012c006802700760f943e6855b0a62132426584cf004a015c0058011177a13b420b841b088e37ac0bc8c9c8047000400a8045099200e4006803f0046012c2258068804714d41708e1b086a008a01fc015008a132401380390a56025c00580690096016c01f80570529016e006803b07fd012e1c084cb0721005602284c9002a1abc41e83130c01005602284c90ce2005496540458002009c01c800d007e012c022820f02320634054805b0a6a0d1c1c183b106fa0c7c3b4405b9a8200341e28e170dd220a441387e11ca6018c02e834500be0c1402d81250136013c0d8815280bb00342c6805c80c7136c041405d80ce0e5c3fd8370808b012c022803f004e00e400681f51bf6015e006834b068601841ca404b8072009c0228549007e00341c083e50f9a0d3c012800b09da1454308842910521f8471981d502b101160228049804a002a022c039001a14dc3338027007e0ffc1a386e710521f8471a81d5072100fe01c800d00770cdc02a80c51d79009e0318001004e033407640278072003401381f505fe04e437388271dc220a43f0882b0002018c012800b02b200ec79d806d020e09dc00682430c7e0bec748840306fa169417286191ff22d5c15b403b801a0e041ca83d300da033404892790749009e000811909120a240d7400985fe002405685bb0d4217ec01f8027001a02b428b809d00761b3c40a8e7f005602648978001012a48cc1a580b502ca21c201fc00d0a2e1a5c34f85fb0bf216941db8f7706ea067401f8105029e00fc07f80af00ea08940b181d1089e11f201fc483012e11fa004c2ff001100d60e481e7006a0152004c5a50bf616ec2da80090a6a171c01581e7007e0d144b5807106760eac00081ff07860aec2ba8ec3044602bc005816502be13b422081f0807f16d42d2869f0b761a34004802b03ce1a8406b803f0726022c29a8f2710563cc42c887f5071e00ac0f38001036a14d479388271dc2011430b826b1e5222f4948800a808b191c12e909b072900fe2d285351e4e20ac7988591104e394c60588290cca16ec34686a10b8e17ec19d803f008a40d4897831f04da04bc096820b1e820b2420240459e6216440da87f5071e19941d3809b0a32002c0598045063a2f1c000826b117a4a4201fc5a50a6a3c9c4158f310b2206d42fd800103fe49aa004c02b00120cdc19d8055014e01748d9838312d6060c11e856f063a08d2004c02b005a090c1be8347070617cc33292fd1dde419c323831f04da12543d485db0c2a209c7a0836901be1e64729857b06020234004402d807e)) (q (ReplayFast.packedGroup 3 0xc5c3028121043e010200ac50117c6104c20d85530039004e01c801100060354326800913e60c5c09b40118006035426e84df0992003c06681a50056001c0768039000a07d400180d5001248c4302800b003610bc2b087d3115a38bc4168380801f0cbc08380031ea60352006c38307fe0e52003c02b0072003c005851b013a409440a8e2f000e003400940078006003c005851b013a409440a8e2f0be2001c01c800501aa20b4777801101c2095c02c400f813a000c06a8017000603540028039000e423c29580150032007c00787e3004200b200fc5f70f7e28f403c8a48801f001c00180d50072002400280e91392) (q (ReplayFast.packedGroup 1 0x34008806107fe01c41d84011868e0ffc1a74009819a0044018802b000e03b4008800f007200140fa800301aa19340048fbb0036004c00a818513e6) (ReplayFast.packedGroup 0 0xc06a800107c200040158039000a001c0fa800f001214ac00580cd01da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31459 : (runProg 6 (evenMask 217) (s31459,get4 s31459 0) p31459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h78 h86 h91 h96 h103 h106 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5358,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1961,Z6634,Z1961,Z1961⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z7826 u64 64),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4230,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5699,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2185 106),Z6946,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3072⟩,⟨⟨(R u106 Z476 106),Z4626,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1469,Z6078,Z1469,Z1469⟩,⟨Z2332,Z7254,Z2332,Z2332⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z749,(R Z5023 u15 15),Z749,Z749⟩,⟨(R u106 Z1740 106),Z6406,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2607 u118 118),(R Z7651 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1119 86),Z5407,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2018 103),Z6678,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u121 Z2933 121)⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨Z1314,Z5810,Z1314,Z1314⟩,⟨Z2213,(R Z7021 u64 64),Z2213,Z2213⟩,Z3096⟩,⟨⟨(R u68 Z581 68),Z4688,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1504 32),Z6146,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7361 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3359⟩,⟨⟨(R Z885 u22 22),(R Z5055 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1805,Z6470,Z1805,Z1805⟩,⟨Z2663,Z7701,Z2663,Z2663⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4056 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,Z5554,Z1157,Z1157⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,(R u57 Z2950 57)⟩,⟨⟨(R u103 Z322 103),Z4412,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u91 Z1370 91),Z5862,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2238,Z7085,Z2238,Z2238⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z633 78),(R Z4923 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1590 91),Z6218,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2441 103),Z7531,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3418⟩,⟨⟨(R u91 Z948 91),Z5250,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1853 68),Z6524,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2706,(R Z7747 u64 64),Z2706,Z2706⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4115 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5585,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R u106 Z2166 106),Z6870,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),Z6006,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2293 u112 112),(R Z7157 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3211⟩,⟨⟨(R u78 Z696 78),(R Z4951 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6290 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7604 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3498⟩,⟨⟨(R u4 Z990 4),Z5305,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6570,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7768 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),Z5382,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1973 u118 118),(R Z6650 u64 64),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2914 57),Z7834,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4246,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5706,Z1288,Z1288⟩,⟨Z2189,(R Z6958 u64 64),Z2189,Z2189⟩,(R Z3077 u64 64)⟩,⟨⟨Z493,Z4642,Z493,Z493⟩,⟨Z1473,Z6094,Z1473,Z1473⟩,⟨Z2342,(R Z7271 u64 64),Z2342,Z2342⟩,Z3323⟩,⟨⟨(R Z753 u80 80),(R Z5028 u15 15),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u106 Z1752 106),Z6422,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2611 u118 118),(R Z7672 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5415,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z6688 u64 64),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u86 Z257 86),Z4310,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1325,Z5823,Z1325,Z1325⟩,⟨Z2221,Z7027,Z2221,Z2221⟩,Z3100⟩,⟨⟨(R Z595 u80 80),Z4702,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u78 Z1532 78),Z6158,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 Z2391 106),(R Z7394 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3376⟩,⟨⟨(R u86 Z897 86),Z5200,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z7718,Z2680,Z2680⟩,Z3677⟩⟩,⟨⟨⟨Z88,(R Z4066 u15 15),Z88,Z88⟩,⟨Z1163,Z5560,Z1163,Z1163⟩,⟨(R u57 Z2102 57),Z6797,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z361 68),Z4420,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1375 91),Z5872,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z7118,Z2242,Z2242⟩,Z3176⟩,⟨⟨Z638,(R Z4932 u15 15),Z638,Z638⟩,⟨Z1595,(R Z6230 u64 64),Z1595,Z1595⟩,⟨(R u103 Z2445 103),(R Z7545 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3425⟩,⟨⟨(R u91 Z961 91),Z5277,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1860 68),Z6534,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,(R Z7753 u64 64),Z2716,Z2716⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4119 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z5675,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u106 Z2173 106),(R Z6880 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z428 65),Z4510,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),Z6018,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2310,(R Z7169 u64 64),Z2310,Z2310⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4973 u15 15),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u1 Z1674 1),Z6358,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7626 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3536⟩,⟨⟨(R u68 Z1006 68),Z5312,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),(R Z6598 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z7778,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1103 86),Z5389,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2004 103),Z6658,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2921 57),(R Z7841 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4258,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,Z5793,Z1299,Z1299⟩,⟨Z2196,Z6989,Z2196,Z2196⟩,Z3085⟩,⟨⟨(R u91 Z525 91),Z4647,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1487,(R Z6100 u64 64),Z1487,Z1487⟩,⟨Z2347,(R Z7289 u64 64),Z2347,Z2347⟩,Z3337⟩,⟨⟨Z811,(R Z5034 u15 15),Z811,Z811⟩,⟨(R Z1787 u39 39),Z6442,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2635,Z7682,Z2635,Z2635⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z5524,Z1141,Z1141⟩,⟨(R u48 Z2041 48),(R Z6698 u64 64),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z269 78),Z4386,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1335,Z5830,Z1335,Z1335⟩,⟨Z2226,(R Z7035 u64 64),Z2226,Z2226⟩,Z3104⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4722,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 Z1544 86),(R Z6168 u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2401,Z7506,Z2401,Z2401⟩,Z3384⟩,⟨⟨(R u86 Z908 86),Z5226,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1831 4),Z6498,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2693 120),Z7728,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4092 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1177 u119 119),Z5565,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6833,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z373 68),Z4484,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1384 91),Z5962,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7127 u64 64),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R Z3182 u64 64)⟩,⟨⟨Z651,(R Z4938 u15 15),Z651,Z651⟩,⟨(R Z1603 u96 96),Z6266,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 (R u16 Z2458 16) 48),Z7567,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3441⟩,⟨⟨(R u4 Z976 4),Z5286,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6548,Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R Z7758 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4198,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1245 57),Z5681,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2177 106),(R Z6900 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z440,Z4598,Z440,Z440⟩,⟨(R u91 Z1423 91),(R Z6028 u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2320,Z7222,Z2320,Z2320⟩,Z3247⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4978 u15 15),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u65 Z1703 65),Z6374,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z7632 u64 64),Z2560,Z2560⟩,Z3547⟩,⟨⟨(R u68 Z1013 68),Z5334,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z6610,Z1931,Z1931⟩,⟨(R u53 Z2761 53),(R Z7786 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1110 86),Z5395,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2010 103),Z6666,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2929 57),(R Z7848 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4280,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,Z5805,Z1305,Z1305⟩,⟨Z2207,(R Z7000 u64 64),Z2207,Z2207⟩,Z3090⟩,⟨⟨(R u91 Z538 91),Z4682,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1498,Z6126,Z1498,Z1498⟩,⟨Z2356,Z7337,Z2356,Z2356⟩,Z3352⟩,⟨⟨(R u65 Z845 65),(R Z5046 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1796 103),Z6454,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2659,Z7693,Z2659,Z2659⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3970,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,Z5530,Z1151,Z1151⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6708 u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z304 u8 8) u39 39),Z4400,(R (R Z304 u8 8) u39 39),(R (R Z304 u8 8) u39 39)⟩,⟨Z1339,Z5837,Z1339,Z1339⟩,⟨Z2233,Z7060,Z2233,Z2233⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z628 78),Z4728,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1555 32),Z6206,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z7520,Z2413,Z2413⟩,Z3412⟩,⟨⟨Z930,Z5232,Z930,Z930⟩,⟨(R u4 Z1837 4),Z6512,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2699 120),Z7736,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4104 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1181 u119 119),Z5578,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u121 Z2126 121),(R Z6847 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z392 1),Z4496,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),Z5982,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z7137,Z2276,Z2276⟩,(R Z3205 u118 118)⟩,⟨⟨(R u78 Z686 78),(R Z4946 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6278,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u48 Z2465 48),Z7586,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3488⟩,⟨⟨(R u4 Z984 4),Z5291,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6562,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2731 53),Z7763,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4218,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),Z5686,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2181 106),(R Z6916 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z469,Z4614,Z469,Z469⟩,⟨Z1436,Z6058,Z1436,Z1436⟩,⟨Z2325,(R Z7247 u64 64),Z2325,Z2325⟩,Z3291⟩,⟨⟨Z745,(R Z4999 u15 15),Z745,Z745⟩,⟨(R Z1734 u42 42),Z6394,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2581,Z7641,Z2581,Z2581⟩,Z3570⟩,⟨⟨(R u53 Z1038 53),Z5339,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z6622,Z1942,Z1942⟩,⟨(R u120 Z2902 120),(R Z7793 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5360,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1963,Z6638,Z1963,Z1963⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z7829 u64 64),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u68 Z174 68),Z4234,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5700,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2186 106),Z6948,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z478 78),Z4628,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1470,Z6082,Z1470,Z1470⟩,⟨Z2334,(R Z7256 u64 64),Z2334,Z2334⟩,Z3317⟩,⟨⟨Z750,(R Z5024 u15 15),Z750,Z750⟩,⟨(R u106 Z1743 106),Z6410,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2608 u118 118),Z7656,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5409,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u103 Z2021 103),Z6680,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z249 u8 8) u14 14) u22 22),Z4303,(R (R (R Z249 u8 8) u14 14) u22 22),(R (R (R Z249 u8 8) u14 14) u22 22)⟩,⟨Z1315,Z5814,Z1315,Z1315⟩,⟨Z2215,Z7022,Z2215,Z2215⟩,Z3097⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1507,Z6148,Z1507,Z1507⟩,⟨Z2382,(R Z7369 u64 64),Z2382,Z2382⟩,Z3372⟩,⟨⟨(R Z887 u22 22),(R Z5056 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 Z1808 103),Z6474,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2665 u119 119),(R Z7704 u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4058 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,Z5556,Z1158,Z1158⟩,⟨(R u57 Z2095 57),Z6746,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u103 Z323 103),Z4414,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u91 Z1372 91),Z5866,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2239,Z7102,Z2239,Z2239⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z634 78),(R Z4925 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1591 91),Z6222,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u103 Z2442 103),Z7533,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3420⟩,⟨⟨(R u91 Z952 91),Z5255,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),Z6526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2707,Z7749,Z2707,Z2707⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R Z4116 u15 15),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u120 Z1215 120),Z5586,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2167 106),(R Z6873 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z418 65),Z4507,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),Z6008,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,(R Z7162 u64 64),Z2295,Z2295⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z697 78),(R Z4967 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6292 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2507,Z7618,Z2507,Z2507⟩,Z3500⟩,⟨⟨(R u68 Z999 68),Z5306,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6588,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2748 117),Z7770,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1065 117),Z5384,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1974 u118 118),(R Z6652 u64 64),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2917 57),(R Z7836 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4248,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1290,Z5707,Z1290,Z1290⟩,⟨Z2191,(R Z6970 u64 64),Z2191,Z2191⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z4644,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1474,(R Z6097 u64 64),Z1474,Z1474⟩,⟨Z2344,(R Z7277 u64 64),Z2344,Z2344⟩,Z3325⟩,⟨⟨(R Z754 u80 80),(R Z5030 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 Z1755 106),Z6426,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,(R Z7677 u64 64),Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5416,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R (R u103 Z2028 103) u119 119),Z6690,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4312,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1326,Z5825,Z1326,Z1326⟩,⟨Z2222,(R Z7030 u64 64),Z2222,Z2222⟩,Z3101⟩,⟨⟨Z599,Z4704,Z599,Z599⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6160,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7396 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3378⟩,⟨⟨Z899,Z5202,Z899,Z899⟩,⟨(R u4 Z1825 4),(R Z6490 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,Z7720,Z2681,Z2681⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1166,Z5561,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6805 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z366 68),Z4478,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1377 91),Z5946,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2248 48),Z7122,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3179 u64 64)⟩,⟨⟨Z639,(R Z4934 u15 15),Z639,Z639⟩,⟨(R u91 Z1596 91),(R Z6232 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2446,Z7562,Z2446,Z2446⟩,Z3427⟩,⟨⟨Z966,Z5282,Z966,Z966⟩,⟨(R u68 Z1862 68),Z6538,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z7754,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4120 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,Z5677,Z1235,Z1235⟩,⟨(R u106 Z2174 106),(R Z6882 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z430 65),Z4511,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1412 32),Z6020,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2316,(R Z7171 u64 64),Z2316,Z2316⟩,Z3237⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4974 u15 15),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u65 Z1689 65),Z6362,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7627,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩,⟨⟨(R u68 Z1008 68),Z5328,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z6600 u64 64),Z1924,Z1924⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R Z7781 u64 64),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1104 86),Z5391,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2005 103),Z6660,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2922 57),Z7843,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4260,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,Z5794,Z1300,Z1300⟩,⟨Z2198,Z6990,Z2198,Z2198⟩,Z3086⟩,⟨⟨(R u91 Z529 91),Z4648,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1495,Z6114,Z1495,Z1495⟩,⟨Z2348,(R Z7291 u64 64),Z2348,Z2348⟩,Z3339⟩,⟨⟨(R u1 Z814 1),(R Z5035 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),(R Z6446 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2639,(R Z7684 u64 64),Z2639,Z2639⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z5526,Z1146,Z1146⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6700 u64 64),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4388,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1336,Z5831,Z1336,Z1336⟩,⟨Z2228,(R Z7036 u64 64),Z2228,Z2228⟩,Z3105⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4724,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),Z6170,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2402 48),Z7510,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3385⟩,⟨⟨Z914,Z5227,Z914,Z914⟩,⟨(R u4 Z1833 4),Z6502,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,(R Z7731 u64 64),Z2694,Z2694⟩,Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4098 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1178 u119 119),Z5572,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u121 Z2121 121),Z6837,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z379 68),Z4490,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1385 91),Z5966,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2270 106),Z7129,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3183⟩,⟨⟨(R u78 Z683 78),(R Z4940 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1608 32),Z6270,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2459 48),Z7576,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3443⟩,⟨⟨(R u4 Z978 4),Z5287,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6550,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z7759,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4200,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1253 57),Z5682,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2178 106),Z6905,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z4600,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u91 Z1424 91),Z6030,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2321,Z7223,Z2321,Z2321⟩,(R Z3258 u119 119)⟩,⟨⟨Z742,(R Z4993 u15 15),Z742,Z742⟩,⟨Z1706,Z6378,Z1706,Z1706⟩,⟨Z2576,Z7638,Z2576,Z2576⟩,Z3550⟩,⟨⟨(R u68 Z1015 68),Z5335,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1935,Z6614,Z1935,Z1935⟩,⟨(R u53 Z2817 53),Z7787,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1113 86),Z5396,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2012 103),(R Z6670 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2930 121),(R Z7850 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4284,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,Z5806,Z1310,Z1310⟩,⟨Z2209,Z7005,Z2209,Z2209⟩,Z3091⟩,⟨⟨Z541,Z4683,Z541,Z541⟩,⟨Z1499,Z6130,Z1499,Z1499⟩,⟨(R u48 Z2362 48),(R Z7342 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3353⟩,⟨⟨Z859,(R Z5049 u15 15),Z859,Z859⟩,⟨(R u103 Z1797 103),Z6458,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2660 u119 119),Z7694,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4053 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,Z5531,Z1153,Z1153⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6710 u64 64),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,Z2946⟩,⟨⟨(R (R (R Z306 u8 8) u15 15) u39 39),Z4402,(R (R (R Z306 u8 8) u15 15) u39 39),(R (R (R Z306 u8 8) u15 15) u39 39)⟩,⟨Z1340,Z5854,Z1340,Z1340⟩,⟨Z2235,Z7066,Z2235,Z2235⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z629 78),Z4730,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1557 32),Z6210,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2438 103),Z7522,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3413⟩,⟨⟨(R Z938 u27 27),Z5233,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z6514,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2703 120),Z7737,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4112 u15 15),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1182,Z5579,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u1 Z398 1),Z4502,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),Z5986,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2278,(R Z7144 u64 64),Z2278,Z2278⟩,(R Z3206 u118 118)⟩,⟨⟨(R u78 Z687 78),(R Z4947 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1617 32),Z6282,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z7587 u64 64),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3489⟩,⟨⟨(R u4 Z986 4),Z5300,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6564,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z7764,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4220,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),Z5695,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),Z6920,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u106 Z470 106),Z4616,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1446 u96 96),Z6062,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2326,Z7250,Z2326,Z2326⟩,(R u120 Z3292 120)⟩,⟨⟨Z746,(R Z5000 u15 15),Z746,Z746⟩,⟨Z1735,(R Z6398 u64 64),Z1735,Z1735⟩,⟨Z2582,(R Z7642 u64 64),Z2582,Z2582⟩,Z3585⟩,⟨⟨(R u53 Z1041 53),Z5354,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1945,(R Z6626 u64 64),Z1945,Z1945⟩,⟨(R u120 Z2903 120),(R Z7795 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5361,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1968,Z6642,Z1968,Z1968⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),(R Z7831 u64 64),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩⟩,⟨⟨Z175,Z4242,Z175,Z175⟩,⟨(R u121 Z1279 121),Z5701,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2187 106),Z6951,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4632,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1471,Z6086,Z1471,Z1471⟩,⟨Z2336,Z7261,Z2336,Z2336⟩,Z3319⟩,⟨⟨Z751,(R Z5026 u15 15),Z751,Z751⟩,⟨(R u106 Z1746 106),Z6412,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2609 u118 118),(R Z7659 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5410,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R (R u103 Z2024 103) u119 119),Z6682,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z4306,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1316,Z5815,Z1316,Z1316⟩,⟨Z2219,Z7023,Z2219,Z2219⟩,Z3098⟩,⟨⟨(R u68 Z587 68),Z4692,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1513 32),Z6150,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u78 Z2383 78),(R Z7387 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3373⟩,⟨⟨Z888,Z5194,Z888,Z888⟩,⟨Z1815,Z6478,Z1815,Z1815⟩,⟨Z2666,Z7710,Z2666,Z2666⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4060 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,Z5557,Z1160,Z1160⟩,⟨(R u57 Z2097 57),(R Z6747 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u103 Z327 103),Z4416,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u91 Z1373 91),Z5867,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2240,(R Z7106 u64 64),Z2240,Z2240⟩,Z3158⟩,⟨⟨(R u78 Z635 78),(R Z4928 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1592 91),Z6224,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2443,Z7534,Z2443,Z2443⟩,Z3422⟩,⟨⟨(R u91 Z954 91),Z5256,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),(R Z6530 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2709 120),Z7750,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4117 u15 15),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u120 Z1218 120),Z5672,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2169 106),Z6874,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z424 65),Z4508,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z6010,Z1394,Z1394⟩,⟨Z2299,(R Z7166 u64 64),Z2299,Z2299⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z698 78),(R Z4970 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u1 Z1663 1),Z6350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7619,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3501⟩,⟨⟨(R u68 Z1002 68),Z5310,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6594,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),Z7771,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),Z5387,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u118 118),Z6654,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2918 57),Z7837,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4250,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1293,Z5790,Z1293,Z1293⟩,⟨Z2193,(R Z6981 u64 64),Z2193,Z2193⟩,Z3083⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4645,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1475,(R Z6098 u64 64),Z1475,Z1475⟩,⟨Z2345,(R Z7286 u64 64),Z2345,Z2345⟩,Z3327⟩,⟨⟨(R Z756 u80 80),(R Z5031 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1761,Z6430,Z1761,Z1761⟩,⟨Z2623,Z7678,Z2623,Z2623⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5417,Z1129,Z1129⟩,⟨(R (R u103 Z2029 103) u119 119),Z6692,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z263 78),Z4374,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1328,Z5826,Z1328,Z1328⟩,⟨Z2224,Z7031,Z2224,Z2224⟩,Z3102⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨(R u78 Z1536 78),Z6162,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7492,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3380⟩,⟨⟨(R u86 Z901 86),Z5206,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1827 4),(R Z6492 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2691 u56 56),Z7724,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4076 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1169,Z5563,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6828 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),Z5954,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2250,Z7123,Z2250,Z2250⟩,(R Z3180 u64 64)⟩,⟨⟨Z640,(R Z4935 u15 15),Z640,Z640⟩,⟨(R u91 Z1597 91),Z6242,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2447 103),(R Z7565 u64 64),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3428⟩,⟨⟨Z970,Z5283,Z970,Z970⟩,⟨(R u68 Z1863 68),Z6544,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z7755,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4190,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z5678,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2175 106),Z6896,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z431 65),Z4512,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1418 u12 12) u27 27),Z6022,(R (R Z1418 u12 12) u27 27),(R (R Z1418 u12 12) u27 27)⟩,⟨Z2318,(R Z7172 u64 64),Z2318,Z2318⟩,Z3243⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4976 u15 15),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u65 Z1692 65),Z6366,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7629 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩,⟨⟨(R u68 Z1010 68),Z5331,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,Z6602,Z1925,Z1925⟩,⟨(R u53 Z2758 53),Z7782,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1105 86),Z5392,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2007 103),Z6662,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2927 57),(R Z7845 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4266,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z5795,Z1302,Z1302⟩,⟨Z2200,(R Z6991 u64 64),Z2200,Z2200⟩,Z3088⟩,⟨⟨(R u91 Z531 91),Z4674,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1496,Z6118,Z1496,Z1496⟩,⟨(R u48 Z2350 48),(R Z7292 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3341⟩,⟨⟨(R u65 Z840 65),(R Z5044 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,(R Z6448 u64 64),Z1789,Z1789⟩,⟨Z2647,(R Z7686 u64 64),Z2647,Z2647⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3954,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5527,Z1148,Z1148⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6702,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u121 Z2943 121)⟩,⟨⟨Z281,Z4392,Z281,Z281⟩,⟨Z1337,Z5835,Z1337,Z1337⟩,⟨Z2230,Z7041,Z2230,Z2230⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z626 78),Z4726,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6194,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 Z2404 48),(R Z7511 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3386⟩,⟨⟨Z917,Z5229,Z917,Z917⟩,⟨(R u4 Z1834 4),Z6506,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2697 120),Z7733,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4100 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1179 u119 119),Z5575,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u121 Z2123 121),(R Z6838 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z387,Z4492,Z387,Z387⟩,⟨(R u91 Z1386 91),Z5974,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2271 106),Z7135,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3196⟩,⟨⟨(R u78 Z684 78),(R Z4943 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6272,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z7577 u64 64),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3445⟩,⟨⟨(R u4 Z980 4),Z5289,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),Z6558,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),Z7760,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4206,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1254 57),Z5684,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2179 106),Z6911,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4604,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1429 91),Z6034,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2322,(R Z7226 u64 64),Z2322,Z2322⟩,(R Z3259 u119 119)⟩,⟨⟨Z743,(R Z4994 u15 15),Z743,Z743⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨Z2579,Z7639,Z2579,Z2579⟩,Z3563⟩,⟨⟨(R u68 Z1016 68),Z5337,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z6618,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z7790 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1114 86),Z5405,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2014 103),(R Z6672 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2931 121),(R Z7851 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1311,Z5808,Z1311,Z1311⟩,⟨Z2210,(R Z7008 u64 64),Z2210,Z2210⟩,Z3093⟩,⟨⟨(R u68 Z574 68),Z4684,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,Z6138,Z1500,Z1500⟩,⟨(R u106 Z2379 106),(R Z7352 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3355⟩,⟨⟨Z864,(R Z5050 u15 15),Z864,Z864⟩,⟨(R u103 Z1802 103),Z6462,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2661 u119 119),(R Z7696 u64 64),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4054 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1154,Z5551,Z1154,Z1154⟩,⟨(R u120 Z2068 120),(R Z6712 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u103 Z316 103),Z4404,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u91 Z1368 91),Z5856,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2236,(R Z7067 u64 64),Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z631 78),Z4732,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1562 32),Z6212,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2439,Z7527,Z2439,Z2439⟩,Z3415⟩,⟨⟨(R Z941 u27 27),Z5234,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1848 68),Z6518,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2704 120),Z7739,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4113 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u56 56),Z5580,(R (R (R Z1205 u8 8) u22 22) u56 56),(R (R (R Z1205 u8 8) u22 22) u56 56)⟩,⟨(R u106 Z2163 106),Z6852,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z2999⟩,⟨⟨(R u1 Z401 1),Z4504,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1390 91),Z5998,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2282 106),Z7147,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u78 Z688 78),(R Z4949 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6284,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u48 (R u16 Z2469 16) 48),Z7593,(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,Z3493⟩,⟨⟨(R u4 Z987 4),Z5301,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),(R Z6566 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),(R Z7765 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4222,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),Z5696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2183 106),Z6926,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z472 78),Z4618,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨Z2328,Z7252,Z2328,Z2328⟩,(R u120 Z3295 120)⟩,⟨⟨Z747,(R Z5001 u15 15),Z747,Z747⟩,⟨(R Z1736 u42 42),(R Z6400 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,Z7648,Z2585,Z2585⟩,Z3586⟩,⟨⟨(R u53 Z1043 53),Z5355,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,(R Z6628 u64 64),Z1948,Z1948⟩,⟨(R u120 Z2904 120),(R Z7796 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1062 117),Z5362,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u118 118),Z6646,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),Z7833,(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z176 1),Z4243,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),Z5705,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2188 106),Z6956,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4640,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1472,Z6090,Z1472,Z1472⟩,⟨Z2339,(R Z7264 u64 64),Z2339,Z2339⟩,Z3321⟩,⟨⟨(R Z752 u80 80),(R Z5027 u15 15),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1749 106),Z6418,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,(R Z7666 u64 64),Z2610,Z2610⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5411,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6686 u64 64),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z254 u8 8) u14 14) u22 22),Z4308,(R (R (R Z254 u8 8) u14 14) u22 22),(R (R (R Z254 u8 8) u14 14) u22 22)⟩,⟨Z1317,Z5816,Z1317,Z1317⟩,⟨Z2220,(R Z7026 u64 64),Z2220,Z2220⟩,Z3099⟩,⟨⟨(R u68 Z592 68),Z4700,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1531 86),Z6154,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u78 Z2384 78),(R Z7391 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3375⟩,⟨⟨(R u86 Z895 86),Z5196,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z6482,Z1818,Z1818⟩,⟨Z2668,(R Z7717 u64 64),Z2668,Z2668⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4065 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,Z5558,Z1161,Z1161⟩,⟨(R u57 Z2100 57),(R Z6763 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2955 57)⟩,⟨⟨Z328,Z4418,Z328,Z328⟩,⟨(R u91 Z1374 91),Z5868,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2241,(R Z7117 u64 64),Z2241,Z2241⟩,Z3175⟩,⟨⟨Z637,(R Z4929 u15 15),Z637,Z637⟩,⟨Z1593,Z6226,Z1593,Z1593⟩,⟨(R u103 Z2444 103),(R Z7538 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3424⟩,⟨⟨(R u91 Z958 91),Z5257,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1859 68),(R Z6532 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2710 120),Z7751,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4118 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5674,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u106 Z2171 106),(R Z6877 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z427 65),Z4509,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),Z6014,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2308,Z7167,Z2308,Z2308⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4971 u15 15),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u1 Z1672 1),Z6354,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7623,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨(R u68 Z1004 68),Z5311,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R Z6597 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R Z7775 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),Z5388,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u118 118),Z6656,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2920 57),(R Z7839 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4252,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1296,Z5791,Z1296,Z1296⟩,⟨Z2194,Z6984,Z2194,Z2194⟩,Z3084⟩,⟨⟨(R u91 Z522 91),Z4646,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1476,(R Z6099 u64 64),Z1476,Z1476⟩,⟨Z2346,Z7287,Z2346,Z2346⟩,Z3331⟩,⟨⟨Z757,(R Z5033 u15 15),Z757,Z757⟩,⟨Z1765,Z6434,Z1765,Z1765⟩,⟨Z2634,(R Z7681 u64 64),Z2634,Z2634⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z5523,Z1135,Z1135⟩,⟨Z2030,Z6694,Z2030,Z2030⟩,(R u121 Z2940 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4376,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1331,Z5827,Z1331,Z1331⟩,⟨Z2225,(R Z7033 u64 64),Z2225,Z2225⟩,Z3103⟩,⟨⟨Z619,Z4708,Z619,Z619⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6166 u64 64),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u78 Z2394 78),Z7501,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3382⟩,⟨⟨(R u86 Z903 86),Z5223,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1828 4),Z6494,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u56 56),(R Z7726 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,Z5564,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6831,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z372 68),Z4482,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1381 91),Z5958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2259 48),Z7126,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3181 u64 64)⟩,⟨⟨Z644,(R Z4936 u15 15),Z644,Z644⟩,⟨(R u91 Z1598 91),Z6262,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2450 u112 112),(R Z7566 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3430⟩,⟨⟨(R u4 Z973 4),Z5284,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6546,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7756,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4192,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1244 57),Z5679,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2176 106),Z6898,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z436,Z4592,Z436,Z436⟩,⟨(R u91 Z1422 91),(R Z6026 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2319,(R Z7187 u64 64),Z2319,Z2319⟩,Z3244⟩,⟨⟨(R u78 Z703 78),(R Z4977 u15 15),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1700 65),Z6370,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7631 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩,⟨⟨(R u68 Z1012 68),Z5332,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1929,Z6606,Z1929,Z1929⟩,⟨(R u53 Z2759 53),Z7783,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1108 86),Z5394,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2008 103),Z6664,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2928 57),(R Z7847 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4268,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1303,Z5804,Z1303,Z1303⟩,⟨Z2204,Z6997,Z2204,Z2204⟩,Z3089⟩,⟨⟨(R u91 Z535 91),Z4676,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1497,Z6122,Z1497,Z1497⟩,⟨(R u48 Z2351 48),Z7307,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3351⟩,⟨⟨(R u65 Z843 65),(R Z5045 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1792 103),Z6450,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2649,(R Z7687 u64 64),Z2649,Z2649⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3967,Z35,Z35⟩,⟨Z1150,Z5529,Z1150,Z1150⟩,⟨(R u103 Z2060 103),(R Z6706 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z303 u8 8) u15 15) u39 39),Z4398,(R (R (R Z303 u8 8) u15 15) u39 39),(R (R (R Z303 u8 8) u15 15) u39 39)⟩,⟨Z1338,Z5836,Z1338,Z1338⟩,⟨Z2232,(R Z7052 u64 64),Z2232,Z2232⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z627 78),Z4727,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,⟨(R u48 Z2407 48),Z7518,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3390⟩,⟨⟨Z924,Z5230,Z924,Z924⟩,⟨(R u4 Z1836 4),Z6510,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2698 120),Z7735,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4102 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1180 u119 119),Z5576,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u121 Z2125 121),Z6842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),Z5978,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),(R Z7136 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3200⟩,⟨⟨(R u78 Z685 78),(R Z4944 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6274,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z7585,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3446⟩,⟨⟨(R u4 Z982 4),Z5290,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),Z6560,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),(R Z7762 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4208,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5685,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2180 106),Z6912,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),Z4612,(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨(R u91 Z1430 91),Z6050,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2323,(R Z7237 u64 64),Z2323,Z2323⟩,(R Z3263 u119 119)⟩,⟨⟨Z744,(R Z4996 u15 15),Z744,Z744⟩,⟨Z1724,Z6386,Z1724,Z1724⟩,⟨Z2580,Z7640,Z2580,Z2580⟩,Z3566⟩,⟨⟨Z1023,Z5338,Z1023,Z1023⟩,⟨Z1939,Z6620,Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7791,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1116 86),Z5406,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2016 103),Z6674,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2932 121),(R Z7852 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z225,Z4291,Z225,Z225⟩,⟨Z1313,Z5809,Z1313,Z1313⟩,⟨Z2212,(R Z7015 u64 64),Z2212,Z2212⟩,Z3095⟩,⟨⟨(R u68 Z580 68),Z4686,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1501 32),Z6142,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 Z2380 106),Z7358,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3357⟩,⟨⟨Z879,(R Z5054 u15 15),Z879,Z879⟩,⟨(R u103 Z1803 103),Z6466,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2662 u119 119),Z7697,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4055 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,Z5553,Z1155,Z1155⟩,⟨(R u120 Z2072 120),(R Z6730 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u103 Z317 103),Z4410,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u91 Z1369 91),Z5861,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2237,Z7084,Z2237,Z2237⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z632 78),(R Z4921 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,Z6214,Z1568,Z1568⟩,⟨Z2440,(R Z7530 u64 64),Z2440,Z2440⟩,Z3417⟩,⟨⟨(R u91 Z945 91),Z5249,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1851 68),Z6522,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2705 120),(R Z7740 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4114 u15 15),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1211 86),Z5584,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2164 106),(R Z6855 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z405 1),Z4505,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1391 91),Z6002,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2284 106),(R Z7151 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u78 Z695 78),(R Z4950 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6286,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z7596 u64 64),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3495⟩,⟨⟨(R u4 Z989 4),Z5302,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z6568 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R Z7767 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4224,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5697,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2184 106),(R Z6931 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3052⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4620,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1452,Z6074,Z1452,Z1452⟩,⟨Z2330,Z7253,Z2330,Z2330⟩,(R u120 Z3301 120)⟩,⟨⟨Z748,(R Z5021 u15 15),Z748,Z748⟩,⟨(R Z1738 u42 42),Z6402,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,Z7649,Z2602,Z2602⟩,Z3589⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z5357,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1949,Z6630,Z1949,Z1949⟩,⟨(R u120 Z2905 120),(R Z7814 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31459 ok31459)
