import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s24375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117019160351539302) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169870) (lf 102260219150394) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215052822) (lf 8191183115727181119514) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3547567)) (node (node (lf 1006739467) (lf 139650460008506) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136309) (lf 117656066375764) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 103365904662576) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 98966046916740) (lf 1116994970222805036) (lf 98966046916740) (lf 98966046916740)) (node (lf 104466222612656) (lf 122055186694156) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563297027211302) (lf 122060286967896) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506547)) (node (node (lf 15100813457) (lf 1144009971320258606) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 90169885884436) (lf 51132458639373) (lf 51132458639373)) (lf 8389566549) (lf 95666437537838))) (node (node (node (lf 1335435) (lf 16643981356) (lf 1335435) (lf 1335435)) (node (lf 1450159) (lf 1116994970223018042) (lf 1450159) (lf 1450159)) (node (lf 9076798002144061571270) (lf 103364830920736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077)) (node (node (lf 783705509597364358) (lf 13825441870) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638710399003) (lf 1144037459111149664) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862863) (lf 118759604551736) (lf 140202833862863) (lf 140202833862863)) (lf 3342673)) (node (node (lf 3825410069) (lf 1117019159478976556) (lf 3825410069) (lf 3825410069)) (node (lf 13222035588) (lf 7010456380421731205134) (lf 13222035588) (lf 13222035588)) (lf 16712016103) (lf 3506557)) (node (node (lf 98967322140804) (lf 1116991671688134708) (lf 98967322140804) (lf 98967322140804)) (node (lf 122609573945487) (lf 8117261029244364079126) (lf 122609573945487) (lf 122609573945487)) (lf 7986798647) (lf 927840488210939956))) (node (node (node (lf 188423) (lf 12080037940) (lf 188423) (lf 188423)) (node (lf 31339638464533) (lf 963883575726948428) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048106303450790821912) (lf 127554087092256) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522861)) (node (node (lf 9731956877) (lf 126458870415456) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504365) (lf 5534662810227242549260) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 127555966140476) (lf 53332287299617) (lf 53332287299617)) (lf 3342681)) (node (node (lf 12550627475) (lf 1144009971319881774) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 91268994875406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735119) (lf 12080685108)) (node (node (lf 3288670245) (lf 113254932774966) (lf 3288670245) (lf 3288670245)) (node (lf 15101206735) (lf 91269531746326) (lf 15101206735) (lf 15101206735)) (lf 136905775325369) (lf 126452763508790))) (node (node (node (lf 1187975) (lf 14362001462) (lf 1187975) (lf 1187975)) (node (lf 9002839869819446395028) (lf 113258019848270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087259) (lf 120957285662756) (lf 14967087259) (lf 14967087259)) (lf 3277113)) (node (node (lf 10403094675) (lf 927837185984806956) (lf 10403094675) (lf 10403094675)) (node (lf 8523341871) (lf 90169349013516) (lf 8523341871) (lf 8523341871)) (node (lf 8302034753247350751392) (lf 120959433146436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457383)) (node (node (lf 4228079631) (lf 8265069182209072152622) (lf 4228079631) (lf 4228079631)) (node (lf 14564270279) (lf 8191327224318187470862) (lf 14564270279) (lf 14564270279)) (lf 811059) (lf 15435874311)) (node (node (lf 3959791659) (lf 8322187318) (lf 3959791659) (lf 3959791659)) (node (lf 51133264076821) (lf 114359276273686) (lf 51133264076821) (lf 51133264076821)) (lf 1711436586065559612) (lf 113258758373454)))) (node (node (node (node (lf 155659) (lf 1144050653250650119) (lf 155659) (lf 155659)) (node (lf 97318524477583) (lf 102262903504954) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 104463939911706) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 10403045515) (lf 15033172044) (lf 10403045515) (lf 10403045515)) (node (lf 11511025036863824265240) (lf 136347495727188) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701903) (lf 108863462883376) (lf 69825498701903) (lf 69825498701903)) (lf 3457357)) (node (node (lf 84023517546404981246148614) (lf 8322121772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103366442483872) (lf 8191020979543525720078) (lf 103366442483872) (lf 103366442483872)) (lf 135255501365446) (lf 3408249)) (node (node (lf 11208532131) (lf 963869282075590708) (lf 11208532131) (lf 11208532131)) (node (lf 12249052440094493409292) (lf 101165002326036) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 7852433461) (lf 95666437783598))) (node (node (node (lf 1597603) (lf 11677384750) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 9150548933142830039098) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 107762877497376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 927837190347636870) (lf 819284) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550600218) (lf 855766399216762902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699579599) (lf 7969849227131725791292) (lf 140202699579599) (lf 140202699579599)) (lf 3473749)) (node (node (lf 5973155865) (lf 6862999539014284247086) (lf 5973155865) (lf 5973155865)) (node (lf 98530627489893313900199942) (lf 6125039686479826386958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712016073) (lf 3408255)) (node (node (lf 88858040197222780681601030) (lf 98964368818228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122059751022734) (lf 6789122477532624715798) (lf 122059751022734) (lf 122059751022734)) (lf 16712130775) (lf 98964972798004))) (node (node (node (lf 1237127) (lf 12080283700) (lf 1237127) (lf 1237127)) (node (lf 103916265447603) (lf 117653516222540) (lf 103916265447603) (lf 103916265447603)) (node (lf 136904298930391) (lf 91270471270436) (lf 136904298930391) (lf 136904298930391)) (lf 3522863)) (node (node (lf 10805715085) (lf 15435874404) (lf 10805715085) (lf 10805715085)) (node (lf 12685107381) (lf 8190993956846249820172) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738332016672) (lf 108864402407486) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408225)) (node (node (lf 2214813711) (lf 837765194913890350) (lf 2214813711) (lf 2214813711)) (node (lf 4899528773) (lf 101164599672846) (lf 4899528773) (lf 4899528773)) (lf 1908913) (lf 12483338298)) (node (node (lf 7046832169) (lf 6711509046) (lf 7046832169) (lf 7046832169)) (node (lf 15101206673) (lf 101165136543766) (lf 15101206673) (lf 15101206673)) (lf 136904835801273) (lf 102263507550266))) (node (node (node (lf 1187973) (lf 16643981366) (lf 1187973) (lf 1187973)) (node (lf 31339772796951) (lf 8486466157483194499150) (lf 31339772796951) (lf 31339772796951)) (node (lf 122060556353690) (lf 96768163708966) (lf 122060556353690) (lf 122060556353690)) (lf 3440955)) (node (node (lf 12013723795) (lf 837768490630152236) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866543) (lf 103363488743436) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013430876934635680) (lf 118760544075846) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3342697)) (node (node (lf 6375530511) (lf 963865983540953134) (lf 6375530511) (lf 6375530511)) (node (lf 15638012101) (lf 122055320911886) (lf 15638012101) (lf 15638012101)) (lf 2007251) (lf 1089660)) (node (node (lf 33538124898317) (lf 1117010363385823286) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632900) (lf 120956346138646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902529118) (lf 6711574535)))) (node (node (node (node (lf 1204357) (lf 12482723884) (lf 1204357) (lf 1204357)) (node (lf 96768768655502) (lf 8265069188806141919290) (lf 96768768655502) (lf 96768768655502)) (node (lf 135804250415303) (lf 90170691190816) (lf 135804250415303) (lf 135804250415303)) (lf 3195149)) (node (node (lf 79174300680324) (lf 1015884) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416622761) (lf 1008923970986836054) (lf 12416622761) (lf 12416622761)) (node (lf 6376054863) (lf 122057602613296) (lf 6376054863) (lf 6376054863)) (lf 3440975)) (node (node (lf 117657945956486) (lf 1035941170838618156) (lf 117657945956486) (lf 117657945956486)) (node (lf 14161600707) (lf 6493929531958414721038) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 3506553)) (node (node (lf 1351717) (lf 7896044232040197341236) (lf 1351717) (lf 1351717)) (node (lf 61029271347279) (lf 107762072190996) (lf 61029271347279) (lf 61029271347279)) (lf 8523817079) (lf 1035923580733145134))) (node (node (node (lf 303109) (lf 11677630510) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 8486511182484352008250) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 8191291205416773091360) (lf 66526426882133) (lf 66526426882133)) (lf 3522847)) (node (node (lf 3288473615) (lf 17046683732) (lf 3288473615) (lf 3288473615)) (node (lf 103916399648923) (lf 10738229280) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051153) (lf 8117459208518689669180) (lf 53332690051153) (lf 53332690051153)) (lf 3424599)) (node (node (lf 14563877015) (lf 95662612332590) (lf 14563877015) (lf 14563877015)) (node (lf 127007486189767) (lf 7231844330904412749838) (lf 127007486189767) (lf 127007486189767)) (lf 909387) (lf 3539327)) (node (node (lf 1035920284480454790) (lf 927843783054671926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412365) (lf 7969714098252183502870) (lf 53331750412365) (lf 53331750412365)) (lf 1144050661371723990) (lf 102263641554998))) (node (node (node (lf 335879) (lf 126455917625396) (lf 335879) (lf 335879)) (node (lf 134702859493557) (lf 117656066375756) (lf 134702859493557) (lf 134702859493557)) (node (lf 136904298930377) (lf 101166076067876) (lf 136904298930377) (lf 136904298930377)) (lf 3424565)) (node (node (lf 14027071633) (lf 136354877866086) (lf 14027071633) (lf 14027071633)) (node (lf 4228341815) (lf 8117243009348296425484) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 120959030493246) (lf 123710025179345) (lf 123710025179345)) (lf 3391845)) (node (node (lf 4228128791) (lf 95663149383726) (lf 4228128791) (lf 4228128791)) (node (lf 5436416069) (lf 7305766415188206534670) (lf 5436416069) (lf 5436416069)) (lf 974965) (lf 13825064967)) (node (node (lf 12416524455) (lf 963883575726948406) (lf 12416524455) (lf 12416524455)) (node (lf 5704933395) (lf 7969849206241004863510) (lf 5704933395) (lf 5704933395)) (lf 1121531562716496056) (lf 1116994971095728186))) (node (node (node (lf 1253521) (lf 113262180548666) (lf 1253521) (lf 1253521)) (node (lf 34638307680295) (lf 8486511193479468286030) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810525) (lf 8191210143922015158310) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 1220629) (lf 963869282075574316) (lf 1220629) (lf 1220629)) (node (lf 12819341473) (lf 107761535320076) (lf 12819341473) (lf 12819341473)) (node (lf 13134604255219359170628) (lf 8117540284307098763344) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506539)) (node (node (lf 10551960982613844508686) (lf 8265105211006091182126) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5302231115) (lf 7010438369321756573716) (lf 5302231115) (lf 5302231115)) (lf 1728691) (lf 17046683655)) (node (node (lf 33538124849165) (lf 1144037459110920246) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775721043) (lf 7010483408616565243930) (lf 52232775721043) (lf 52232775721043)) (lf 115457101795695841518534718) (lf 8322187271)))) (node (node (node (node (lf 1204359) (lf 14362001452) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 9371873833230728282170) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 101165807632416) (lf 118211661586583) (lf 118211661586583)) (lf 3326221)) (node (node (lf 5301985295) (lf 123159127523406) (lf 5301985295) (lf 5301985295)) (node (lf 16711622825) (lf 1117010363654537302) (lf 16711622825) (lf 16711622825)) (node (lf 15101321423) (lf 104465953177656) (lf 15101321423) (lf 15101321423)) (lf 3211601)) (node (node (lf 2214797335) (lf 136347495596076) (lf 2214797335) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 8117243010447808053262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500738633) (lf 3391869)) (node (node (lf 88255274414891845003001860) (lf 8265069185507607035956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465358) (lf 5903651740395191353366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800679) (lf 1144009971790233646))) (node (node (node (lf 1351813) (lf 126455514972206) (lf 1351813) (lf 1351813)) (node (lf 837768498751226002) (lf 1144016568390025274) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769429) (lf 118757993938976) (lf 66526963769429) (lf 66526963769429)) (lf 3260709)) (node (node (lf 5435957261) (lf 136353804124246) (lf 5435957261) (lf 5435957261)) (node (lf 104466222637210) (lf 13959454800) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332689952801) (lf 118759872987196) (lf 53332689952801) (lf 53332689952801)) (lf 3178841)) (node (node (lf 12416458905) (lf 1008901980485500974) (lf 12416458905) (lf 12416458905)) (node (lf 127008023044291) (lf 87970459942926) (lf 127008023044291) (lf 127008023044291)) (lf 13355992208999971373098) (lf 1089580)) (node (node (lf 2751782949) (lf 102261292744758) (lf 2751782949) (lf 2751782949)) (node (lf 12396644407632502259728) (lf 6125057705276382412822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13872496543863466164280) (lf 8926167094))) (node (node (node (lf 335897) (lf 12482723894) (lf 335897) (lf 335897)) (node (lf 134702322458773) (lf 1144040757645852748) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867454570648) (lf 8191210142822503530532) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3522871)) (node (node (lf 1543675923) (lf 139654620758136) (lf 1543675923) (lf 1543675923)) (node (lf 8523341883) (lf 7674566187574735667212) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961569) (lf 114362363281476) (lf 123709890961569) (lf 123709890961569)) (lf 3539301)) (node (node (lf 6375858209) (lf 1035923578652557358) (lf 6375858209) (lf 6375858209)) (node (lf 7047094345) (lf 8191237152325639897102) (lf 7047094345) (lf 7047094345)) (lf 974947) (lf 14362402902)) (node (node (lf 15637749925) (lf 1144027563506122806) (lf 15637749925) (lf 15637749925)) (node (lf 48933972369477) (lf 7969885235038023893014) (lf 48933972369477) (lf 48933972369477)) (lf 1007675) (lf 1117005966212005966))) (node (node (node (lf 1646745) (lf 12483067962) (lf 1646745) (lf 1646745)) (node (lf 93696104730989123407855638) (lf 1035941172315209806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556749) (lf 120957419880486) (lf 68725718556749) (lf 68725718556749)) (lf 3227973)) (node (node (lf 10182981059645284720644) (lf 113254932594732) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685090993) (lf 114358605185036) (lf 12685090993) (lf 12685090993)) (node (lf 57731273252903) (lf 120960238452816) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 6509830169) (lf 1008901982364893230) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 6789122476433113088020) (lf 51132458688525) (lf 51132458688525)) (lf 8121131109) (lf 102263507337260)) (node (node (lf 26941189316623) (lf 126452159529014) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 87971265249306) (lf 52232641372183) (lf 52232641372183)) (lf 17114579134) (lf 117656066375687))))) (node (node (node (node (node (lf 90119) (lf 1117019160485757030) (lf 90119) (lf 90119)) (node (lf 91277957943850287122137102) (lf 963872580610654266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038389123694614) (lf 101165404979226) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3383707)) (node (node (lf 1812045835) (lf 13825065036) (lf 1812045835) (lf 1812045835)) (node (lf 66524279136297) (lf 123152013983828) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690001999) (lf 8191210149419573297200) (lf 53332690001999) (lf 53332690001999)) (lf 3342663)) (node (node (lf 98966248267908) (lf 102262903357484) (lf 98966248267908) (lf 98966248267908)) (node (lf 104466222612640) (lf 5534689832924518449166) (lf 104466222612640) (lf 104466222612640)) (node (lf 135805324288199) (lf 122060555403356) (lf 135805324288199) (lf 135805324288199)) (lf 3539315)) (node (node (lf 123156108083344) (lf 1035923580129165358) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249052440094493458500) (lf 91269397528596) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8389566517) (lf 837765197128482862))) (node (node (node (lf 1597579) (lf 1015852) (lf 1597579) (lf 1597579)) (node (lf 1450153) (lf 102262903570490) (lf 1450153) (lf 1450153)) (node (lf 8191327264458147414166) (lf 8191210140623480274976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293461)) (node (node (lf 927820697673220230) (lf 139651802185806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33539064487979) (lf 126452159529060) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967038159) (lf 120958627840056) (lf 14967038159) (lf 14967038159)) (lf 3375445)) (node (node (lf 5972893717) (lf 126452159529004) (lf 5972893717) (lf 5972893717)) (node (lf 13423386756) (lf 7231817309306648477710) (lf 13423386756) (lf 13423386756)) (lf 15638257865) (lf 3539325)) (node (node (lf 1368103) (lf 98964368687156) (lf 1368103) (lf 1368103)) (node (lf 122609439662223) (lf 8191048005539336503318) (lf 122609439662223) (lf 122609439662223)) (lf 7986667575) (lf 98964972666932))) (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (node (lf 33538661720085) (lf 1035941170838618188) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 6936723459416915230756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3408175)) (node (node (lf 10805715087) (lf 136354475212896) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860085) (lf 5903597691702104670220) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600517712) (lf 7674737351848366751806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342685)) (node (node (lf 12550627467) (lf 7600896323561772761134) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489772093574) (lf 8191147080333092323342) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735087) (lf 12080701492)) (node (node (lf 3825541157) (lf 5637767222) (lf 3825541157) (lf 3825541157)) (node (lf 123709085573265) (lf 96767089967126) (lf 123709085573265) (lf 123709085573265)) (lf 136905641238745) (lf 136348368306230))) (node (node (node (lf 1253511) (lf 15033172022) (lf 1253511) (lf 1253511)) (node (lf 9002857884217955877012) (lf 1144027563506171982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832787611) (lf 122056797306916) (lf 14832787611) (lf 14832787611)) (lf 3309881)) (node (node (lf 12013707411) (lf 1116988373152940076) (lf 12013707411) (lf 12013707411)) (node (lf 12819325103) (lf 8560036924712169029644) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714764448) (lf 122058944790596) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506535)) (node (node (lf 6375563279) (lf 927837187461464110) (lf 6375563279) (lf 6375563279)) (node (lf 15638012103) (lf 118756785979406) (lf 15638012103) (lf 15638012103)) (lf 679987) (lf 15436144742)) (node (node (lf 3959808043) (lf 1008923970718318646) (lf 3959808043) (lf 3959808043)) (node (lf 48933972254741) (lf 8117540252421261557782) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050675216444) (lf 117656670355540)))) (node (node (node (node (lf 286731) (lf 11677319212) (lf 286731) (lf 286731)) (node (lf 105015240155279) (lf 1144016568389828666) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881991) (lf 118757591285786) (lf 122610110881991) (lf 122610110881991)) (lf 3260681)) (node (node (lf 1155085) (lf 819276) (lf 1155085) (lf 1155085)) (node (lf 94300641405253634983526424) (lf 8322318420) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338127) (lf 114361021104176) (lf 6510338127) (lf 6510338127)) (lf 3490125)) (node (node (lf 83573018345606) (lf 113255335444524) (lf 83573018345606) (lf 83573018345606)) (node (lf 1597507) (lf 81373390077966) (lf 1597507) (lf 1597507)) (lf 135255501365414) (lf 3424633)) (node (node (lf 12013838499) (lf 1116991671687888948) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 103364025614356) (lf 1695823) (lf 1695823)) (lf 16712114357) (lf 95666572001326))) (node (node (node (lf 7158066364012550996100) (lf 102266258800686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 963872583160873018) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 108862389141536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463)) (node (node (lf 1187857) (lf 15435874388) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 972859989528608790) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621446862) (lf 8560145037491505184828) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3490133)) (node (node (lf 10268893333) (lf 8264952088618760306734) (lf 10268893333) (lf 10268893333)) (node (lf 98531217821732469624815622) (lf 6493974567954688507918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712016041) (lf 3441023)) (node (node (lf 127005338443943) (lf 9371981916323250487348) (lf 127005338443943) (lf 127005338443943)) (node (lf 999913480378695822) (lf 6936696430122569564182) (lf 999913480378695822) (lf 999913480378695822)) (lf 17114783975) (lf 98962757812231))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (node (lf 101716973740197) (lf 123151745450060) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 7010555471708161441828) (lf 123709622509721) (lf 123709622509721)) (lf 3211569)) (node (node (lf 11879456909) (lf 16643981412) (lf 11879456909) (lf 11879456909)) (node (lf 12685099188) (lf 78074720927756) (lf 12685099188) (lf 12685099188)) (node (lf 123710025212121) (lf 8191291221909447508030) (lf 123710025212121) (lf 123710025212121)) (lf 3490145)) (node (node (lf 4228128795) (lf 837765196524503086) (lf 4228128795) (lf 4228128795)) (node (lf 5436416071) (lf 8117414147233648443406) (lf 5436416071) (lf 5436416071)) (lf 1712305) (lf 12483354682)) (node (node (lf 7046897705) (lf 8322121782) (lf 7046897705) (lf 7046897705)) (node (lf 1008921229322158224) (lf 8117414151631694954518) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1121531563521933528) (lf 963872583764852794))) (node (node (node (lf 1253509) (lf 1015862) (lf 1253509) (lf 1253509)) (node (lf 34638441930791) (lf 9150548944137946316878) (lf 34638441930791) (lf 34638441930791)) (node (lf 14899970202) (lf 101166210285606) (lf 14899970202) (lf 14899970202)) (lf 3473723)) (node (node (lf 14161207443) (lf 98961147199532) (lf 14161207443) (lf 14161207443)) (node (lf 139650796044462) (lf 104463000387596) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 8191345269503022563398) (lf 827491) (lf 827491)) (lf 3359083)) (node (node (lf 6375858199) (lf 1008901980485746734) (lf 6375858199) (lf 6375858199)) (node (lf 14564335817) (lf 127552879132686) (lf 14564335817) (lf 14564335817)) (lf 2007219) (lf 1106044)) (node (node (lf 33538393350181) (lf 117656066375734) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726246480931749908) (lf 122055857782806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14093884496544902529086) (lf 126452897726548)))) (node (node (node (node (lf 1335429) (lf 622636) (lf 1335429) (lf 1335429)) (node (lf 104465417232526) (lf 927843784531230778) (lf 104465417232526) (lf 104465417232526)) (node (lf 119311441649815) (lf 91270202834976) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 9463480452) (lf 17046683724) (lf 9463480452) (lf 9463480452)) (node (lf 12416622745) (lf 1008923972597448790) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 127555160834096) (lf 8523604055) (lf 8523604055)) (lf 3457359)) (node (node (lf 117657878806662) (lf 113258019799084) (lf 117657878806662) (lf 117657878806662)) (node (lf 115462010077379) (lf 6936651389728249266190) (lf 115462010077379) (lf 115462010077379)) (lf 66527500755045) (lf 3187075)) (node (node (lf 55528894308389) (lf 8264979113515059462196) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232238784527) (lf 118757188632596) (lf 52232238784527) (lf 52232238784527)) (lf 8121147495) (lf 1116988374025961518))) (node (node (node (lf 565253) (lf 117659421818926) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 1008908579434659898) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 114359947362336) (lf 66526963769431) (lf 66526963769431)) (lf 3211553)) (node (node (lf 5435957263) (lf 123159664394326) (lf 5435957263) (lf 5435957263)) (node (lf 105015911276699) (lf 882806688678707256) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051105) (lf 108864268189756) (lf 53332690051105) (lf 53332690051105)) (lf 3473751)) (node (node (lf 10805780629) (lf 927837185984872494) (lf 10805780629) (lf 10805780629)) (node (lf 127008023060679) (lf 7674566188674247294990) (lf 127008023060679) (lf 127008023060679)) (lf 909355) (lf 1105925)) (node (node (lf 1035923583082487942) (lf 102260219002934) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750395921) (lf 8117288050842128351254) (lf 53331750395921) (lf 53331750395921)) (lf 2039929) (lf 8926101558))) (node (node (node (lf 598023) (lf 136351522422836) (lf 598023) (lf 598023)) (node (lf 134702591025317) (lf 1144031961552699468) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930329) (lf 7010609514903689986084) (lf 136904298930329) (lf 136904298930329)) (lf 3408183)) (node (node (lf 14027202705) (lf 15436054630) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705591) (lf 8191029985643268849676) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 122058542137406) (lf 123710025179297) (lf 123710025179297)) (lf 3424613)) (node (node (lf 6375612439) (lf 963865983540887598) (lf 6375612439) (lf 6375612439)) (node (lf 5973286981) (lf 7674701296663068655630) (lf 5973286981) (lf 5973286981)) (lf 958563) (lf 13825531982)) (node (node (lf 15637749927) (lf 1008919572671742006) (lf 15637749927) (lf 15637749927)) (node (lf 1761491) (lf 8191210135125922136086) (lf 1761491) (lf 1761491)) (lf 1121530463204868280) (lf 1144016568860000314))) (node (node (node (lf 1384593) (lf 12482936890) (lf 1384593) (lf 1384593)) (node (lf 30239992635415) (lf 1008919574550937678) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767885) (lf 104464745218086) (lf 53332555767885) (lf 53332555767885)) (lf 3547567)) (node (node (lf 10182836929063844724740) (lf 1116991671687872556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308721) (lf 8117459182130410602508) (lf 12819308721) (lf 12819308721)) (node (lf 13134604255219359170596) (lf 8191327260602071187536) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3539307)) (node (node (lf 10551960982613844475918) (lf 963865984480493614) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 44535388921869) (lf 7969669061156398088212) (lf 44535388921869) (lf 44535388921869)) (lf 135256306499762) (lf 17046757502)) (node (node (lf 11068316684945203691532) (lf 126450683117622) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232775721031) (lf 7231844337501482516506) (lf 52232775721031) (lf 52232775721031)) (lf 17114775774) (lf 139646903238740)))) (node (node (node (node (lf 1335431) (lf 15033172012) (lf 1335431) (lf 1335431)) (node (lf 1369121227842846736) (lf 963872580610719802) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122609976533143) (lf 7010609512704666730528) (lf 122609976533143) (lf 122609976533143)) (lf 3178773)) (node (node (lf 96216999387275) (lf 13825245262) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622809) (lf 1035951066443448416) (lf 16711622809) (lf 16711622809)) (node (lf 17114603743) (lf 107764488110136) (lf 17114603743) (lf 17114603743)) (lf 3244369)) (node (node (lf 3825410071) (lf 8322187308) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 8191029986742780477454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500738601) (lf 3416479)) (node (node (lf 92370051022980) (lf 927840487606960180) (lf 92370051022980) (lf 92370051022980)) (node (lf 100949364644899552838074382) (lf 6789095455934860443670) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523800663) (lf 98964972421172))) (node (node (node (lf 1613957) (lf 136351119769646) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 1035930177198932026) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 8191345248612301635616) (lf 53332287332377) (lf 53332287332377)) (lf 3309861)) (node (node (lf 3288604689) (lf 14362312790) (lf 3288604689) (lf 3288604689)) (node (lf 103366643826842) (lf 990910671921840216) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332555800657) (lf 8191345264005464424508) (lf 53332555800657) (lf 53332555800657)) (lf 3211609)) (node (node (lf 14563942553) (lf 95664222945326) (lf 14563942553) (lf 14563942553)) (node (lf 127008023109831) (lf 7010501416418004992014) (lf 127008023109831) (lf 127008023109831)) (lf 8523735143) (lf 1105964)) (node (node (lf 3288670247) (lf 1116994970222805046) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632368042000) (lf 6936714444521079078934) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 13872496543863466033208) (lf 117656670355510))) (node (node (node (lf 598041) (lf 622646) (lf 598041) (lf 598041)) (node (lf 6936804533563976614036) (lf 139646433460300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117012018962432152) (lf 104464611000356) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178809)) (node (node (lf 1812111379) (lf 17046683772) (lf 1812111379) (lf 1812111379)) (node (lf 4228309039) (lf 8191075021639542636556) (lf 4228309039) (lf 4228309039)) (node (lf 123709890896033) (lf 8191327254005001420868) (lf 123709890896033) (lf 123709890896033)) (lf 3359079)) (node (node (lf 1812127759) (lf 95665833738286) (lf 1812127759) (lf 1812127759)) (node (lf 7047159881) (lf 107761669537806) (lf 7047159881) (lf 7047159881)) (lf 974931) (lf 15033491552)) (node (node (lf 12416589993) (lf 117653516222518) (lf 12416589993) (lf 12416589993)) (node (lf 48933972369429) (lf 8117459187627968741398) (lf 48933972369429) (lf 48933972369429)) (lf 1711436586065756252) (lf 1117005965339246599))) (node (node (node (lf 1646761) (lf 126456320278586) (lf 1646761) (lf 1646761)) (node (lf 93696104730989123407757334) (lf 1117005965608026190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124878412) (lf 127554489745446) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3260741)) (node (node (lf 810731505810817156) (lf 136347495350316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685090977) (lf 118756651761676) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798918) (lf 122059750096976) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391859)) (node (node (lf 6509830161) (lf 9371954891426951331886) (lf 6509830161) (lf 6509830161)) (node (lf 51132727140421) (lf 7969714097152671875092) (lf 51132727140421) (lf 51132727140421)) (lf 8121131093) (lf 8926298156)) (node (node (lf 34637904994319) (lf 1144040757645852726) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 90170288537626) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243140798) (lf 123152013983751))))) (node (node (node (node (node (lf 155655) (lf 126452897906790) (lf 155655) (lf 155655)) (node (lf 91277957943849737030778894) (lf 1008908577555447866) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110882003) (lf 103364428267546) (lf 122610110882003) (lf 122610110882003)) (lf 3178761)) (node (node (lf 9597722763) (lf 688204) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136281) (lf 1035951066443415636) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825498701911) (lf 104465416306736) (lf 69825498701911) (lf 69825498701911)) (lf 3375437)) (node (node (lf 1237015) (lf 1144016568389681196) (lf 1237015) (lf 1237015)) (node (lf 104466222547104) (lf 5903624714399380570126) (lf 104466222547104) (lf 104466222547104)) (node (lf 128108608413863) (lf 127558247841886) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)) (node (node (lf 1335331) (lf 1116988373421981742) (lf 1335331) (lf 1335331)) (node (lf 12249052440094493458444) (lf 7010555462912068419604) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 7852564565) (lf 837765197262700590))) (node (node (node (lf 1335443) (lf 17046683692) (lf 1335443) (lf 1335443)) (node (lf 1450129) (lf 8265105217603160948794) (lf 1450129) (lf 1450129)) (node (lf 9076798002144061571222) (lf 104464342564896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326229)) (node (node (lf 7600842263877932630150) (lf 14362001492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665770) (lf 1117019159747559526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587351) (lf 122058139484216) (lf 17114587351) (lf 17114587351)) (lf 3391829)) (node (node (lf 3825475609) (lf 139646433460268) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 8117261024846317568014) (lf 1630279) (lf 1630279)) (lf 15638257833) (lf 3359103)) (node (node (lf 30239724216359) (lf 8265105214304626065460) (lf 30239724216359) (lf 30239724216359)) (node (lf 122059751022790) (lf 84672461881366) (lf 122059751022790) (lf 122059751022790)) (lf 17114800375) (lf 98961684070407))) (node (node (node (lf 581639) (lf 12080218164) (lf 581639) (lf 581639)) (node (lf 93091568025198314593337380) (lf 113258019799116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297449857048) (lf 7010510435711887654948) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3440943)) (node (node (lf 11879456911) (lf 15033401440) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860077) (lf 6493893502061884063756) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517664) (lf 7969885257028256448574) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3318163)) (node (node (lf 102264984453258) (lf 7896044228741662457902) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489704943750) (lf 96766553096206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449731119) (lf 1089590)) (node (node (lf 7046766629) (lf 117653516156982) (lf 7046766629) (lf 7046766629)) (node (lf 14027448465) (lf 7010591492808599076886) (lf 14027448465) (lf 14027448465)) (lf 136905641238713) (lf 139646903238710))) (node (node (node (lf 1384583) (lf 819254) (lf 1384583) (lf 1384583)) (node (lf 9002857885867424645268) (lf 8265105228598277226574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967005339) (lf 8191147093527231856678) (lf 14967005339) (lf 14967005339)) (lf 3359035)) (node (node (lf 14161191059) (lf 95665833492524) (lf 14161191059) (lf 14161191059)) (node (lf 17114325179) (lf 96766418878476) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714698912) (lf 8117504250012521594950) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539303)) (node (node (lf 6375858203) (lf 9150512897748741242926) (lf 6375858203) (lf 6375858203)) (node (lf 14027399365) (lf 8191345238716696985614) (lf 14027399365) (lf 14027399365)) (lf 111830139851395718072385586) (lf 16644087928)) (node (node (lf 26941055131661) (lf 117654455762998) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327403610133) (lf 118757322850326) (lf 64327403610133) (lf 64327403610133)) (lf 1711436585662906428) (lf 123154228576340)))) (node (node (node (node (lf 548875) (lf 12080021548) (lf 548875) (lf 548875)) (node (lf 105015105872015) (lf 927843783457488954) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653084887) (lf 120956614574106) (lf 135804653084887) (lf 135804653084887)) (lf 3293449)) (node (node (lf 9887652990688889487364) (lf 15435874380) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11511308765289750265880) (lf 126452159529044) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523620447) (lf 118759067680816) (lf 8523620447) (lf 8523620447)) (lf 3359055)) (node (node (lf 963853893275631750) (lf 963883575726948396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 5682272792713718054926) (lf 4765294659) (lf 4765294659)) (lf 127558852591782) (lf 3449251)) (node (node (lf 12013854883) (lf 7600896326860307644468) (lf 12013854883) (lf 12013854883)) (node (lf 52232238784583) (lf 8191210134026410508308) (lf 52232238784583) (lf 52232238784583)) (lf 16645005492) (lf 95666437914670))) (node (node (node (lf 106501) (lf 11677564974) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 9371909862027747311674) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7969930276531855818784) (lf 1777753) (lf 1777753)) (lf 3408159)) (node (node (lf 1140973581) (lf 16643981396) (lf 1140973581) (lf 1140973581)) (node (lf 105016045559987) (lf 990874388038123542) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 104466221613116) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 10805780631) (lf 810743598760230958) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821735768226848774) (lf 6936696425724523053070) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1117020816129196200) (lf 3473791)) (node (node (lf 783718705347707014) (lf 1144013269855338548) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122059683840142) (lf 7010483406417541988374) (lf 122059683840142) (lf 122059683840142)) (lf 17114783959) (lf 1035926879268028468))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (node (lf 103915996995749) (lf 8322187340) (lf 103915996995749) (lf 103915996995749)) (node (lf 136903762043081) (lf 96768029491236) (lf 136903762043081) (lf 136903762043081)) (lf 3309873)) (node (node (lf 14026940557) (lf 1015908) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 7231790286609372577804) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 114361960628286) (lf 123710025212113) (lf 123710025212113)) (lf 3514795)) (node (node (lf 6375612443) (lf 9371783754641110941742) (lf 6375612443) (lf 6375612443)) (node (lf 5973286983) (lf 8191201123528620867598) (lf 5973286983) (lf 5973286983)) (lf 15638077617) (lf 1089612)) (node (node (lf 11342766245) (lf 139646433067062) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 8191201127926667378710) (lf 1728595) (lf 1728595)) (lf 1121531563521933496) (lf 102263507681338))) (node (node (node (lf 1384581) (lf 17046683702) (lf 1384581) (lf 1384581)) (node (lf 34638441930775) (lf 963883578277150798) (lf 34638441930775) (lf 34638441930775)) (node (lf 14765670554) (lf 7010609516003201613862) (lf 14765670554) (lf 14765670554)) (lf 3506491)) (node (node (lf 12013756563) (lf 927840484519739436) (lf 12013756563) (lf 12013756563)) (node (lf 12819341497) (lf 7305793435686459179020) (lf 12819341497) (lf 12819341497)) (node (lf 843875) (lf 120959567364166) (lf 843875) (lf 843875)) (lf 3391851)) (node (node (lf 6375858191) (lf 1035923578652622894) (lf 6375858191) (lf 6375858191)) (node (lf 15638077641) (lf 5903633724897170210836) (lf 15638077641) (lf 15638077641)) (lf 2023635) (lf 17046683653)) (node (node (lf 26941055082509) (lf 1144031961552699446) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400518164) (lf 127553416003606) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14093884496544902398014) (lf 136348368306260)))) (node (node (node (node (lf 1597573) (lf 13825065004) (lf 1597573) (lf 1597573)) (node (lf 855780697969049742) (lf 9150512904345811009594) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135804250415255) (lf 96767761055776) (lf 135804250415255) (lf 135804250415255)) (lf 3260685)) (node (node (lf 9664831620) (lf 13825114190) (lf 9664831620) (lf 9664831620)) (node (lf 16711622837) (lf 1035945570361720918) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 103366441533496) (lf 8523604047) (lf 8523604047)) (lf 3490127)) (node (node (lf 1253401) (lf 117653516222508) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 7010438366023221690382) (lf 1613893) (lf 1613893)) (lf 57731273498665) (lf 3219847)) (node (node (lf 55528894341157) (lf 837768495059386420) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232104501263) (lf 120956211920916) (lf 52232104501263) (lf 52232104501263)) (lf 8121147479) (lf 1116988374160179246))) (node (node (node (lf 1155205) (lf 123156980039726) (lf 1155205) (lf 1155205)) (node (lf 12550824099) (lf 9371954898024021098554) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 8117540257918819696672) (lf 66526426882121) (lf 66526426882121)) (lf 3244321)) (node (node (lf 2214731789) (lf 14362116182) (lf 2214731789) (lf 2214731789)) (node (lf 104466222637234) (lf 12617277500) (lf 104466222637234) (lf 104466222637234)) (node (lf 53332690018385) (lf 114361826410556) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 12416393365) (lf 95663149203502) (lf 12416393365) (lf 12416393365)) (node (lf 118211393151171) (lf 8117288046444081840142) (lf 118211393151171) (lf 118211393151171)) (lf 811051) (lf 9060139013)) (node (node (lf 1035923583015338118) (lf 963872580610506806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553310987325458780586000) (lf 8191075027137100775446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 66527500640313) (lf 9060319286))) (node (node (node (lf 335889) (lf 12080611380) (lf 335889) (lf 335889)) (node (lf 134702591025301) (lf 123153624596556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570696) (lf 7305757420083579682852) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3424567)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341807) (lf 82472767504396) (lf 4228341807) (lf 4228341807)) (node (lf 123710025113761) (lf 8117459212916736180292) (lf 123710025113761) (lf 123710025113761)) (lf 3457381)) (node (node (lf 4228128783) (lf 1008901980485681198) (lf 4228128783) (lf 4228128783)) (node (lf 7047028805) (lf 8191210130727875624974) (lf 7047028805) (lf 7047028805)) (lf 958547) (lf 1089620)) (node (node (lf 11879653541) (lf 113256409186358) (lf 11879653541) (lf 11879653541)) (node (lf 1728707) (lf 104463671476246) (lf 1728707) (lf 1728707)) (lf 1024123) (lf 8926167116))) (node (node (node (lf 1646737) (lf 117660227125306) (lf 1646737) (lf 1646737)) (node (lf 34638307581975) (lf 1035941170838798414) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725987057749) (lf 7969885243834116915238) (lf 68725987057749) (lf 68725987057749)) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 98964368425004) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819308705) (lf 108861046964236) (lf 12819308705) (lf 12819308705)) (node (lf 13134604253569890156580) (lf 118761215164496) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3285391)) (node (node (lf 10551960982613441822734) (lf 963865986091106350) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 51132458688581) (lf 8191029990041315360788) (lf 51132458688581) (lf 51132458688581)) (lf 2007157) (lf 95666437472300)) (node (node (lf 1433647) (lf 8322318390) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 8117288053041151606810) (lf 52232775720983) (lf 52232775720983)) (lf 17114775742) (lf 117654455762951)))) (node (node (node (node (lf 1597575) (lf 819244) (lf 1597575) (lf 1597575)) (node (lf 1369121227708629008) (lf 1008908577555513402) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653068439) (lf 8117414157129253093408) (lf 135804653068439) (lf 135804653068439)) (lf 3195157)) (node (node (lf 113811198713999) (lf 126457662455886) (lf 113811198713999) (lf 113811198713999)) (node (lf 1116994424494424216) (lf 123153624629344) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025162959) (lf 108863999754296) (lf 123710025162959) (lf 123710025162959)) (lf 3260753)) (node (node (lf 5972893719) (lf 1117010363385823276) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115943860034904068) (lf 82472901722126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 13282128667113555558440) (lf 3441021)) (node (node (lf 810740302977712260) (lf 9371873829932193398836) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 122609573945543) (lf 7010456384819777716246) (lf 122609573945543) (lf 122609573945543)) (lf 8523800631) (lf 837768495663366196))) (node (node (node (lf 1105927) (lf 11677958190) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 1144016568390221882) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865689) (lf 120957017227296) (lf 66526426865689) (lf 66526426865689)) (lf 3162407)) (node (node (lf 5436088337) (lf 139652339056726) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454618) (lf 14496325720) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332555800609) (lf 120958896275516) (lf 53332555800609) (lf 53332555800609)) (lf 3227993)) (node (node (lf 14564139161) (lf 1035923578652377134) (lf 14564139161) (lf 14564139161)) (node (lf 7896134315035445444742) (lf 90169483231246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449927759) (lf 11678031918)) (node (node (lf 3825541159) (lf 102262903357494) (lf 3825541159) (lf 3825541159)) (node (lf 123709085573321) (lf 90170020102166) (lf 123709085573321) (lf 123709085573321)) (lf 113643491687329514818043960) (lf 123154362794038))) (node (node (node (lf 598057) (lf 13825065014) (lf 598057) (lf 598057)) (node (lf 9002857885867424759972) (lf 963883575726997582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9150593986187843141784) (lf 114360215797796) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211577)) (node (node (lf 1812127763) (lf 810743593928343596) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672815) (lf 87970325725196) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709622460577) (lf 118760409858116) (lf 123709622460577) (lf 123709622460577)) (lf 3408231)) (node (node (lf 4228079639) (lf 927837186387722286) (lf 4228079639) (lf 4228079639)) (node (lf 13490512069) (lf 108861181181966) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 1089636)) (node (node (lf 15637881001) (lf 123151745450038) (lf 15637881001) (lf 15637881001)) (node (lf 51133264076869) (lf 8191246163922941165590) (lf 51133264076869) (lf 51133264076869)) (lf 1711436586065756220) (lf 113258624155726))) (node (node (node (lf 7379454317793767374980) (lf 136351925076026) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730988573316399126) (lf 9372062995410194464846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1567320846489067604) (lf 7010591507102250238000) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3342661)) (node (node (lf 83572884127876) (lf 102260219002924) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685025441) (lf 8191345237617185357836) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563847118798886) (lf 8191345279398627213400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 1297089471455625232) (lf 1035923578652753966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535388872717) (lf 8191075026037589147668) (lf 44535388872717) (lf 44535388872717)) (lf 8121131061) (lf 136348368306220)) (node (node (lf 34637770711055) (lf 136347764326454) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151126) (lf 91269800181786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3416479) (lf 136348368306276))))) (node (node (node (node (node (lf 548871) (lf 1144050653720461432) (lf 548871) (lf 548871)) (node (lf 105015240155303) (lf 102261292892218) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 8191210137324945391642) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 10403029131) (lf 14362001484) (lf 10403029131) (lf 10403029131)) (node (lf 66524279119913) (lf 123153624596564) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338135) (lf 107763951239216) (lf 6510338135) (lf 6510338135)) (lf 3391821)) (node (node (lf 5838921751) (lf 123151745384492) (lf 5838921751) (lf 5838921751)) (node (lf 104465954111648) (lf 7010429358823966933006) (lf 104465954111648) (lf 104465954111648)) (lf 135805189808295) (lf 3375481)) (node (node (lf 2617548835) (lf 927840484519755828) (lf 2617548835) (lf 2617548835)) (node (lf 12249052438445024641036) (lf 96766955749396) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7852564533) (lf 95666437718062))) (node (node (node (lf 1597587) (lf 98967723868206) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 963872581550260282) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 8191237162221244547104) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)) (node (node (lf 927837190414786694) (lf 15033172052) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 94905178124558541550665754) (lf 972855591482097678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587343) (lf 7674701321951836094524) (lf 17114587343) (lf 17114587343)) (lf 3424597)) (node (node (lf 5972959257) (lf 810743594062610478) (lf 5972959257) (lf 5972959257)) (node (lf 56630687948871) (lf 84671925010446) (lf 56630687948871) (lf 56630687948871)) (lf 136904835915977) (lf 3383707)) (node (node (lf 56628540203047) (lf 963869284625989684) (lf 56628540203047) (lf 56628540203047)) (node (lf 114363102445710) (lf 6493974572352735019030) (lf 114363102445710) (lf 114363102445710)) (lf 16712130791) (lf 963869285229969460))) (node (node (node (lf 1171591) (lf 113261777895476) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337364) (lf 1144027563506122828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509769) (lf 8560036937906308562980) (lf 123709622509769) (lf 123709622509769)) (lf 3457327)) (node (node (lf 14026940559) (lf 139653010145376) (lf 14026940559) (lf 14026940559)) (node (lf 68723570810925) (lf 7674485122781442850828) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600452128) (lf 8191246185913173721150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375457)) (node (node (lf 2214813719) (lf 8264979110216524578862) (lf 2214813719) (lf 2214813719)) (node (lf 1646665) (lf 7010591488410552565774) (lf 1646665) (lf 1646665)) (lf 1908945) (lf 1105974)) (node (node (lf 3825606697) (lf 123151745384502) (lf 3825606697) (lf 3825606697)) (node (lf 15101206729) (lf 8191183113528157863958) (lf 15101206729) (lf 15101206729)) (lf 136905641107641) (lf 927843786745823290))) (node (node (node (lf 1646727) (lf 15435874358) (lf 1646727) (lf 1646727)) (node (lf 31339772796967) (lf 963883576666538062) (lf 31339772796967) (lf 31339772796967)) (node (lf 14899970258) (lf 8560081975002093977638) (lf 14899970258) (lf 14899970258)) (lf 3391803)) (node (node (lf 10403111059) (lf 98959670804524) (lf 10403111059) (lf 10403111059)) (node (lf 17114325167) (lf 101164465455116) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976446263456) (lf 8117540278809540624454) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309929)) (node (node (lf 4228046863) (lf 927837189072076846) (lf 4228046863) (lf 4228046863)) (node (lf 14564270277) (lf 120955809267726) (lf 14564270277) (lf 14564270277)) (lf 2023669) (lf 16644104312)) (node (node (lf 24741897609229) (lf 1035945568885194806) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 8191345243114743496726) (lf 51132995510293) (lf 51132995510293)) (lf 2089087) (lf 8926298196)))) (node (node (node (node (lf 1138821) (lf 442412) (lf 1138821) (lf 1138821)) (node (lf 104465417232550) (lf 7896134307331279798330) (lf 104465417232550) (lf 104465417232550)) (node (lf 122610110881943) (lf 122056126218266) (lf 122610110881943) (lf 122610110881943)) (lf 3326217)) (node (node (lf 9887797105876965343236) (lf 16643981388) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511308765289616048152) (lf 136347764326484) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 120958090969136) (lf 69825364418639) (lf 69825364418639)) (lf 3408207)) (node (node (lf 963853893275631750) (lf 113256409186348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 5903633721598635327502) (lf 13356277955) (lf 13356277955)) (lf 135255433986214) (lf 3473785)) (node (node (lf 97867676287139) (lf 837768492375031860) (lf 97867676287139) (lf 97867676287139)) (node (lf 44535523106831) (lf 104463537258516) (lf 44535523106831) (lf 44535523106831)) (lf 2023543) (lf 95666572132398))) (node (node (node (lf 172037) (lf 113261375242286) (lf 172037) (lf 172037)) (node (lf 12550840499) (lf 1008908577824047162) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 8117504229121800667168) (lf 53332287348821) (lf 53332287348821)) (lf 3490079)) (node (node (lf 2214731791) (lf 1015892) (lf 2214731791) (lf 2214731791)) (node (lf 105016045559963) (lf 999881587292880918) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051161) (lf 107764756545596) (lf 53332690051161) (lf 53332690051161)) (lf 3408215)) (node (node (lf 12416393367) (lf 837765192095285294) (lf 12416393367) (lf 12416393367)) (node (lf 118211393167559) (lf 7010483402019495477262) (lf 118211393167559) (lf 118211393167559)) (lf 909411) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 102259682132022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 7231844335302459260950) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 102263507337270))) (node (node (node (lf 204807) (lf 12080414772) (lf 204807) (lf 204807)) (node (lf 103916265447573) (lf 139646433132620) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043033) (lf 6936804524210208047140) (lf 136903762043033) (lf 136903762043033)) (lf 3375413)) (node (node (lf 11879587985) (lf 17046683748) (lf 11879587985) (lf 11879587985)) (node (lf 34638576148527) (lf 5903633720499123699724) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 118760007204926) (lf 123710025212065) (lf 123710025212065)) (lf 3375461)) (node (node (lf 2214780943) (lf 927837185985052718) (lf 2214780943) (lf 2214780943)) (node (lf 7047028807) (lf 103363622961166) (lf 7047028807) (lf 7047028807)) (lf 15570960560) (lf 1105996)) (node (node (lf 11879653543) (lf 113255335444534) (lf 11879653543) (lf 11879653543)) (node (lf 5839167571) (lf 103364159832086) (lf 5839167571) (lf 5839167571)) (lf 1121531563521802424) (lf 1035930177802911802))) (node (node (node (lf 1646725) (lf 12482871354) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 1008919572940324942) (lf 31339772698647) (lf 31339772698647)) (node (lf 14899888282) (lf 103365233573926) (lf 14899888282) (lf 14899888282)) (lf 3522875)) (node (node (lf 14161240211) (lf 98961684070444) (lf 14161240211) (lf 14161240211)) (node (lf 12819341489) (lf 8191237151226128269324) (lf 12819341489) (lf 12819341489)) (node (lf 57731139018789) (lf 122059079008326) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 10551960982613844508694) (lf 95665833803822) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15638143177) (lf 6789077440436839301140) (lf 15638143177) (lf 15638143177)) (lf 2023603) (lf 17046741118)) (node (node (lf 33538393350157) (lf 123152013983798) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 6789122479731647971354) (lf 1761367) (lf 1761367)) (lf 14093884496544365527102) (lf 136347495596039)))) (node (node (node (node (lf 1138823) (lf 688172) (lf 1138823) (lf 1138823)) (node (lf 104465350049934) (lf 927843786141843514) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609976631447) (lf 8191183119025716002848) (lf 122609976631447) (lf 122609976631447)) (lf 3293453)) (node (node (lf 1171471) (lf 117661569302606) (lf 1171471) (lf 1171471)) (node (lf 136901614280857) (lf 9371981935014948159574) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321431) (lf 8191210153817619808312) (lf 15101321431) (lf 15101321431)) (lf 3539279)) (node (node (lf 1677910037) (lf 123151745450028) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 7231799294908138962958) (lf 55531042086981) (lf 55531042086981)) (lf 66527500754985) (lf 3375485)) (node (node (lf 88253503491431971867082756) (lf 9371783757939645825076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465414) (lf 122055723565076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147447) (lf 95666572329006))) (node (node (node (lf 1220741) (lf 11677761582) (lf 1220741) (lf 1220741)) (node (lf 12550824083) (lf 102262903701562) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 8191327234213792120864) (lf 66526426882073) (lf 66526426882073)) (lf 3277089)) (node (node (lf 3288473613) (lf 126458199326806) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844221082) (lf 12617474108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690018337) (lf 8117540273311982485564) (lf 53332690018337) (lf 53332690018337)) (lf 3539287)) (node (node (lf 14563877013) (lf 963865983540707374) (lf 14563877013) (lf 14563877013)) (node (lf 127007486173379) (lf 8191075022739054264334) (lf 127007486173379) (lf 127007486173379)) (lf 614443) (lf 8926167047)) (node (node (lf 1384489) (lf 1008908577555300406) (lf 1384489) (lf 1384489)) (node (lf 12396576851988690042896) (lf 87970996813846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13872496543863466164312) (lf 113258623778870))) (node (node (node (lf 598033) (lf 139650057355316) (lf 598033) (lf 598033)) (node (lf 134702859460773) (lf 126452159529036) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008925627905540248) (lf 103365099356196) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473719)) (node (node (lf 1204243) (lf 16644014200) (lf 1204243) (lf 1204243)) (node (lf 69823216705583) (lf 6493974566855176880140) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 8191291225207982391364) (lf 123709890961617) (lf 123709890961617)) (lf 3506533)) (node (node (lf 6375612431) (lf 95664223125550) (lf 6375612431) (lf 6375612431)) (node (lf 5973352521) (lf 104463134605326) (lf 5973352521) (lf 5973352521)) (lf 958515) (lf 14362001415)) (node (node (lf 12416524453) (lf 1035941170838618166) (lf 12416524453) (lf 12416524453)) (node (lf 1728659) (lf 8191237156723686408214) (lf 1728659) (lf 1728659)) (lf 1040507) (lf 113256409186311))) (node (node (node (lf 1384601) (lf 123157785346106) (lf 1384601) (lf 1384601)) (node (lf 93696104730989123407855654) (lf 113258019979342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 118758396592166) (lf 68725987057741) (lf 68725987057741)) (lf 3195205)) (node (node (lf 83418980840614172431630340) (lf 1144013269854748716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819243169) (lf 8191291194421656813580) (lf 12819243169) (lf 12819243169)) (node (lf 1892455) (lf 8191345275000580702288) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 1318945) (lf 1008901980754280494) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 82473304375316) (lf 42336231399437) (lf 42336231399437)) (lf 8389599349) (lf 8925921324)) (node (node (lf 34637904994343) (lf 139646433263670) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106488855) (lf 8191075029336124031002) (lf 48934106488855) (lf 48934106488855)) (lf 140204243140798) (lf 1117010364258517078)))) (node (node (node (node (lf 1204363) (lf 15435874348) (lf 1204363) (lf 1204363)) (node (lf 11879702697) (lf 102261292957754) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 8191201133424225517600) (lf 135804116066455) (lf 135804116066455)) (lf 3227925)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (node (lf 1531963) (lf 1035951067919859808) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 114361557975096) (lf 140202833862871) (lf 140202833862871)) (lf 3293521)) (node (node (lf 2214797333) (lf 117656066375724) (lf 2214797333) (lf 2214797333)) (node (lf 109964384813188) (lf 5903651735997144842254) (lf 109964384813188) (lf 109964384813188)) (lf 13282196222757367775272) (lf 3473789)) (node (node (lf 98967120789636) (lf 98962758074420) (lf 98967120789636) (lf 98967120789636)) (node (lf 114912858267791) (lf 7231817313704694988822) (lf 114912858267791) (lf 114912858267791)) (lf 7986798679) (lf 98964972601396))) (node (node (node (lf 122887) (lf 139649654702126) (lf 122887) (lf 122887)) (node (lf 33538930286613) (lf 113255335444556) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 122056528871456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3457325)) (node (node (lf 5436219409) (lf 15033204832) (lf 5436219409) (lf 5436219409)) (node (lf 1548349) (lf 14764761180) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 122058407919676) (lf 53332555735073) (lf 53332555735073)) (lf 3277145)) (node (node (lf 1269787) (lf 95665833558062) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 8191102044336818536462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927727) (lf 11678048302)) (node (node (lf 7046766631) (lf 1144016568389681206) (lf 7046766631) (lf 7046766631)) (node (lf 14027448521) (lf 6936723451720333836310) (lf 14027448521) (lf 14027448521)) (lf 136905775456473) (lf 8926298166))) (node (node (node (lf 79791760605869320014184452) (lf 688182) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424759956) (lf 1008919572671791182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454455960) (lf 118758262374436) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3227961)) (node (node (lf 10134659219) (lf 837765192095219756) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 7010501415318493364236) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764496) (lf 8191345268403510935620) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424615)) (node (node (lf 6375563287) (lf 7896134300734210031662) (lf 6375563287) (lf 6375563287)) (node (lf 14027399367) (lf 114358739402766) (lf 14027399367) (lf 14027399367)) (lf 811091) (lf 15436128358)) (node (node (lf 3154485291) (lf 136347495596086) (lf 3154485291) (lf 3154485291)) (node (lf 64327672078421) (lf 108861718052886) (lf 64327672078421) (lf 64327672078421)) (lf 14020088513050675216444) (lf 113258019799047))) (node (node (node (lf 1138699) (lf 12483264570) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 1008923970718318676) (lf 1515577) (lf 1515577)) (node (lf 1835229) (lf 101166881374256) (lf 1835229) (lf 1835229)) (lf 3162439)) (node (node (lf 810731505810817156) (lf 963872580610506796) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416589985) (lf 120955675049996) (lf 12416589985) (lf 12416589985)) (node (lf 108203214755541699262988326) (lf 120960775323736) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473779)) (node (node (lf 15100813465) (lf 95665833934894) (lf 15100813465) (lf 15100813465)) (node (lf 51132727140365) (lf 87970862596116) (lf 51132727140365) (lf 51132727140365)) (lf 8389566565) (lf 810743599364210734)) (node (node (lf 91277957943850287122169894) (lf 927843783054819386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511405016791359471638) (lf 96767358402586) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3514795) (lf 136347495727111))))))
set_option maxRecDepth 524288 in
private def p24375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x367e0238d9e9aff01246bf4d6f8a8235ba6a7c1cd1a9d352e01b8d4a9a93074c6a440fb806e03ea0d6c04b035906be02581ae8363012c0d841b5809606d21a0c04d06810d160268344867f013419f433d809a0cf21a1c04d068506ce02581b2833700e40cd4093806a024a07ec03701f9029602380a48153011c0544101806e0402087c049021d044e02481128223012408840a7808e029a050c0470141028e02380a2812b00d404a40ff806e03fa085c0490215040e01b8102834300e40d0419d807206720cfc039033d0c8601d8320863f00ec18f432380760c8a68fc5d51a3d37ae01c8dea9a1b00ec68646ed8dda14e2704c1ef03d62b82703c43316c538166498c8d0b6a31fa188c341062215ca701cc21196a130465c4e018a7613f26abc543092a026469b8d57040937fe24a849314d937f62d485210e49174e2e98dfb809a108a6fcc53f0b3217c26fbc4eb09da2a8a1ccc37107620e626facb5703f231ca6f9c5430a76260a2e9c5a908461094188833e8ba317442b385d29be31bec2744def86c20d9c18946fb88a21bea6f6c131025e173a6f5c06500360672665c45109d211842734cc796aa332c1c78cc697e72cc45d7815b17e52fd65fa8bb302b62cd2332c7170e4e19943424de988e211b26f3cd0b0d9d37963bb8775059e1de26f1c4ed0a7e16846f14c4585ae31126f1c1a709f931162a185eb8baa17aa59dcc4503f22cea327c4eb0d9e193c27982450a2209fc2e64c4f8afe17762ea85dc988716942fa4bbb989e2eec1378c428c7f1bdc31f4de198ae2e2c1208c949bbf0f041d545df8baa177a68bc1e31a2d37762908ddb8b4e142a6acc21903fd17ae2ee8d590bd51a4e37b86929aef17546bb85dc880f101c2b94dcf806e00e46e74dd989ba060a6ebc5d903c60b3c1524dd58c9e09126e9c6470cd534d669a85649ba316a422485ca8dbf1b7c38686909b9f0a5413046d58dee1b526e6c53b09f51826382860900bd372e1dc8dad9b5a017a6e4c57f09d6098412f8191057e13cc2ee8dc78da61c3438e4905825e01f2313c7130c4d1bee229807c8d771c6c37d85648c971aec30ec7150c391846308864b043923de47b82c3120937161a984448d7b1af43828dc38c6a05f26e0c4531b7f0f2403e4dbd8e56195638686549b77161c37ec70d0dfa15926dcc7050d7936de370866a9b6b1c543084db381a201f26d8cd190ca5182e02f860b0d7d36b66d686089b5f1af46d6c7050d3536ae11083069b530894111807c8553078416282a89b4f16ac2fa4da58bb20b4c3654d9d8b4636726c6cd8d0be91ac638686b08d2b1b3434a466f8ce619ba370c6f70dc1358e2ec82d31ac51a162ec822d05a20a921c4c4eb0d9e1a1427a81f107111c9619d85088bd71c9433285d70bd615741524da39a5e1c5a346c7170e4e1a326b4c4ed1ad136862cc853b0bd1367e06280a29b3b041c13e4d9b864e13ea6ccc2df19a1365e1b4807c9b2b182c02f465f8c6a1c1432f4d9381322da2376c6ed0e361a3a331c6c50cc5364617485f89b1f14142964d8d8ade0ad2377c6ef0a71362e0838bea9b1316b42f949a188d215c415e47198b0226822fec5fd0e31361e17182b89af735ec3584d85828634ac6c245ef8bae17ba6c2c1430575360e03a8079030536062a085ee8d9716742f645ff8bfe1b2a6bfc0e70225116621783fc88ab115403c8458885316b417285f6884710a42b684229afb150c2eb859d05ba17aa6bdc70d0e5535e62eb85db1aef19246bac5d70b3214ec2f5450189da1402375c33b0b5e143a2f2c5810bc9180e30186eb0a7135ce29c87170e4e1baa6b8cd6b0e5535be2cd848f0bd11a2637b86889adb175c2f546499ab21c92300c6010c9135ae38686de9a1f343c29c4d69864e14026b3c6e10dee1aca6b2c5f11aae07fa6b1c22d0549358610285370731357e0f1822d05553576098810a9ab70f4c23345e98bae17a26acc7270e2d191e37b86469aaf191c37b872c821b02a4053801f00e20432146c28d00be1984305c6f50c15099601c81cd0312067212dc25b0ad609926aac04b039e081c0d64d5387a611a2072c0e501c615ca6a8c22f0569103601b858b02051016202840d0ae5352628283631a91353e0c4819a8003003400083e7063135260258d489a9b012c0e8807c81f7038407d4d4b81c204d407d464b8e2a192a6a4c1b100520d026a3c04d06c601f26a2c2f31829024601a80909a7f012c69f4d43839a012c0c481b09a83081c69e4d3f8362004c03e4d3d8096073c0d9467f8e2619fa333c5a51a7518b615581750cce1c6c3164d3b85ce17d269cc299053601f269bc5d70b3a0b7c2f845e38bc61c5c30186650df20a9429a85649a6b1bf438686688203037c0804d338932119a698c07108ad34be39386649a5b175c116859d0556346c2f5438587620dc41c24d2b8ae211ba1ebc3d708dd34a62eb82d70a86078c2f78d1b0551345627585871a29349e11782629a4b0a5412f46c79a161b1a0b7c10702dd348e1e984a308cd34861e984a308dd347e2c182c70bb934762eb85ed0aa2177268dc7291a331c6c3334d1784560a9268ac19509e913260bb84c89a270f4c2374d118bae150c0ef85eb0a721ca4687c71b0dd93436187835d063d342e39387249a1311b42b882ba87af0f541eb802a9a0f120c1b88327072d) (q (ReplayFast.packedGroup 6 0x3a42b94f2b81b203da794c23505753c9e07982890cc6188a792c13301f918f609781d1053906a631e81a903ea0282791c6071e43187407a40598272030c6cb405580ba016402a86bd087d3c7e2e4852c9e3b13046804f1b863219f430c491d86c60d0a48ac91d087210cc48a491d923210bc48e4f198cfa189278bc0e71ab93c560838ee117c93c4e09180d907ee0422379c6e10de518ee07685728c2f07340d6405b80b6015c02e81970c76188c30b800981e600240464f1181c203f2787c5c905393c3676980f49e17036c07a4f09873a106c19e4f07810e0242782c63b0c453c0e187831e9e0316b42fa4eff810a03040514efd8ab2158477dcd6d1df3346c1524ef78b0211d42ef4d978076365a77ac357098202f46e54ef387a61092388c6b50e213bc636687068d8b371c278455d8aba0a9234fc6c50d3d3bbe1f080f49ddb16042ee4eeb8b3235d46b886f09dd315bc2b884249a2f0d7468b46c78da61caa263c5ef0d8e131a773c1a70e153b9609b81029c6b13ac71a4ee381920252770c12d02213b7e06180a69dbb030404a4edb8a8617c2597c15b165d3b6632882469daf0f3c7504ed5885e1312769c6150c413b366ca8ecc9da316442f64ecf85d23632766c6bf08813b2e073810e9d9308a413c4ec7820e09e2762c5911d5d1c4e2a187128e4b16bc3924ec3832a161c2794ec185be1b2a75fc2e10bd93ae61708eb89d7b15742f84ebb85861bd275cc5430bdd3ade18b84f49d6b0ac42b94eb3834e3672758c09906e2081430085389d5f176c756c6490bd91a9635287289d5716bc2b94e918b063a42754c5111bc53a3e29d8e8f0e5634da753c2e31cc13a962a08d369d47169474d4ea1820e3a7e21883fc9d3b10c41f44e9b8b160a542e74e99820e0c9c20146f78dee3a5e6b88de29d2b16bc2854e9386b236b2748c2c70bbd3a3e27685a10df909a613486fc9a8b15146a2468583c20b143424e8d8da616ea745c0990a8a0802744c1131afe03a415b4e878d9a1c5a742c1a718e53a0e04c85450731390e72183fc9d03041c2d18459879e116273fc5771c3534962c58d249cfb04c40884e7b83a206ca73cc07300ee060a73bc5670be933ae1fb8cea9ceb08bc12f4e73825a042a736c2e70bf5360624685411b020ec473683989ce318743034e6f879e0fa2736c155098d39ae11785729b5b36b41db4e698afe176a733c33b074939962c0842f1cc71b242624e618592354272fc5ab0be5397617182b49cb70a542e64d5f8e3a0c946af4d7b9af60ff2364c6c90d5317f42ed469d862e16141e783e90d521a8c36a869d09e20fec72cc511064a142272bc09916ad39562dd827f0605394e2888e51885a16da727c6490bb9393635587209c970c3c19e4e4988ee386c1d88e139c261c82723c14707f939162178585079e11cc18b83e907061a243544e438d6a1be2720c14717a938fe34a839a9c7b0b9c6d34e3b83a606b2197c0791a260cbc2238e0108452e5e1f18b969c730c6433e805e9c6f1ab43834e358d761ca2719c089014138c62fe87089c5f039c716c12f021538ae2bc85130b7138a609a80fe9c4f0224054464d988230e42da8c1884371834326821a9a5b144c6e44d059a5a3412313c1090c4e1812712c0890145388e2cf872d0e561b8435886f107f61444710c42d0ba1387e17385f89c3b13c41f486ab0dad386e23b85da9c3316b469d470187621c0270bc0c7014d385606881829c2717fc2614e119672054458e4e0f82ee0c1a706c1c70519382e0ea81a09c03039c0854df98af610e42db421d8c1a193410e4dcd88ee35e26adc4971ab5372618b84f09b8310cc2db4d9b83c60aaa6b2c5a50be5357e35883fa9aaf03140534d4583be1ba2696cca50b6a340268bc30f0681341e25385f28e4f144c2db471b886216da327c5870c9d1c562ea8dc88e27175c6b2462d8bb218b22f1c5d50bc51c361e38dc08e170b6c6ab47058b3e366a381c2d31a591c0629e8d068dff13b470046f78bae37e237ac5d91a2d1bc62768dcc85531764154410d80920432377c2cf1abd1b2e2eb86ca8db70bd46a244ff89da13fa278c4eb09e103ce01780f289f713b427d4199806206620cbc031032d0c660198318863700cc18d408d805a0232047c02d011d0426020810881ef00bc07b41a9808606a207cc02f01f10c76019831c81eb00bc07a432b808a0caa194c04506510cb6022832c8bdb175c2f644fd89da13f2343c71b0d0d1a9638d86a48da31c6c36846cd8e4e1bc2356c7270db51a7639386ac8cf71bd433d46398dea18e230ac6f50c2919e637a869c8ce71c1433c46298e0a18a230fc7050c3d196633986588c8319cc32046318ce618c235ac6cd0d691aae36686aa8d171b34345462f8d9a18ba374c6f70ddd1b4e386870a8ca31c3432846a78e1a1a9a361c70d0da519c633886c28cfb19c433e46e78ce21ba2360c6710d811a8633886a08d0719c434146c58d8a1b9a326c6c50c9918ee362863a8cef1c5433b463d8e2618f22b2c7030ac91be638085648de71bfc2b246f18df2159229cc6f30a71183e378853880bf183c02f460d8c1a017a303c60700bd1816302805e9b03175c6c042a58bb20a92155c5d905550a9e2ec82a68bb717542ed45e18baa17822f8c5d70be113ce27584f289eb13ac27a4d5d809235726e7c58b1b9d) (ReplayFast.packedGroup 6 0x61e0dc818703311fbe1d18e24835f0d741d18e4a814b08240d7802101491fa601983531b291f6e36886dc818308fc09080f2810b030404280a08f5736542da8661051d1e96041808c8e8704ac06f80fc837f010c0df80098c12181c309861d00111d0600f8090843b02ec10e473786de14b231ec3171c39182e1d08efe8b8b1d043a1807c826b0d9418f4103826a040a283c58709de091220fc3630fd10016020800516391066305843e84b3090412ac0ff161504060c6823880a704c4209804f86c2116a002c04516ba1eac0028f0316b500160808b0b0f5601145ae841f08262d8c20d8b6907de10640218b4107c61cdc00287a5009e141c1328b3d09de09045b58b490b8a18f2027c049096e12d459c8b5f025a034403e8d4d039a2d241208b3c800b0f8c1f78007000a013c029823b01ee1fc431086250cf61b0418c843f08ee12b423f8b6682031eac0228b5d083e104c5b1841900862d04080825904aa162c59e8b491e062d6c3ed8b6b0fd3074c6c747db8b6a13bc3ff47ab808a2d7420f841316c6106c5b483ef00862d0403d833306c60d7c1ae8d4303622dac5af8b5b167a009425a84ef0a0e0f8c5858f2509ce1fea283c007009e014c21f831b0a0b19ec35f441f883e01e4088441f883e2d8c0228b5d00862d046a48b6b022610640228b5d004e009406f834116161414283831f16b60f8c3f787e90b6a13bc5a482531679141e0218b410c7a2d242da87ef07c60c7c5ad4505808a2d742b3858b1a1a3d345ad8b3d07c613bc3f4441f808a2d740218b411a922dac20c813106c2043c22d80df0b1634342e38b0b16b62d241328b3d048213bc3d5441980862d040228b5d083204c42098361021e009c7968507068110660218b41008a2d7468b8419083e15cc796818d0a0a06c403b810a8a0b01145ae841b16d2107c7968b6300862d0419d85051ee6397c5b587db0b6a38b45a447db901212543ed4d1780862d040228b5d1a2e141c7c3cf2d0225345e5b18043168201145ae8d1716b63e1c6a18d49167a2dac27787e90fea10c43ff4f879a923e1c09785d09f0f043c6a480250ba207440d84f7d81be04ac0874f738a0a141c2e54f4d833a09940ec850a9e6f08d415a4e558a1e38ec28448278b4a3da239ec0c31c6507a60f48f3710663a3c41f84931e6e20cc2cd883d0baa3d2441883cf0e7a0afc16488271dda3e1438e852f1e991cf679b883303d21cf468488291afe362a39ecf371066166c41e883103d23d24238847f0e7a20ec75785db08620b3438e8d010da6136472a4e8f85ca17e239ec83d0baa3cdc41981e91e921cf439f8f7308a2114c6d48831079e3df42a785210a5617242df883900fa17cc0c0883f06120b244148827092608a47474f7d83d23cdc4198f731062114439f873d08a636a441e83c909ae0f0426e8d39105a20bc183847905ca20fc0888829091e041c5f34f73907a3d2439e873f1ee20f241e383c11a723cf441785d102fe1444290854d09c60c2441c8471057e14f43828f730bbd3dc6273817f03023cf42948f6b8a9e0bfc2e84f3d9a7201f429585d09e6f3df441a8f3d105e0f047c3883f03d23dc473388390a763cda79ecf87107e150441e88311ed63e2438b8d0b092a3cf27c4cf490bb53dfe24a85e89efb3df44184f3b9e761c1a7bec83d1e663e1c41f848d1e921c7438b86d31a16368441c8f7d1076164421c85e90b6e15042888725105d3df67c3883f091a1c5c6858da1107237f441785411e7907a60f488331efa125c41a4f7d907a3df439485fd1efd3df67c4883f09023df27c4c1e910663e1e2d68f689f0b393c2f44f679ece17442288f8388a63e066d4854e9ecf0f2426883c71a7217420f4cf67107a17547a4849b093220fc41785411ade1cb439485fd105a0dc42ed85dd08e20afc684814307de20dc4058093105235fc27581070dd207a456a470589da1c127b3cf67107e120441e8f810e2e342c7be4f81906a3dfe7a48e1b10593df676088289ecf20d41f78f67022204bc098812d10520b941818c43059220ec4138433050232827b3c829020e129c417883507de0b946218da7107620e421983271ece2f941b08bde9ef715c423282bc9ef3176c71885b69e9b3d3437e45f78b5a17da7bbc02503593dd609781109ee71ab438b4f718932163c2cc85910b3620e441d8833067611247b7c3d308413cde418883d1e923cda7b6c33b0b5e108279ecf3d0bd1370e3048dc29e6f3dac2ed87171a163cdc6b64f6b907a11e44164b9799c62e5c6804f6985ca17d27b3c839106620bc1a1832717bd3d9639586d30b6d3d8e33787311ad93d8624b8d529c6f3d042db44fb8b6e38dc27d4f5f9ada14cc1524f5d8ca21b4c37e82471eb70f6c2dd4f598b5e14227abc5b507d112862508d648daf13c41c1868b8d161b5a7aac49b0be53d4e0ec81a09ea30da41914f4f84521b327a6c22910513d2e1938d6f091e1cb4349839684f3155c2a885550aea1954358827907fa09fc21685ce9e9320dc2c288309e8f0784152416f85be05ba7a2c56f04b93d0e24b84209e831b443844f3f9a1635b279ec59d10513cee68585e89e73160c16185dc9e6f0b7c41444c9875e132279ac3d30ae53cce23a85810bb519666f181a70dca196413e4dd981a23762798c5c30b7e15ca0cbc241032d3cbe0878f2d81d6))) (q (ReplayFast.packedGroup 6 0x3dfe2a08f7e9ca71c947298f6ca103144c76145018a761402622c2c503c2311272cc59508620f3c35886d307f6396438d4eed858a3bb2052c1cf014941fe06180a2a0fb11e42ed507b8e561b2a83cccb9198216d464a50778b5a15ca154cda305512a86550849514e541d635390738e3a176a126c24d0ae541c623f8d22a0df00e401b8262a0db09fc18b857b0d861a9c75b8dc9032216d412d80f107d941ae5ca8cff07c633822b2c5d70ac941262ec8d19209141a62a18d6ca0cf30e4832cbe5028e302a831c54320c53d7e2a18f3f9e7e1c5a77ec6691df9159629a85650dfa19bc77ec72b1ebd14d629a8efca0c715044b05061969e055c610505f997232bc1f18b8aa0bb30e45b1814f17c9416e5d9871ca0b31b4c2de5057997e2d3c0b48bcea0ab02645a75049a0921aea5b0c09909222d82829c36506450ce619c8e549e9f165c7a74ef18b2a3bc438d436786ce0c8a7b7c3711edd2eae1e78baaa0a311e4449504f8b6e0f742784f579b920c5c7ab504d8c3e1a6a820c22d0b024102825c35b0d7d307e2c085d5079e307a824c5350ac20a92820c3cf20813bce22485a91de518261ac8608a08f0c5c7f34ec78b463b1a822c5a70a11410e1b886e8a083168c2f1503f80960134287503d8b2e08a45d9503b88f221ba818c0db01e50fae017803307d5307e2768c1e8d570fa435586f89edf13b429e86e89ebb125c7b7471b8af61c6a74fc57b20613a761e78e9c8e37165438d4c1f8b3e1bf260bc5ab0a152f366e98e8a976715ec7ae4baf8046009c0a24bab8b2a3a7a5a6c19b04c12cc65988169175d2cb65968bab02d2307a59acb35176605a461d4b13969a2f340ab8b12969b054c0a78b4c97df2fbc60b815f17512df65b68b7d02d22c12567cadb158605a45674d2b9a560aea81cc56d08dd40de17482bc89eb0c5c27a50358d9a1b3a60ec367063d2d2e5a58c1d029e2f2a819c05f0d420ed2818c595086216ea19cc04d067200aa158c571056211b26cfc20f1b3e085a817cd5d085540b601180a2a05734ac15e4f918b4613b41938f910df209d435a840281271b842804087810e024a814c1e3045a069c13b81ff204f191c32b502598b607c45754f458ace3d12811ce27057540860a48b4e82573dd4088812b04bd407e0c8857f09e540761ea84668ccb19942ee501b858a205a80cc4990751405e2898de2a02b17743248ec0a027347c3248eb89f87150c24a80991f8617c2808ce4f1ad936fe1e38dbe9d773ce46d18eba9e8f08ac1608f46a01f0a042cb85b89d6315147584f9189da3e42325c1230c953c9e0908f269deb049c77a4ea18b463a82188c04d06213d8e2ce8f628a0b0d342824e6f8b0239ba7dec5911f7905be249816e9e9715047a546598b42196277ec52f1df93b5e2d18ed6a00f08b4803431986b60c626d9c0491b65363e0908d8e814b03140524dd98266376202cc1dd00b1065e0e181969e3f0dbc78f4f0386d23c0a806c48d1d8138ae2c98e2a9d07122c741432f89320cba805c3a11c2d40261b6831e9e1f07747874f9589ba3e52382c53d0e093c261af8f089d4b125475246ff8b321bfa378c5990de11bbe2ec86ee905707a4415403f82663c42002c03f000917ee2d585fa9c970d747254d4f8072353a7b1c2d31ec6358a803c1e105a60a92802c5ab1ca93fb61198fec8fff048c3ff50038cde1c8c2ef4d8d85ca3632800c4a51b113ffe04c854505c212542f8872d0c8e1a4c7fec2050a6e0e6a7fdc36f08bd3fe618f80230121141608e830d07ee0c6c28284409fef010408e86089feb031c1d08e249ddf036c0918eee9fe704a43044319825216d42224007806619cc30480070631032e0658f069fe303147194fef819a3c1a7f6c23100553fae014819a8c2f062430b4fe987ae05040154db3825a36ca6d8c22d04fa36c41524e6f88f239ba7f3c3710705156e2dd855b07d13f962b4856d0b9d3f8e1af833e9fc31cc42f74fdf88d611b41e984aa82df05bc31887311a6d3f7629085d09fb73f2c7eb4fc589263f127ecc2c510ed3f5e7dd88c489eb1b5427a4fcb9f963f5623a8fd388e622427e1cfc302e13f460968e009f9f150424685e89f9b030c71247fb8ff63b2c2364fcb915e3f2623b88849f8f0f4c25284669f8b3b040b78fc38c5e1cba7e0c22104253efe0648f069f7b15dc7c24fbb914e11e44444fb98836043a35fcd950d7e110a7dbcd0d074918ee05e8dc281df03bc31d4fb586fe0204056808e9f670d7c1cf833c9f630e8c77f464b81ea192c2204faf8d06017a7d6c3a1018e028a7d5c4d90276117a7d4c4f703613c3e09e8f0e9f4f0d8c1a04fa5827a17241b7845a9f4703240484fa181720df40474f9f8106023a7cec34b06513e6e0ee807c8c57198c3154f998c6605f23f8c1d91a8d08e607087f08317062c11c440d801e005c03e4253881a03f2072c0e501f9092e129824b0ae53e5e1c0808e9f2b0dac7c9c0d107953e4635d86dd0a01103620680e49f1f07742964f8d87861bea7c5c40f1e993e261b4831e9e4700bc7914f73805e048c1ab8f229e9b04c47654e1d806a032403e44a9895236226c7c0db048203ca6a6c4cf030534c6098840f021d345e306866305112d6e014819c9013036c09183e10fff03d4325843e8ff7105c075810e8fe304dc07e41b987460cf20ccc0751a61) (q (ReplayFast.packedGroup 6 0x9dc47a8aaf115d0f362ec822d0e563c7c27585970af21bf41e687291a321b4c35886550e5a14bc21582d3055604fc4488d491142348423788bb090210cc6ce81070b6e068c20085110a260c941f842778af2165c140900f04ee16ec7158511034610cc4918e95123d3c7e29788cc9dfb2424239891a9a9315048214aaf88e62aba297c42b05a6165c11685771a92204c23b852f079a3abc2ed84810e2e11bc6858d2f1df92abe3698aae9dfb35b409f908e969b09fc14882931f5d13d62758b4c8857093c27a8efd1236406c2154efd849e13d46a488ae9df712642374d49858a10aa5a6c5d90a86078c3744aaf887241b42dd4a8b8afa403a381c3c109ce0c24381854e9463423418447039cce077478f4565893a137a1f8c50d11a5093e12782bf0856208a127c24f057e401c337873112e1093e12782bf08562a1c12782bf0b2e08b477d842b12de0b4c77e86d30442246c0f090071ec619bc29d85410e622a345308da507821204545854f0af2144473385650b6e0fc4540442b8b2e15dc29a433b867610aa127c24f057e09c42bd870312e21ca468c9007104525c62468da4849f0afc2bd824f0e07165c29a448f8a82123c2f8424f8e06165c15f857b049e25c416985e70b660a7c51883c1093240642a783a51a922d3410782f109ce014c5574b4d8a9e0d8c1758b4d02fe06040508023081a14941a04b4da11a0c1a381c597057e15ec127870312e20b4c17c82fd0442088c11285b314620f0424c901909ce0e947f880a1009e11bc01081370ad215c45a64a318e521abc2cb8dff0be215045188a6c9d9f0f0454fc49909c925c6169822d1a32412480383cf123d093e1278703853e0b2a127c57b057e0b4c116824f05fa1c0a127c57b057e0b4c2cb822d12e22a7c183827f049e159477e8b8f0da63d6a54fc49705a608845518d5711422a7c41e4aa3878234847f8901892e30afc169822d05de1c0e38188a11046401c68d8ea48e07125c1c583c11a421acc2a783a5027e144419282a70cd61b5437086f114ae3724551453585a617744b8901089eb295438184f5045a0b4c84a8d63103113d611682d3212a15ec29a8ecf101a06040bf849709ea0a4417a8cd30e721cec03e8495065e205227ad063007e204c12d907d03221c7c27a881c9d9f125c11682d3212a15ec2cb85351d9e41644064ecf8442204c767880aa0b308b416990950b2e0c2413f8293052215ec39c873b102636fc83e854f09ce1c74288842d20b12aae039807105391c0e3818aaaa11b153c7d284e6955f08b445d85d70b2e15ec1e78a310926041c3578aaf0d752aae1698aaaa0c7125c68947038e06208a7d7cfaf0b711c0e52a87030a76150476b470383c2125c1e98703027e11ba81ac3091aaa0c0a379c4ed0de6378a7d7c5111b7e153a199c5230b5e0ccc2844f598606088417546ab89d60c5c3554ed791a61acc4504ec988e2348c4504d6385be41ea555d07b11752a8e55186b314ed2a862d78424953f026424a8b549527281c23c8a3694ab09c44314a2585023b224b8c7170a6634bc6b146f9820e2f9235acdc9079e40d2138c97104e21ad417288c68d6b09c451282e7200216cc22a85970af6231443b8835117e22cc2ea822d09d60f3c21881070df22aac35a90391dae124444c4a25918e25c61388a2505c611fc2f385970af625c484d8a5512f22a4c2a18faf0e5a1b5434986e11a4629cc550809906e20e6c1928a9d0af6405c6e48a9f0a223d624b8c59704e20b3438b89711a1635b46919062944b2314512908ca13741f4444508d84e20b3484d8a2e944b3f5c2cb8271059a15ec734908d0e2e3abc6858493116609c4166909b144942366bc88c08fb7405c3ed8d2c81ff006407f5039894e40e4683500381d2044a79fd00305493a1e16290030d0934d655e8e868a5f42342978f3f0bb52a4e5498271059a34d45188a92a14b1abc27586baa0f728c469ac4930d6241ea555c22d027e35fc3778aab1a693b3e83e86491f5d091632882448a6b0b0c29a4d99820e31e604c8be5021a2d8a138c863118a09c46cc8e8f1b3212942408c79057e15ec2ee871d0d623b3a07fc06301fd3b3e76b88b29d630b6c2768eb098f309c415c8ecf04e23cdc6cc8e8f1e02369c2308e89036a3f6c63c4ecf84e23b3c6cc4c7999a22fa413a8c78a14713ac7438e689b33231c7eb847f1b3140f609c818292e3165c38e87170d62342c7d78a3112e13b6676c871c9f5f0b748344eab87a63aaa29ac28105a608b42c885d91dfa14d481e4f9d9f5e3e7284cc1e11ec53fee01281449f2304c47fd4a3189263b5a512c9b70d663a9450846b387a6128c8488d2084e3426413882d110c509c684c8a33214617547808a25079e26dc2cb857b0bf2369c24084a71462284429e83271f223a84138809381261aca851c9b721320b7c51a50a18bb619246b7509990c6426443b509f8bfa177a84cd099118942763778db71bc5426e4319099845a425440d46a98d521ca2773c1df1dcd425e1b683ca9d63069c758509583c20b147768da30549424e2ec81e1208534b62bd8d2ca12316bc19d8f6d1e2e10aa847c533055506ce0e981b2a11b1754845c6fd20e53bc62bd83cf1de142261708d6ca10f0b846294e478926391a77dc2d70a86078c77d50859a5e1b3a154c2c505521792841c5431f79) (ReplayFast.packedGroup 6 0x17cc24090011d7a095c275858b0aea28e445c4ebd8ace3da42c5887c95472a8c71980731ca714b42a74e438bae15041b886e90cd61cb475e82a498f315a42b3902f0841024e0498402952710bc54c4a39879e10bc503c5d9045a041c2d18e428c5b041c31649e58b16235a4eac5671a0d27262c588ac92fb11e4447493b8b16227a487c58b11b11fd623c86f31b8e177a3ebca07030238ca12bc2570b16232a373c59d0a69095e12b88a88a3b041c2198c788a03159c69d4257919a095c52a8f330aea24ec2c888cd04ae295421c871d0da616ec6fc81cb08ea1a9c4c087210bfe1c5c685850109ee159c24690190bd2130c72c81250a8202f41ac851d0dce017c3eb86b30fe91aa62a1908884af1aa438b8d0b04ae24ec41b8d7d10c91e3e2ba85691ca51aa64be88cc84af3a9c280893b0b22159c12b84810f1e1c7438b8e591a1617a42a089e5093a1aa23c7ca391199095e49d8591119a14042ba8257059a272423c8eaf092a124c3548aaf13c9095e28085691526233449d825704fe3a7c4f285750b2216ec2168f6d0ace16e4288850b0346109408289c9105a1c7432a84790b221e3c13d8eaf092a275212bc501127608843c78301060e321466984950926095c77189e518b62bac55781ed121d2a4e46687090bfa28e641689c892e738b44b949e5944e09c44f249f7892e10924f9cd09099e34aa4c0c02f00660fb2280c93b13020b3446685010a8616444f98d6c927724ec46749819276233c28081f513020b2479b81b5119227dc4324981919224ec4c08a390a0241244668575152635e272bce271cad27de16e8e849303260449d89f69303140446682d71301412616e89b89cef1ca42fe8f32930327cc6ba493b927609c443249738e86096a49dca3110f114062808973130224ec138894914630b9473b497392e6140473b904892e7140475382e713ed140628088cd12e627ce39485fd12fb20b444549739aea2322280c5011d4e1e3e16c82df13711aa6509827113a914063548a5512fa15a446689f309021e3c3c685750ace255c23c882d1af21c7c16686e1146210b42188973084a10841928501034641f424a8962a0fb15ac1e083a91a420cd404480e7028a00ac79b8257031d28c64f9848112ae20b438e86d30e3e1b8423c85751af216442dd849512c60f041d283250a0209ac49d49f39b421ca42fe882d12ad1aa641b8a3113e615d446684750b26412429d848d0d5217a2824cea713ed27ce4f982711d4e21ea518c5671a7624ec13885f505ca2522503c3c115623fc43818a309393281c13889c893ef27dc1388a389c8b133c26d84d91ee1079e0f3838687630ec41b88e44a03705545b3501988ea160421c8e62a0230d841a04ed5890e3b527f3c08902893e6e1b68f9a9f5f2da40a78bea9e83115468046a383321a8a779c5fd1cd13bc62c885e89d6f0f047b845898452162435d4ea18c9220b26e4c9b10e4a26d21cdc69307353186088810b0b523cb2571cc8d170e0f8c643452f885a0f8c2974abf810e0aea55ec513034e2b8a55dce91058e0654122c2450e392ae606c8f2295630f0480c448f8b36123a492c5851d6d14062cc8500905b160483e47db892e3bca379c5851b91016602380588d9b144c7618f411c551ade30086b68cdb3a0c34a866c8d470dac1e5463b8b561422277c1e3179a10aa1fdc84508f221521c8c8bb08f2221a1aac2c1124909c612782711bae0e442bd8597045a17641aa847508f22954443849b079e397c70f888d105a1bcc289888a86ab093c1388dd7112211cc52a849b1cbe387c469883d0fb62332138c3910b660d541388455087211fc67f4355a0220fec1aa83cf072215ec24d8e5f0bb61c7c36a8887116e34b445a43fb86aa0f3c82443eb8ace3d521f4c2c310190d562cb822d07f60e442d9835504e2115421c84ef08fe2aea1aac3fb0af6165c11684ad09de13b42ed871d0d4e1ac436983eb157e1a8c2188fe71d3e1c6c55e83e9050a0a0c26c84d706aa2ac431d8ab88d4740441c8901b116d13be2bd85d921150fee1c885b307f61a8c1fd84ed20220e4455f84ef08622af42658fae8d4709c422a8439157913be80d8a9487f708b42bd85d90b2e0fec13886bb07221abc75088ba87f708b42bd85d90b2e1b34351904908620fa435d8ef120221abc4668511086215ec355851309de295c1fd8e5f18be132c630505983aa0c22824c391117539b624d8e1e87f716ac284850b064a185c1fd84811cd9406e2d58f54a0230e4412790110af6093c2cb822d0bb2406c85188cea037093c46d4ea1890e3a82808c3cf1179403e3b88dc29fcf011402083fe855708b4168814705550e46800839091eb23d47344faf9cbe234a1c8c24f0722375e82888da8723093c46d88cf1cd21c7c36a8689072209c46eb889287231a2436a88cf09d615ec24b8893062e3724696851111aa16bc5578509114634347f38ce30722424c4124f63862e25c27adc71f0d1225c278fc3dd172138c603883ca9baf0c5c696897111aa1acc45148f58a2623d2557c49707a6348c7b684d71ccd25c61d88fe6923f122c724490986e21bb247ace311bf114be1c183af09cd10ae1168dd687e3127c6c443cd83c60a9219dc5af067509de2198a80849f10ac4b8822d0e563c7c2cb857905a61954369852f0856093c1e681e11212)))) (q (q (ReplayFast.packedGroup 6 0x39a438b8d0b0d521c7c36a87df092a124c2c58d2d105e20cc19d883884d30ce413489b50a3e1f7c101848d14aa125424082570b1615a419788a106760f041d28325078208842a785110de61b3c49186ad13790cbe101849511420ce428f87df0406123452a84810b1615a477d833b065e0f045518ab0867309a4101851f092628ac12789ea84d3080c24087df04ae26d418b85690a3e123452a84950b2215d42b389c90fae0b247538d8504d229e46ff87dd0fc2259c7648d2b0d5205043958c7906721b4c8368d0d1e6e326c1798b4c93930b8416f8ea7127d26d610184810ad21254249858b148a294419d8a57127a0b7c4e549b1936a0cec4d847d78fae35d2491c92310f526f628986f093070c5c4e4433b8e4a3db45578f91067524f610184810a3e095c28985910aea15a42b3893c930310c44b6c317105a393473744fb8a2613ea4b5cdc7105925a66858d7c8fbf080c24687de926f11c473447df8a3e1f7c1018257126e27744b58d7d092612543968a7f14be1b843599017150924de28f89370fbe080c2c882570ad2124c24a896d12d2297435489811a6525b61018495112a147c49b82570fbe080c24085910aea15a46998efb212211c473487171a161aa449a896d05be35e249bc7df0406120428f8257150e25bc4f0824f05ba288c1648d2b0282124c24a8a8114c22abc49b8c788fbf3a9c43987df0a3d260639484711de524f67758d75064a1cac21086d31ca124de54683250a263baa491c24f13f11f5e6f38d2c87a310e452a42699df612643eb8ab0840709a44c0892304063b044de420387a2095c134898114120c5c28f820314aa24dc2eb84eb0ace1cb439586d51a5a249451d890303ce396450b8aaf1455248e7538269107a0f4412b856b0a3e080c52a82691d4e0b24491893d062e24dc2c885670a8617a4396872b0daa41b437982b50a2214246868ce319c2326c26682f30a9d24f64ad89cb1ac624f2491c2690a3e164412b8df30bd21cb4370892312b6272c80b8a569247147c2c882691be617a439586d30e5a1b5449b83d10bae095c2758d2d20da260c4918e9f03be352476b8a94927b294435984972046364c52249378a3e080c1e88a5504d211c44358d63126d09a628f83d104ae15d413485910a263684396872b0e521b5436985fd0f1f413c73442698a3e0f442c885750f1e3abc23c888d0a3e16443c7857507a23abc238820314aa09a449bcd5b072109a628f85910bda1cac36986b107a2095c2ba85d709d6159c1f783cf17563a7c13489368f1f0f4428f85911302080c52a82570ad21e3c38e872b1cd217a423885410a860b7c6998dc88f1f0f443c787290bfa20b416f885a926f3964430478f8da60f4428f85911302080c52a85670bd215042a1893d1cb20b7c6e4878f136a3a9c49b4dc993623a9c499493d90f63a9c16f893c843b3a5428481a3043936b62b485671e851e3e24e878e9303260428f859104ae0b646d68ead189d36b655f851e9a2304940be865f0511260628f8981157f093c43544f586e213d24c0c2d90a3e16441e885751d5e11e4162881287a3147c1e887df849e217a1e8c3d10fbe23f2487c2c510e51f7e1e888730a3e1f7c12b8591058a313c38b8d0b0ff30b642f647df8a3e0f44511824f13c10f461e88203150e3a9c4b7891b03be095c275851f0b220b846888ebf0e5a150c2eb87df14c2410c52647df859215ac1e08499149a2afc67d837316010f461e888171d4e147c12b820309d615a4238829f105616442eb854303be17a439688a7110a34cc6a488948407080c3ef8fc9040622ba3efc90f040622bc1e8c51f0b2215d475782e105be3a9c49a4203921e147c2c8857507a2080c75782e10e173a9c0f44203840621aa1e8c20308ea21aa101c90f1d821ca42fe8f331fa6080a10ec3251ffd080e28f85911d821cac36982571bf2144c39485fd1e66234c2b3851f0aea10e42c882571d821cac36987290bfa3ccc6fc85110e5e17fc26184c51d4e02f435389810b760a1428d85190e5a191c36a82df20f608ec1e881e90406068c28542038132150416f8fff0e16080c02281df04390f464c087df0c0e36b430e83171eae0fb41e880f28fbf1fe439287de921f147c4878ec1049e1ca42fe8dc91e6621fa6e4c51f121e27961278872921f147c48787290bfa27946e48e7f138537264f089e5921e1ca42fe8f3310d5243e28f85911b4217b47bf82d90a3e159c4de89b3121e1c74799490f90f61b4c72c8df90a22372228fc9e5121e3af42c585750a3e4054434451f921e123428f4ee385b2157275cc48d1d713af675e858b10fa279416290489d7b162c45689e50a3e243c2c58f330e2e342c7538ee303d1272623f8ce092771a2c7b1490f9d7a243a28fc58b0a3e3af446c469f858a14d228fc58b1186272412b89e50b16147c38f897d1cd1147e80c904913ca1b5412b89250de60714288831708f21a242ea84eb03ce40bc49d83c10a3e14c42a78219044241f228fc6890dd20e0c1c3853b06b202e428f869f077124ee12b89e508f20c5c36a892509d617540f3893aa0fb191c2c5883b05c2080404b8ab0a093162c41041e78d120dc40f38d48a05f14dc0f34d0f83be343a4bec97d115940662c5888e9dc735f4434455d8bde17b4299855c9d7b0fac2c588c30b1622b42c588690ace) (q (ReplayFast.packedGroup 6 0x2dc04649c989a2119a4e2c20b1c65270e11689ad83c23cfa47bc1d303610d5647b8a3d06aa26b24dac5a10a7e0b3c81449b19162236c23a88c693070fdc35f47f58b0a1fd24b9c82511020b1446d496b8c8207ca4b4cec3210a3d1a206c40d012123de47b82c7058a265a4acc67f0651254e23b85e092a307540cd493f86d636fc22f493d98c632440f68b00927729544614937987a33fc2608cf8926b171c2024925858e1712491c4bf097a33d2485ced90bbd1b7e38086df0e0924262d28f548e4f14a4295807c8b27164c39348f58a823bc23f8c5ab207d1f861b0836b07491f7e29090448fbb00e43f847d7804e0cf23c7cde310f51d861708fc288e711cc7b147579b3a409c102462d845a18b23a8c12f1d951c6e6dc844483ff14fc0ff469d858a078416b865f8a86146231dc2d3208117ae1af83408bc70b9c6d545998aae17722c5c1071b610cee2cf833a8ac316642f8455f89d635cc6274553815e370a2a8c55f0aa615642b085e28a7b197c0be451f92d21c5a28ec82d1b8e249228cc5eb0a32155c77c45199ada15442f54501858a401a0ffc2cf0856069c6e981fe887b07640cd43eb846a0af21c1cbcf029e2d3a19dc53d1ad10ce616c84950be10cbe1018039006e098212bcda30799080e280851f06760ce42188257065e080c4b6851907d5080e197851f06760ce421885950406095c2ba85671a0e0e0a1f5ca43087a0fac52a438394f229142898e371a590cbe28f833b067210c42ca820304ae159c1978f5514aa11cc1c1450184ae147c19d8339086214042ba896d09f6080c197888c8a030fac19c858b07de115419c851f067610c41f7850118723c5443545018716147c19d833908620fbc10185671a76140404c8b631c4e043483243398a3a0ce22fdc5450132122c7fe43398672095c2fd833b0406147c2c585671eaa2184138859714aa0f4422a8f33087a1c7443d86d31bf2144431d8d0d19ba0c5c50145fb8a3e0cec19c84fe8ab72d245e4814f18311476800820289ff13fc4f545018676080c28f85671a7624fc1388a31129513fe1388a2a8677147427f851f115e156c28c83eb0baa080c12b858b0ace34ec4e789352002122c0f18545013211544ed850108660cea28ec4ff067226ca27fc33910e615d4457851909fe14744ae81e30cca0b14485451d89fe20c42c583eb040614642ad851f09fe400422a851d1149156e1f588a68a33275410143eb87d6080a285cda3189d14062758909073113fe280820289f71654193853d09f50ce6518820284d30f0426f42518b2a3702101c20304a222c2133c6f308e624ea128c25104ae0ce41c3825706720944101851f0aea09a452c8593087a295413386cf0e0e1c5c3c7443d8b2611d447a42678d5a147c101826914b2164c12b83390baa09442ba8569087a294c8288e690e3e1c7436a86d309e238ac2db842d07b236b4851832509fe099c4e6443d8e361c143848a470bfa24dc699438792d61bca128c2570a3e144c10188d5087a1464285833904d2095c28882030a3e09444c0855b0e4a0e1a2adca190a6309c44ec450b867209a428585691df6080c12888a28a1715a419c826908f2095c18b85670a22142c101851f0aea05046a782c912e620b44c0871d0d4e1b4c836855b085a27dc45e443d887a146610188b0887b159c28885091a1a09a412b833908f2260a1f6c43316c10e1e516827113d90e0e243869c8673080c46d425188f20dc412b83170a3e39a44c0871f0e3a1b5434486a70de634b41c390470a220e0c05c8257124a00c428f86f30a36146418b82030aea15a419c83ed19ba16d464d8251195e07c441243ed895a10b426c83ed1852047c8074383840615a46868321064637bc2b38dad0a122a5a19cc38b19c234341918ced08da01d41c78e2516cd09a6101832f149e147c1348a0b04e22732197c5670a3e0cbc19c832f07d6292a19dc5f5147e292417389c31b322542197c885065e121c24582690706147a197c32f0a3e3ccc38e85671cb2147c134833b1cbd0e0e1c18271138a1acc4e0438394061acc4ff433b894a280c13889c4865f09a428f8a4d141209c44e5426984d2159c1018f6914b509a61348203065e147c2b3888508ea0ce67aa8a54865f414452742698406224c17288850a3e095c2b385fb09023c04734871d1cb2221a101c32f0672080c16c82df1d4e26ba101c3390a3e09a410185690fbe123452a857506760e0c69984711af222321c1c33b0672080c24a8493148224f4521433b8672080c24a88830672080c24085690926162c19d88868673147c13482570fbe080c2468495092612042c8858b0aea15a418b8479105a1c7c38e87170daa1a2435386d31a161bcc4928d2d0a32146c0188339087a1d446b68531070e0e0c05c8dcb0ec20cec3ab47518ad2147c3ef820304ae09a4416871f0daa34b41978495092612042c582d905be3a9c4d8887a887b15d428f85910fbe09a412b831708f220b438e86a70da60ce438f86d5124a1bcc28d85190e2e342c344832f0406123424a843d0a6235b416c8ea710e110f60188387070602e43a88dca867310f42dd812107d90cbe28f826904ae080c2408569092a124c2c8858b0aea119c2388e690e2e342c354832f12a6253c19d89591af20b7c498432f8a3e16441348257040612042b4846708e2) (ReplayFast.packedGroup 6 0xdd41c0896b0a7101a616386cf0db21b0c30186410e3a07cc1bc8e90807700ec00a87890e72146401d80690f46347c38b8d0b1afa1efa034c06b00d201b4037892503be150c3bc85d700d601a4036806f189e157c38f86d50ede0ddc68a85c48edf313c38b8d0b1afa1c7c31f81df03e606543cd474d86ee07ca28cc0150efa14643a687748a331df42a1876f0ef61f340ef82c50a311dbe3be876f0afe31143a4476f802a1df43b782bf0eba1dd46f2865f83c6197a3b7c0370072096c3bb82950edd1de601d87d48a330b5c28c474d8f1a1e0c3c0857f0d3d091e162851880771d1400a859d0bae1d343bc8793049e1e0c00a87930b0201ac01d806d0eea1df414e877f1a3e0b1c140871d048e3a323bec0370072080c1648d268ef301b400a8013035a16046ee878d0f221e1c3ba8479062e1a7c6bc879d0f060b34730877e8e9b35f439485fd105a1d323b7c203006e00e43be824f0eba349c3bc475d85921de229ac2290edd005600a83d98ed21d54035806900da01bc3a6875d0e7217140f3c31708f21e7200ac7450072079c14a803704b60afc75387550ed2160400a859d07b214d43bc43d98eaa1da42c080150d3e0f623d3cd2f1a16123477147a18406396a34fc59d0d3d1e7e16982c513851e767488dc71a291a9e0d18ddc8b1b0104514451d8b4e14842e542458afe386a0f3c0150ed21d942bb87390f52079c3dc824f0f923a9c3d18d1f058e065414082290489079e3d487690e7200543b281e70a3a1ebc0f08eed0e3e1ecc36a84eb0bae26041c38d2d1a921eec28887c10e4a1eda28ec1e70f521ce43b48ea70f36065428e87b283cf1ce43b4806b00d201b403781e7124a3a9c3b28015049e1d220f3c0150eca093c0f383d99d4e1d220f3c7690eca15dc00a85910f5213ac2eb8c4f0e3a0f642c686fd079e1c7c39c87cf049e004c036879d0f4e0b8c110820f03621e7c23c83170a3a0e1c0f385110e4a1e822c6c76504fe1ea43b48015189e1c74353871f0daa175c2c8873909d61f3c2bb8563044e0cbc1fd8f570f3d0f663b287a90ed20054627871d0da6175c2c8873909d61f3c12785771c5616ec74f83d90dfa089c3e5832f0b1a1eb475587a68f9701ac036829d1d4e080c43d8eab0f950f6601b803b07b60f645c847cf9a3e0b1c140822920b51ea639c80150ed21d942bb85910bae01ac01d806d0f9e1c7436987d9053a1f9c3df87a905020b1c2dd82478ca20a041148bb3048e0f8c55947d98eca3a9c3f387bf04e21f323e7c7690e721d942bb8d1f0bba0b143d48ea70f99189e02086268a0f141c68a47c7891215047c2476f89d636ea22fc16302b62ed2174cb3702be2c3a10bcbf1165e2eb200ac0150cce1dba00ac2170fe6085c00a8011001e051200ac217002a1f2473687e500d601bc22f87b905a20ba470c87e285d301ac008810b0f721fb4219810705ce2f4200ac01505d239b446142e98e9209c43a2401580d6005403784ad08be0ba481c87d907de0cf43e382710f6e1f3c71e87c08f9f10e43fb47c780de00541f7833d08721f1c1738da70f9e1fde1938ce88fb31f6470c87ca8fb309c480087ba85d31f0c035806900220054036806f05ce34ec6d385ad1a7e20041a0810f0fee10bc81c87d9064e31d45ec82751989085e3b78d9100da0ba40098807042e369c0d8480780d2003c25380a28fe71f143f9880704e21f4a31ec5850c7924ee23c82a88daf0d6410d40e59dca080c07245e99276229a210c42110ee1b5c440848d10fe080c42185e90e5217f452f45e98dae22042f4887d0b2217b416f88588bd3294c43a85e910e21b5c440842110ee37f443d848d14b5294e210887714a610bc4394a538dae22042cd842110ee1214529887d14b621fc439887b079e3ccc6af87de94a7294c53f887e94a71b5c440859b0406210c2ba8a530e3929fe101884314bf347c4084a538da6294c2dd4a5b8dae2204210887710fe21cc73b8da08bd3108443b86d7110212242a0887f10e63ccc38b8d0b0bd229462ce88588daf108443b8203108615d42b385f310b2120411484a510ea168c083887f10e621e42ea83cf214a1162210c56708423d5444044219022294443e842114be21c42ba8203108621fc439887914b621d40ca82c705961b5c53f85210a523d4c43d8343064e315253fca7f0a9d1b5e36b903b09a2135c65d4a7f8e961d2411182250442068437d882b0ba20bcc8434a5f8e961d242b483c1093234cc77d8f711c8a332c2e18f8294b71d2c3a4844914b621c424e8eb694b711243a587490dae125c7b846d78e961d241d783c7079221bc81d8d390dad1086528887d10f221fc439874b0e9215d42b485670902124c43a844908423dc41af83af07820f2469c886f207621c436bc5d1062e1b5a52cc5db14ab1c5c6858f7e94a70a0442c4a518b66293e101858c949704cc0c14a4982663532523c30d065129167698f9e94830d2c6ca40f981f218747cc49c5818a271251fc0db1e4528f61ab83b51b5e10fa51dc045069a370a518c74b0ece093c3a34a2d8c2a0232514c1171571282e1a68ff294070b142ef48ed931a266c16288ec93f315fc6bb49f7825a3b2a4f6c4d113d703444f0c13b0305276e064818293b3012402684268daf0dc428886d693ab21ec51483271429273e00f8f24939b030c0c149cb8106))) (q (ReplayFast.packedGroup 6 0x120c1f7885914b608c42b782271a7620ac1cd887b200a0c940544a858ade341a53fc56f1ea90e6e0d38491064e0e6a52fc47510bd296e52d8a5f05b2249252fc2cd0ade17d216ac2d505a220a252dc22f0ade216416d82df105634ec440480788ea21ca386c74b058a1daa2ccc2c503c2166415246998f121ca232bc807078e0f2438680e504460c1a29bc4e309be01be09c80d100dd091e0f08246849b080c126450f9d2e35f2054c099020e0e6c0d18c170152143a1cdc0990a8a36743ab86570a6e0e6a07bc11b01b208fc07b400186f60d4405c83b50d361a643398db500023e5a004c02f0011294e7f58f88948f030c0dc83a32059290609d845688bf052422f4a07879e281a31ec5110c7928e61e785a31d3128a60c681b0941704145fa8147029e2c924f8cc191942130464f41d38096074c03e49e7995e414c65a468b83423d4c14c85d08b8b08ac16085c488e711cc18b868a877b0f0c1de807c8a0f0b0428349cb9e3a33ea29ec53d051d270e14a8f4504b600d474d49bf85b226fa16ec2dd105526fe4f882d1146925ee25c84b719e90b3e4df8a3513e20b3c4bd49bf937e251c16e89b6937f0b5c1698938929b0b6c16a82e1137d24be4a682df125d087e13281a1043e083a328c4891c85141e11589691e8e144433586690ba21b54328827f0a0d26ce03d807708ad25ae2a085f1091e15842ce89e6929326e40d38948927f263c11489b2924b0b4443649058462066a3d7c18102fe1ebc393845109ba1f023d7c18102fe1ebc39383c71ed5201e1e483c701ca17442a6830681530d8c19e8023004e02a40898b1c900301cc0d647fd83360a4482c47f78502165c2dd41dd83b2077413043a7878a02741d346ff8a22068c37f47f384ba08c40d640c181b203023f7c02d016e36523f6c0c30fdd1f9e05c8f9e8fcb3e841be8f1a8daf072436b47e385ae3b6a3ecc5890e51158629d85608fab16942e747d395aa2bec1fb8af48fa31c146b88d6e8f9b124c0838d7b0f991f3e22485a91eb91f362498d368d171a2c68a468d9cfe1a3474147cb89222da23e4c1bb04de1f1611f8f268f8733941be8af2801f003c49f4727801e1c9a3e0c00f1f011efe0078dbe8f77003c6d947b9801e3fb23dbc00f1fd11ece0078f8c8f5f003c79e47ad801e3d9a3d4c00f1be11bee00786fa8e1b003c38647a3801e36a21ebc00f07ad1e6e0078d468057003c015407d801e01f221ec20305e20bd401f8d2504b615bc118843d0b991e662bf8dcc83db2ba40f68c568f2715fc2ef47919516004c383478d8892137a3c4c4eb0b0e08a435d47878ada15a47c347839c22059c0aa8bb68c5b0b443164781890e28e2381c49d0e0503ee07080fa8e73011439c477f85b63aca034c5d500d11df60228a0a8ef7175468744fb8af213ea3bcc58315751dde09681828eeb04b46a643398a820ce23b7c57b1d390036242800c800f045c003476981b6030201dc0c700751d961a48a468ebf129c1d6475d840639d2355c2031cd50976101825c84c7080c131425f8406097a2c2c5850d551d562cd8e468257080c095474d87de3c5238ac2030e291d262ea9042802715f47a7400d88ea3992003c0d901e5000e1be80070c26023c001800d002503ee09980fb1d4e05123a2c20304c91ce605e8a4082db1ce46128c3f02da2ce239cc73919a605545b4473982b2055c5ab4719858e215a36cc5fd1e71147e28f85da8d872fa45b3814f1879197e0a48b188c9f16bc81f464180c601840c144278ace15a42134539820e0c9c5ee452d809a01241e985a9084d142e2c88f651efd10ee16c82a887b312ec6184261840609821bcc40f1cf90cbe097810b02221074796431b83de272a072c00f1a7101be0078f9a80db0c341a4831a80770e7c0514039808a10ec2178f9c806f15dc2c18718806b04dc0724015801e0124482401380660df41a88e38801f00ec3208037001e193c3e9400f87b200dc113832f040641bc17c82ed00da005400981ad001e197c3208035007201bc6d3852d0e8a08b43c187d10eba21ec28981a7157a311c0f68c66806f1da432f857f002a1b0c1bc80370f02078c28582d51e7d142e01b86c30ed20b143bb40378d861da439c82c5006d0de636187690eaa11e43a687b2806f1b0c32f8769189e1c5c69783790e3a1b4c01b827f00da005400981ad0afe10ac2cb85390b710de600780150f2610ac3e140378c821d241ec8039006e096c15f87690cbe0de436c850a8e9b003c13887648db30f64197856f002a00ec16682d50bea1e62285c50b0549003e361803b002a1b643cc8379001d1b66036801500260f640d68203052a373c2b785cd1bba00e41ec8037052a096c15f86c30a221d7c3a280119bc636dc215400f80720f6401b829504b60afc6e78571044e1b0c3b4865f0afe1904008800f18860b340a28de91e7d1b0e32087488cbf19043a4873907b21b0c6e782270ed2197c3df82cf212a1f9a361c769058a197c3df842b0cde1c8c2ee85770ff9197e00a878c8c9f08b43e246418efa0f62301c2cf1d7517167a381951a5e193a2afc49b1d1d14e601d80150f3214442898c170f2114666408ae503e231320ffc1e303fd0de600a81e303c21dd21bac3c109320e9201dc03b0ed101ae16b865e80d30b1c275819500d234540358e910e3e18fc3a686e880d7) (q (ReplayFast.packedGroup 6 0x12946b242678cde3f82123c047009a0eaa113c227089e113417e82ef0f4601240238782844f089c23f8fc6844f089c23f824704cd0ac644488bf109a079c40d42678a9e0f4c23682b108cd091e11385c30b92113c2d483d31e6a3ad463082ad060e2784061832a844f2e942d48035057e11fc1658203052a1734290822704ce091c48b8a1d1f762a0c2bf879f13b9091e2d482030b9a144421684091156205c454853b048e296c38a44099a461222133c5a904060a542e6852108fe2a1c526891b144637dc0f082d90ca2348c53042278b520b2c1b38203052a1734290851108fe2e9415f8267044e3eec6338d230b02175c20485810fea177c40e8a6f15361c7c0f08f6e8813241c3cf89c6844f16a410182950b9a08ec01a85b31dee3f545918b9519461c5c0e38121051e34bc32e861d0b5200d45ca823b000e40c45f4822708123cc2133c8c50b52080c14a85cd0a2211fc691826698cf28143fa8a2e84cf2244466826711411f8e68d87e2974b2e941648c5591b6313e4588c47904a215c44981e7119d2e962d482bf11b60b2c10182950b9a22c45d28892988b00847fd4ba58a221fd44674a298e2e342c8064a018fea2072244ca0d1402287c2448a28866b0cd40154b6584da2e2259ac14b19a52bf659a8afd17ce053c5b243499bea07dc0fd8b4086570cac1a4815d02c22c721a4cb2702ce2e92195cb5717aa056c604430d9146227c438824f10b9093618683490655062e126818a9763118459642a782d22d12113c2270152296c1534b2d965a2ec25e3c8a3091a2262596cbc71f5d000e05c800296272c4c59642319cf608c2618c1171e551d0606487408213045c08449db8266276a57ac11f15e9294e0ec8a52981b15b401a452f87c214ba3abc2db0ead08762d7821c84a704dc12946d7817e1b5a485c5831215301e6428bff02ca32425b3cb67187a052460649ed855e0c1a49acc131782053c5a042b185620abc49a89ec97eb21cc43b847510fd2c6617082d9125d2bf60a9815716312bde4108811049e203a522c0b914892bbe5778cf715fa0df466f4a3194621dca577cbf515de0dec57b4bf586fe0e0466b42318c2e06d4118825c97e70acc1754bed83aa2f7612d81a097532ea45fc8bb702be30fa5ecc0c71c652ea65d48147029a2faa3a0c7411e492f4614a8308978f055c0a98b1c976702cc05f8b4497632edc61f816916712eae05b80b919152b160e181bd189102c60588ac488bf047c0928b8885d30ba422f8ba9974a054c60743838706308257fcaff18812e9e05780b5159527b64f68306974308d4015439b85b60e6a590cb21186524e64e9809912712e7e60c8bb704de304a5cdc11702422f22058c0bb01612e4608c812517912de613a826f193109ae5ea8bc104d62f225bac29504b92dce1058d5696572cac5fc8bb702ba3092595cb2b181205445d24b2b8296390258fcb1f060d2c960a48b56952f2fcc54b8149028e2c5a591cc8f170e0f9c6434b11964a2c44593814f17492c460a481471639282e5058149028e2c42505cb2b02b62e9a4e5c9cb17fd197e5918a0b0cbe2fd2514c57f1c911f2606c87c8920b350c514826084b7097c482825a8e1b1c3439d4b6f8f72097a5b5c7e115452cde03d8b3696c3019c031845a969b01d4038845a966f01dc22d4b2394162e8258fc13d05392c6e42688c5058621da56bcb1b15ad28fe08f8a3e959b00bc019802d15992b5e56b8b6d02362de2551c3410749085e5518216952f2c8c0a78b9e8cb700cc05e865a842f085c54b8b1f02ce2e62599c14702a2054c6034b2f978e05345cd4b1b823e2c6a32dc3511b8506a60d4865a962b2d145ff815b17852c367658bfe960b30545a2814f1785272e60a814717851e0e3c18b57184a053c5ea497b92f6272a3d5c1cb0f552b6605e8b1495af048408f811717512b1e0ad8b0495472a5c551815502a22c324a0c2d112810a2e137828a958b2b1459580ad15ad2b0e5638ad9017202cc5614ad995b202b45994ac7816a02f40578ac6964b2fe459c815b176d2c865af814f17c12c6e092811916dd2c560578b5e81f3047c07c4ac5816a02bc5624b0f897e322a580c15f19211b16627857f0d892be608f8af886bb01341ae807c816302c405b8ac2821303640844aff97da053c5b54afb82ae053c5ba4ad3829e2b4a57cc123022e2ec257ac119024e2dca579c20d0c2d1eae1ad87aa95e3106c08947e586a20c343f24aed98d606ec63f4abd8312355255dcf1900d92ae620b87868c13072c3044ab384122abe0e781ac8c5718ac14447cd8b361f32551cb9d17e2053c5904a97952e05840a5815d161d2a5e10b8149028e2c5222fc2e908be051c0a68b1a85d32a5c22f82e8952f2c7c5cc816917ed1f0e1d78a970f86335254bc37f06f62bb2546ca8d152a2bfc1bd8af0952b0df41bf8ce0951b336457c838119f12a2e57d837d19b92a165a2838f191114660e181c71899000e1a8800283db146470481ec94ff09c444a4807894e2172054c22f10fe08bc403887710b202a4440859d14b629fc38b8d0b0d9635b46ba84810a8221ec43883c11cce124c43a4a7f845e21bc117882d10e5201e117880710f1143e287887a900f08bc42c80a91102403439485fd100e39a2054c22f015221d46c4822f0152129443a40a9845e2a144388a7f10ee) (ReplayFast.packedGroup 6 0x100c2f283250fbe2bd21bbc89710ba21c431d82bf05860ddc423464990be21cc45482d1045a15fc4d6881683cf175c59a864903ce221c42d888311162114752859b079e1a620f3cbdb1846307c45a884b03ce2062611c8651082079c4074c1f879e166c0838ea50e561ac451c8403064a1f7c40f88c903ce21425edc89b108e079c40a464990be225442488171d4a19247484a8b917a139c44988b108c22f6c46c84311872302c67a814915163b745b14bdb88e2236c4588bdb17e3220446d886d05a2410415f837706a92f6e4588b35188d2f4e77381e89403088416a49a390420b1c42943e993460fa4408496b92d6158444e45598e3e1c5c6a28d0b0ab23afa48cca0112312eb61648ba7845e0aea5d1cd7f0f052e76114839a966b0b244e18f29033d0e261c48b7c93cb279442f4b338bce197c75382d48207040c2e84b198bce2c6254cca99162128d63748a35166a2ccc5ce4b85892e139a5c1c49b09cd2de624a849313a1257e24a849312bd2db60ac8b34964f12542498896924b24944404b098aea173a4d0c56b17050556166815484cf150c13344398872268232bc7af0cad04ae801812a946b053451a428b82360a2a4f4c4871d011ff62cd89e8891315dc2444039869600e20cfc7fd033d024e2cf8092851706f41454a39892228e218dc0b706352be606c87fe95db0af45764af590f6207c16288d295db09841654a9996e62caa549c0791c0126b616289ac844f11241134a8f852a2c6a081c29502052a06253833c9433006450c4a7d8e86098250cc06301f923ce66684c1199d09b6135826d11e527ee08d8125176d271e01280fc91f7007c089462795262bb20aac9c702aa052c5934411882223ec313492198e62de45ea44bb997a32e425d8cb49203033c52548fb993223ce13a8c6a91c72e9c5478adc8823046c20842018a8608020ffc8fb1202238c0ff892083fb0d246428c6903fa2d12477cb7918e5239e5c28c7d0482312a3fbc4b519190eae21184250b5e0cfa19acaf50fed091e1238335075510461368626880f104420347f795f22c2408e8b6c87ff0ffc50c444d91d223bc479827111cd0f36227844d00f90b5e1ab844283e706540f9426785ae099c1e6457d8afa1fda4f4c59f0b4627ea293c59b0a4d14d62d185348a4f16442ce89e889ff2a6427f8a8086630cc4293904494c73a846b745318b2241a21ffca7d0a62298a139c3cf064e167c38f871d0dc21ac460f8705067609cc2888e2107fd287e2c0857f143d2e661fa83f317b52e0e2b785ce96f732e45e783f5197d1f8e2d1822d0df91bd616b87e30de908d611a818e83f707ec0fe8c6496b711fc2344ac98ad215b42e646e995921ba46114b35946a2fc40b58b9896132bd457c8b7a95b700bc7388768952706f40e38c68951f2e9c0568b3888733dec236427784ee10e4549424b97ba092c0d0427784ee2a3a556c1d7033925ee56d897b15592b6e4bd8c3895a707645ee4611966a30fa18dc1ef0c220c6a564c6e9170500ee01d80231f651ba63748ac895a308847f84ac996662e8c0ac8b9c955b30fc25a8c3281e7048c0794a3582be05945d649c797f22ce40b08c248dd3052c0a38bd28bdf334c0a88bea87132bec58443738bde0e241b98a351a0510ee56d8ad315910e26463849311650dde14a8f5917a10dce2f78a3506e634244df88771166231c46288a70c76218a1b9cd7f0bde30b451a84ab074610ec1bb88c516b63a9c1b943779166271c65b43738902231446388b310c6206c41a85d50b36041c0ef85431d7e2ab43968d0b010e22243748ad1117e0ddc1b9857f071110ee09f88c5118e21dc40d843b114d30b66bf8a350d852fde2bf8eae97973d442e84a358bde3f5a4dfc8c51fb2206a4dbc9bf146a0b7c4db409d813a0baa5adc84d058e206a191c323064201ec5ad4b9387ce2e4a5dac42f11712e96456843311492e0e5fb815d17692a0e43f88550582208a32fc2df05b2216216ac2d510560b8432f499f90220b4c40749418b361674430471991b61c64412492f928224ba3d5c1290f551be62c0857f0b06267a32fc2db10d917be25984b10cbe34247fa8b9509562a0c24083af03d21be455f8b830a8617bc18187510d8517be16685ef11d639dc45646f991ae22bc21c86f8972b0b8c7e04b839362224c45e88d90866384c73f46f9917635fc37c886a8cbf197c259490f85b20b84415465f896212ac487846b08da0e847e58ab90cbd243e25884ab150612c47fa8d7f126e241c55f8af71696243c162885910fa358c43a4abf9faa3f22543c54b06112a0e1e283bf01ca29be2e88a5b8a9a0c22526c2c515ed268e16282c7108524de43f89a311ad23ae2bb8ec48b730b0c16288ea8973164479d85b887b30f6425c4923879e1612259c4b3126d12c62588922938f32c41fb8bca8b9734642fe85988973172c4e384b7097233c22e5cc35187612d461744af8e4e172a1ecc4af07b1277603c8e30938f33dc2608cfc924730f467f84b71a0512ce4918c39097630ca1ecca4d07b230da258c9c713b912be25784b3096230b2526c4bd097e33ca50ec57f1f09277661f84bd1a01271e25784b31871241e48388d893472afc46d491b961607e45c14907920e22c248bc6511ca5241e440827110d91c5606383ca8ca30dbc1b5854e891315f42bd89a28813))))) (q (q (q (ReplayFast.packedGroup 6 0x7a424d8e5f105220e42d1822d09da20c43a483cf10761aec25086af147220ba0f4c919106620f40f4882b1e921cfc41f82d9092620a41758107049e20ec3d78657013613a42168e7d10622aa45034919907a20ac24b81e90e7e20a4800883f05d6093c41d87af0136195c3c647f38c2e1fca487c2ff0f05242e29388bd0b2a2362482c2030b520a5474d85cd089e1c9a3dcc3e915051be62bb8f788997132c08146118c22303a0e8c1d1041d1ba618189c50611192605380a100462daa156c09b02062cdc1568649169a132c73e852f8a5e2ea2324c2211d4e0b8c58f42ad8206135c2658e7d013611c419f86490bce149c1568b1905d60982156c42d04420ab42a785770a223de2324c4cb09ae192437c8b37169a39f437489068df3241c15f8b4d099639f42f98e5f0ade40441f48375014e0ba40cfc239188a067c13146e99cbe17e48088375014e2c4c17789168c93387c48342ad8442153c2888fa506120afc4478919055a277c5108a89062315fc74342ad8fea232a130ccd3184a054c5ea425396322534497409b8136148408184d708a2114c3e0409d8dd22db451a409b8206132c6b2845308a2112426b84710f461f0428885c30b9216fc1838309059a0afc04d82e305920ab418883a50df2177c38b8d0b0e3e1b84627896b12be124c5bc84951bc629a204dc10308a611443d184d70f82172418485bf04a614ac22484cb1aca144418382cb120a0afc393809d059a11c4175833f0422026c3dc826103221924485857f1151242e2ef871f0daa13cc45446498b02177c38f87170daa34bc279881d121e2194803887b14260a8c513409d813a2ac22cbc5971449183e545886e867313b429f860e82070c340818649099a0f046b283f11cbe387c70b85e506721d243e780990f951f3e42e8a7f10e11d26418882b04e220a2324c103099a3a3c18645e591722184452827110e90ce644f88d110d221f419c883a8ab340e42fc84a91cbe387c1728e33067e0d043af430d861a040c23888910782228446d88af075e21ac752872d0d12411c466452f9c662cb219fcbaf14a50c363a48103099a14bc2ac85910aee344c23883c10c920cfc1e384cd0dfa17945d7831f061a2cb424a89f88bcb0a7c5ca82d510563d7c2ed45598a5e040c3a4833f099a22b4689833f111e0f04238813f0dfa156443e82d912762bda2acc88f0782227c1b884950baa2e543e788211076268c2ac85e48a5f040c3a483d3099a11bc081874907820cfc46c88b1099a11c437e890711260f0445183710baa0a7c5ca87cf10da1c6427388251056215c38f80991a8a0a04114890b0d1214bc55347cf8c5a250a19fc3c1078e0f240728fdd20c61f3c2e8833f0a9a1a645d7476f9172223c4568a63113d1d2608184cd07821d241e383af08e21dbc529831f13ca149c59389ed0aee2ea432489f98e862e5a4f6c88f115a227c4348ea50e5a1a2482388ca93cb22f445888a311b2224c218849119b6259618b88ce8edf040c26683c10edd257600f8e2c9287152c34c476f9afe1bf4596474982060f1c1e4874902060f0423885110a421dbc290851107820f1c1e480e50cae296c16682bf12ba250c45b89f91169257644a88830fea226a4a1c48f0e5a1ca437085fd0e0a1e4c464490f917a22c4436904111011dbe45e88b110da228c15188d48e9303942e842498b52080c2e782491e691bf60638e248d4b0bcc17c82b48d3327b4184462d85220a4c3df44f59162279445644e7904a3a4442b43778132078c31642a39472359c382421792862594499827112b9079e0d3893482072e0c5c284710546079c0818377062a139c24084991406243c10b88bb11ae22bc450876f0d4a123a10bc8eb111e21f445c889f1076123c39684f51195040e15181e709ce118424c810314061d2417582cb060a0c0c6ab8f75042d0dde6868377117a1f3c483437791b622c42c0831506ee2cd446c437797e222c20f3cb8503ce2e74273849906ee22ec46b88af11420f3c21885410df90dde273849908c211c427384810a4e2eb401b8699115a0ddc44f4b9d83ce0a8c18a88b1173a2e1445e4b9d91b215ec46d8471166b41d43b741e78546343423887cf02060dd42738461166a079c4508d0d0fbe234c501882317a621aa0f3c4e70902079a59ac8bd114634343ef88d50e92280c42b886d173a07a2545c85b049e223a16ec2d305b929662c8859d10d1294e011802907ad280e1108f510a9d040e7a881028fb308a43bf4755820e069c5df4749852a174474d82950ade294c130456385921d72151cb830545024e2b18092867308b41cd42a3970a139c54584710902118424c82a3112222ec4508541115e0f3c2cd833911ae10c437ec7cd10d50ce62a088cd09d61bf443f83390e5a424c41146fd919a13ac45785d7166a21ac42a87d91d490a8e15185910aee1a6632485db0e3a1c5c3588d0b11ea225c1e7843118721d54605464994b22252151c2a30a4e22b444f858106ee21f419c87290bfa280c410437790d23a9439485fd0bca2eb44d142a383ce175c1518885110e21bc42d888311163a942c0859b079e08b471a42a38c9216041bb82a310c221d43cf8818854715042c085d70b360f3c34c885910ca0ce4275872d0e561ca43a486fd0bfa0a8c2f24699879e166c75281070e561ca435885fd1472) (q (ReplayFast.packedGroup 6 0x46408f8bc3087f1d0c5c343ed825a3efc58a43e98cf20eea1aec11701b2163407a81b70c4218943cd835d0cf61b046498c87063a146c6e2437787ea28f21b7c2290cb1079e2a684e883b711242d483771ba215a44ec85d103b6153c1e383c901c9076e1b7844906ee17440ed85a91ba215a44ec829b02061efc0f3436f88920ddc2e882ff08920ddc2a784d506dd0dde2248377092e1f6c68983ed01ce0fa21f6c44907da14a429585210f1a138c3dd85d287db0f042b243e99ce6040a1bbc4490a590dbe41787ae84ef012458841ff8b4a03fc2fa41e78ba20bfc274419f87c210fa080cb4104de2c7207fc19f1212067c6b280ff0202067c2d28d0703fe079c17382e504320b342528277106615d41b787b909de1aea1b7ca6114e629b453b84eb0f0109de252848101fe04040cf85a51a0e07fc0f385d905ce0864166836f027e09dc1f486ef06ee19a45308a7314da1ac44f443e992ea25bc4bc85a313d20f3c357878912fd0dde0f18bcd0ddd0dbe0cf85a51a0e0bdc54c4277933624b41bb89a681ff067c2d28ea304060eb417782f309fa03fc17b8b2d094a0dba080c19f0202242423f410185ee0bbc0cf84fd1f8e0b9407f890903fe079c17982e7020209dc2ac8b4b07d20dbe0cc89b30b1109de6b284811f8e16946838ea30ba23f942a6846d096604fc6bf8b4b058624ac4cc83771349040617b82ef033e13f4172890903fe079c17982e709623f1c2d28d0702022a64115c78708d904060808ea30ba215342598b1a820335947e384651afe0b0c2d2810104060fa2080c55b0b661734077857306de153422b8b21022a040449a8b9f037a2b6425f853c8203073c080419f85ce07fc115819f07da120425285e905ca115427f82770e910fb627e83ec8ab3400473e44fd85ce271481c8d5687db0b9c11282f70a5e0b9c800819f045639f46bf903911761aec46b88c507da22820cfc0ff05de0b9c17b849b1cbe0aac8008e7d044a16846ab82e916263d542b7849b05560b940cf87b8896341842ac84a5197d11361388848845712c41158fc70f0e35fc236422b83ce07fc11584b108e2113401b8e86889b0b941f4844d08e204140f381ff045a0b342c189ad213e194c2cb882089630bcc17782e705ee12c427e90390dd22cb227ecd57165912c611581ff03ce0bbc17382e505ee12942538d5709022c4409f838305860b1425888ed06ee23c2115c2e705ee0bbc17980ff0456355c0e781ff03ce0b34800812b045a1aec0f184fd0dde04fc58844fd843219ac33486470caa3a2c44b877f09fa2272115c4a7045515666109021180a35fc1c144b185860b1446e43ad9e5a35720ffc5b51aca16d443580ff05e60bbc17382e505ee07fc11590011aae0eb415582ad1cfa13941e385f30f4615bc09b825f0f722c4a1d6cd5713c6274c49c87ca83ff16d407f82f305de0bdc0ff822ba0721ba41d483ad01a60d7c2ac41ff8b6a0b9c6ab81ff20020bdc177812b165907fe17385b510d6079c17982ef05ca0bdc16681ff200212b422a41ff9aae397c10c84b112f611c42a690010c8608ac2c182c3135a41e40ff46439316262470389270132261a2dac2e705de079c43584a71aae20a4407885d058a41522d0c3c10c922ac20f3c2e503ce21622c4c5a50b69079e0f385a501fe0bcc17782f7044a088c2d085890b6b080c751825b0b9a04dc39345a18df6040c53787a88b1303fc0f38e0b05ca0bdc17382ef05e616d443d8d41044608942c481e705e616942e782e5084116261e68e7d0b1224a44c9899111d2263c0d3853f03be27a435b88308b13190c2c482c7129628dc51581a7032a041c5dc45898452168427688df120623fc47e877f0baa0f3c2c486528c872eec321819511be1d5447f46439292289c0838bbe8b6b359411182250a42376c3ef8fdd206a0d841e680291501079e17982ef05ca0bdc0f3887b0b6a13f230ec743162116d672f9035094a009472f8113094e311454c44fd8a92305a0f3c22501fe0b9c17b81e707e2126c2978e7d0555079e172887d200213dc6a082f305de0b9c17282f709fa069c29f8c1318d60a0430e81df106219146b58de30b6a31dc73e8935178227140f3461d91fe23a4083812b178113f64a38945090e10cc22a87488557040c27141cf839e1fca0f3c14717f903fe17382e505ee0124023804b0fe203fc43d878503ce1ec207fc2f305de0b9c17b82cd106a1d1c3f8821901fe13f4155879504e21e2a27ec80304e21faa155c1e3045a16840d3853f1062191432186551a3209f46cd804b008e0aaa07fc22d0fe2012c02380ff100a1e5c2d081a70a7e078c41886450c86195468c827d1b360aae155815b165103fe35d82c30b4a16cc116804703c620dc2d089b5034e14fc41886450c8619546b58d1904fa13f46cd811b0a22072c14785cd0cba080c30e80ff2062051c56348378fe21d8a41ac04905ee0bbc0238382906737b4797483186060c241668d58905f01246fd44e182061382363c5911da21b1c6fc459f8dca1964300815b0409162e0f1859f034e162a415c8d110ce09c4455480b905e20ac41e82c5101520be35d883f10563d2441e86e710511aee80086ba8e93041c6808be50e9a129c6bf810d1872302c0a48b628d7720cc41481e9106a20ac7a488310f0213ac41b41e9905617647a489191066) (ReplayFast.packedGroup 6 0x3f445ff80c302c22d12041cfd117fe015c5c3812d02ee00cc640808f0db631fc09087690c3619fc0858ee1004a0fbc078841b081e32246468045069a39e40c18d830156030c0418adb065a3ea431340f1825a3f445ff80331922058c4e68b44811f0c046428c811fa22ffc096803302163b8407480eb056e023c2b99077065e10544db87f71921023e64282a10841020e5a2838b07262a146488fb908361f5a02bc0df1e4900ce04181051ec2015c08a803302222f0a02bc32100ae32340198bc3011e3c5c5ff408f811e020c09f8f6080af00cc5e1843f0642015c0418c8f085a00cc5e18049095a03c429b8c9306b603ec1f788091c5e2ffa07dc0331eea2f0a078c0331786015c0978083191e12b426a8c8b06ae03ec5ff80f1101103ee26a8c8b00662f0c02b8083191e0f843a880fb093a061a02bc083191e015c7778bff020b041419041879f9a2eca082c0331fa22f0a07dc033178627dc1f7812d01ce020c64784ad09aa3ee424e8c8b1f9a2a1451e837f0815037631a82870e35015e1908c7f01ba2b940418c8f07c212b431286c10632324c3108033178604b4064805701f60db43dd81d3036e31a402187e91ff2321a07dc033178604b40418c8f095a18943608c8b06ae067c078c3ef0221015e63f80dd15ca00cc5e18083191e12b431286c100ae067c1f789f717fe03c46458edd176503c626a80f081bb020c64783e1095a189436083190ce2188431c861501ba03ec02b80b5015a067c60a8b4507de135401d8c9107e6322207dcc9306da020c6478033178612b40388c15025a03443dd8fd103a607645ff8c69189a11ec3d2847d0482061c1c081f10d89037631286c10c4218542168083191e00cc5e184ad191613a41ab837f025a067c3f383ef1619020e0418c8d09b20c82041c03317860124216810301060fbc047c0331dc22f0a041c033178601242168103025a38040198bc3009210b408184cf09b603ec06e8bff15ca020c5d58c8b085a12b45c38123180e0bc417a8c8118fe1da431086250c2a1b0404782d70316381207dcbff00662f0c024842d0206133c078cc911dba058c5a240dd81e200ce190803317fe03742678b0081bb12b41f48033191e064c64684df01ba2e1c07d8c8b0496221c1bf874115c903ee645835717fe03ec5728bab01060dfc04786190d420eea07dc3f7191204147d88b1481bb323c0198bff01ba0f8407d8c8c81bb00cc5ff8c8f022e03741f48c8b095a03d431086150326323426f83570ffe0fbc1fb8c890342321c1bd87e715ca03247d88bb307da0d720d0c1af02b62d120c9c03317fe03ee2698b00806700cc01f8b868067068464783e9191600cc5a28193022e0364232403383260fa464584ad1dba1cf47e6808915ca0e2c07d8bab170e045c06c803319120d2c1538c8f099e0e92153c37f076a413407a40338066343464341938066321c1f4803f170e068464783e1191a134c0c981a1007e2e1c64783e1191a134c1538c90834300cc64383e9099e324415381939f6e3f32019c315007e00cc57184d9164500ce01f8b8701b2045c1f48c8b07ea12b425880331dba2b945d58001191e133c26c8c9106ee3232019c3e9191600fc5c3811701b212c41fa8351006601042568bb3076a40cc34d81b70c3e19cc618831d0476064c0d08c4c89630e2c7e68b45072632442678c8f08cb102c20bcf0d1f690fd61be840a87d312b426a84dd09b632446468c8f07ea321c1a983e9013e2e1a205cfbf15c90fd626a8c9109ba323426d8c8f095a0fd4187840b170e0fa41ad90091925102e26a809f19210fd626a8c9109ba323426d8c8f095a32241a683e9170e00fc26a84db08d5027e0b4815f168a2ffc39e8fcd013e03ea1f4c3f507c22be2190c0711829092e0788071182a00fc5ff810502be2c54648849d139e41fa0a5c39d1c95047e57b882481e31d0c5e1407182ee01c44e58b051786054c6488ff5191603c404484b1023e092c6478b0f029605f4572863706fe0fa2125c071178605dc4e5815308c232420c5c37d1ea2321a0a5c07102ee3b7458240f186ae0d2c1a88c8d1912321c051c3a30816392a038c0711922055c0a68b4517fe039c716808902ee1a640a2407188ca32340788bff00e212f42308c8e80e3119464680a307de106c6448743170e00bc0a5834d008a012408f817700e2106435f83e106420f420a5c0bd016a02bc6458ae50c162d12038c0a3082e10740788bff0e8601c40db814b18fe189c28c87450ae6383c159818b04950c860818c8e829701c471640f188ca028c20d8c89083a0fbc038814902962d146428e2d09fa10fc0a48b45191a0d3402280f10642323c277817b098213fc51f44ef991a0d341908c8f01b603c408f87ff09de13fe57184cd191513f663f81b70c4e14640c481b1041a3952277c0bd005e28ea266c3a1099a0d9438a4321897a2022051c11300e311946468027003e035c06f80e717fe05240a58b45190a12c405183a10746322c64484c1008a0c847ba8111170e323403c80710142083431384ef1ee50c86646835701be2e1c06b802707de1ffc1908ae28147039c5ff8149168a037c5c380d7003e009c2328c8d014601d403880c7191613041ab811107de1ffc277c31f15c511961bc8464896302ac05e80a30742322a232c131192205347008bfe823f))) (q (ReplayFast.packedGroup 6 0xece1d6837b1cda21da1bdc57708660dea1d6ce1910e90e5e27d8a36870f144429086df10f50d7673f87210bfe1c74369857708ee165421985bb04fe0d721bdc4831c910d7624384c502ee178a154c1db034a09dc15440918286024212ac5e904aa2e92154c2ad09d106ae0d2854f09d20894111804c8313127c214404b80960fc4449844703560dec224818920c608e4154851111b6233c7c787f50ac61c62154c3d307e2012c0d585af0d563152025c2a9009616441bd857b035610b40c485110b6e142c38787090e0e1b842fe8d0b105a1aa4441880b0d660f04171835d1119012e225844700960aa42c8837b0af606ac224842d070e062424b83d30a2216f413f90630d323eac23343878e1e1b541bd81890a22224437988cc8553112444788cb0896111c025844911ae0dec0c4851110d21fd437982bf0d9e342c752889f0e063eac69141e98f9e227a0d5c2a9035614940c441ab835607a4225844700960fc41bd844901ca153c2888397070e24da1cbc89310de204c34e8890870f0eb41cb838710f10eb61c3881c872f0b143fa869d119d06ae225844700960aa41f8837b089210b40d580e5120e183c52c8af7126e160423c839710fa1e7c43441ab8a4a06ac74a43978a9e144437c893685530f4c24b81890896111c02583f106f6112439b8f8f1ab611c426c8307061211bc166813f04720b2c0ee8937120e2bdc15480a886f70dec1f888b086f711244568591085a0dec4578577102e0e5c38487071a3217f46858d1f0b3214c4424870b10e50e5e2db851103110dee16f885e86ef08940b7437389b2026a1aec2210a9e1bfc1074349845a0a92150c45507b1005e00b82a08343005c0d04189802e0622155c01705550d1600b84e0867f005c482432f802e18b2190c017067d0c3600b830c855b005c1564103802e040a04dc017013501be00b806e863b005c1e64319802e12ba18ac01706e50c4600b8b6e850b005c1de4277802e195a0d2c0170f5d003e00b800e82df005c3934145802e1f02072c0170f7d024600b87b680fb005c70e4067802e1eca031c0170f59018600b8d96809b005c37d404b802e1e8a024c01707ad00ae00b802a808f005c03e403d802e039201ac03504bd00762d886aa80372b244e4401988ee0c4200bc76b0032005c0318061008e01240c18b2c80331d1c0268047002e377c3a980670ee6125402480190fbe076c3b185390eb100660338773092a005c0238a31172a00645b4401780ce1ccc026804b007a011c0248017003a1d8c3ef8a310ece193c3a38759012212b426a84d30036041c3a68b9517be2f045f08435086e202c0d2838f0166372a048c641002d007600b806300c200743ac84970305007600b806300c2060c00b80670ee60134023804909aa2ac43a983270fa2006c5ef851102ce153c17b8cc8803302644054017808e012458880170eb6118402380490e9e11dc36140178902019c3b98019002e011c2568277027e0514558849708c21d4c3ac859b02de1d8c00e8ebf172a1cfa00ec32700ce1dcc2a08061009a005c00e872d0d2602443a78371072e0ebc3e18c1d09d105be03387730a821ccc026804b007a14343ef85110ece15dc47a87470972142c39782df020e05bc1428283086a18bc2a9817484ef011c13b40678fe21d8c03180610096011c0248747062a202c0d38067059a0b9418c818312690c663a587f10ec60fc43ac870d0b15019e3f887630e8e0c5440581a7188617e4780849b0eb21d9c031804b00ce1d6c22e843318ed0c56023822105ce084a16bce130bc10a9e7ad8f32854303b45d081448517418465f42879662055c0a98b1684eb3094604814d19a509665f78b2f02a6051c60042579dee17a212ac3d11769092e0268a530689092624d846a8343133c265419d8cd61cb42ae4193984e2d640a78bd68317121c6c541898896111c3e084d71ab5061e60c8c03029a3292097c8f31849046e6128b25181104561138248821339cc77085ad1e5904161d684151cf9040612b85dc81f70b241178b74813f0a542b189010601023e0968743021608cc12f4065957603d200dc06300ce0194030840d011e006c5a48049013e0bb43c1409f80362d240248b1d1596012c5a08b4f0e8e09d45ab82f3006607bc39d408f80362d2402582ff05ea00cc10a83490e7d006e00d8a191616012458e809f00960404084811b168206f4315401b8036019411d808f033a2cf2047c23b011d027e0318019013e08ec12a809f047609046f58b3c813f012458e804d16ba0fdc5b183ef00962d0404f80fb0cc20a2c2d98b6081f701345ae8b5f0696012c02481010e6a2c741fc8b6907ee2d8c5a081bd0236001439c8d951672134c3de83b30f69027e0248b1d009a2d741fc8b6907ee2d8c1f7806300ce134422b408f80c6006412c408386ae04a430640718742402c1738fde806701c460a8083178600cc0478b1517fe057464282f518fe046c0af8c91018601046c182f11496278476e80f119022e1c6468ae519162eac11f802f0f560d5c6498adb0c4e146410681891c75023e0388c1501062f0c07d8c9102d22d1404f8b8701b205ac64282f518fe1cf41068c6904de189c178808f1e4d03ee2308c8f00663f6a078c3a10e29020e019812d01063854645408f847e3202041c12d0066060c04182f1190a) (q (ReplayFast.packedGroup 6 0xde4001403b992a06f40e381c318de320406f8c56800700ec0018ae9017202dc65a854b1901000e01d8003025a022c05d8edd09aa2d3c0598cb4807732e406b8ae90e86000c0458cbd17160f8407c8c051716036c01d8c95025202946598045069a3c8c0e381c319022fb462b40a581f2301406d8003019200ec64a8129025a3ec405280051e4606dc0e5879b1981035e01d8c95197204a407c8c05000604b408e8cb3083602947dc8f7d004e035c5c58f09196a04941d8837d195e0e3c06e8f22824b343482f411d81f23014016803b192a32e40948045069a04746ca8621024a1d0c5c5905f1b1e40c462b823b0645049601d8c95197204a41a6802d008a04746ca862101f2301478587431715047601d80dc81f33f4400140bb832a385425d408b81921dd201dc03b169e000c17a8cad02c201567e88c048077000c0618edd0eea1ddc3a18ae9197a13542698b8b196a32e41bf812307c200ec1d8849d13ee3012028ccaf20be1f9201dc00312ba41fa001c0551eea000c1bc8a871c05000e02a8f7501f232cc02a8c2101763254092811d197202940dc83a3035e00ec77f8f7d195e417c65a8ae90116014400141b981f232cc08e8cb9014a308402a80bb000a3df4045411d81f232cc7c58c0506c2015461081491a6206e45a740f986f201547be8cb9069a3084022805501763dd404540dd992a070c1d9408b99722e2c04583e1043632f2045cc21005e049c6e18c951842049c0be80dd01f1015661080bb07de103c20d8cb91966049c022834d0e862e2c017811d05162ba4045833b197a0d3c02a841887670ecc62b408b99720d340228c21024e380c1e68c21197212f465e8e03192a2e2c09380330116071c3f784cd1fea188482f8f0b18090f3664a8b8b005e32e42a68cc120f2072c766905320bd0a2e08e8743081e106c6598c2101760a2c701860b169e3fbc0a48c0485172e2c65c834d1842049c1f7833b197a0a2c1a7d05f1796040c2f4428b8ffe036c126c461180904762078c21023a380c7178c05029238b45a7801f1f5904761f7840f083632cc65c834d0e86047410dc103032904765c58c21197232f425e83e10ffe035c71640bb817a02d40578cb515d2182c5a740a586ae03847848cb481172d3c6108c95006605241c1828b180a022c63781f901ce34c465c802d000a071c610812501762bc4659834d0435022e0738d31197230840198081011600b40e380bb15e232cc3be8613011a353c0f6406d823a0fdc6578cc1069e00b402083cd19020f5c03685050cea19f433f824d0eca13dc27c8517071631bc052805e87af01046608caf07ee04741e68c81085a0d3c01683d70cfe1ae422090790a36181405a82ff18410f5e1e68c81069e00b4126876509ee13e42898515071631bc76680a5814a02b45a743cd869e00b405b81c90c0e181476686770cfe01b4289824c877b057c65f43bb9dba2d3a1d9cc95037a353c637438f808a00140d78cb2862303c45a7430f87160e3c7e68b4e846708cc12e40e1869a0d4c659830f195d037e06f831105fe325206fc1d501be03847bb8209040e0caa188c27f003e009c18882648763291478543ad8522416412e433b8d7a067a0b4cb8d16e205a458342b184123fc213dcc9702d22d1a0f2c117005e01041a689828373009c0dc4195832a09ec405419583ca21dc0ca88c7118a199c70c89bf04a109ee0ca88c710c6079443b822d03c609ec46085ab056222cc68388990a8a02643ab833b0bd10ac60ca9001118d09ee0f28877032a231c431827b200222ca13dc2d1137e162a0f2c195118e209c2f441958bd207940ca887683cb218c45388c50b023eec3cf881a832b218c2ce82df114e07940ca880b0a860cec75f872d0e561b8432a82b11166041c1e787cd04f610b413f8fdd0ba23aa446041e5892612544599071113106564628ea704422e54171884d1dba22fc444881b043e065462c8c4b15be0794034853b0a82230444c83a30fbd0ac62d483d30d56229c15888c48677068c0d38ddd11810b5e4438fc510b500ae0a1802a8127125424888bc80b70e6c0838491064e024a005c88306762232004c8a10e4a234a003c04103860904004800700b618840058a2c84ab2b54565814f15b9094608085d504aa11541288821115a21a42c08eed079e168c1168d3484a315dc12885dc84af095c40b42518e2e34bc12888630d0a206a128c7210bfe1c5c697871d0da615dc2ca843304a216ec288827f075a202c21583b10a9e0ebc42d8477090e0b5a1d8c0ff1b4e219c2898864875b088470f85e30a9e120426441018bca22ec43a83b110ea0e5c45e86671016078c45d88b50afe310c16681011166218411683ad1e7d040645d8397117a21d41d98909020222e21d9c8bb10ea0ec61628818820315dc43082d1045a39b4080880a875b11d44524397917621d445a857f10321a7c430435d89b6040a125cd65094e28242048a37121228ac50b8a330762288a0c5c66710fa062c1d682e71c3e369c24d84a710f628cc50b8433072d062e1ae83ad031628544dd85a307de092c461847709060b9c6d3887b13aa1c0408386910d1e1ac42fe84030aaa176a125ca1513760fbc7aa849b0b56041c24889d517d633bc6bf824a831726ec1f784a7207239b46bf818b11850d761d98e6d075a387c253835d1421) (ReplayFast.packedGroup 6 0x4c2568f92804f00bc0118013095a000465c8003179e015c5c580d9022e01041a680391e4601140688027195e000465c8003179e0fdc1a680571716036408b864b00ca146c84b8cc080730ebc0008cb900ae2e2c1f189e6805f008c5a780011972000c5e780571716056c82b8c05005e0f84059402f8046000c0008cb9179e00bc65983f70716015c5c580390706034406c811700823c8c0138caf00a21d92017c023000600ba01cc023000232e4001834d196600be1ce90568047004c25680011972008c65f84b5196a00bc1a3834d00aa1c52017c0011972004c0118cbf096a32d406384b71842000c5bd84ad179e015c5c58117005e010401c905f06ca04d401387151a1a0c2c302838b12b232ca01cc0011972004c0118cbf096a32d425b8c2100062dec01c838b073e32cc02c83290eca0c2c09a8cae80b3000c5e780571716036408b80519e421a0201cc003179e3f3405d402786ca01b2011c013095a000465c8023068e0d5c0788cb48047004c000805d1966017c65a8e030976118406180011972000c5e783f700ae2e2c08b802f00823014011838b1dba2ba402c803900f60da40308cc10142008402886050cfe06b4013832c80a301f406e403980b2004c0008cb900ae2e2c0018bcf00da036408b802f00823c8c18f830b0071008e0008cb900062f3c1fb805720fe3b7c77f802300fe2ba40288061063d01b60db80dd0272011a030c1f500062f3c02b8b8b01b2045c017804106d2330436b8c8105fe082c10480dd082232b202fc0011972000c5e784ad00ae0e8477f80f115d20d941b6905f00d90176009800100062f3c02e8c211c063fd402f405d802612b47d887ed15d2301402e835f01e1017665a8d0d00b300040018bcf00ae2e2c08b8caf20be0df41d8404580060e0a009c0011972000c5e780571716036408b802f156e2ad4022805d07ca0f6c0308cb3069a016430f86291b723fdc0798f13088608a43c88013050607146ea4059800232e40308cb300ae2e2c022805d07c232f40018bcf0d3601bc6108147180a0e0c0a88cad138a00cc02c81e502060f42037c0011972015c5c5804500ba0f8465e806f196a136c0ca406f80e201bc602407180c232cc0008cb900ae2e2c022805d07c232f40018bcf00e2133c1e881e502ba037417a8cac80e3000c1de8bce80df000465c806119660d3418783b880c3000402b8045024a01760008cb900062f3c02b8b8b01b21ffc1ab835306b6038465a8caf20123302022c0011972000c5e780571716036408b804107de2dec1fb8cb300e203d431080451ee61fa40308cb4808b000c5e780571716036408b807101ea1894360800119720fdc6598b7b07de01742228045184201bc64a9079038e1524640406f836e01bc660807d83920bfc640406f8272000c5e780571716036408b806f06c632d4523807d169e2ba40ad8417017d01c60008cb900062f3c1fb8cb300ae0492022c177000232e40018bcf07ee32cc5bd8383028e05441d18c05195a0114713400181160004610803b095a000c5e780571716045c01780410706051c0a88c05195a271401980591b8600046108003179e051c6028071196a054c65f838306960d4465980a3195d01660dd81c118de2bcc62b4001811612b40018bcf00ae2e2c08b802f008204ec26e84d309b232d465f8cbd20ae057c0b580c3180a32b439e8edd1f9a27141068ae9071600cc63780b906fe00040dd9033195e0d2c1ac8cb3198201643ee8c9518ae07b4003408b80062f3c0648c2102a632fc0a38c05011632d40ca84bf016503260018bcf13c2030c5a790571fb6056c05fc24d197902ce2308cbc81170dac0458c0500062f3c0af815b062232fa052c16b1959022e4f580719842000c5e7838302a63fd465f405780ae029402b808b196a03440018bcf027e057c0ad815d197e2d3c65684d5149201c2045c05700062f3c0598c050116030c05f408b8116015c09980c901ae134c0c140d78166303423440c989b211fa05fc15b169d022e0458003179e02cc602805714920ef2045c08b19720d5c57480b9197a0dfc1d784bb016630147cf86190d420ed41c580bf180901165b9820d008a00ca05fc05700062f3c792801f02b641fc5a740bb82be3012059c03f00ad029601f8c0481171d0402b4061829632ba02bc003179e308402f80611972015c610808b08c232f425e819481170184081800300ae01842748ff5070501866108003179e08e402fc1471809015e0018bcf1842054c65f402789f231ba001c0271842000c65f9061029a301471786e8807702d405783bb15d1009e02b8003197e3f44602802715d23b740b18b4e804f009c77083ef197200ec65a8357000632fc25a8b8b1fa2301406d87ff20be02e46868cb3071a017c34d83b880bf009c65c803b196a0d5c77083ef000632fc25a8b8b024636e42218fd1180a187c81880db0ffe417c017812d02ca058c6568b4f05ea030c64a8de120f20a040308c95197207340ea81d918de00cc6609079008602dc1ad8e0c80ab0e7c659403b8076015400184db1dc204fc6a94045837631ba01dc12d1c29009e73e804b025a38540018cbf1cfa104c6598cb5071a0d2c7e8804507de35743a18027171600bc04582f7006602fc60e8caf0eca1a0c17a8c950076048402f408b997e30140b28cac8007)))) (q (q (ReplayFast.packedGroup 6 0x2322038c80f004e207a037c80b009b21ac01388d2808b02646b04029805201ba013c22d03c6009a014c85b045a01c40f18c43059a00642888521111a009e29f81a71bc6167c84e40198026069462182f5000a153c2e886511f2a12a452040138b4a17cc333849b2002011400988870032256c498895712aa15fc27587811109006600c88272002004c4438029008a001402682bf17a2009c2dc822d0736295a026c0452002004c44380290b4a17cc2408c43059a0134009885a809b078c215804d020e19a452b82790cc9006633390010026221c01480450b4a17cc253894f138201fc0268a42802700a40228667200216942f984a70936004c03f801914ca2584538804d13a50066009807f0052011433390010b4a17cc253808b002600a402285a50be6129c33380ad014a259c4b18019126502b653a89d7003229e2052c045002601fc80085a50be6129c052804d14da006453340a580261694051c8070be5022e470890d11f20134488407f808a16942f984a7104e001415f8bd111da0b0c16089128027004c2d285f30936065203ec3d5062500a633390010b4a17cc253849b000a14848228ddd0a9e0d7c19e83cb00522002009c045002613ac03280718cce202a009c013103901961b885d903c63a0c2a286ec8027019402285d90cce40042d285f30936310c16681e100e227bc54889771d62041c00986a7153501c602286670b4a17cc24d806500e2310c16684770aa2202c03dc3711d0615143bd868e80e327d454e897f0cda10aa032c045000a0afc5e8881d058a0b044d44045904e199c80085a50be6129c24d848118860b34002880b049601bc02289b9145e289c5098477020e3a0c04c83870d221a3c34b854f04f21a1c2fe86312016277440e83850bbe05d408881ef141501160378827000a0114032406f904e199c40590010b4a17cc253849b18860b3400289af140a27fc44380710a4201bc43d86e30dca069c19386950c0217ea038c9af110e041c40589ff0132153c80589dd02222c72032c827049640042d285f3094e126c03285110a421fd443d88a7141a1b7c50d4065904e092c33390010b4a17cc253849b188600142a7900b20a6277408886a30ba23a6c13f82ed00e2229c49f88fd00ca263a038c479062e2d2c2308a9680df1444290878e80db14442908ec310f61b3c3568de280cb11dc3bc4045857e2f443dc400583fe0012015c0d90f8900160028003044a088c015804508fd01862ec87e280bf11e4153405d8246067a02bc2f3121d013616d858a807715e42c9402389ae0d72003c30100060c0a002c03b044601340158005026e008c77240058a9200ec001802b00ae001c1128223008a013473e8ad7044214bc255809507163424374854b15862bfc2ad800504aa2c841b381cb005a2a547494057844600ac01d825b00a900ee026802b000e088c177805700763d34098810f004a03a40cd8aec8077000c1778783044a00ac1108e330a9200ea02bc04d005604dc1bb8ac9047211b2026c003005617442a684b3044a088c0ca8045809a040c0f385d08057089401e829b05e60be40228f37056a0ae42b5856f0ae203b418c8def0055011614a82f900a900c623f8314800f088c112833f0b520c7400382f905e600f414d83190ad600c41af842700021ee471782b6806316a41128223063a001c14d83190ad6088401e83331a7a14a417982f9067e1a2c0ed83ef00060ad4018812f1c060d5416e8026806316cc1678a8f194e306c6548c5318da32ac09380bd00620714021904a800f088c112831d0089000e02f806100ae0bf4001800700ba001c4204061800e21aa02fc2fd0006001c028405785ee3982028c85910d60b14407402790b22104161886a800f009c0678a4b000d00ee564846c807309b4490400780760bf417f82f700a200e42b18f3700ae000c64c8b9b17aa2484557820904ca0ae45ab8c5b1f7e2bac81280ad000d015e7e880568073088402882ff05ee326417e80011016014401d802705fa0bfc17b806100be08fc4c98995047e00e44cb8da71a7a3a1443d4039847e05dc2ce900d091a1ca439785fd0c5e0194639803904de069c770817310f61bac04c898c80cb08640d18617155e1c4c62d8025030a077c7398f33032e2f5478280f680c300ec11f81211016014406782f700c201940368617155e316c01281c31ce62f5406086230cc60a3c127835480db08fc0908c73007206f40d38fd11dc239cc604801f0ed202843118b570cc60a3c12789ab0dd602644ce40659b4e34f401c8f011dc1018602882fd05fe0bdc02fc1cf011e00e2028c22105b6202a01dc03b004e033c3bb403b85ee2e3c5bb82ff16c9009e110880b05ee0bfc17e80271e6e2abc4f98fd100760bf4028800110d6210402ec2c7101d009e01380510f71016680e8090807300e45ea4057856e08dc73940558f720002028c17f05fa0bfc1118022808b15242e8403b84d60b6c477403984de31ca017c937149a25ca013c2fd0001008e12d80fd004a254411940138b4636c2000c001000600ec6104003800202ac0018b4f015a025457440039dba000457480b7190202e465a8003179e004c65f82f70149004e1d084d51b061c52000c001002632e40138cb5096a32fc25d8023169e000c5e7815b0499009e01180030706009c659835f005e) (q (ReplayFast.packedGroup 6 0x3a9c719800f047603940238fef068e0ccc1b683650462152c70a80b11e22202c566833500020954019893512362bfc02681be81af040c6ad40cf83f62cfc0fb8b42819308bc15d82930ac604cc4a14031878200c205bc0b7052e1d74099806c816f0a5405b800f02de174205bc0d100d9003e11780b71a4a08bc05b825f027a098c0eb800e816f04dc05b800f045e37641d640b79bb201b2052c2fb05ea029416a80c91aa20bd417d80030272083c0e880b70539029617d800105ea033c79b8d51005202945c78243155a316a067c2fb0002000c01982f500220a5408f81ef15d63e8c7df8edd003e38b419540c98cbe2492060c21503fa202a05fc16f0a9d02f60aa811a817701c42e840b987260e345a840b780060bd479b81ad0362361c1098fcd01860cc402340759c66389c5ec8075154502ce5be8afb1606054c1c440ad87222292052cd4b1c52038c15b40a3826e000c788861c813f0014183408b847e00a2037c06f20d501fe546888480f709ec5e24071834a01541e483c70079019617a8d50803711c40328521000a01ac00d8fdc80cb11c4032888500f624240ed88ab1162229444a807106e2144403f83af1e9501fe23881aa80f7076c24c837504d240743f0834080e301940ed88a5121222c445587d11129019623881db000a0694009806b060e0b34032848100c61444290807b09d20f041c880711bae0f7c1ee896b0e5a1b5403f847909e2222a03fc86b11420a8c469407b88e206940328499034a0014238806b085a0194031852109020c1c166801303b601c61c88dd712d60f3c3fe872b0d620ff4083885b08f221aa032c4e300ca1392035c1a503b60a6c14c806b01ca3e9402a401b8036153a037c3e11e3d01ae14d80e5035501a660e831f06ca137a032c3c909a2114c0b7805f08a2119c01e8ac880bf136404d84d708e210b40ed88af117622441e780050a9e18f44664055820613a2026c25503de00ca022cda110cd00d602584e28053011442a802910922114416871f0daa00d442586b310a234b44274035908a21240228855086200d2022c85500520154691884b009a215c249804506ea2ac424c83c11a1a3b74577884480ab214c42a804510aa069404d402990aa0154425805f0052214a02fc04d10ae211c2c88a55108a20b4424402983b600a202ac8471092013442b858107f64282026c8452002212c00988551082214c083804d032a10cc1bd8847094e40e42438beb1e9a3402026c01310a6210424d8e8f089a210a022c195109200a4425842f108a00d64b6884e805321240149071108d00a60ca8855108a017c18b884e804f3d44829854e80230b2c02a4009852a00140048309000e10f400981f5174e0baa004c005052a07d416480090a9e1744002801305d60c1c13b89ea80130b2415f85110a42004c004894d002201ac0264011910221b400888d4803331c464181f916a900260098019032a0024013886f1126224424680291026404c42282c9013d00a600981951126150c42d80650e5e18bc39485fd000a2244019848d02ee07d416a82f505e200a44458e6908e2348c684813f05ad00a6000885b0b3a39e40bb81f511063b7c04c8761169204fc0e38f29035a05dc0b88b41169205cc18d87c91596276c48d402780320024437801311260654036848d1122211480988128033002400981a503b6221c449886f0926166c170854300da17c442d88450e56041c114865504fa1dfc0d18ddd111900260fa8013000a00642a78009034a076c1e3827707820f241758e17007a018c2e886991cfa0ba2004c0050032153c1d781f500260b540ca8027005212342a1803510d6234c03285a71bba1cb439587a10346191c349865510aa011411480091b3a22ea01ac543091a001423b8eb9098e1ca439781770bfa17fc4a985db09860afc2ba8583085a2f4428e88508053004c46a85a70f423152013c53f09ee004c0ca80050032153c1d781f505aa009c0d38029091a0194396872b0e52191c34986550bfa011401a83bf078a00f42e889e1060e0c2417582bf0592089c4a988bb0fb2215201ac8a10f32226a014c53f09da004c0ca80191102236c4678029114601ec41240298026236c002854f077e0f1401e88250ba2077c4f0806900da215a00cc1f500260b542888521003200a40ca8027006a14fc6f18d6b0e562094032c48d1a6d00d646a88d3119212342ce847717ed00a629081f5006a00a440f4035834a004c002887f05d60c1c2e482a88053076c0d2851103ea004c16a806d101a203c1b781071031006628881f500260b540ef8019034a076c01a85430052019442c886b10ca01b403488408053148400288c911a601a4428802910f501b6002802880cb150c0d38de30dca35ac300872b040a34dc04b8ab1164d00d60ef85210026001446a888111b6233c29f806910ae00a61648bd08033148428881f500260b540ca80270032122c243848d178e41c445e402790da21ac432879910cd006600c802711b61bdc469402788ee009c46a88c90afe147a013c53f1bc61b746b586d10bfa1cac7488d3710ae233c80f80fa8033143c44040138b4a199c6218827059a004c17a82f1034a006428885210052009c40588790842216440887d500da210c0548034804f01bc4058071058a2ad40ca806508ee028c0138e870afe) (ReplayFast.packedGroup 6 0x1b8468c87050de2401c4508325057e0e9c4f08bd0822b2334275886b0b0e1e04457409b8026236c435859d101600240148195001a12343dc86f480c30184080801100e70a5474d8115067e113c03980b113850186009809b119e01ec0ca800d00c2091444940618026018438e40ef8012180c014409b80f6065400684850136044439485fd01de2192088c59b0ff103be122885a813736943948d190bfa14040ca8f33102d01ee006801b03b604040d2807b000a004c0358309057e026c4488885112618ec42d409b834a001403d806b06120afc04f82cd0026006c04d80ef0afe177c38e871700c2342c24781111d9e2172088c79f0c76205a077c01310ca233c00281a500f6006c03588a906120afc31d409b8026176446d886b0b3608b4466801b01de01c4584809a81df10b449188ae813713ac44880710ba2144435a88ae801b021c0068195013603bc2e0807081df026c09280ef0202021c2d3887b10b20444438887f04e621ca04dc87f001a06540438127013601ac0438859000a00340ca801b01de0404093811110e2108443f85cd0612148443982bf143e21ec13985de8223048c0068195010e21fc0888373153e049e0068195034a021a088c00d032a021c093810102461284440805502fe21640888107092612645f54127824600340ca80870942108422485a9093a0d1405285ce824700341e0819481df003405bc0650329021e006819510de21f443f887310f2260405b400d801a22040938087001a220409183ef090e129c0774123801a22040918087801a22040438127802621f2043c871001a220443f886f0d1a021a077c101086616cc077400d90e6049c080848514a221fc2c084ad17ea41cc3588459001a0544757412794a212b409287171a1611fc6918fcf10e10496439887f105a21ba091c4a9020104864358271115d047636c87290586046e2ae8da31a39045e6eb88b0820b080c08240c181823da2084c49b0bf103ee61e901b19a1030617280c081db137c07683c7068503e64fe8aa5130a016c53d40f7974602f2060c5f90936002e2d285e90b4a002c07c8869101e03042d580f7059221ac43388411a3e1c7c36a908110c903de172856f1cba03da07cc00b01f21694219842f13bd03de2d68e890ade0adc6678be502a2059c61c873d16c503062d685a508a9002e17285f901f60b9421c80fb0ade0b9407b80f90b5616b46bf84a70286030415f82c90052160c08385dd17d22f5438f847705b61b844058d9f0346002a060ce5d1e6e001c81181b500ae030207dc2e51d1e118407c856f0ace40dc4058107094e0b6c07d8bd5021202f2087cd1f1dee205a07bce8f090203e42d585a50b1e129c07b88d711a622840148433020e0c9c2be8711080103f613f8281000e0b2401440fb9c4e0af207cc5ab0b4a16b407b8861005222e445b881905021b3445a40f785ca398207ac70511a903ce004870a80c321b445883cf11b6160403084eb119d016e0d3853f00b503be2568f4081db03b45f18b9917cd03b60768cfd07f2339a076cb9919d503a60748181033103a65258c0d09b2134c0998f1108d103961438192812709d4308815902ca2fe203fcb270126228a037c06f00fd038e164803081c3385c76f84e881bf3fd47e684e881bb121406740db999e334c25b8c248173331c05c8b53072a330a03acd07094e16ac03a40d58f06389c59540cf85a6401c68d86ca819329ac52e8a0f04e22742037c06f20d62e4c66e40b780ca040203dc05f02050126012801f01de0122032c04b07a6125c8318065016e01ec211832105560324001818102fe0bc4011854f06c6074c1d5820f0e7a0ea203dc04b092e01ec2fb82ab014a001a03dc06520c6012c24b82ab016e00fc17a8ee904be0042032c04b092e06240328d53205634ac178830c80cb012c24b82ab00ca05040258e73019101960a084970312012c011830d1e4a02dc001818102fe108c03280a50052153c1b181d30fba033c157820f0e7a0b54405816911ce01ec1208b3a819f012c0c48497061a02dc211802300061f6c0a08f251dd201942a7836307a610942c7817708e2050c09f8e5d0e7a202c067824701aa31543b0889f1142122428f40d5831221b43b0885c80cb158c1648064819f125c774842302fe06040a281d30fba063a066c0cd0bde30fa066c16b02b22eda064c497203a348c1e98aa108463f8c26f40c79a560bc481540b79fa23c5c15540b18336271c5ee40878316202a00cc0cf003101de717822f14f901d62549039064201d41d485eb0ebd01b6788825e806300c4036800f00aa01dc0078031045e0aec03680550bd211844bd403180621944117800f0576153c101823904be04f47d28405080e0e940ee80471d4e389c04380d4806300c43a1822f044a01b4753800f057638cc0518055176201de25985e8806308bc352825e801f3a9c6c680b1001e08bc095803104be0cbc032831505762f645d84031845e00c403b83ad016e3c444f94031806204cc0728e14806300c41978a8680633a9c0188e17016204ac6c684ab165900c66c680b1001e0f141e083bf016e011c0998030816f08bc73c83ac816302dc06480b101a20f2406680c701a608bc15d8e010bd211fc00086c3009a036655f8efc816308bc15d80b105220eb401f875c8163032411782bb1c02))) (q (q (ReplayFast.packedGroup 6 0x198c4a8802105e60bbc5f6802b00820884012814f005e028405188e304aa2d8c2a5802d01062c82017c003015603140698d11162208e4039402b84420094001805d13f6007c179802f0056020406280031c16353c4a8823b182600840c281a9051102060de8d4f182500ae001801f00ba00ac0de8617182500ae0018add005a238c0408c330082007c02e82ef000200ac5bf80851882022c1a5835118563c0c614408b805a345c11d8f52810b000c6198add11c600b402e82f30a220d6414680a30c990206020805d05de000417980030a9a31040e5802b16fe028c61c864d06b60a3203cc34706ae0d640238be515fe04dc569402580060204012402f957a2e7a00fc02f00ba000c00f8c1105de01e4000401f80ba0bbc000801f047a00a4017c2ef000203fc179825d045e00140174075845e0972017c02f001900960658b10803f08840128c4900ba2b1407f82eb044a007c59e80850006038c02e82ef00021d0c045401f808627146ab80810a9602845fd838b15c2317400f8147005a2ef477a8d5d18bd00961778207155e01d479489c5167a06340128005029e055c5de8c6302262ae420e8a4f0ae501d610380748117022c5c04085829e2ef203cc23d005101d607f82ea80bb0bcc03c8ae700063064046807501022d240a48c031f160172040c20b010901761798ca1000630640408075011a27145a48461015e328c25e817d0c6a36e40738d7f0e862bc41f78b89193a0d3402e407985e6000c03c808d00ea0de42a589f080eb3064652818702ae01d203cc2f3000601e4046cbc91832156c0a389c5180501e617982ef0002000c60c80b5010205f43198db500f207c462881d5010f1d0c5ee408188be1d0c5c840798f4a0234601808100eb27145a4407380e62ce201ecd13018e016a01cc0eb16b5002e01e800b019e0be4177800300ea0b2401c89b1010d00e601c8b2b07d60af41bc8ab3046e2684085809f00f203c201cc2b11fea0654436803906f21184259409f8bd22364014886d050200e41bc89f0810f02f423080fa80eb033401e800b120d00f617c82ef0006027c03a803d010d01d617c82ef057e0b2400282210052065440582e11d72326439485fd021e235c07e886a807b033c01e82bf04321204177800305b2309406d8ed10e5217f403a85570bba088441e40db85b2067432381e31a52052410040759da21ca468c82bf04ce0a9429981e11f7a0884472403d807a033446b403d81b60b640678481057e01d4337855d0e5217f412b80cf09020b6408e829f007a00a206dc2d9019e120415f85cb0e52046a005c2ef01b60bbc70c800b0be9036e78080d1844a000c07b8ad1014223ec595400b8016016a067c2ef0bf2033a049c00301262b440b640cf819e0bbc00180931afe01ea067c0cf05de000c03d40cf87a611bc06685e905de000c78b8a0101b5033617c82ef0006027a061c06500b5026e032809a817f076411a409b800604ec26e81810ca202fc22d409981a2030c1d4408f9afe2fa2038c5c900e101ee066826080eb1c8c3988d1c80e72d8c2608b5e80b70024080403d801204042d480f300c1004e1908fa707490026004801300ea24da004c00900e6016c1e0803c80eb01cc009800d00ea13d416285811dda1b9c38b8d0b10d20b642498ed080eb205c410881313022072039c013104a236c00680731dda22c2039c01312e6209438b8d2f10da00340f08075069101461e788ae8013002402888230afe2072028c0090aaa065400983ef001a01cc15f8973005e01443dc848500c2001416986cb052a00cc5e8856f0b4e07bc6928af5011e03a471189db064a1f4a039c013001a01cc2bf88db01ba21aa039c8cf01ba2192004c099032a004c006810d1016002403d8073019e2364077886c80f7202c0048013001a00bc162809a80130264009800d1046203c410807b00121ee2086c19500260434411880f104a267c2ce84851fb63aba086c221032a004c006810d057e25cc01780510f720b1424280611b4a2f44019856f119a1cb40f58d250daa13cc52581331b0614440688144821b00340f081950026033c46d89b110da08b41688f3e819f1214067886b1c9e044204cc195002600342d98937023e00bc2bb85dd0e2e1e9c4d88e8710d901d60098924807b0fbc0068061034a001400d805b0b4e0f1c1e48277007a0b3418482bf164e25ac3948d190bfa01d4411900710d501d63c988650a02207202dc0050a9e01840d285bf00a9004e006805b0026048446b405b80b6202c17381090cce0fbc006807500a2094203ac05b10160fbc00682d1020e0b9c0848667001a09440918bd480b700342ec81f503c604340ca8115093601d472f809900b607d403a811503d1016e02d882a8133216c42e88670922151404c8371064e38fc19c410d83ea01d40864123857e0b0c0958028821b043400684ad07de045412882c510290436009800d095a0fbc086843304a20b14410410d81320e2c25681f507de11545b1810d1dbe389c83341158b4a018203dc195085619bc39187311dee35f4458407391b6208c43585432131018603d80610136003408a810100e600a4466801311b621ac169800510460b2c4b485070b8a14442e3854f13d60c2208ac01311b621ac1698005032a121408a80291d361e8428885211046234c2b0872d0e52) (ReplayFast.packedGroup 6 0x2c0078001032a0044293848d00b6004c0148ea71016150c8418a1d1195004e006800b0a4e00040ca848d001e160c68f8f85202a1c7c390853310d2218431f85ff0866216c43284770f3a07cc1be84c280230014005848d001a016c07980291282160c80987c71f0a4054405853b10ba2e54171821f10ce3b74025893c80030034000805a801f003402d8001001a016c0078821001606540798029101e28a4087400f801606542bb802d0bbe1c5c685900d101d003605b800b091a179c008800f0086003432f8a590bda1ca42e5811e801f203c00580130052347c38f87170e421a4c68585ff001e1acc42d885d08ee3602009c00b091a03cc599886914be23aa008c00b091a3b043948d19002200340098029015200a42f382c91d4e00c401c803f1cc20bd401540138016123476087290bfa160c68f8e1b10250046005829f049e14040218820801700f4005801508fd002e00880651a46065445188b10b02002c46c83d1123e224a005c01100ca26c44588d2311460654449804301e625944b886890e3e002a008c7710eda22f400888d9121615dc08b8013032a121c21986f90bb61c7439086d30bfe16ec26284c302ee05e40bd83af06b2182434d82a109560e2c1db88cf130222c2009c05b0026038c62a40118022006c4d84011917a21b402d810701e6006415f80170016065438f8003002201ac37088a300c6144429080f48033023c684401780b603cc014858310da22f445889e9213e1aba00ac1a10021003e246900d008900260088001001e125c00440018022125c00180010026005417181a101c2029c00b8b4c802b0014008849700060c1c0d0802500d6008406f4001972a001400884970006004c000801d060d00060098011092e006402a80230792001400780030a8e02ec04a801f055e35fc000905d0d86013400a80ad0862205a00fc22b1621006600284d1003e153a00bc013003630f40088497000612b42688453002e1fec0178be916e604642a7836700e20062007c0270022068424b8003001e004c2748025079238945d1400f8026009c00881a1092e000c01e84e900b6003c01982e301c100ce08b8b66801f003c15787190001009e0088497007a10b446d88bd112622c44b688ce804b10e402d4021969a389200fc0e31cfa3c3c34c8b10803b03543a880bc803300cc61e8cf919462fa467081c70082196a00bc6c31d962d9a009c0130022133c061843905e20082009c01109a61354267803f1f7e0014013806e802300440328013003e016a009c01100ca080c0018013006a3f3404d818102fe00140d2803d09be153c2318047003a247462285b111ee15cc1088bf304a602e406483ff042e124c00c401180ca004c01a81a50022000c7e68b95007a029404d800513ee005c2a784db078e4074233833d0ada142403f8d05117203e44be80ec802f004c01a81810022000c7e68b9502fe00147a98047004e247403e8091036608d2009c0650026000c01a8e250dfa0d14272805f1699004e5968d7f0069000e558837507820124012849900ca005c1a2873d0132013c001854f083e011c10782e30025013e24c83c1002e05fc1a24017804a01941ba83c10932005c027813b09c9005e5588049004a01945a68e3307820dd40448463166e293c00b820b09321364029807a802f153c48b8503066e005c2b94049893200d2012c499006a017402f8499034a1394012805d0046019c69982991591009602e845108a612640248011004a008c02b8058804b0694012805d0b8616fc229804900223cbc24c84e508c63cc4159807a8093126402e85c30b7e012411c81a500c2139423186ab1fce0ea2030c05d0046019c699857103b901760d281030932138a02bc3c3050a074c05f404b8a421f7c1ce854e808f14942918046807b00f47aa856f0abe126c084804b02fe0bc417a803500da0042025c03d0936387c0028e5f12120fc415586511cfa2cdc5a6845b1ca604dc26b83c11c2e02cc124901d00d22bf478380e507ce22141c08acf0876054c0ab8ac0807b00f406084a500b500f623f85f30ada119a01cc2bd05e20aea01ac035018600e201ac0c7009600f401c80230069012e01e803900960d1201ec03d0022015c02e8d2b013a00e41a282ed09ca0ab412c802910d60a0402f88d680bb015c01c8e7d0689015e01c802308d500f601e805b0592342201ecba9007204140814039807a2ea401c8d130225003e157800e8087016c2d48060805f30f45f4815119a100b606c8194803f0b24007400980120e5a00ac76f11ad002e27388da800f001c1844005800a088400f8093092e0342002c01f0442088c112800300160014181802d201602f400a8056800b11fc01780050bd2000c259402f800a1154016840f003e088400184a301a900b600f8092800f007c003401595260054181402b8ac60baa012c44901ad008668481a11a55007e00f802103aa0bbc17980868043007c110802100ba00ac0178bc1037a010c0018bb7004a2b5405a802d13f601cc6e1854b16222cb45db8b21097e11845f44073800600ac00f82ef05e608940ea80790a962f82010c0c5014200844a8402f8442185c00f402b8442007c30b805d005606f40e5854918f500ae015800300ba007c6a7802f04de051c49a89c517f900be001805d13f6007c705823b0512)) (q (ReplayFast.packedGroup 4 0xc45084951046001440588af0d8e144410e88d31dce21aa006c195001a0016000803d11b6002c46b85910006228424a85410be21cb43498005172a025c1cc8890801b065400680010006228472b880a801b000401e88db0016235c2c88003114212542a085f10e5a1a4c00282e310163a0c44840038002002c46b8005007a236c4118003032a1234768872d0e561b5437086d3001a22ec25186b31a4223344698579137a144c01d9081064a13cc21680290846064403b400d800200f446d8003032a123400588d71da21cac35888af13d221aa005c001007a236c466800b117600142eb80f3005221ac00688a1091e1cac0288534801b000401e88db0bae233400588bb0b360014079802910d608a40018195112222bc21783cf1faa1612005c00103b6002c83888a0801700040ed83d30b5222bc00286ab0052065441184731121001e16f886a800b010c000803d126d00060008009032900060028177095a0004006805b000e03cc0148583058e00b440c86c91daa205a003c4ad000a39e4006817700020afc02d80070016158c03a81330161002e006800b091a12b40148037058e00b448a8e62800f0bd481e8e6115550016000800500160afc006805b01c6001c182802904fe0b3417182c71016203c40c8eb9045236f47634001801a) (ReplayFast.packedGroup 1 0x401e88db000e00240028003007a12ac0068034800b0194005803d032a000446d88d70b22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24375 : (runProg 6 (evenMask 217) (s24375,get4 s24375 0) p24375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h91 h96 h106 h109 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4698,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,(R (R Z5522 u102 102) u106 106),Z1153,Z1153⟩,⟨Z2214,Z7350,Z2214,Z2214⟩,Z3339⟩,⟨⟨(R u1 Z176 1),(R (R Z4825 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1398,(R (R Z5759 u106 106) u126 126),Z1398,Z1398⟩,⟨Z2401,(R (R Z7651 u64 64) u128 128),Z2401,Z2401⟩,Z3644⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5112 u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z6882 u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2639,(R (R Z7847 u64 64) u128 128),Z2639,Z2639⟩,Z3840⟩,⟨⟨(R u96 Z804 96),(R Z5302 u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1942,(R (R Z7094 u64 64) u128 128),Z1942,Z1942⟩,(R u57 Z2952 57),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4765 u14 14) u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5548 u106 106),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2236,(R (R Z7452 u64 64) u128 128),Z2236,Z2236⟩,Z3417⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4857 u14 14) u78 78) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1450,(R Z5852 u126 126),Z1450,Z1450⟩,⟨Z2435,(R (R Z7726 u64 64) u128 128),Z2435,Z2435⟩,Z3696⟩,⟨⟨(R u4 Z560 4),(R Z5184 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z6923,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,(R u120 Z2697 120),Z3878⟩,⟨⟨(R (R Z916 u86 86) u114 114),(R Z5379 u106 106),(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨Z2012,Z7184,Z2012,Z2012⟩,(R u57 Z3014 57),Z4270⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1302,(R Z5654 u102 102),Z1302,Z1302⟩,⟨Z2266,(R (R Z7488 u64 64) u128 128),Z2266,Z2266⟩,Z3534⟩,⟨⟨(R u68 Z361 68),(R (R Z4884 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1505,Z6714,Z1505,Z1505⟩,⟨Z2472,(R (R Z7768 u64 64) u128 128),Z2472,Z2472⟩,Z3732⟩,⟨⟨(R u109 Z644 109),(R Z5221 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1815,(R (R Z6970 u64 64) u128 128),Z1815,Z1815⟩,(R u53 Z2820 53),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z5443 u91 91) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u120 Z2064 120),(R (R Z7226 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3088,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1338,(R (R Z5715 u106 106) u126 126),Z1338,Z1338⟩,⟨(R u109 Z2325 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3585⟩,⟨⟨(R u65 Z418 65),(R Z5062 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u15 Z1573 15),(R (R Z6805 u64 64) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2502,(R (R Z7814 u64 64) u128 128),Z2502,Z2502⟩,Z3789⟩,⟨⟨(R u15 Z719 15),Z5261,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1853 68),Z7028,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2927 57),(R (R Z4031 u14 14) u78 78)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2149,(R (R Z7282 u64 64) u128 128),Z2149,Z2149⟩,(R (R Z3182 u54 54) u64 64),(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1161,(R (R Z5530 u102 102) u126 126),Z1161,Z1161⟩,⟨Z2219,(R (R Z7369 u64 64) u128 128),Z2219,Z2219⟩,Z3353⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4842 u14 14) u78 78) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1415 u32 32),(R (R Z5776 u106 106) u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2409,(R (R Z7672 u64 64) u128 128),Z2409,Z2409⟩,Z3675⟩,⟨⟨Z517,(R (R (R Z5136 u86 86) u102 102) u126 126),Z517,Z517⟩,⟨(R (R u96 Z1658 96) u128 128),Z6898,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R (R Z2660 u113 113) u119 119),Z3859⟩,⟨⟨(R u65 Z840 65),(R Z5318 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1950 u54 54),(R (R Z7127 u64 64) u128 128),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u57 Z2956 57),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z5556,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,(R (R Z7467 u64 64) u128 128),Z2240,Z2240⟩,Z3425⟩,⟨⟨(R Z333 u79 79),(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1471,Z6197,Z1471,Z1471⟩,⟨Z2444,Z7736,Z2444,Z2444⟩,Z3712⟩,⟨⟨(R u4 Z566 4),Z5194,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1787,Z6933,Z1787,Z1787⟩,(R u120 Z2709 120),Z3882⟩,⟨⟨Z938,(R (R Z5406 u114 114) u126 126),Z938,Z938⟩,⟨(R (R Z2027 u101 101) u119 119),Z7191,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,(R u121 Z3028 121),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1315,(R (R Z5663 u102 102) u106 106),Z1315,Z1315⟩,⟨Z2274,(R (R Z7500 u64 64) u128 128),Z2274,Z2274⟩,Z3543⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1527 96),Z6728,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2479 u64 64),(R (R Z7781 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3759⟩,⟨⟨(R u15 Z707 15),(R Z5229 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1822 4),(R (R Z6991 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u118 Z2898 118) 120),(R (R Z3994 u14 14) u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5448 u91 91) u102 102) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u120 Z2076 120),(R (R Z7247 u64 64) u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3098,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1344,Z5720,Z1344,Z1344⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z7577 u64 64) u128 128),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3593⟩,⟨⟨(R u65 Z427 65),(R Z5074 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1594,(R (R Z6847 u64 64) u128 128),Z1594,Z1594⟩,⟨(R Z2506 u128 128),(R (R Z7826 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3800⟩,⟨⟨(R u15 Z723 15),(R Z5268 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1860 68),(R (R Z7035 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2933 121),(R (R (R Z4042 u14 14) u78 78) u126 126)⟩,⟨⟨Z1084,(R Z5478 u91 91),Z1084,Z1084⟩,⟨Z2157,(R (R Z7289 u64 64) u128 128),Z2157,Z2157⟩,(R Z3232 u64 64),(R (R Z4567 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1178 u85 85) u119 119),Z5535,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z2223,(R (R Z7410 u64 64) u128 128),Z2223,Z2223⟩,Z3373⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R (R Z4847 u14 14) u78 78) u102 102) u126 126),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1431 96),(R Z5796 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2419 15),(R (R Z7686 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3683⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5143 u86 86),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1700 65),Z6905,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,Z3863⟩,⟨⟨Z864,Z5331,Z864,Z864⟩,⟨Z1985,(R (R Z7151 u64 64) u128 128),Z1985,Z1985⟩,(R u57 Z3000 57),Z4234⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1270 121),Z5567,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z7476,Z2245,Z2245⟩,Z3467⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1479,(R (R Z6345 u64 64) u128 128),Z1479,Z1479⟩,⟨Z2456,Z7750,Z2456,Z2456⟩,Z3719⟩,⟨⟨(R u68 Z581 68),(R (R Z5210 u91 91) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1797,Z6938,Z1797,Z1797⟩,(R u53 Z2728 53),Z3886⟩,⟨⟨(R Z967 u91 91),(R Z5420 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2032,Z7197,Z2032,Z2032⟩,(R Z3050 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4794 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1327,(R (R Z5678 u102 102) u126 126),Z1327,Z1327⟩,⟨Z2285,(R (R Z7521 u64 64) u128 128),Z2285,Z2285⟩,Z3566⟩,⟨⟨(R u68 Z378 68),(R (R Z4895 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u15 Z1565 15),Z6760,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2485,(R (R Z7793 u64 64) u128 128),Z2485,Z2485⟩,Z3776⟩,⟨⟨(R u15 Z711 15),(R (R Z5248 u102 102) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1831 4),Z7002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2914 57),(R (R Z4007 u14 14) u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z5455 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2093 57),Z7260,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3103 u128 128),Z4410⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4815 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1352,Z5733,Z1352,Z1352⟩,⟨Z2348,Z7602,Z2348,Z2348⟩,Z3613⟩,⟨⟨Z440,(R Z5079 u86 86),Z440,Z440⟩,⟨(R u96 Z1635 96),(R (R Z6862 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2581 u54 54),Z7833,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3808⟩,⟨⟨(R u15 Z729 15),Z5278,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u53 Z1874 53),Z7044,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2944 121),(R (R Z4047 u14 14) u78 78)⟩,⟨⟨Z1093,(R Z5493 u91 91),Z1093,Z1093⟩,⟨Z2190,Z7298,Z2190,Z2190⟩,Z3237,(R (R Z4583 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,Z5541,Z1182,Z1182⟩,⟨Z2230,(R (R Z7443 u64 64) u128 128),Z2230,Z2230⟩,Z3380⟩,⟨⟨(R u15 Z301 15),(R (R Z4852 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1438 96),(R Z5814 u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 Z2429 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3690⟩,⟨⟨(R u4 Z551 4),(R (R Z5154 u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1734,Z6913,Z1734,Z1734⟩,Z2680,Z3874⟩,⟨⟨Z888,Z5366,Z888,Z888⟩,⟨Z2001,Z7173,Z2001,Z2001⟩,(R u57 Z3010 57),Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4779 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1282 u91 91),(R Z5576 u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2254,(R (R Z7482 u64 64) u128 128),Z2254,Z2254⟩,Z3493⟩,⟨⟨(R u4 Z347 4),(R (R Z4873 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R Z6669 u64 64) u128 128),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2463,(R (R Z7762 u64 64) u128 128),Z2463,Z2463⟩,Z3725⟩,⟨⟨(R u68 Z589 68),(R Z5215 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1805,(R (R Z6945 u64 64) u128 128),Z1805,Z1805⟩,(R (R u53 Z2736 53) u54 54),(R (R (R Z3978 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z973 4),(R (R Z5425 u91 91) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2055 u56 56),Z7202,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3074 u64 64),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1334,(R Z5701 u102 102),Z1334,Z1334⟩,⟨(R Z2291 u106 106),Z7536,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3579⟩,⟨⟨(R u1 Z389 1),(R (R Z4902 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u15 Z1569 15),Z6787,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2493,(R (R Z7807 u64 64) u128 128),Z2493,Z2493⟩,Z3783⟩,⟨⟨(R u15 Z715 15),(R Z5253 u102 102),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1837 4),Z7013,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2920 57),(R (R Z4016 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5463 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2138,Z7273,Z2138,Z2138⟩,(R u57 (R u53 Z3123 53) 57),Z4542⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1364,(R Z5745 u126 126),Z1364,Z1364⟩,⟨Z2365,(R (R Z7629 u64 64) u128 128),Z2365,Z2365⟩,Z3635⟩,⟨⟨(R Z466 u14 14),(R (R Z5091 u86 86) u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1643 96),(R (R Z6873 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2623,(R (R Z7839 u64 64) u128 128),Z2623,Z2623⟩,Z3833⟩,⟨⟨(R u15 Z765 15),(R Z5296 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,Z7071,Z1933,Z1933⟩,(R u57 Z2948 57),(R Z4134 u86 86)⟩,⟨⟨Z1135,(R (R Z5501 u91 91) u126 126),Z1135,Z1135⟩,⟨Z2207,(R (R Z7306 u64 64) u128 128),Z2207,Z2207⟩,(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z4615 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4700,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,(R Z5523 u102 102),Z1154,Z1154⟩,⟨Z2215,(R (R Z7352 u64 64) u128 128),Z2215,Z2215⟩,Z3341⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4838 u14 14) u78 78) u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1403,(R (R Z5768 u106 106) u114 114),Z1403,Z1403⟩,⟨Z2406,Z7657,Z2406,Z2406⟩,Z3651⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5113 u86 86) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6884,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2647,(R (R Z7850 u64 64) u128 128),Z2647,Z2647⟩,Z3841⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5305 u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1945 u54 54),(R (R Z7106 u64 64) u128 128),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z2953 57),Z4198⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4766 u14 14) u78 78) u86 86) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5549 u106 106) u126 126),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2237,Z7458,Z2237,Z2237⟩,Z3418⟩,⟨⟨(R Z329 u79 79),(R (R Z4858 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1452,(R (R Z5855 u114 114) u126 126),Z1452,Z1452⟩,⟨(R u109 Z2438 109),(R (R Z7729 u64 64) u128 128),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3707⟩,⟨⟨(R u4 Z561 4),(R (R Z5185 u86 86) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z6924,(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,(R u120 Z2698 120),Z3879⟩,⟨⟨Z917,(R (R Z5380 u106 106) u126 126),Z917,Z917⟩,⟨Z2021,Z7185,Z2021,Z2021⟩,(R u57 Z3015 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4785 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1305,(R Z5658 u102 102),Z1305,Z1305⟩,⟨Z2267,Z7491,Z2267,Z2267⟩,Z3538⟩,⟨⟨(R u68 Z365 68),(R (R Z4886 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1507,Z6716,Z1507,Z1507⟩,⟨(R Z2475 u64 64),Z7776,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3749⟩,⟨⟨(R u109 Z645 109),Z5224,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1816,Z6979,Z1816,Z1816⟩,(R u53 Z2821 53),(R (R Z3988 u14 14) u78 78)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5444 u91 91) u102 102) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2065,(R (R Z7237 u64 64) u128 128),Z2065,Z2065⟩,Z3092,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1339,(R Z5716 u106 106),Z1339,Z1339⟩,⟨(R u109 Z2328 109),(R (R Z7565 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3586⟩,⟨⟨(R u65 Z421 65),(R Z5070 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1581 96),Z6816,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2503 u128 128),(R (R Z7816 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3791⟩,⟨⟨(R u15 Z720 15),(R Z5262 u114 114),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1854 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2928 57),(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5474 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2151,Z7283,Z2151,Z2151⟩,(R Z3183 u54 54),(R Z4554 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1163,(R Z5531 u102 102),Z1163,Z1163⟩,⟨Z2220,(R (R Z7391 u64 64) u128 128),Z2220,Z2220⟩,Z3355⟩,⟨⟨Z228,(R (R (R (R Z4843 u14 14) u78 78) u102 102) u114 114),Z228,Z228⟩,⟨Z1418,(R (R (R Z5777 u106 106) u114 114) u126 126),Z1418,Z1418⟩,⟨(R u15 Z2410 15),(R (R Z7677 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3677⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5138 u86 86) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1659,(R (R Z6900 u64 64) u128 128),Z1659,Z1659⟩,(R (R Z2661 u113 113) u119 119),Z3860⟩,⟨⟨(R u65 Z845 65),(R Z5324 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R (R Z7136 u64 64) u128 128),Z1977,Z1977⟩,(R u121 Z2976 121),(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4770 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),(R Z5557 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R (R Z7473 u64 64) u128 128),Z2241,Z2241⟩,Z3428⟩,⟨⟨Z334,(R (R (R Z4863 u14 14) u78 78) u106 106),Z334,Z334⟩,⟨Z1473,Z6213,Z1473,Z1473⟩,⟨(R Z2452 u79 79),Z7739,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3713⟩,⟨⟨(R u68 Z574 68),Z5201,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1789,Z6934,Z1789,Z1789⟩,(R u120 Z2710 120),Z3883⟩,⟨⟨Z950,Z5411,Z950,Z950⟩,⟨(R Z2028 u119 119),Z7192,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u121 Z3036 121),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4790 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1316,(R (R Z5665 u102 102) u106 106),Z1316,Z1316⟩,⟨Z2275,Z7503,Z2275,Z2275⟩,Z3546⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R Z6730 u64 64) u128 128),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2481,Z7784,Z2481,Z2481⟩,Z3762⟩,⟨⟨(R u15 Z708 15),(R Z5233 u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1825 4),Z6997,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u118 Z2901 118) 120),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2078 u102 102),Z7253,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R Z3099 u128 128),Z4386⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1346,Z5722,Z1346,Z1346⟩,⟨(R (R u109 (R Z2345 u101 101) 109) u125 125),(R (R Z7587 u64 64) u128 128),(R (R u109 (R Z2345 u101 101) 109) u125 125),(R (R u109 (R Z2345 u101 101) 109) u125 125)⟩,Z3594⟩,⟨⟨(R u65 Z428 65),(R (R Z5076 u86 86) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6855 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7827,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3801⟩,⟨⟨(R u15 Z724 15),(R Z5270 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1862 68),(R (R Z7036 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2934 121),(R (R (R Z4044 u14 14) u78 78) u126 126)⟩,⟨⟨Z1087,(R (R Z5479 u91 91) u126 126),Z1087,Z1087⟩,⟨Z2161,(R (R Z7291 u64 64) u128 128),Z2161,Z2161⟩,(R Z3233 u64 64),(R Z4572 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4756 u14 14) u78 78) u86 86) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1179 u85 85) u119 119),(R Z5536 u114 114),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z2224,(R (R Z7422 u64 64) u128 128),Z2224,Z2224⟩,Z3375⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z4848 u14 14) u78 78) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1432 96),(R Z5800 u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2420 15),(R (R Z7687 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3684⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5146 u86 86) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1706 u101 101) u113 113),Z6907,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,Z2668,Z3866⟩,⟨⟨Z879,Z5333,Z879,Z879⟩,⟨Z1986,(R (R Z7166 u64 64) u128 128),Z1986,Z1986⟩,(R u57 Z3001 57),Z4242⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4775 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5570 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R (R Z7478 u64 64) u128 128),Z2248,Z2248⟩,Z3470⟩,⟨⟨(R u4 Z341 4),(R (R Z4869 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1485,Z6501,Z1485,Z1485⟩,⟨Z2458,(R (R Z7753 u64 64) u128 128),Z2458,Z2458⟩,Z3721⟩,⟨⟨(R u68 Z583 68),(R Z5211 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1799,Z6940,Z1799,Z1799⟩,(R u53 Z2729 53),(R (R Z3894 u14 14) u78 78)⟩,⟨⟨(R Z968 u91 91),(R (R Z5421 u91 91) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2045,Z7198,Z2045,Z2045⟩,Z3052,(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4796 u14 14) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1329,(R Z5679 u102 102),Z1329,Z1329⟩,⟨Z2287,Z7522,Z2287,Z2287⟩,Z3574⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1566,Z6761,Z1566,Z1566⟩,⟨Z2487,(R (R Z7795 u64 64) u128 128),Z2487,Z2487⟩,Z3778⟩,⟨⟨(R u15 Z712 15),(R Z5249 u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1833 4),Z7003,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2916 57),(R (R Z4008 u14 14) u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5457 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7262,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z3104 u128 128),Z4418⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1355,(R Z5736 u126 126),Z1355,Z1355⟩,⟨Z2359,(R (R Z7604 u64 64) u128 128),Z2359,Z2359⟩,Z3620⟩,⟨⟨(R Z461 u14 14),(R Z5085 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1637 96),Z6865,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2582 u54 54),Z7834,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3809⟩,⟨⟨(R u15 Z730 15),(R Z5279 u114 114),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1928,Z7048,Z1928,Z1928⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R Z1101 u54 54),(R (R Z5494 u91 91) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2194,Z7299,Z2194,Z2194⟩,(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5542 u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2233,Z7444,Z2233,Z2233⟩,Z3412⟩,⟨⟨Z310,(R (R (R Z4853 u14 14) u78 78) u114 114),Z310,Z310⟩,⟨(R u96 Z1439 96),(R Z5838 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u109 Z2430 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3691⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5155 u86 86) u106 106) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1736,Z6914,Z1736,Z1736⟩,Z2681,Z3875⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z5371 u126 126),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z2003,Z7177,Z2003,Z2003⟩,(R u57 Z3011 57),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4781 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1288,(R Z5579 u126 126),Z1288,Z1288⟩,⟨Z2255,Z7483,Z2255,Z2255⟩,Z3495⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4874 u14 14) u78 78) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1498 u85 85) u125 125),Z6673,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨Z2465,Z7763,Z2465,Z2465⟩,Z3726⟩,⟨⟨(R u68 Z590 68),(R (R Z5216 u91 91) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1808,Z6950,Z1808,Z1808⟩,(R u53 Z2817 53),(R (R (R Z3980 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z976 4),(R Z5428 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2056 u56 56),Z7205,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3075 u64 64),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1335,(R (R Z5707 u102 102) u126 126),Z1335,Z1335⟩,⟨(R Z2292 u106 106),(R (R Z7538 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3581⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4903 u14 14) u78 78) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u15 Z1570 15),Z6790,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2495,Z7809,Z2495,Z2495⟩,Z3784⟩,⟨⟨(R u15 Z716 15),(R (R Z5256 u102 102) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1838 4),(R (R Z7015 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2921 57),(R (R Z4024 u14 14) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5464 u91 91) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2140,Z7274,Z2140,Z2140⟩,(R (R Z3179 u54 54) u64 64),Z4543⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4821 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1366,(R Z5750 u126 126),Z1366,Z1366⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R Z7632 u64 64) u128 128),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3637⟩,⟨⟨(R Z487 u78 78),(R (R Z5099 u86 86) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1644 96),(R (R Z6877 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2634,(R (R Z7841 u64 64) u128 128),Z2634,Z2634⟩,Z3835⟩,⟨⟨(R u15 Z767 15),Z5297,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1935,Z7077,Z1935,Z1935⟩,(R u57 Z2949 57),(R (R Z4166 u86 86) u114 114)⟩,⟨⟨Z1137,(R Z5502 u91 91),Z1137,Z1137⟩,⟨Z2210,(R (R Z7319 u64 64) u128 128),Z2210,Z2210⟩,(R (R Z3263 u119 119) u125 125),(R Z4651 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4704 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1155,(R Z5525 u102 102),Z1155,Z1155⟩,⟨Z2216,(R (R Z7361 u64 64) u128 128),Z2216,Z2216⟩,Z3351⟩,⟨⟨(R u65 Z202 65),(R (R (R (R Z4839 u14 14) u78 78) u102 102) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1404,(R Z5769 u106 106),Z1404,Z1404⟩,⟨Z2407,(R (R Z7659 u64 64) u128 128),Z2407,Z2407⟩,Z3671⟩,⟨⟨Z493,(R Z5114 u86 86),Z493,Z493⟩,⟨(R (R u96 Z1656 96) u128 128),Z6886,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2649,(R (R Z7852 u64 64) u128 128),Z2649,Z2649⟩,Z3854⟩,⟨⟨Z811,(R Z5310 u126 126),Z811,Z811⟩,⟨(R Z1948 u54 54),Z7109,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u57 Z2954 57),Z4200⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4767 u14 14) u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5552,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2238,(R (R Z7460 u64 64) u128 128),Z2238,Z2238⟩,Z3420⟩,⟨⟨Z330,(R (R (R Z4859 u14 14) u78 78) u106 106),Z330,Z330⟩,⟨Z1469,(R Z5866 u126 126),Z1469,Z1469⟩,⟨(R u109 Z2439 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3708⟩,⟨⟨(R u4 Z563 4),(R (R Z5192 u86 86) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,Z6928,Z1765,Z1765⟩,(R u120 Z2699 120),Z3880⟩,⟨⟨Z922,Z5383,Z922,Z922⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7187 u64 64) u128 128),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R u121 Z3026 121),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4787 u14 14) u78 78) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1310,(R (R Z5661 u102 102) u126 126),Z1310,Z1310⟩,⟨Z2268,Z7492,Z2268,Z2268⟩,Z3539⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4887 u14 14) u78 78) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1509,Z6719,Z1509,Z1509⟩,⟨(R Z2477 u64 64),Z7777,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3756⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5226,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1817,(R (R Z6981 u64 64) u128 128),Z1817,Z1817⟩,(R u53 Z2822 53),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z986 4),(R (R Z5445 u91 91) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u120 Z2066 120),Z7239,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3093,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1340,Z5718,Z1340,Z1340⟩,⟨(R u109 Z2334 109),Z7575,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3589⟩,⟨⟨(R u65 Z422 65),(R (R Z5071 u86 86) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1583 96),(R (R Z6828 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2504 u128 128),Z7819,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3792⟩,⟨⟨(R u15 Z721 15),Z5265,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1857 68),Z7031,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2929 57),(R (R Z4038 u14 14) u78 78)⟩,⟨⟨Z1079,(R (R Z5475 u91 91) u114 114),Z1079,Z1079⟩,⟨Z2152,(R (R Z7286 u64 64) u128 128),Z2152,Z2152⟩,(R (R Z3184 u54 54) u64 64),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1172,(R Z5532 u106 106),Z1172,Z1172⟩,⟨Z2221,(R (R Z7394 u64 64) u128 128),Z2221,Z2221⟩,Z3357⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4844 u14 14) u78 78) u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1419 u32 32),(R (R Z5781 u106 106) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2411 15),(R (R Z7681 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3680⟩,⟨⟨(R Z541 u79 79),(R Z5139 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1663 1),Z6901,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2662 u113 113) u119 119),Z3861⟩,⟨⟨(R u65 Z851 65),Z5329,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1982,Z7142,Z1982,Z1982⟩,(R (R (R Z2998 u106 106) u114 114) u126 126),(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1248 57),Z5558,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7474,Z2242,Z2242⟩,Z3462⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1474,Z6217,Z1474,Z1474⟩,⟨Z2454,(R (R Z7740 u64 64) u128 128),Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u68 Z577 68),(R Z5206 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1790,Z6936,Z1790,Z1790⟩,(R Z2716 u114 114),Z3884⟩,⟨⟨(R Z964 u91 91),(R Z5417 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z2029 u101 101) u119 119),Z7193,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,(R u121 Z3037 121),Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4792 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1319,(R (R (R Z5670 u102 102) u106 106) u126 126),Z1319,Z1319⟩,⟨Z2276,(R (R Z7511 u64 64) u128 128),Z2276,Z2276⟩,Z3550⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z4892 u14 14) u78 78) u114 114) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1553,Z6740,Z1553,Z1553⟩,⟨Z2482,(R (R Z7786 u64 64) u128 128),Z2482,Z2482⟩,Z3763⟩,⟨⟨(R u15 Z709 15),Z5234,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1827 4),Z6998,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2904 120),(R (R (R Z4002 u14 14) u78 78) u102 102)⟩,⟨⟨(R u68 Z999 68),(R (R Z5453 u91 91) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,Z7254,Z2083,Z2083⟩,(R Z3100 u128 128),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1347,(R Z5723 u126 126),Z1347,Z1347⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z7588,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3595⟩,⟨⟨(R u65 Z430 65),(R Z5077 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1633 96),Z6856,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7829 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3803⟩,⟨⟨(R u15 Z725 15),(R Z5272 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1863 68),Z7038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2937 121),(R (R Z4045 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z5480 u91 91),Z1088,Z1088⟩,⟨Z2162,(R (R Z7292 u64 64) u128 128),Z2162,Z2162⟩,(R Z3234 u64 64),(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1180 u119 119),Z5539,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2225,(R (R Z7433 u64 64) u128 128),Z2225,Z2225⟩,Z3376⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z4849 u14 14) u78 78) u106 106),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1433 96),(R Z5809 u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2421 15),(R (R Z7696 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3686⟩,⟨⟨Z546,(R (R Z5148 u86 86) u106 106),Z546,Z546⟩,⟨Z1712,Z6908,Z1712,Z1712⟩,Z2670,Z3868⟩,⟨⟨Z882,(R Z5338 u126 126),Z882,Z882⟩,⟨Z1995,(R (R Z7169 u64 64) u128 128),Z1995,Z1995⟩,(R u57 Z3002 57),Z4244⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4777 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1279 121),Z5571,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z7479,Z2250,Z2250⟩,Z3471⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z6565 u64 64) u128 128),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2459,(R (R Z7758 u64 64) u128 128),Z2459,Z2459⟩,Z3722⟩,⟨⟨(R u68 Z586 68),(R (R Z5212 u91 91) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1802,Z6942,Z1802,Z1802⟩,(R u53 Z2732 53),(R Z3914 u91 91)⟩,⟨⟨(R Z969 u91 91),(R Z5422 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2052,Z7199,Z2052,Z2052⟩,Z3072,(R (R Z4324 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4797 u14 14) u78 78) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1330,(R (R Z5691 u102 102) u126 126),Z1330,Z1330⟩,⟨(R Z2289 u106 106),Z7524,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3575⟩,⟨⟨Z384,(R (R Z4897 u14 14) u78 78),Z384,Z384⟩,⟨(R u15 Z1567 15),(R (R Z6763 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2489,Z7799,Z2489,Z2489⟩,Z3780⟩,⟨⟨(R u15 Z713 15),(R Z5251 u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1834 4),Z7006,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2917 57),(R (R (R Z4010 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5458 u91 91) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7264 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4474 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4817 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1358,(R Z5738 u114 114),Z1358,Z1358⟩,⟨Z2360,Z7613,Z2360,Z2360⟩,Z3632⟩,⟨⟨(R Z462 u14 14),(R (R Z5086 u86 86) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1638 96),(R (R Z6868 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2585 u54 54),(R (R Z7836 u64 64) u128 128),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3823⟩,⟨⟨(R u15 Z731 15),(R Z5283 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1929,Z7050,Z1929,Z1929⟩,Z2946,(R Z4122 u86 86)⟩,⟨⟨Z1129,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1129,Z1129⟩,⟨Z2196,Z7303,Z2196,Z2196⟩,(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z4599 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4762 u14 14) u78 78) u86 86) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5544 u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2234,Z7449,Z2234,Z2234⟩,Z3413⟩,⟨⟨Z317,(R (R Z4854 u14 14) u78 78),Z317,Z317⟩,⟨(R Z1444 u91 91),(R (R Z5841 u114 114) u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2432,(R (R Z7717 u64 64) u128 128),Z2432,Z2432⟩,Z3692⟩,⟨⟨(R u4 Z555 4),(R Z5162 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1738,(R (R Z6916 u64 64) u128 128),Z1738,Z1738⟩,(R Z2689 u56 56),Z3876⟩,⟨⟨(R Z914 u114 114),Z5372,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2008,Z7179,Z2008,Z2008⟩,(R u57 Z3012 57),Z4258⟩⟩,⟨⟨⟨Z88,(R (R (R Z4782 u14 14) u78 78) u126 126),Z88,Z88⟩,⟨Z1299,(R Z5586 u126 126),Z1299,Z1299⟩,⟨Z2258,(R (R Z7485 u64 64) u128 128),Z2258,Z2258⟩,Z3498⟩,⟨⟨(R u4 Z352 4),(R (R Z4875 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z6685 u64 64) u128 128),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2467,(R (R Z7765 u64 64) u128 128),Z2467,Z2467⟩,Z3727⟩,⟨⟨(R u68 Z592 68),(R Z5217 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1813,(R (R Z6958 u64 64) u128 128),Z1813,Z1813⟩,(R u53 Z2818 53),(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z5429 u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2061,(R (R Z7214 u64 64) u128 128),Z2061,Z2061⟩,Z3076,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1336,(R Z5708 u106 106),Z1336,Z1336⟩,⟨Z2293,(R (R Z7556 u64 64) u128 128),Z2293,Z2293⟩,Z3582⟩,⟨⟨(R u1 Z398 1),(R Z5057 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1571,(R (R Z6792 u64 64) u128 128),Z1571,Z1571⟩,⟨Z2498,(R (R Z7811 u64 64) u128 128),Z2498,Z2498⟩,Z3786⟩,⟨⟨(R u15 Z717 15),(R Z5258 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1848 68),(R (R Z7021 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2922 57),(R (R (R Z4026 u14 14) u78 78) u114 114)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5466 u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2147,Z7275,Z2147,Z2147⟩,(R (R Z3180 u54 54) u64 64),(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4823 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1367,Z5751,Z1367,Z1367⟩,⟨(R (R Z2371 u14 14) u45 45),Z7634,(R (R Z2371 u14 14) u45 45),(R (R Z2371 u14 14) u45 45)⟩,Z3641⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5105 u86 86) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1646 96),Z6878,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2635,Z7843,Z2635,Z2635⟩,Z3837⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5298 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1937,Z7079,Z1937,Z1937⟩,(R u57 Z2950 57),(R Z4178 u86 86)⟩,⟨⟨Z1146,(R (R Z5506 u91 91) u126 126),Z1146,Z1146⟩,⟨Z2212,(R (R Z7331 u64 64) u128 128),Z2212,Z2212⟩,Z3331,(R Z4682 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,(R (R Z5526 u102 102) u114 114),Z1160,Z1160⟩,⟨Z2217,Z7367,Z2217,Z2217⟩,Z3352⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1409,(R (R Z5772 u106 106) u126 126),Z1409,Z1409⟩,⟨(R u15 Z2408 15),(R (R Z7666 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3672⟩,⟨⟨(R u15 Z512 15),(R (R Z5131 u86 86) u102 102),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6892,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2659,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5316 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1949 u54 54),(R (R Z7117 u64 64) u128 128),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z2955 57),(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4768 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5553 u114 114),Z1235,Z1235⟩,⟨Z2239,Z7465,Z2239,Z2239⟩,Z3422⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4861 u14 14) u78 78) u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1470,Z6081,Z1470,Z1470⟩,⟨(R u109 Z2441 109),Z7735,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3710⟩,⟨⟨(R u4 Z564 4),(R Z5193 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1782,(R (R Z6931 u64 64) u128 128),Z1782,Z1782⟩,Z2700,Z3881⟩,⟨⟨Z935,(R Z5388 u126 126),Z935,Z935⟩,⟨(R (R Z2026 u101 101) u119 119),Z7190,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,(R u121 Z3027 121),Z4278⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4788 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1311,(R Z5662 u102 102),Z1311,Z1311⟩,⟨Z2273,Z7499,Z2273,Z2273⟩,Z3540⟩,⟨⟨(R u68 Z367 68),(R (R Z4888 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1518,Z6725,Z1518,Z1518⟩,⟨(R Z2478 u64 64),Z7779,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3758⟩,⟨⟨(R u15 Z706 15),Z5228,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1818,Z6983,Z1818,Z1818⟩,(R u120 (R u118 Z2897 118) 120),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z987 4),(R (R Z5447 u91 91) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u120 Z2073 120),Z7245,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3094,Z4378⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1343,(R Z5719 u114 114),Z1343,Z1343⟩,⟨(R (R u109 (R Z2342 u101 101) 109) u125 125),Z7576,(R (R u109 (R Z2342 u101 101) 109) u125 125),(R (R u109 (R Z2342 u101 101) 109) u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z424 65),(R (R Z5073 u86 86) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1588 96),(R (R Z6838 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2505 u128 128),Z7823,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3799⟩,⟨⟨(R u15 Z722 15),(R Z5266 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1859 68),(R (R Z7033 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2930 121),(R (R Z4040 u14 14) u78 78)⟩,⟨⟨Z1082,(R Z5476 u91 91),Z1082,Z1082⟩,⟨Z2154,Z7287,Z2154,Z2154⟩,Z3211,(R (R Z4566 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1177 u85 85) u119 119),Z5533,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z2222,(R (R Z7396 u64 64) u128 128),Z2222,Z2222⟩,Z3359⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4846 u14 14) u78 78) u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1420 u32 32),(R (R Z5786 u106 106) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,(R (R Z7684 u64 64) u128 128),Z2418,Z2418⟩,Z3682⟩,⟨⟨(R Z543 u91 91),(R (R Z5142 u86 86) u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1689 65),Z6902,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2665 u113 113) u119 119),Z3862⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R Z5330 u106 106),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z1984,(R (R Z7144 u64 64) u128 128),Z1984,Z1984⟩,Z2999,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4773 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1268 121),(R Z5566 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z7475,Z2243,Z2243⟩,Z3465⟩,⟨⟨(R u4 Z339 4),(R (R (R (R Z4866 u14 14) u78 78) u106 106) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1476,Z6221,Z1476,Z1476⟩,⟨Z2455,(R (R Z7747 u64 64) u128 128),Z2455,Z2455⟩,Z3718⟩,⟨⟨(R u68 Z580 68),(R Z5208 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1796,Z6937,Z1796,Z1796⟩,(R u53 Z2726 53),Z3885⟩,⟨⟨Z966,(R (R Z5419 u91 91) u102 102),Z966,Z966⟩,⟨Z2030,Z7194,Z2030,Z2030⟩,(R u121 Z3039 121),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1326,(R (R Z5671 u102 102) u106 106),Z1326,Z1326⟩,⟨Z2278,Z7512,Z2278,Z2278⟩,Z3563⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1564,Z6749,Z1564,Z1564⟩,⟨Z2484,(R (R Z7790 u64 64) u128 128),Z2484,Z2484⟩,Z3775⟩,⟨⟨(R u15 Z710 15),(R Z5247 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1828 4),(R (R Z7000 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R (R Z4004 u14 14) u78 78) u102 102)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5454 u91 91) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2086 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3101 u128 128),Z4402⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4814 u14 14) u78 78) u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1349,(R Z5732 u114 114),Z1349,Z1349⟩,⟨(R (R u109 (R Z2347 u101 101) 109) u125 125),(R (R Z7596 u64 64) u128 128),(R (R u109 (R Z2347 u101 101) 109) u125 125),(R (R u109 (R Z2347 u101 101) 109) u125 125)⟩,Z3596⟩,⟨⟨(R u65 Z431 65),(R (R Z5078 u86 86) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1634 96),Z6860,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2576,(R (R Z7831 u64 64) u128 128),Z2576,Z2576⟩,Z3806⟩,⟨⟨(R u15 Z728 15),(R (R Z5275 u106 106) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1864 68),Z7042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2938 121),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨Z1090,(R (R Z5488 u91 91) u114 114),Z1090,Z1090⟩,⟨Z2189,Z7296,Z2189,Z2189⟩,(R Z3235 u64 64),(R Z4579 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1181 u85 85) u119 119),(R Z5540 u126 126),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z2228,Z7441,Z2228,Z2228⟩,Z3378⟩,⟨⟨Z281,(R (R Z4850 u14 14) u78 78),Z281,Z281⟩,⟨Z1436,Z5810,Z1436,Z1436⟩,⟨(R u109 Z2428 109),Z7702,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3688⟩,⟨⟨(R u4 Z548 4),(R (R Z5150 u86 86) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,Z6909,Z1729,Z1729⟩,Z2675,Z3873⟩,⟨⟨Z885,Z5339,Z885,Z885⟩,⟨Z1998,(R (R Z7171 u64 64) u128 128),Z1998,Z1998⟩,(R u57 Z3003 57),(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z5575 u114 114) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,Z7480,Z2252,Z2252⟩,Z3472⟩,⟨⟨(R u4 Z346 4),(R (R Z4871 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1496 u125 125),(R (R Z6567 u64 64) u128 128),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2461,Z7759,Z2461,Z2461⟩,Z3724⟩,⟨⟨(R u68 Z587 68),(R Z5213 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1803,Z6943,Z1803,Z1803⟩,(R u53 Z2735 53),(R Z3935 u106 106)⟩,⟨⟨Z970,(R Z5424 u91 91),Z970,Z970⟩,⟨(R Z2053 u56 56),(R (R Z7201 u64 64) u128 128),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3073 u64 64),(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4798 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1332,(R (R Z5700 u102 102) u126 126),Z1332,Z1332⟩,⟨(R Z2290 u106 106),(R (R Z7530 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3577⟩,⟨⟨Z387,(R (R (R Z4901 u14 14) u78 78) u126 126),Z387,Z387⟩,⟨Z1568,Z6781,Z1568,Z1568⟩,⟨Z2491,Z7805,Z2491,Z2491⟩,Z3782⟩,⟨⟨(R u15 Z714 15),(R (R Z5252 u102 102) u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1836 4),(R (R Z7008 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2918 57),(R (R Z4015 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5459 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7269,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4819 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1363,(R (R Z5741 u114 114) u126 126),Z1363,Z1363⟩,⟨Z2362,(R (R Z7626 u64 64) u128 128),Z2362,Z2362⟩,Z3633⟩,⟨⟨Z464,(R Z5087 u86 86),Z464,Z464⟩,⟨(R u96 Z1640 96),Z6871,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2613,Z7837,Z2613,Z2613⟩,Z3830⟩,⟨⟨Z758,(R Z5292 u114 114),Z758,Z758⟩,⟨Z1931,(R (R Z7052 u64 64) u128 128),Z1931,Z1931⟩,(R u57 Z2947 57),(R (R Z4130 u86 86) u91 91)⟩,⟨⟨Z1134,(R (R Z5498 u91 91) u114 114),Z1134,Z1134⟩,⟨Z2198,Z7304,Z2198,Z2198⟩,(R (R Z3260 u125 125) u128 128),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1213 96),(R (R Z5545 u106 106) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2235,Z7450,Z2235,Z2235⟩,Z3415⟩,⟨⟨Z323,(R (R Z4856 u14 14) u78 78),Z323,Z323⟩,⟨Z1447,(R Z5845 u126 126),Z1447,Z1447⟩,⟨Z2433,(R (R Z7722 u64 64) u128 128),Z2433,Z2433⟩,Z3694⟩,⟨⟨(R u4 Z557 4),(R (R Z5163 u86 86) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6917,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R Z2691 u56 56),Z3877⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z5376 u106 106) u114 114),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z2010,Z7180,Z2010,Z2010⟩,(R u57 Z3013 57),(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4783 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1300,(R (R Z5653 u102 102) u106 106),Z1300,Z1300⟩,⟨Z2264,(R (R Z7487 u64 64) u128 128),Z2264,Z2264⟩,Z3531⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4883 u14 14) u78 78) u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1500,(R (R Z6697 u64 64) u128 128),Z1500,Z1500⟩,⟨Z2469,(R (R Z7767 u64 64) u128 128),Z2469,Z2469⟩,Z3729⟩,⟨⟨Z599,(R (R Z5220 u91 91) u126 126),Z599,Z599⟩,⟨Z1814,Z6968,Z1814,Z1814⟩,(R u53 Z2819 53),(R (R Z3984 u14 14) u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z5430 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u120 Z2062 120),Z7217,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3086,(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1337,(R Z5710 u106 106),Z1337,Z1337⟩,⟨(R Z2294 u106 106),(R (R Z7560 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3583⟩,⟨⟨(R u65 Z415 65),(R Z5059 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1572 15),Z6797,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2501 u128 128),Z7812,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3787⟩,⟨⟨(R u15 Z718 15),Z5259,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1851 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2926 57),(R (R Z4030 u14 14) u78 78)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5470 u91 91) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2148,(R (R Z7277 u64 64) u128 128),Z2148,Z2148⟩,(R Z3181 u64 64),(R Z4547 u126 126)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4824 u14 14) u78 78) u126 126),Z175,Z175⟩,⟨Z1394,(R Z5754 u106 106),Z1394,Z1394⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R Z7642 u64 64) u128 128),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126)⟩,Z3642⟩,⟨⟨(R Z490 u106 106),(R Z5106 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1649 96),(R (R Z6880 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2637,(R (R Z7845 u64 64) u128 128),Z2637,Z2637⟩,Z3839⟩,⟨⟨(R u96 Z803 96),(R (R Z5301 u114 114) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1939,(R (R Z7081 u64 64) u128 128),Z1939,Z1939⟩,(R u57 Z2951 57),Z4190⟩,⟨⟨Z1151,(R Z5521 u102 102),Z1151,Z1151⟩,⟨Z2213,(R (R Z7342 u64 64) u128 128),Z2213,Z2213⟩,Z3337,(R Z4683 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24375 ok24375)
