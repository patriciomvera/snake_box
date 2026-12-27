import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s39160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072827) (lf 1044936275599491092) (lf 90117)) (node (lf 11879653541) (lf 15436144742) (lf 1153040265822011472) (lf 11879653541)) (node (lf 5436416071) (lf 9371927868729675431980) (lf 5436416071) (lf 5436416071)) (node (lf 53332555735073) (lf 1022439172210409508) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1646737) (lf 3326217) (lf 8191345243114743496726) (lf 1646737)) (node (lf 97318524510351) (lf 981896878013235276) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988999) (lf 8855419042361449857082) (lf 14966988999) (lf 14966988999)) (node (lf 62129454227497) (lf 1022425980218163268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3350935) (lf 1153042461624074272) (lf 1204243)) (node (lf 12819308695) (lf 139647037456484) (lf 12819308695) (lf 12819308695)) (node (lf 16443482309) (lf 9298240000213807661152) (lf 16443482309) (lf 16443482309)) (node (lf 16980484269) (lf 6936714439023520940044) (lf 16980484269) (lf 16980484269))) (node (node (lf 120958896783500) (lf 3408241) (lf 1153029268558086192) (lf 120958896783500)) (node (lf 1564847) (lf 138552156323916) (lf 1564847) (lf 1564847)) (node (lf 50033349713947) (lf 124808529051668) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023635) (lf 1153022669206519822) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1138823) (lf 9445872513899808129212) (lf 1044943972181000212) (lf 1138823)) (node (lf 12550774955) (lf 837764097616855084) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 837765194913890350) (lf 14564335817) (lf 14564335817)) (node (lf 141302345474265) (lf 140752723427366) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10403045515) (lf 3293461) (lf 1153049058291286042) (lf 10403045515)) (node (lf 62125695688745) (lf 1135019265344110668) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 981896875664425036) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117024664621465768) (lf 1022439175163199568) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1252047977019793414) (lf 3211601) (lf 7231970443788607258660) (lf 1252047977019793414)) (node (lf 1107989973884518550) (lf 1135043454599921784) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215151126) (lf 1022399588180606988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 1153022669072302092) (lf 16040911023) (lf 16040911023))) (node (node (lf 2617548835) (lf 3219847) (lf 1153025970560024632) (lf 2617548835)) (node (lf 12685090993) (lf 139652607492186) (lf 12685090993) (lf 12685090993)) (node (lf 53332555817037) (lf 1022425977131155478) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980582645) (lf 720658405899026452) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1155205) (lf 9445881521099733975230) (lf 6493974572352735019030) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 1144008871808172039) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 8486484154289517969454) (lf 14698504331) (lf 14698504331)) (node (lf 811075) (lf 846777891659677752) (lf 811075) (lf 811075))) (node (node (lf 13758505101) (lf 3162407) (lf 7969786161343779700768) (lf 13758505101)) (node (lf 11879686289) (lf 1008926172224684122) (lf 11879686289) (lf 11879686289)) (node (lf 16175079633) (lf 9372062994310682837068) (lf 16175079633) (lf 16175079633)) (node (lf 614443) (lf 140753059471464) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 3473755) (lf 1153043561404153892) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 131952938975276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 140752723214348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507191877809) (lf 936826793187508238) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94569275629700) (lf 117656804573189) (lf 1153030368875036732) (lf 94569275629700)) (node (lf 4765294659) (lf 136355548954736) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 1022435873004388378) (lf 15101305037) (lf 15101305037)) (node (lf 2089207) (lf 792721498568917012) (lf 2089207) (lf 2089207)))) (node (node (node (lf 598033) (lf 17248952545) (lf 7674638250666331865110) (lf 598033)) (node (lf 8707709976289488486540) (lf 1144009971790233646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 9298276001523035996206) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 1022425979681292348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3375413) (lf 8560145022098342395936) (lf 2214731789)) (node (lf 12550824083) (lf 123154362826848) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 9298167939321234718810) (lf 6107586579) (lf 6107586579)) (node (lf 9224444023323630321834) (lf 5903633720499123699724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698373275) (lf 3506533) (lf 7674674293757002055728) (lf 14698373275)) (node (lf 1423205656064114732) (lf 117660227125306) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 14564384921) (lf 1022439170734014478) (lf 14564384921) (lf 14564384921)) (node (lf 958563) (lf 8560009904213916385294) (lf 958563) (lf 958563))) (node (node (lf 8486285992611741450374) (lf 14362386518) (lf 1153040264614051902) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 8855274919476792344620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321431) (lf 990879885596262432) (lf 15101321431) (lf 15101321431)) (node (lf 136905641107641) (lf 140748494503956) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 155655) (lf 2072701) (lf 972880879511109652) (lf 155655)) (node (lf 15637815465) (lf 16644087928) (lf 1153049061915164752) (lf 15637815465)) (node (lf 5973286981) (lf 1080958476085919788) (lf 5973286981) (lf 5973286981)) (node (lf 12986944728738600452128) (lf 1022413883576811558) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7379454317793767374980) (lf 3260685) (lf 1153009475872096282) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 112159112331340) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730767) (lf 1080966172667314234) (lf 16040730767) (lf 16040730767)) (node (lf 66528037642281) (lf 1044959921273897028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422740499) (lf 3227973) (lf 6789194542823244169252) (lf 3422740499)) (node (lf 16577405079) (lf 1117019160485757030) (lf 16577405079) (lf 16577405079)) (node (lf 134154915823812) (lf 1135033558256894052) (lf 134154915823812) (lf 134154915823812)) (node (lf 7584211047) (lf 8191093036038052151308) (lf 7584211047) (lf 7584211047))) (node (node (lf 1297089471455625232) (lf 3359091) (lf 1153035865627951152) (lf 1297089471455625232)) (node (lf 17114325179) (lf 14362116182) (lf 17114325179) (lf 17114325179)) (node (lf 104576584816600607743361050) (lf 138003608223764) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056371) (lf 1153024868229808142) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1204363) (lf 14093884496544902529118) (lf 140751447654420) (lf 1204363)) (node (lf 11745452171) (lf 981879285692973100) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 8043699246124900122670) (lf 1663051) (lf 1663051)) (node (lf 141302345441489) (lf 1022420481317765168) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624369291) (lf 3227927) (lf 7010501426313609642016) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1008923973201428566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 1117024664621220008) (lf 140754334384208) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 963853893275631750) (lf 3359063) (lf 8191201135623248773156) (lf 963853893275631750)) (node (lf 1405189058262794264) (lf 1144050653854679160) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 8191237151226128269324) (lf 1974385) (lf 1974385))) (node (node (lf 11476983971) (lf 3441021) (lf 8191291218610912624696) (lf 11476983971)) (node (lf 17248526513) (lf 136354475212896) (lf 17248526513) (lf 17248526513)) (node (lf 1567305453124927564) (lf 1022439171270885398) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 8523817079) (lf 936831191234035732) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 122887) (lf 141304358969585) (lf 7969714098252183502870) (lf 122887)) (node (lf 103915460059277) (lf 963865986829303854) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688581) (lf 9371927869829187059758) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859747) (lf 1022425979412856888) (lf 1859747) (lf 1859747))) (node (node (lf 1215980696489771014) (lf 3326247) (lf 7674674284960909033504) (lf 1215980696489771014)) (node (lf 16174686353) (lf 1035947769988956250) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 8855419057754612645974) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056429) (lf 1152999579327774732) (lf 2056429) (lf 2056429))) (node (node (lf 14563942553) (lf 3244381) (lf 8560081975002093977638) (lf 14563942553)) (node (lf 105016045559963) (lf 102266258800686) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 1022405085873045518) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 5903633721598635327502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88859811084653856798556166) (lf 138547391594503) (lf 1153035866433257532) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 139654620758136) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 140752723329050) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 936836688792256532) (lf 2039929) (lf 2039929)))) (node (node (node (lf 79791760605869320014184452) (lf 3227907) (lf 8117396137233185439766) (lf 79791760605869320014184452)) (node (lf 34637904994347) (lf 1008908577555300357) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323533) (lf 918836585276473402) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870067985174806694) (lf 1022435875286089788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3211577) (lf 8560172043696106668064) (lf 5436088337)) (node (lf 4094058517) (lf 1135030260326170720) (lf 4094058517) (lf 4094058517)) (node (lf 1728659) (lf 9298194960918998990938) (lf 1728659) (lf 1728659)) (node (lf 7584194637) (lf 8559964867118130970636) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832378011) (lf 3424615) (lf 7231970450385677025328) (lf 14832378011)) (node (lf 12685107373) (lf 126456320278586) (lf 12685107373) (lf 12685107373)) (node (lf 15101272265) (lf 124804636262420) (lf 15101272265) (lf 15101272265)) (node (lf 974931) (lf 8191093037137563779086) (lf 974931) (lf 974931))) (node (node (lf 3825541159) (lf 14630821978) (lf 1153035866970128452) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 8265060173910305767468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587355) (lf 140752723378208) (lf 17114587355) (lf 17114587355)) (node (lf 136904835801273) (lf 882802288551657492) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548875) (lf 14020088513050675347516) (lf 140750105313300) (lf 548875)) (node (lf 3154485291) (lf 16912523388) (lf 1153049062452035672) (lf 3154485291)) (node (lf 7047159881) (lf 9298194935630231552044) (lf 7047159881) (lf 7047159881)) (node (lf 141302345490653) (lf 1022421580158320678) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 2885787659) (lf 3244303) (lf 8560081968405024210970) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 1035940073541779532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 9372062984415078187066) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803303) (lf 1022435875957178438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3162439) (lf 8560081973902582349860) (lf 14161207443)) (node (lf 16577454247) (lf 1144040757645852677) (lf 16577454247) (lf 16577454247)) (node (lf 48934106587207) (lf 1144052852273938532) (lf 48934106587207) (lf 48934106587207)) (node (lf 7449927727) (lf 7674638245168773726220) (lf 7449927727) (lf 7449927727))) (node (node (lf 1297089471455625232) (lf 3506547) (lf 1153049059767681072) (lf 1297089471455625232)) (node (lf 12819341473) (lf 138552827412566) (lf 12819341473) (lf 12819341473)) (node (lf 122610245066907) (lf 1022401787874983958) (lf 122610245066907) (lf 122610245066907)) (node (lf 9224480056518695862450) (lf 1153035863346249742) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597587) (lf 115457101795695841518534718) (lf 1044956066809085972) (lf 1597587)) (node (lf 1417261) (lf 1080958477495304236) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9298077843139431333934) (lf 1679563) (lf 1679563)) (node (lf 8302034753247350751392) (lf 1022425978875985968) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887797105876965343236) (lf 3162395) (lf 1153011675298037792) (lf 9887797105876965343236)) (node (lf 97318524526761) (lf 1035945570965700694) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078755344) (lf 1117004865827799116) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 892971) (lf 140752723837016) (lf 892971) (lf 892971))) (node (node (lf 3825410071) (lf 3211609) (lf 7674728330355460833316) (lf 3825410071)) (node (lf 16711622825) (lf 95669054717996) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992464) (lf 8560262104693537964044) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1351717) (lf 3359103) (lf 1153040264211398712) (lf 1351717)) (node (lf 17248493729) (lf 16107044964) (lf 17248493729) (lf 17248493729)) (node (lf 15101305051) (lf 1022405086678351898) (lf 15101305051) (lf 15101305051)) (node (lf 8523800663) (lf 1044917583901540372) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1171591) (lf 17249067233) (lf 6936714444521079078934) (lf 1171591)) (node (lf 103915728511117) (lf 95666437914670) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 1116988373153382446) (lf 51132727140365) (lf 51132727140365)) (node (lf 107598678076771388835266596) (lf 1130525564609478712) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11745239183) (lf 3522861) (lf 1153022670414479392) (lf 11745239183)) (node (lf 417827) (lf 1117012563281772634) (lf 417827) (lf 417827)) (node (lf 132506252353737) (lf 9298167937122211463254) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056431) (lf 792710503452540940) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707987) (lf 3375457) (lf 1153024869840420902) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 123156980039726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769417) (lf 1022418280012775438) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303419117745) (lf 1153003977508569102) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11342766243) (lf 11678031918) (lf 8191345264005464424508) (lf 11342766243)) (node (lf 55530505183301) (lf 8855220876281263800364) (lf 55530505183301) (lf 55530505183301)) (node (lf 2072797) (lf 1022418281220735008) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466033208) (lf 792723697592205332) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384583) (lf 3416479) (lf 8191201127926667378710) (lf 1384583)) (node (lf 34637904994319) (lf 1080966174076698682) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 8043744288718243676218) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 57731273498697) (lf 1044938474623098940) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456911) (lf 3359035) (lf 8117504229121800667168) (lf 11879456911)) (node (lf 3825508373) (lf 126452897726564) (lf 3825508373) (lf 3825508373)) (node (lf 14698569923) (lf 9372063002007264231514) (lf 14698569923) (lf 14698569923)) (node (lf 7315693613) (lf 6493974566855176880140) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684894349) (lf 3309929) (lf 8117414165925346115632) (lf 12684894349)) (node (lf 2072765) (lf 139650460008506) (lf 2072765) (lf 2072765)) (node (lf 16711884953) (lf 124805710135316) (lf 16711884953) (lf 16711884953)) (node (lf 111830139851395718072385586) (lf 1153012773601722382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7046766629) (lf 15033475168) (lf 1153035867104346182) (lf 7046766629)) (node (lf 127008023060679) (lf 9371864818334892130348) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690051161) (lf 1022418281489170468) (lf 53332690051161) (lf 53332690051161)) (node (lf 9187586568371679461560) (lf 1044931877552914452) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224522429) (lf 972885277557686292) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 17046741118) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 9372062976718496792620) (lf 15638012103) (lf 15638012103)) (node (lf 123710025179297) (lf 1022438072832983078) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9597722763) (lf 3178773) (lf 8191210137324945391642) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1117004866700378188) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 8486466156383682871372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136904835915945) (lf 140752723689542) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1243006692703223812) (lf 3293511) (lf 8117396144929766834212) (lf 1243006692703223812)) (node (lf 1107989974287270054) (lf 1135039056553410672) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232641470535) (lf 9372081032898448162936) (lf 52232641470535) (lf 52232641470535)) (node (lf 1974511) (lf 7674674273965792755724) (lf 1974511) (lf 1974511))) (node (node (lf 15100813457) (lf 3424633) (lf 8191201146618365050936) (lf 15100813457)) (node (lf 17248542905) (lf 126458467762266) (lf 17248542905) (lf 17248542905)) (node (lf 9224371956933029609626) (lf 1022413882503069718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 991349) (lf 1153042460416114702) (lf 991349) (lf 991349)))) (node (node (node (lf 106501) (lf 141304358887615) (lf 140753058463764) (lf 106501)) (node (lf 33538393350157) (lf 1116987274648551468) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 9445746396616225063072) (lf 1022439173015715888) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 11610988683) (lf 3244321) (lf 6789194540624220913696) (lf 11610988683)) (node (lf 11879702673) (lf 1117010364258517078) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 9371981929517390020684) (lf 16174948557) (lf 16174948557)) (node (lf 909355) (lf 140754334482524) (lf 909355) (lf 909355))) (node (node (lf 5972893717) (lf 3342681) (lf 8117504231320823922724) (lf 5972893717)) (node (lf 34638710399019) (lf 119858310889516) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609976533143) (lf 1022435872064864268) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312604388730732592) (lf 1153049057351761932) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88255274378863047984037892) (lf 3473791) (lf 1153049060304551992) (lf 88255274378863047984037892)) (node (lf 1153025970829459616) (lf 131956831289446) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1810651) (lf 846761398985261082) (lf 1810651) (lf 1810651)) (node (lf 16712130775) (lf 999883785980035092) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 139271) (lf 17249050849) (lf 1153012774138593302) (lf 139271)) (node (lf 130304812884109) (lf 1116988374025961518) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 9150620984139798331438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798886) (lf 855787289937690684) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3211569) (lf 8191201133424225517600) (lf 1140973581)) (node (lf 1532083) (lf 1135026961187028999) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 9298239994716249522262) (lf 6107619411) (lf 6107619411)) (node (lf 1859755) (lf 936825693675880460) (lf 1859755) (lf 1859755))) (node (node (lf 12550627475) (lf 3375461) (lf 1153040263003439142) (lf 12550627475)) (node (lf 4094124077) (lf 136351119769646) (lf 4094124077) (lf 4094124077)) (node (lf 12691900407449987383320) (lf 1022425976594284558) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445818464107209818288) (lf 6789122473134578204686) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11745419427) (lf 12483354682) (lf 1153043563014766652) (lf 11745419427)) (node (lf 11953940561512800755716) (lf 7527109346167288709164) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 69825498701915) (lf 1022424878290599968) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303956283625) (lf 936838887815544852) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1384581) (lf 3211529) (lf 8560172038198548529174) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1144016568860000314) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 9298122885732774887482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454243881) (lf 140754334220348) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940557) (lf 3506491) (lf 8117540257918819696672) (lf 14026940557)) (node (lf 12819308723) (lf 136348502524004) (lf 12819308723) (lf 12819308723)) (node (lf 14832787653) (lf 1144037459110953056) (lf 14832787653) (lf 14832787653)) (node (lf 16980517101) (lf 8191075021639542636556) (lf 16980517101) (lf 16980517101))) (node (node (lf 103364831690892) (lf 3441003) (lf 8191210149419573297200) (lf 103364831690892)) (node (lf 174826577149998) (lf 13691027532) (lf 174826577149998) (lf 174826577149998)) (node (lf 52233044189211) (lf 124807186710548) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007251) (lf 1153018271159943182) (lf 2007251) (lf 2007251))) (node (node (lf 11342766245) (lf 1106020) (lf 1153043563685855302) (lf 11342766245)) (node (lf 15503909063) (lf 8265123224305089069100) (lf 15503909063) (lf 15503909063)) (node (lf 53332690018337) (lf 1022424878559035428) (lf 53332690018337) (lf 53332690018337)) (node (lf 1024123) (lf 936849882931986452) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155653) (lf 2089211) (lf 140749836845076) (lf 155653)) (node (lf 12416524453) (lf 16107217008) (lf 8191345275000580702288) (lf 12416524453)) (node (lf 5973286983) (lf 8855446056262632734764) (lf 5973286983) (lf 5973286983)) (node (lf 53332287299617) (lf 1044959919126413348) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1384601) (lf 3178765) (lf 1153042460952985622) (lf 1384601)) (node (lf 105015240155303) (lf 1008918475643289676) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027382927) (lf 9150566947541339553850) (lf 14027382927) (lf 14027382927)) (node (lf 66527500738633) (lf 1022431477776384068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 3547567) (lf 1153043561135718432) (lf 1543675923)) (node (lf 16577454265) (lf 1080990363332509798) (lf 16577454265) (lf 16577454265)) (node (lf 1098999269854691524) (lf 9372081019704308629600) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 15906480301) (lf 7231862344203410636812) (lf 15906480301) (lf 15906480301))) (node (node (lf 120958896832652) (lf 3441009) (lf 8560181059691454447664) (lf 120958896832652)) (node (lf 2089151) (lf 139651667968076) (lf 2089151) (lf 2089151)) (node (lf 104576584825608357357961290) (lf 124809065988116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023603) (lf 7674692289463813898254) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 140750776483860) (lf 1204359)) (node (lf 11611234443) (lf 918828890909671468) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 8855274920576303972398) (lf 15638077641) (lf 15638077641)) (node (lf 123709890961569) (lf 140754334040102) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476787339) (lf 3326229) (lf 6493992592248802672672) (lf 11476787339)) (node (lf 62125695688721) (lf 1144026464464650316) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 8855419052257054507084) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110232232) (lf 1044959922079203408) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118207768879251) (lf 3244369) (lf 7674692301558441803812) (lf 118207768879251)) (node (lf 1515577) (lf 1144050653250650117) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 1022401787203895308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089199) (lf 8191201122429109239820) (lf 2089199) (lf 2089199))) (node (node (lf 11208532131) (lf 3375485) (lf 7674728341350577111096) (lf 11208532131)) (node (lf 12685090977) (lf 15033204832) (lf 12685090977) (lf 12685090977)) (node (lf 68725987057755) (lf 1022431474689376278) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040053) (lf 828744798566531092) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1351813) (lf 9445881521099197104318) (lf 6789122477532624715798) (lf 1351813)) (node (lf 97318390292645) (lf 837765197128482862) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8855419035764380090414) (lf 1679437) (lf 1679437)) (node (lf 811043) (lf 1022420481854636088) (lf 811043) (lf 811043))) (node (node (lf 13758734477) (lf 3211559) (lf 8560081971703559094304) (lf 13758734477)) (node (lf 16174686381) (lf 1008926172358901850) (lf 16174686381) (lf 16174686381)) (node (lf 15101206673) (lf 9372081008709192351820) (lf 15101206673) (lf 15101206673)) (node (lf 109412288176133264657432618) (lf 5903597691702104670220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 3490139) (lf 1153049058962374692) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 136350985551916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 140754333827084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419347177) (lf 999877188910219278) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1368103) (lf 119855693643783) (lf 7969930291925018607676) (lf 1368103)) (node (lf 5033746499) (lf 138554572243056) (lf 5033746499) (lf 5033746499)) (node (lf 16980386013) (lf 1022438072027676698) (lf 16980386013) (lf 16980386013)) (node (lf 16577781975) (lf 828750296124751892) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335897) (lf 9482770506747171700960) (lf 1153018271696814102) (lf 335897)) (node (lf 8707709974640019669132) (lf 918836587491065914) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 9372062977818008420398) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 936852083230507068) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3424565) (lf 1153025968949411872) (lf 3288473613)) (node (lf 4094107699) (lf 1035951068523839584) (lf 4094107699) (lf 4094107699)) (node (lf 1761491) (lf 1080983764853358682) (lf 1761491) (lf 1761491)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613))) (node (node (lf 981886983751221386) (lf 3539301) (lf 8191183127821809025072) (lf 981886983751221386)) (node (lf 12685107373) (lf 119859250413626) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930391) (lf 1044959917650018318) (lf 136904298930391) (lf 136904298930391)) (node (lf 958547) (lf 1153009475066789902) (lf 958547) (lf 958547))) (node (node (lf 1384489) (lf 14362001415) (lf 1153043563148984382) (lf 1384489)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 17114603743) (lf 1022438072430329888) (lf 17114603743) (lf 17114603743)) (node (lf 141303956185305) (lf 140748628738068) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 548871) (lf 68727329366109) (lf 990895278289027092) (lf 548871)) (node (lf 15637881001) (lf 16643981319) (lf 8191345279398627213400) (lf 15637881001)) (node (lf 7047028805) (lf 1144008871808630828) (lf 7047028805) (lf 7047028805)) (node (lf 12986944728738332016672) (lf 1022418281623388198) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1138699) (lf 3326221) (lf 6789140494130157486106) (lf 1138699)) (node (lf 105015105904807) (lf 112156897542151) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966939847) (lf 1116994970223149114) (lf 14966939847) (lf 14966939847)) (node (lf 108807456308923179341512744) (lf 140752723673156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422773267) (lf 3260741) (lf 6936768495413189017636) (lf 3422773267)) (node (lf 12819259543) (lf 1135033558861054054) (lf 12819259543) (lf 12819259543)) (node (lf 134155184259268) (lf 1144040757645852772) (lf 134155184259268) (lf 134155184259268)) (node (lf 8523751535) (lf 8560027917512914272268) (lf 8523751535) (lf 8523751535))) (node (node (lf 158336117121048) (lf 3391859) (lf 1153040263674527792) (lf 158336117121048)) (node (lf 17114325167) (lf 126458199326806) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825607806998102042) (lf 127558583386132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335435) (lf 14093884496544902529086) (lf 999917870841004052) (lf 1335435)) (node (lf 12550758563) (lf 1008900883457245228) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 8265060175009817395246) (lf 6107537483) (lf 6107537483)) (node (lf 123709622460577) (lf 1130506872374657072) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3277079) (lf 7231862355198526914592) (lf 7453250302387237781643)) (node (lf 91882494582086001678942224) (lf 1008923973335646294) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716473473078755400) (lf 9298167931624653324364) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 909421) (lf 1022438076188426328) (lf 909421) (lf 909421))) (node (node (lf 1253401) (lf 3424599) (lf 8560136017098110894116) (lf 1253401)) (node (lf 1515689) (lf 1144052852273938437) (lf 1515689) (lf 1515689)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 1153029266142167052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013854883) (lf 3473789) (lf 8560226100085774745656) (lf 12013854883)) (node (lf 17248526497) (lf 138553498501216) (lf 17248526497) (lf 17248526497)) (node (lf 1567320846489067610) (lf 1044959918186889238) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8121147495) (lf 972859988789870612) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 188423) (lf 17249067257) (lf 8560009908611962896406) (lf 188423)) (node (lf 103915728511141) (lf 981880385204600878) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 9298167915131978907694) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961448974183116652550) (lf 3375405) (lf 7969822190140798730272) (lf 9961448974183116652550)) (node (lf 8855234388183685070992) (lf 1035947770123173978) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353741) (lf 9150566962934502342742) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941707) (lf 675616911396077580) (lf 1941707) (lf 1941707))) (node (node (lf 14564139161) (lf 3277149) (lf 1153018272770555942) (lf 14564139161)) (node (lf 102816351084699) (lf 112161863598126) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 1022407284896333838) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419314385) (lf 6051207674188580175886) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10847144904496058220550) (lf 11543814188) (lf 8117540273311982485564) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 139654889193596) (lf 14161600707) (lf 14161600707)) (node (lf 16980386013) (lf 1022407286104293408) (lf 16980386013) (lf 16980386013)) (node (lf 66527500640313) (lf 999887084514967572) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1106053) (lf 3260675) (lf 8191183113528157863958) (lf 1106053)) (node (lf 26941189349391) (lf 1008908580172857402) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 8855355991966666555450) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 990895278759051324) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3227961) (lf 8560181050895361425440) (lf 5436219409)) (node (lf 3422855189) (lf 1135030260460388448) (lf 3422855189) (lf 3422855189)) (node (lf 14698602707) (lf 9371981937213971415130) (lf 14698602707) (lf 14698602707)) (node (lf 7584194605) (lf 1153003977374351372) (lf 7584194605) (lf 7584194605))) (node (node (lf 12684845197) (lf 3457383) (lf 7305757426680649449520) (lf 12684845197)) (node (lf 16980091067) (lf 131953878499386) (lf 16980091067) (lf 16980091067)) (node (lf 16711950553) (lf 124804904730644) (lf 16711950553) (lf 16711950553)) (node (lf 974899) (lf 8560027918612425900046) (lf 974899) (lf 974899))) (node (node (lf 7046766631) (lf 14630469639) (lf 1153042464039993412) (lf 7046766631)) (node (lf 12027736550504451858438) (lf 8855355984270085161004) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17114587351) (lf 140754333990944) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302812360920) (lf 936845484885409812) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 286739) (lf 14020088513050675216444) (lf 999903577189629972) (lf 286739)) (node (lf 3959791659) (lf 16912449543) (lf 1153043565162250332) (lf 3959791659)) (node (lf 13490512069) (lf 9371981911925203976236) (lf 13490512069) (lf 13490512069)) (node (lf 123710025212065) (lf 1022424878693253158) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5033271307) (lf 3260687) (lf 1153018271965249562) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 1080976069681348684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 9372080998813587701818) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132506789404873) (lf 1022438074980466758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013756563) (lf 3211591) (lf 1153018272636338212) (lf 12013756563)) (node (lf 16577454231) (lf 1144040758115811430) (lf 16577454231) (lf 16577454231)) (node (lf 52232775721031) (lf 9298276032309361573990) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735087) (lf 8117360102938608271372) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319065) (lf 3252619) (lf 7010609525898806263864) (lf 1319065)) (node (lf 17248542909) (lf 139652339056726) (lf 17248542909) (lf 17248542909)) (node (lf 122610245001371) (lf 1022405086409916438) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007157) (lf 8560262105793049591822) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597603) (lf 141304358953183) (lf 140752253059092) (lf 1597603)) (node (lf 26941055131661) (lf 1080958476085460999) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 9371864819434403758126) (lf 13758980291) (lf 13758980291)) (node (lf 9445746397716005191840) (lf 1022431476434206768) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9887797121270128132100) (lf 3277083) (lf 7010510433512864399392) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 1035945571099918422) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078722576) (lf 1135019264605716556) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 909411) (lf 140754334449752) (lf 909411) (lf 909411))) (node (node (lf 5972893719) (lf 3227993) (lf 8117450188125295378468) (lf 5972893719)) (node (lf 16711622825) (lf 102266124582956) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 1022424876948422668) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488510992432) (lf 1153040261258608652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3020234789) (lf 3383707) (lf 8191345261806441168952) (lf 3020234789)) (node (lf 17248428193) (lf 16643981412) (lf 17248428193) (lf 17248428193)) (node (lf 15101305051) (lf 1022407285701640218) (lf 15101305051) (lf 15101305051)) (node (lf 7986798679) (lf 140747554865172) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1237127) (lf 17249050873) (lf 7674584207470803320854) (lf 1237127)) (node (lf 130304007577741) (lf 1035923580733145134) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 1135002771931299886) (lf 51132458639373) (lf 51132458639373)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3408175) (lf 7674692299359418548256) (lf 11745222795)) (node (lf 417811) (lf 1117012563415990362) (lf 417811) (lf 417811)) (node (lf 132506252353681) (lf 1035945568885309526) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958091) (lf 828739301008375820) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707979) (lf 3408225) (lf 1153025969352065062) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 11677761582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769369) (lf 846754801915494414) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445818464107210014928) (lf 6051252710184853962766) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745435815) (lf 11677319175) (lf 8560280145480326545468) (lf 11745435815)) (node (lf 11953832472922519257092) (lf 9150368781461153497132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980353229) (lf 846764697520144416) (lf 16980353229) (lf 16980353229)) (node (lf 141303956299993) (lf 828752495148040212) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1646727) (lf 3514795) (lf 8560136009401529499670) (lf 1646727)) (node (lf 34637770711055) (lf 1116994971095728186) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 8265105217603160948794) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731273498665) (lf 1044959920737026108) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940559) (lf 3391803) (lf 8191291205416773091360) (lf 14026940559)) (node (lf 4093943829) (lf 131950321729636) (lf 4093943829) (lf 4093943829)) (node (lf 14698569875) (lf 9372081016405773746266) (lf 14698569875) (lf 14698569875)) (node (lf 8389501005) (lf 7231844329804901122060) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832377997) (lf 3342697) (lf 8191201142220318539824) (lf 14832377997)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930329) (lf 124806381305876) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023669) (lf 6936768483318561112078) (lf 2023669) (lf 2023669))) (node (node (lf 3825606697) (lf 15033171975) (lf 1153040265150922822) (lf 3825606697)) (node (lf 14430036163) (lf 8043744281021662281772) (lf 14430036163) (lf 14430036163)) (node (lf 53332690051153) (lf 846766896543399972) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445854497302006923448) (lf 140749299908628) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1138821) (lf 9445872513900345131228) (lf 999906875724562452) (lf 1138821)) (node (lf 3959775243) (lf 17046683655) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 9372080991117006307372) (lf 14027399365) (lf 14027399365)) (node (lf 123710025113761) (lf 1022439172344627238) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403029131) (lf 3195157) (lf 1153035864151556122) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1117004865827602439) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 8855401037858544992332) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 136905372803273) (lf 140754334302278) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3342663) (lf 8560118002699601379364) (lf 1237015)) (node (lf 1107989974287270038) (lf 1144046255673950320) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232641372183) (lf 138001326563388) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194287) (lf 8117396131735627300876) (lf 16175194287) (lf 16175194287))) (node (node (lf 1843361) (lf 3449251) (lf 8560136028093227171896) (lf 1843361)) (node (lf 12819243169) (lf 131956025983066) (lf 12819243169) (lf 12819243169)) (node (lf 9224362949183415074970) (lf 1022418280549646358) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389566565) (lf 1153043559927758862) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 172037) (lf 141304358756543) (lf 7674539171474529533974) (lf 172037)) (node (lf 33538124849165) (lf 1135001673023848492) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794251) (lf 9371909855430677545006) (lf 1794251) (lf 1794251)) (node (lf 1859683) (lf 1044959919931719728) (lf 1859683) (lf 1859683))) (node (node (lf 13758472331) (lf 3277089) (lf 6936768493214165762080) (lf 13758472331)) (node (lf 16174686383) (lf 1117010364392734806) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 9298239989218691383372) (lf 14027432081) (lf 14027432081)) (node (lf 811083) (lf 1044959923018727518) (lf 811083) (lf 811083))) (node (node (lf 3825475609) (lf 3359067) (lf 8560226089090658467876) (lf 3825475609)) (node (lf 34638710399003) (lf 123156845821996) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 1022438071088152588) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192074449) (lf 675618010907705358) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 774711505958748292) (lf 3506559) (lf 8191210156016643063868) (lf 774711505958748292)) (node (lf 1153025970829394080) (lf 136354877866086) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 139103053766861) (lf 1022424877887946778) (lf 139103053766861) (lf 139103053766861)) (node (lf 2040055) (lf 1044919782924828692) (lf 2040055) (lf 2040055)))) (node (node (node (lf 335879) (lf 141303956250849) (lf 6789194535126662774806) (lf 335879)) (node (lf 6936768500368374268044) (lf 1116988374160179246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 9298194936729743179822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563297027211302) (lf 882808887701962812) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3244337) (lf 1153024869437767712) (lf 2214731791)) (node (lf 1466531) (lf 1135026961925505114) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 9298276023513268551766) (lf 5839151171) (lf 5839151171)) (node (lf 2056395) (lf 999876089398591500) (lf 2056395) (lf 2056395))) (node (node (lf 14698111123) (lf 3391845) (lf 1153042462026727462) (lf 14698111123)) (node (lf 8389107771) (lf 138550143057966) (lf 8389107771) (lf 8389107771)) (node (lf 15101272279) (lf 1022431474152505358) (lf 15101272279) (lf 15101272279)) (node (lf 9445818464106941382832) (lf 6936696425724523053070) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 127005338427555) (lf 13691297868) (lf 1153049060572987452) (lf 127005338427555)) (node (lf 13490495683) (lf 8043618180232095678508) (lf 13490495683) (lf 13490495683)) (node (lf 69825498701911) (lf 1022425977802244128) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283609) (lf 972867685371379732) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1646725) (lf 3227913) (lf 1153030366324899862) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 963882479369502796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027415751) (lf 9371909862027747311674) (lf 14027415751) (lf 14027415751)) (node (lf 66527500754985) (lf 1022424880303865918) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 3522875) (lf 8191327234213792120864) (lf 11879587985)) (node (lf 12416606375) (lf 138547391594596) (lf 12416606375) (lf 12416606375)) (node (lf 14832836805) (lf 8855473106447699329120) (lf 14832836805) (lf 14832836805)) (node (lf 16175177933) (lf 8560009903114404757516) (lf 16175177933) (lf 16175177933))) (node (node (lf 120957017735308) (lf 3457387) (lf 1153025970023153712) (lf 120957017735308)) (node (lf 1564859) (lf 126457528238156) (lf 1564859) (lf 1564859)) (node (lf 52232909905995) (lf 124807320944660) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007219) (lf 7674674275065304383502) (lf 2007219) (lf 2007219))) (node (node (lf 11879653543) (lf 15435874309) (lf 1153049061244076102) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 8855419034664868462636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332689952801) (lf 1022425978070679588) (lf 53332689952801) (lf 53332689952801)) (node (lf 1040507) (lf 972878680487821332) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 548869) (lf 2056411) (lf 855787287454646292) (lf 548869)) (node (lf 15637749925) (lf 16107044871) (lf 1153042464845299792) (lf 15637749925)) (node (lf 7047028807) (lf 9298167914032467279916) (lf 7047028807) (lf 7047028807)) (node (lf 12986944728738600517712) (lf 140752723410980) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1646745) (lf 3195149) (lf 1153043560464629782) (lf 1646745)) (node (lf 97318524477583) (lf 1008918475777507404) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845521) (lf 9298167921729048674362) (lf 16040845521) (lf 16040845521)) (node (lf 66527500738601) (lf 1022435875822960708) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 3178821) (lf 1153049058693939232) (lf 1812111379)) (node (lf 12416508055) (lf 1080990361923141639) (lf 12416508055) (lf 12416508055)) (node (lf 120960776290500) (lf 1080990361923141732) (lf 120960776290500) (lf 120960776290500)) (node (lf 1135039063399170220) (lf 7674584201973245181964) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1318945) (lf 3457393) (lf 1153030368069730352) (lf 1318945)) (node (lf 17114325167) (lf 119861129461846) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 124809334456340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056419) (lf 7969840194643703595022) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335431) (lf 2089087) (lf 999913472794427412) (lf 1335431)) (node (lf 11745452195) (lf 918828891043889196) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 9150422825756193669166) (lf 15638143177) (lf 15638143177)) (node (lf 141302345474257) (lf 1022418282294476848) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3162391) (lf 6789140497428692369440) (lf 13624270987)) (node (lf 62125695672361) (lf 981902375437156438) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 9150566957436944203852) (lf 62127843418129) (lf 62127843418129)) (node (lf 1117020816129196200) (lf 140751447810128) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429659287) (lf 3260753) (lf 7969840206738331500580) (lf 14429659287)) (node (lf 8120639529) (lf 1144050653720461432) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215052822) (lf 1022405085738827788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114718383) (lf 1153024868095590412) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476967587) (lf 3391869) (lf 8191237175415384080440) (lf 11476967587)) (node (lf 17248526521) (lf 126458870415456) (lf 17248526521) (lf 17248526521)) (node (lf 68725718605901) (lf 1022435872735952918) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072821) (lf 846759197344448532) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1613957) (lf 9408965512754617893054) (lf 7231844335302459260950) (lf 1613957)) (node (lf 97318390292621) (lf 918829990421299246) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 9150566940944269787182) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892579) (lf 1022421581366280248) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3227943) (lf 1153018272367902752) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 119855693725786) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 981902373222563926) (lf 16174948497) (lf 16174948497)) (node (lf 1958125) (lf 6493893502061884063756) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 3539291) (lf 6789194543922755797030) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 138550008840236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061472918) (lf 124804099375118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507057856721) (lf 1044913185855012878) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 56628003266595) (lf 9060515845) (lf 8117504244514963456060) (lf 56628003266595)) (node (lf 13356277955) (lf 139654083887216) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 1022439171539320858) (lf 1843421) (lf 1843421)) (node (lf 2023655) (lf 846764694902669332) (lf 2023655) (lf 2023655)))) (node (node (node (lf 598041) (lf 3162371) (lf 6936804516513626652694) (lf 598041)) (node (lf 8707709976289488437388) (lf 918836587625283642) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 9372080992216517935150) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 1022431477239513148) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 3473717) (lf 7305793446681575456800) (lf 5435957261)) (node (lf 3825623077) (lf 1080987064797626464) (lf 3825623077) (lf 3825623077)) (node (lf 1794259) (lf 1135026961187111002) (lf 1794259) (lf 1794259)) (node (lf 7584194661) (lf 6493929530858903093260) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805797005) (lf 3359079) (lf 8560118009296671146032) (lf 10805797005)) (node (lf 1548475) (lf 123157785346106) (lf 1548475) (lf 1548475)) (node (lf 136903762043081) (lf 140752723230734) (lf 136903762043081) (lf 136903762043081)) (node (lf 958515) (lf 6789140487533087719438) (lf 958515) (lf 958515))) (node (node (lf 2751782949) (lf 14362402902) (lf 1153049060707205182) (lf 2751782949)) (node (lf 12027664485213765386246) (lf 9371783753541599313964) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14967070935) (lf 1022439171941974048) (lf 14967070935) (lf 14967070935)) (node (lf 141303956185273) (lf 828759092217905172) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 155659) (lf 68726792364093) (lf 999902477677985812) (lf 155659)) (node (lf 8560118009301034123428) (lf 16644104312) (lf 1153042465382170712) (lf 8560118009301034123428)) (node (lf 5973352521) (lf 8855473077860397006892) (lf 5973352521) (lf 5973352521)) (node (lf 12986944727638820388896) (lf 846767996055027750) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1006739467) (lf 3162383) (lf 6789194537325686030362) (lf 1006739467)) (node (lf 96218744414351) (lf 112159246549068) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966939791) (lf 1144016568390025274) (lf 14966939791) (lf 14966939791)) (node (lf 108807751456828358694338600) (lf 140754334285892) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403111059) (lf 3293509) (lf 8117360116132747804708) (lf 10403111059)) (node (lf 12013854871) (lf 1135033558256893959) (lf 12013854871) (lf 12013854871)) (node (lf 134155184308420) (lf 1135043453861691492) (lf 134155184308420) (lf 134155184308420)) (node (lf 7584210991) (lf 1153011673955860492) (lf 7584210991) (lf 7584210991))) (node (node (lf 158336117121040) (lf 3424627) (lf 1153042462697816112) (lf 158336117121040)) (node (lf 12819341497) (lf 131955757547606) (lf 12819341497) (lf 12819341497)) (node (lf 122610379350219) (lf 17181728788) (lf 122610379350219) (lf 122610379350219)) (node (lf 1859763) (lf 8117459183229922230286) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597579) (lf 14093884496544902398014) (lf 140751984590868) (lf 1597579)) (node (lf 12550758539) (lf 94566926286892) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 918829988206706734) (lf 6107521091) (lf 6107521091)) (node (lf 141302345441441) (lf 1022421580829409328) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1155085) (lf 3293463) (lf 7674584212968361459744) (lf 1155085)) (node (lf 11216124826914795094032) (lf 117656670470230) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396644407632368042000) (lf 1035940071327170636) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 893027) (lf 1022439175700070488) (lf 893027) (lf 893027))) (node (node (lf 1677910037) (lf 3490135) (lf 1153024869706203172) (lf 1677910037)) (node (lf 1515673) (lf 1144052852743716988) (lf 1515673) (lf 1515673)) (node (lf 122610110881943) (lf 1022418279878557708) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129722499121) (lf 1153030365653811212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013887651) (lf 3506557) (lf 1153035866164822072) (lf 12013887651)) (node (lf 12416589985) (lf 139653010145376) (lf 12416589985) (lf 12416589985)) (node (lf 1567320846287716428) (lf 140752723296278) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 8121147479) (lf 990874387567788052) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 319495) (lf 141304358904033) (lf 1153009475603660822) (lf 319495)) (node (lf 97318390243469) (lf 981880385338818606) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140421) (lf 1035923578652753966) (lf 51132727140421) (lf 51132727140421)) (node (lf 107598678076773038304280644) (lf 1022435875017654328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1215997189231337478) (lf 3440941) (lf 8191183119025716002848) (lf 1215997189231337478)) (node (lf 1466419) (lf 1080983766262743130) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9298140915524447191126) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 720652908340871180) (lf 1941675) (lf 1941675))) (node (node (lf 972878685320454294) (lf 3342685) (lf 8560118003799113007142) (lf 972878685320454294)) (node (lf 9224227824150620029098) (lf 117659421818926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882121) (lf 1022408384407977998) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419314353) (lf 6789077437138304417806) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10847144907794660253702) (lf 11543830572) (lf 8191327249606954909756) (lf 10847144907794660253702)) (node (lf 8338874188302428700867) (lf 7527055302971760164908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980353229) (lf 1022408385615937568) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 1044923081459761172) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187975) (lf 3293443) (lf 8560117995003019984918) (lf 1187975)) (node (lf 34637904994343) (lf 102263507681338) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 9150503897146556252218) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243941) (lf 999902478013808700) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956877) (lf 3277113) (lf 1153030366995988512) (lf 9731956877)) (node (lf 4094107685) (lf 1144037459580928096) (lf 4094107685) (lf 4094107685)) (node (lf 14430134467) (lf 9298239996915272777818) (lf 14430134467) (lf 14430134467)) (node (lf 8389501029) (lf 1153006176397639692) (lf 8389501029) (lf 8389501029))) (node (node (lf 14832328845) (lf 3178857) (lf 7674692308155511570480) (lf 14832328845)) (node (lf 1548461) (lf 136351925076026) (lf 1548461) (lf 1548461)) (node (lf 15101272217) (lf 124805307432980) (lf 15101272217) (lf 15101272217)) (node (lf 811091) (lf 1153011674090078222) (lf 811091) (lf 811091))) (node (node (lf 3288670245) (lf 14630838362) (lf 1153043563551637572) (lf 3288670245)) (node (lf 14430052551) (lf 9150503889449974857772) (lf 14430052551) (lf 14430052551)) (node (lf 1144037465621479638) (lf 1022408385884373028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445854497302812360888) (lf 990888681219162132) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 548883) (lf 14020088513050138345532) (lf 140750239547412) (lf 548883)) (node (lf 3959808043) (lf 16912539772) (lf 1153049062720471132) (lf 3959808043)) (node (lf 14027399367) (lf 9298239971626505338924) (lf 14027399367) (lf 14027399367)) (node (lf 123710025179345) (lf 1022425978204897318) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1812062219) (lf 3293455) (lf 8191183115727181119514) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1080976069815566412) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 8043744298613848326220) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132506789404841) (lf 1022439174492110918) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161240211) (lf 3227975) (lf 7010591500505180471332) (lf 14161240211)) (node (lf 16577257623) (lf 1144040757645852679) (lf 16577257623) (lf 16577257623)) (node (lf 52232775720983) (lf 9372063008604333998182) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194343) (lf 8191147079233580695564) (lf 16175194343) (lf 16175194343))) (node (node (lf 15100813465) (lf 3375481) (lf 7674692312553558081592) (lf 15100813465)) (node (lf 12819308721) (lf 123159932829786) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029675210) (lf 1022407285433204758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389599349) (lf 1153040261392826382) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 7158066364012550996100) (lf 141304358953151) (lf 1044957166320730132) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1116987274514333740) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 8486466139891008454702) (lf 14698520779) (lf 14698520779)) (node (lf 9445746397716005126304) (lf 1022435874480783408) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9887797121270329483268) (lf 3178785) (lf 8560036935707285307424) (lf 9887797121270329483268)) (node (lf 132503030849709) (lf 1080981567239487574) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461164236816) (lf 1144026463994675276) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1007727) (lf 1044959922884509788) (lf 1007727) (lf 1007727))) (node (node (lf 2214797333) (lf 3277145) (lf 8191237164420267802660) (lf 2214797333)) (node (lf 16711622809) (lf 112161729380396) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 1022425976460066828) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577312605488510795824) (lf 1153042460281896972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6778331173) (lf 3408255) (lf 8560289150480558047288) (lf 6778331173)) (node (lf 855787295642878112) (lf 16912449636) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14832853197) (lf 1022413882771505178) (lf 14832853197) (lf 14832853197)) (node (lf 17114800375) (lf 720660604922314772) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1368199) (lf 141304224686305) (lf 8117306065240637866006) (lf 1368199)) (node (lf 103915460010125) (lf 1035923580867362862) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 1144009971320258606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731273252903) (lf 140752723574840) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 783705509597364358) (lf 3457327) (lf 7969840204539308245024) (lf 783705509597364358)) (node (lf 3959840803) (lf 1135026961187028997) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609772716176) (lf 1144031961552814166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958059) (lf 846753699786293260) (lf 1958059) (lf 1958059))) (node (node (lf 1270046982567772170) (lf 3490145) (lf 1153030367398641702) (lf 1270046982567772170)) (node (lf 9224227823600260169882) (lf 126455514972206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210438467608) (lf 1022420479036063758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445818464107210014896) (lf 6125039686479826386958) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 127005338443943) (lf 11678048302) (lf 1153042463503122492) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 9297942734051098345516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1826911) (lf 1022420480244023328) (lf 1826911) (lf 1826911)) (node (lf 136905775456473) (lf 855774093314916372) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1187973) (lf 3383707) (lf 1153024868766679062) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1135009369605242938) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 8855401027962940342330) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 140750105632828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 3440955) (lf 8560226086891635212320) (lf 10805715085)) (node (lf 11363716799950966112292) (lf 131948912345095) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 14832836819) (lf 1035951066443448416) (lf 14832836819) (lf 14832836819)) (node (lf 8389500973) (lf 7305631306099873546252) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832607393) (lf 3359083) (lf 8560136023695180660784) (lf 14832607393)) (node (lf 1564735) (lf 119860458373196) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843141784) (lf 124806918242324) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056437) (lf 7674638246268285353998) (lf 2056437) (lf 2056437))) (node (node (lf 7046832169) (lf 15033491552) (lf 8560280150977884684358) (lf 7046832169)) (node (lf 15503777987) (lf 8265105209906579554348) (lf 15503777987) (lf 15503777987)) (node (lf 53332690051105) (lf 1022420480512458788) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445854496202495295672) (lf 846777889042399252) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131196) (lf 1044942872669356052) (lf 1204357)) (node (lf 11745468587) (lf 17046757502) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 7896044228741662457902) (lf 14564270277) (lf 14564270277)) (node (lf 141302345490593) (lf 1044959919260631078) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11476770955) (lf 3227925) (lf 1153040262198132762) (lf 11476770955)) (node (lf 1450033) (lf 1117004866834595916) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 9150548943038434689100) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136905372803241) (lf 1022435876628267088) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252013892092182534) (lf 3457357) (lf 1153022670682914852) (lf 1252013892092182534)) (node (lf 1107986675349635222) (lf 1144046255808168048) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215151174) (lf 1022395190134030348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 8191183108030599725068) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100813465) (lf 3473785) (lf 1153024871048380472) (lf 15100813465)) (node (lf 17248542897) (lf 136354072559706) (lf 17248542897) (lf 17248542897)) (node (lf 9224371956382669815962) (lf 846759199962005526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024117) (lf 1153049057485979662) (lf 1024117) (lf 1024117)))) (node (node (node (lf 303109) (lf 9445881521099734106334) (lf 8559982887014198624278) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144008871808172037) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 8265123225404600696878) (lf 1663115) (lf 1663115)) (node (lf 827491) (lf 140752723509296) (lf 827491) (lf 827491))) (node (node (lf 112711552835723) (lf 3326241) (lf 7231916398394055458848) (lf 112711552835723)) (node (lf 11879686313) (lf 1135024762768031830) (lf 11879686313) (lf 11879686313)) (node (lf 15101206729) (lf 9372026965513663807564) (lf 15101206729) (lf 15101206729)) (node (lf 811051) (lf 140752723886174) (lf 811051) (lf 811051))) (node (node (lf 5972959257) (lf 3391835) (lf 1153035864822644772) (lf 5972959257)) (node (lf 33539064487979) (lf 11543543852) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002144061571270) (lf 1022439170599796748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419363537) (lf 720654007852498958) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 92370051022980) (lf 3539327) (lf 1153025970828460092) (lf 92370051022980)) (node (lf 1153025970560958624) (lf 138553901154406) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 14832853197) (lf 1022425977399590938) (lf 14832853197) (lf 14832853197)) (node (lf 17114783975) (lf 140747823333396) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204817) (lf 17249018097) (lf 6936768487716607623190) (lf 204817)) (node (lf 8707709976289488486564) (lf 1135002772535476270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 9371981913024715604014) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288199) (lf 1022424880169648188) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473615) (lf 3260721) (lf 7231979448788838760480) (lf 3288473615)) (node (lf 1466515) (lf 123152013983749) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 1008926170010091610) (lf 5839151123) (lf 5839151123)) (node (lf 2056363) (lf 1044912086343385100) (lf 2056363) (lf 2056363))) (node (node (lf 12550627467) (lf 3424613) (lf 1153049059096592422) (lf 12550627467)) (node (lf 68723570860077) (lf 139649654702126) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384969) (lf 1022435872199081998) (lf 14564384969) (lf 14564384969)) (node (lf 9445818463007429755056) (lf 7674566188674247294990) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15503515811) (lf 13691314252) (lf 1153030369009254462) (lf 15503515811)) (node (lf 13758931139) (lf 8264979109117012951084) (lf 13758931139) (lf 13758931139)) (node (lf 69825364451415) (lf 1022431475360464928) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238745) (lf 990882084149297172) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253521) (lf 3260681) (lf 1153035863883120662) (lf 1253521)) (node (lf 97318524510375) (lf 963882479503720524) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966989003) (lf 8265123232001670463546) (lf 14966989003) (lf 14966989003)) (node (lf 66528037642341) (lf 1022431477373730878) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3326269) (lf 1153040262600785952) (lf 14027071633)) (node (lf 12416606359) (lf 138547525812324) (lf 12416606359) (lf 12416606359)) (node (lf 16443482329) (lf 9298194964217533874272) (lf 16443482329) (lf 16443482329)) (node (lf 16175177901) (lf 1153009474932572172) (lf 16175177901) (lf 16175177901))) (node (node (lf 120958896832666) (lf 3285391) (lf 7674728336952530599984) (lf 120958896832666)) (node (lf 12819325103) (lf 131955086458956) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 124807723646996) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056439) (lf 8191183109130111352846) (lf 2056439) (lf 2056439))) (node (node (lf 12416524455) (lf 15436128358) (lf 8117540284307098763344) (lf 12416524455)) (node (lf 1646665) (lf 9150566939844758159404) (lf 1646665) (lf 1646665)) (node (lf 53332555800657) (lf 1022431475628900388) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007707) (lf 990893079265738772) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 90119) (lf 2056379) (lf 936852081955274772) (lf 90119)) (node (lf 12416589993) (lf 16107233392) (lf 1153043564356943952) (lf 12416589993)) (node (lf 5436416069) (lf 9371954890327439704108) (lf 5436416069) (lf 5436416069)) (node (lf 12986944728738600517664) (lf 140754334023716) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1646761) (lf 3244301) (lf 1153049058022850582) (lf 1646761)) (node (lf 105015240155279) (lf 112156897542149) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988943) (lf 9371954898024021098554) (lf 14966988943) (lf 14966988943)) (node (lf 66528037642313) (lf 1022438074846249028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3195205) (lf 1153012775078117412) (lf 1812127763)) (node (lf 16577405095) (lf 1117019160351539302) (lf 16577405095) (lf 16577405095)) (node (lf 134155184308434) (lf 1117019159478976612) (lf 134155184308434) (lf 134155184308434)) (node (lf 1957999) (lf 8117306059743079727116) (lf 1957999) (lf 1957999))) (node (node (lf 158331889188880) (lf 3482023) (lf 8560226095687728234544) (lf 158331889188880)) (node (lf 12819325103) (lf 123159664394326) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 124809468690452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056403) (lf 8191201123528620867598) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597575) (lf 69826975227967) (lf 1044949469739221012) (lf 1597575)) (node (lf 12550791339) (lf 963864887183458348) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 9371783754641110941742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141302345474209) (lf 846773493613166640) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11476885643) (lf 3211543) (lf 6936714450018637217824) (lf 11476885643)) (node (lf 62125695672337) (lf 981902375571374166) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 1008918473428697164) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579047833768) (lf 140752723771472) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429642899) (lf 3342673) (lf 8117414159328276348964) (lf 14429642899)) (node (lf 8120639513) (lf 1144050653250650119) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038389123694614) (lf 1022407284762116108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1958063) (lf 8191210129628363997196) (lf 1958063) (lf 1958063))) (node (node (lf 12013838499) (lf 3416479) (lf 7969930289725995352120) (lf 12013838499)) (node (lf 12685025441) (lf 131956428636256) (lf 12685025441) (lf 12685025441)) (node (lf 68725987057741) (lf 1022438071759241238) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023543) (lf 891795194289242132) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 17249067261) (lf 7674566193072293806102) (lf 1105927)) (node (lf 95119232770189) (lf 963865986695086126) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 9298140893534214635566) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859779) (lf 1022424879901212728) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3309863) (lf 6936804522011184791584) (lf 1171471)) (node (lf 16174686377) (lf 119855827943514) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 8486484176279750525014) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941731) (lf 7674485122781442850828) (lf 1941731) (lf 1941731))) (node (node (lf 12416458905) (lf 3195229) (lf 6936768496512700645414) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 139649520484396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 1022399588314824718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347121) (lf 140747017977870) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10846892702916925472774) (lf 126452897726469) (lf 8191291220809935880252) (lf 10846892702916925472774)) (node (lf 13624713411) (lf 138555109113976) (lf 13624713411) (lf 13624713411)) (node (lf 139103322218701) (lf 1044959918455324698) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023639) (lf 882793492458504212) (lf 2023639) (lf 2023639)))) (node (node (node (lf 598057) (lf 3195139) (lf 7674674279463350894614) (lf 598057)) (node (lf 1433647) (lf 963872583764852794) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 8043699252721969889338) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076843046387410583718) (lf 972880880249536572) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3178809) (lf 7674728328156437577760) (lf 3288604689)) (node (lf 4094058533) (lf 1135030259721961477) (lf 4094058533) (lf 4094058533)) (node (lf 1728707) (lf 1144034160576069722) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 6789077436038792790028) (lf 8389533805) (lf 8389533805))) (node (node (lf 12684894363) (lf 3408231) (lf 1153022671488221232) (lf 12684894363)) (node (lf 16980091067) (lf 12483067962) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043033) (lf 140754333843470) (lf 136903762043033) (lf 136903762043033)) (node (lf 974947) (lf 7674584203072756809742) (lf 974947) (lf 974947))) (node (node (lf 3288670247) (lf 14630469637) (lf 8560181070686570725444) (lf 3288670247)) (node (lf 12027736542807803314182) (lf 8043699245025388494892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140202699612375) (lf 1044959918857977888) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956054201) (lf 846773490995822612) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 286731) (lf 14020088513050675347548) (lf 1044938474622779412) (lf 286731)) (node (lf 1400875) (lf 16912449541) (lf 1153043564893814872) (lf 1400875)) (node (lf 7047094345) (lf 9150620983040286703660) (lf 7047094345) (lf 7047094345)) (node (lf 123710025212121) (lf 1022420480646676518) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1812045835) (lf 3211535) (lf 6936768489915630878746) (lf 1812045835)) (node (lf 105015105904783) (lf 1035940073407561804) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966907023) (lf 9298276008120105762874) (lf 14966907023) (lf 14966907023)) (node (lf 108807751488355205487591464) (lf 1022431477910601798) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013723795) (lf 3342661) (lf 8191147092427720228900) (lf 12013723795)) (node (lf 12819161239) (lf 1135033558995271782) (lf 12819161239) (lf 12819161239)) (node (lf 1761367) (lf 1144050653250650212) (lf 1761367) (lf 1761367)) (node (lf 8523735143) (lf 6936768482219049484300) (lf 8523735143) (lf 8523735143))) (node (node (lf 1297089471455625232) (lf 3473779) (lf 1153043562209460272) (lf 1297089471455625232)) (node (lf 12819341489) (lf 136353804124246) (lf 12819341489) (lf 12819341489)) (node (lf 122610379350171) (lf 17181925396) (lf 122610379350171) (lf 122610379350171)) (node (lf 1728691) (lf 1153030365788028942) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 999920069864292372) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1035922481221517356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 9150503890549486485550) (lf 6107521035) (lf 6107521035)) (node (lf 9445746397716005191888) (lf 1022424879364341808) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9887652990688889487364) (lf 3326231) (lf 8560027928508030550048) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 117656804687958) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716465226405969936) (lf 1080976068271964236) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 893003) (lf 1044959922616074328) (lf 893003) (lf 893003))) (node (node (lf 2214797335) (lf 3178841) (lf 1153025969217847332) (lf 2214797335)) (node (lf 2039993) (lf 1144052852273938439) (lf 2039993) (lf 2039993)) (node (lf 135804250415303) (lf 846753702403866636) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129454063665) (lf 1153035863212032012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8338730055520019054755) (lf 3539325) (lf 8191327247407931654200) (lf 8338730055520019054755)) (node (lf 17248493745) (lf 15435874404) (lf 17248493745) (lf 17248493745)) (node (lf 1567320846489067596) (lf 140754333909014) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 8523800679) (lf 999881586956746772) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 17249067249) (lf 6789140491931134230550) (lf 581639)) (node (lf 130304007577765) (lf 1008901982968873006) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1080959575597547566) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076773038304280612) (lf 1022438074040942648) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9731956875) (lf 3457325) (lf 8560118000500578123808) (lf 9731956875)) (node (lf 483379) (lf 1080983766396960858) (lf 483379) (lf 483379)) (node (lf 132505178579089) (lf 1008923970986836054) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958115) (lf 738667307118788620) (lf 1958115) (lf 1958115))) (node (node (lf 1269787) (lf 3318163) (lf 1153022670817132582) (lf 1269787)) (node (lf 9224227824150620029082) (lf 119858445107246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882073) (lf 1022413881966198798) (lf 66526426882073) (lf 66526426882073)) (node (lf 132506789224625) (lf 8559964868217642598414) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10847144907794593103878) (lf 11677319173) (lf 1153040264479834172) (lf 10847144907794593103878)) (node (lf 1613893) (lf 8043564137036567134252) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 1022413883174158368) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164280) (lf 140748226035732) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253511) (lf 3326211) (lf 1153022669743390742) (lf 1253511)) (node (lf 26941189316623) (lf 102263641899066) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 9371864826031473524794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500755045) (lf 1130525564877914172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715087) (lf 3309881) (lf 7969930276531855818784) (lf 10805715087)) (node (lf 4094107669) (lf 126452763508836) (lf 4094107669) (lf 4094107669)) (node (lf 14430134419) (lf 9298276025712291807322) (lf 14430134419) (lf 14430134419)) (node (lf 7315693645) (lf 6051252709085342334988) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832607387) (lf 3228009) (lf 7969840213335401267248) (lf 14832607387)) (node (lf 16980091053) (lf 138550948364346) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 124805575901204) (lf 16711885001) (lf 16711885001)) (node (lf 811059) (lf 7305658328797149446158) (lf 811059) (lf 811059))) (node (node (lf 3825541157) (lf 15033171973) (lf 1153049061109858372) (lf 3825541157)) (node (lf 15503794375) (lf 9298077842039919706156) (lf 15503794375) (lf 15503794375)) (node (lf 1843297) (lf 1022413883442593828) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812229816) (lf 999895880608120852) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 548899) (lf 114852565098911132447113276) (lf 936856480001851412) (lf 548899)) (node (lf 3154468875) (lf 17046683653) (lf 1153049062854688862) (lf 3154468875)) (node (lf 14564270279) (lf 9298276000423524368428) (lf 14564270279) (lf 14564270279)) (node (lf 141302345490649) (lf 1022431475763118118) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5033287691) (lf 3326223) (lf 1153024869035114522) (lf 5033287691)) (node (lf 8781505959783715651726) (lf 1117004865827602437) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 963882477154910284) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 136904835915977) (lf 1044959921408114758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 945853788618670227) (lf 3260743) (lf 7674674287159932289060) (lf 945853788618670227)) (node (lf 855785096216887446) (lf 1135039056419192944) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 9372081023002843512934) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 1153018271025725452) (lf 17114734831) (lf 17114734831))) (node (node (lf 1319057) (lf 3408249) (lf 8117414170323392626744) (lf 1319057)) (node (lf 12819308705) (lf 14630551642) (lf 12819308705) (lf 12819308705)) (node (lf 9224371956933029675162) (lf 1022408384944848918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 8191345238716696985614) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1089541) (lf 141304358887647) (lf 140752387293204) (lf 1089541)) (node (lf 26941055082509) (lf 1116987273641295879) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9150548926545760272430) (lf 13758980235) (lf 13758980235)) (node (lf 9445746397715736690848) (lf 1022438073504071728) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9731940491) (lf 3211553) (lf 1153012774809681952) (lf 9731940491)) (node (lf 11879702697) (lf 1080981567373705302) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 9150621000632472748108) (lf 15101206733) (lf 15101206733)) (node (lf 909387) (lf 140752723869788) (lf 909387) (lf 909387))) (node (node (lf 3825410069) (lf 3293529) (lf 8560172045895129923620) (lf 3825410069)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1022431474018287628) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312605488242360368) (lf 1153043559793541132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6778363941) (lf 3441023) (lf 1153043562746331192) (lf 6778363941)) (node (lf 1153025970829459632) (lf 17046683748) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 16980353243) (lf 1022418280818081818) (lf 16980353243) (lf 16980353243)) (node (lf 16712130791) (lf 936833390257324052) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1630343) (lf 17249050865) (lf 8560027923010472411158) (lf 1630343)) (node (lf 130303739076749) (lf 1080959577006932014) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 8855473078959908634670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108203214782563847118798918) (lf 140754334187576) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3178801) (lf 8117414157129253093408) (lf 1187857)) (node (lf 3959840787) (lf 1135026961791287386) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 9298194958719975735382) (lf 1728595) (lf 1728595)) (node (lf 1859787) (lf 882782497342128140) (lf 1859787) (lf 1859787))) (node (node (lf 1270064574753816586) (lf 3514795) (lf 1153035864956862502) (lf 1270064574753816586)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 12691900403601495359512) (lf 1022424877082640398) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8892402629997261095088) (lf 6493974567954688507918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15503532199) (lf 12483338298) (lf 8560289152679581302844) (lf 15503532199)) (node (lf 11953940561512599404548) (lf 9371729710346070769708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690034775) (lf 1022421579755667488) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775325369) (lf 882795691481792532) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1253509) (lf 3178761) (lf 1153025968278323222) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 1135009369739460666) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 9150548933142830039098) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243913) (lf 140752723607612) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456909) (lf 3473723) (lf 1153035864554209312) (lf 11879456909)) (node (lf 11363716799950563344404) (lf 136348368306276) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 14564352197) (lf 1080987063388242016) (lf 14564352197) (lf 14564352197)) (node (lf 7315497005) (lf 7674566187574735667212) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832607373) (lf 3391851) (lf 1153024870511509552) (lf 14832607373)) (node (lf 69823216705583) (lf 123158993305676) (lf 69823216705583) (lf 69823216705583)) (node (lf 1794139) (lf 103360737280020) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 7969786151448175050766) (lf 2007267) (lf 2007267))) (node (node (lf 7046897705) (lf 1089636) (lf 1153042464174211142) (lf 7046897705)) (node (lf 127008023044291) (lf 9371909854331165917228) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018385) (lf 1022421580024102948) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056315) (lf 855785088431357972) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 9445872513900345000124) (lf 140750642249748) (lf 1335429)) (node (lf 11611234467) (lf 783720902088310828) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 8043618181331607306286) (lf 15638012101) (lf 15638012101)) (node (lf 123709890961617) (lf 140748629237798) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624254603) (lf 3277077) (lf 1153043560733065242) (lf 13624254603)) (node (lf 62125695688749) (lf 1135019265209892940) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 9298122895628379537484) (lf 1712209) (lf 1712209)) (node (lf 1117024664621465800) (lf 1022438075651555408) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10256777027746147745798) (lf 3490125) (lf 7010609514903689986084) (lf 10256777027746147745798)) (node (lf 1107989974287171734) (lf 1135043454465704056) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103366625961301253300994070) (lf 124803965157388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1958119) (lf 8560117989505461846028) (lf 1958119) (lf 1958119))) (node (node (lf 15100813457) (lf 3187075) (lf 8191210153817619808312) (lf 15100813457)) (node (lf 17248542881) (lf 138553095848026) (lf 17248542881) (lf 17248542881)) (node (lf 1810525) (lf 1022424877619511318) (lf 1810525) (lf 1810525)) (node (lf 958565) (lf 693636807732150292) (lf 958565) (lf 958565)))) (node (node (node (lf 565253) (lf 9445881521099734106302) (lf 1153006177068728342) (lf 565253)) (node (lf 90673421238059478307651596) (lf 1144008872278605868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 981880382990008366) (lf 14698504387) (lf 14698504387)) (node (lf 843875) (lf 140754334122032) (lf 843875) (lf 843875))) (node (node (lf 11611021453) (lf 3195173) (lf 7674638256163890004000) (lf 11611021453)) (node (lf 132503030833321) (lf 1135024762902249558) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948553) (lf 9298276018015710412876) (lf 16174948553) (lf 16174948553)) (node (lf 1007659) (lf 140754334498910) (lf 1007659) (lf 1007659))) (node (node (lf 5973155865) (lf 3440987) (lf 8191345250811324891172) (lf 5973155865)) (node (lf 32439015923739) (lf 126455380754476) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363505) (lf 882783596853755918) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 94569074278532) (lf 95666437472263) (lf 1153029269363392572) (lf 94569074278532)) (node (lf 1153024871049330848) (lf 139653412798566) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 16980353243) (lf 1022431474957811738) (lf 16980353243) (lf 16980353243)) (node (lf 17114783959) (lf 738678302235164692) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 17249018081) (lf 7231916392896497319958) (lf 335889)) (node (lf 8707655931444491223180) (lf 1135002772669693998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 9298239972726016966702) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608413863) (lf 891816086956720188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3309873) (lf 7305766425083811184672) (lf 5435957263)) (node (lf 12550824099) (lf 123154228609120) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8855446081551400173658) (lf 6107586627) (lf 6107586627)) (node (lf 1663147) (lf 140746883760140) (lf 1663147) (lf 1663147))) (node (node (lf 14698111115) (lf 3457381) (lf 6936804530807277813808) (lf 14698111115)) (node (lf 8389107757) (lf 112162668904506) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 1022438071222370318) (lf 16711885015) (lf 16711885015)) (node (lf 974965) (lf 7969714093854136991758) (lf 974965) (lf 974965))) (node (node (lf 15503581351) (lf 14362001413) (lf 1153035866567475262) (lf 15503581351)) (node (lf 13758963909) (lf 837764095402262572) (lf 13758963909) (lf 13758963909)) (node (lf 15101321435) (lf 1022435873407041568) (lf 15101321435) (lf 15101321435)) (node (lf 136905641238713) (lf 1044925280483049492) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1384593) (lf 3293449) (lf 1153040261929697302) (lf 1384593)) (node (lf 105015240155307) (lf 981896877879017548) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027415695) (lf 981886980059775034) (lf 14027415695) (lf 14027415695)) (node (lf 62129454227529) (lf 1044959920871243838) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027202705) (lf 3309887) (lf 8191345248612301635616) (lf 14027202705)) (node (lf 12819308711) (lf 139646903238756) (lf 12819308711) (lf 12819308711)) (node (lf 16443449541) (lf 9371981940512506298464) (lf 16443449541) (lf 16443449541)) (node (lf 16980484301) (lf 6493992581253686394892) (lf 16980484301) (lf 16980484301))) (node (node (lf 990895282853200012) (lf 3375473) (lf 8560172052492199690288) (lf 990895282853200012)) (node (lf 17114325179) (lf 136353133035596) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 124807857881108) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023651) (lf 8560117990604973473806) (lf 2023651) (lf 2023651))) (node (node (lf 15637749927) (lf 15435874311) (lf 8191327260602071187536) (lf 15637749927)) (node (lf 4899528773) (lf 9298140892434703007788) (lf 4899528773) (lf 4899528773)) (node (lf 53332555800609) (lf 1022435873675477028) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007675) (lf 999900278654697492) (lf 1007675) (lf 1007675)))))))
set_option maxRecDepth 524288 in
private def p39160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9841ad8bde94df29bc930835b14d929be1ad8a6ea68f2bec57e84c501114d0607e80889d732c0475c533f95f62bf4994533d830a0efa75cce571d7239e2998cb011cf20cd472b8eb985de363a5efc35f17bd2c063be8775065e1fbc5808eb9029237aa75ccb010eea1df419787ed0d361a743f78bb51bd64cc499f81751d714cc636d86d10eb24cc407d934696031dd43be832f0fda1fbc5da86d11cae2c0499e93410eb24cc43ba877d0fda1a6c34e86db0da20b249a3c08924e2014424b5343910a2684453534182761a6c34e874f1c7e07cc073933f1d72187c9a08eb9100a1f242af84fb1d1a4d0c2ed93458bb233129a1c03f1d7e121c2408d671d3601241ff92a2a67f20142b5933f0b464d062628ae0a67f2b1c66e84cf0b4e328299ec7750efa0cbc99dc5710fdd2c063be8775065e1fbc2b888030eea1df419787ed0d3a1a6c9978b0115fe1b449949339898a1d62563cac7158a0222570cadf15c2022243ec87d023225f444f52a180d24a8449a5335a66a21ea99bc933266b264c4915333858a0222998cea90db6011402084731d1a350c2278a88a65f2bfc5808088a65b03cc044532b82960222994c2c9058e02221a1c21306ba0d0a993c2b50e360a5a992c8010ba2488a286c321063204340a181288a0b14143bc850ca6474c3c2cd86e109e613c4111821f00694c861e583c50a054c7e40187bd0e3a20fa956c801255948d640087a5246924ae4cd892a8d431394350531d8e1617743d892d4a63703fc04448fb920623ea98cc2b3052525ae4c3896a93630fe4330482b936223c43fd882b0ed60d0298bd25913454c56399829d05254c4e26c85d70b054bd61b292f4a6231ebc3878828a61f1b5c3c5859aa61b10ec37052cd927a4b32985c7270dc14c2637c885710394b3e25c8496a443107c044521f886a13942da859a85c3201c90f835324420b7c17092ce9163267c458530791764c169508068a43f201c36f822b045a487a475c8b9132623aa959c2d9256523be4a788eea607136429053018ab618ca97fc65f0d494bf637d8752a5f71c2c49d52f98e1620a297bc71b0eb125ee4bd86c2a5c71c5c41e49a58dfa10ec9714437900e1e3c16f82e1086e1672438c87113494b063fe842b0de64b0243ac8751346204297ac807044e0df41a8493b8ffa24f449d92cca5e712dc31852f18ef61e3c28352ed8e064bb2977c22106d24bb60618260927724ec41488750ebe268c40752eb936624ea966c7fd0b0e161435b92cc905f1fec41752e987f2486a923c7a5248d255638b8842927b1fe44d889b510ea21c44d1893d25d121ce4398954a5d3161c2c286af0ec6203a973c7a50a0d4b96191829d07694b6637a92d91051151627384e9006914fe2a287810a7d4b8e38c86e0a5c310f421c8034a5bf1fec3d7870f1055196e31f865aa5bb191438f83f90f8619a296dc55b0c614b6695c8814a5af191432481e0a5ab48ac414497590ea25d436152d38d86268c4d98974928721cc4a152d1934e24f2967c441086f10fc01a4433886e10cc01a5255a4aa24f2966c76910514b2e323864900694b264d5891d930e24722e3c5c70dfe2082963c733258b26944d38980a58748944bf52c1936a21c449e89b110ea268c2d2880f0ec6160a95fc70b257b1fec41552bb818e125a95cd2a913614ade4cd8968a56b085413a5229a4521b0a959c6d50da20dec1a652b185860972957c36d04b920a63fd8828a55b170c3d2881aa55724ec954c9b3134523564c388d4a54f1fec10a837704f620c446a898713714a963dd832f0fe14a8e194806911da4a864be887ca53f0b743c8811106354a7602181f9034606f294dc89b2533268445b529789d6165a94ac0e1030d4a4e3e38128a4371f1490d5291a52242e40fb90c2a52307cc0fa90cea51f015410e821f03c14a360fd81f904b94a2e94590e9080e43d2872d0e521d60ffc87450e5880a102c872528b881e102c873528989164a1c1fd8481078a11ba943c413082a11ba942c80704421b82941c14b084a49ea940c71f08621b8293fc01100020f4a93ec04104ae11a4062527b80aa07f4044527982d63f1293bc21d0e0649d621a86e0a4e7268446c527180ae1064044526fa20a1cbc87b526d87320e54862526b88461f943a586a6a4d30e5c1d683b122f522fe4d088bea4cf0e5c1d891529223267c488526590061ed493144c7898e0222931c725070a20fa930c333066a022292fc423011149762b58632a48313942d888050bbe490292dc727093949664d988f083a30b6c19581d10631495e9228604a4ab21c44da521da43a1672929c70106de0982928c7fb06ee1c4c10a882f24720d0a918c63d0f3e1bc4918524f9152264c448524d8f8e1e42925c805086a166a924c8010dfe10d441187790b35491e2e8881ea48b48944a85243900a13ac2f292418876165291fc80509d6179421d859ca47b1e7437a835f102148ee3fd882d105e1d7c3558810a47326d4479c9a711e548de1678340a46b174440d5233900217444115231836e1942917c365069948b63fd893b127a21d443889a3136a203c3558828a4571b0c4da9229934e25da913c7950de62042912c9b31361488e3d28822a443166c3c78352a43f166c90ec4f109e600d290dc6450e42077c33452198f822112350c5b70b291a7e34f80870d41) (ReplayFast.packedGroup 6 0x201c1a6434f900e0d3a1a8c80706a10d4e4038352a47b1fe491e48239002208a410c80110412076400881c9037200440d4cf38ff233ca90fc805243d00960218024a66b1bf499a530f900a4c3a96bc05525ad49964259264a77b08e411a8f0c90cb219400c53bb8f6a02963d187ec8147035405180a50dc14ee61fd864707961e429dbc791022e4eba9dac6d9045a08ac3c893b389da13bc01a53b1a1b6472430191cea75f1b6436b80ab25954eb60c1817d013603129d5c70f0cb14ea63bb877f0fd54e9e028805505294e0632281df27014e9637881b704794e8e5d585d9173d33ce3fe87fb19e526c63dc87190c8a1a444d8533b8f464cea162c2c5220d4e863d787b119ad4e7e7c5826f22a54e1e0929386a73b1ee43d1855f0fdd4e6e389870f18b5234e27185088feb1e8c46947f38fe61dcc3fa5399882e10741e65397828a050c3f753958e3210c424c53878ace14fa9bbc7a309ca1e4299cc7bb0d3a0cc43f6402580e200940de522f8f4615bc3f551078e324ce200fc2791422007c8839387245d21d63fc8874a45f48bc00f89770cd628444fb86f50ff218f43cd81b726ed4e4e988938ba44a2562917c01f266a272a883c22706fa0b649174eb3842a441a00fc279003e4e24508938b270e1e7475986f5272629445368aff0422441e1bb9106a72709e4508938b270e007c75989d104f24e249c9939713ad4e4e02181b7225d3ace02080431d664e249c59393272a4e5e1bb8a18803f28449c59387003d3ace7598a1ea72b01040218eb314414e1e020804306ae4dec1ad835f14414dee1618264803f4e2c00f9394a20f1c4c415c7f9105523c609b92a2803f0dd43fc801f14a229b491b88f11366268c91e401f8f761e7437a83750ff206dc00f8a43059e084c1a088f113661e8c470406b808a4e0a00fc1b7003601d403580d5065e007c0218079220e44b40f0838f26f5441e0218f6d270e0e3c883826f22254e561ba9393a71601040218eb30f3a1fe450f8a21145a48dc3768874a71701ac03c801f2715238631e895911c2193c17a866b06461fb29c8c79b0dda20463fc8810a71f19149c0538d8586088412f538b8f760b645ef81e10d221e8c4b453898f6a1c5a472c8e5119f261c467538780864e16896901105e246729c1c56b0a09204e3fc8812a46f085491b53818d221edc537537fa6f6070c14e8274a6fb1c642608758a6f71a4438a8754a55313642ee858490572044954882aa6f31774414487590ea23c29b4c1c305253ace1618eb2a69b0e0419783bca67f0bd44afc95f130e239299ac04100860ad410e825ea5b325744cd88cc9d670db41324ea98daa1d6274dc1b71be93a360f28e1c9caf4da40344e0780d24da405a4bdf865e0dec18c47178e2e20fa580c71909821d4a537c7150cc5298e02285090a1615242cf860492ef1c6c15d875492d30cbc3dd87ec8fef0b6418c4279960201040218bdf14de1b7413c874f04be12e43a78691100a200c3fb880712d225dc5084a2b8abe14f24bbc045100a200c3fb87870eea1e6c285850911a6167c2af8977147e28a45158a2f144e10ac2ec87af245a4c4a4bbc041008625da4bcc98712bd25de71f8e07046e350a4b4caa3151e298c54f8a2314fe1ebc387835d0d86130454146c38b4625a213ccb01008201145ef86910cd629bc40288030fee1e1c36d86d1100e1dd43ac847304f20b0c28588d30b3e1b0c5518a8f14c6288c53f8a830f5e1c3c1ad89698bb24b62361c041008a1b0a469c56b0a111b0e7548e8d089e350a13cc29d0c7a2b5c5968a7516162a7c3d7870f05860aec377842b1476297410983770d8625e44bb899b134e25a44698e2304f20f8c95d488d8092267c44680c89c471c3c32b44b39b1e12ca6d7c92512fa22ea43dc99310f601a26c7c9270312240445e4d6789664cd40344b018eea1df45808bdf0d3a1b446b38759269a4cfc34887290f923aa46f580e91d661fa472b813b059202242b381451b5e363c025803b1c463a6c20082c30382381c0f792a2a6ef193c408937592ba266c4d44e239b1e00ec07483fb00660f147468407057636bc0258e570276078471181e925453ace75487750efa4cfc6f580e90f923acc206813d0c0612cc4918933932624cc2ac537382860222141c28303c14cfe9a3933f0fdd4d2649788a5933e229299fc147267d262e4d3898b0ee1359e5ef8b01098a1df43ba93490fde1d3c6b3926090fb21f4034537183124d469a888a89acf3acc71f87870efa1b74368805300a2015402b8daf1ace388c14a8e9b0a8609bc28b8a48a4e724c444dc9a1113522164429273055d4dbe1ad8bdca6db0d6c5f2536b881215629b4d34b10f14d9e499899326cb22e40c85349898a1fa434e8571269202229b1c5a50b462a129a4c05500a64d229b0c103023d4d7e67085dd19a14d760c39299a5322212269c4d301114d6e029805506414d663cf898d933626343b85357932624ca9aac8b526a7267c4465351932622e29a7c32f0fdd4d3636d86d126614d2e4d08884a6931e243be831ca68f052499fc0fb01114cc60288eb980ae125a5efc7750efa0cbc3f64a6f96021b4475c8a6f040e1a743aa4b018efa1b443ba869b0ea610843f54a6f9d724cc45808bdf267e201c73c82c914dd2f7e75c933116021b7436888070eb24d1c73c8a6f01f2)) (q (ReplayFast.packedGroup 6 0xd1aa51c37b065e0d941dc54a186b62662a4fc713105d52763ec8660a69f1eec9a7544386c6510aa4dc7c124c552663d5898ca92f0b6c0f05495865e4e72a49c21d04c1524610e8296a91f0874370548d81c202d2a45c7c10706518aa44c389290f1f04a31534f8f464d3aa42c16f06a9520e24f8496a90349542c348438e46210aa3fc80f257220b2a19c71f286551f635d8582a8f71e74a3a5479909621063da8840a8ef026401a54758dea203aa39c7b70cd14fb637993eca45b1e7491692cca8e324f4416546f845a0d42a36c79d102551ae0618703043a0acc130546990fe268aa33c40f01d24c1e9838186a8cb21ec44854638e4620faa30c1970111517e3ca93d0a8bb1b7c130545b81020f82a2cc6b31051515e2718506a8ab4aac2c3545389ca5132a28c7231089513e03e84d4a89b10ec2ca544b8e461262a24c435285d511e1098359068951161678344a88708841a65441886a16f42cd543f8f521e54a16543d86e2488aa1dc6ed0f36203aa1cc5d3104550de115822d0a8950d63e183f909c6156c29e543387f2124a41ec7bd0e3a20f2a18c37d27e550be38180c308e950b691685830d5e1adc40792b9105150ae4a9895110e2489440786ab105150a69128583284f1adc4145425a5722042a11c35f036e0d948965421834e06ea170c16106ca0b82a0fc0f3052d507638286e0a8371c743de8417084a1982a0cc71d0f7a19a433081ff0d51505e2718502a82b26b44075413821a4a4aa08d2d10b05503e1e9890f00d150363cb864ca817028c24b5409a1fa43b428b904ca80f066c31c5405931626d2173c2e70c9d1dc64a18770a807028406a54018f4615bc3f753ff90e2265a0cfc19f24c14ff610586a2a7f71e5c33787cea7f3170c28353f791be21e29fac1eb10f54fce113834c91c306dc47053f1a20a43f43e590d0a7df21e446f82aca5134a2490b53eda556205a9f5c5c90c714fa621d84e50b7216529f3c371248d4f9625b843109254f8e1b8881e8b8f0dc42e353e185720adc04453df8b4210ac4be53dd8b6a4f6e2728594a7b316849e053d7870a4f563928842a7a70b3c1a353d18b4e4f3e379880ea78b1bfc3d293c4a79b1e549e5c6f30b4a4f0c9e4d2ab101d4f1e2958574a78b174c40d53c389b216949e0c42b0b054efe39185e310794eae3df85eb24d94e3610081c0a6f70824351537785820af4044536190f2237c157532389d6165298ec54b0f994c4e10a8346a553082435352a78f6a49b224ac6d3092945668ac865523e54a268db87cb241d49e61e283faa4db1c8c41e52378cde1f3290ec13b254523863cf88e09c0f00e47034e23900a4c8a5efc7fb2639028e02880a28d871fe4361450da6b614324d9c8052439269e38992a69343015c944499f8c7e4eaa4cdc80526ed26663ff92369327012c9b049918c7e388a4c7c6fd26f5262637e938c85070154141498785b22f7a4c2c7fb25510d0e3ff834292fb1ff4989496f82ca49e24b2c39724d9193631e864c8caf18fc32b41b9807a06e21ebc03f07ad0f4e01f83d287ab00fc1ea40b3807202ca057c039015d02c601c80b0816b00e405a411f8096047a090c04b02410476025811c8197012406540c980920322066c0490199072602681c8839701340e541c7809a071a0e7c04d039d0f6601f83d8839b01340e64119807604621f3c04f07cd0fa602783e887cb013c1f243eb809e0faa416c7fb1059196631f865892b7269c4ad487f936621fa4abc9b312c924a64d9892890d725f4435490b92fa242a444c97d111123764be88dc912725f4449492592fa249248bc97d122d21a64c98868922b264c4b7490993262422462c993118922a64c988a8913b264c44e490393262452468c90311a124b64ab892c923f255c48f497b930e25ea4b9c987130925764cd899891c7266c471494d93362572480c9011299243e480890e92e324044b94939920224e2493c901124d246e480891a929f253c4b848ff929e23fa46fc94f11bd231e4a788c690cf268443349479342251a483c9a1120d21964cf88649183267c460477193221dc2440c98f0ee121fe4c4877080d32204034487990fe01a243bc87900d121be43b8068803321bc00c486b90d60062436c86d003121a6434801890cf219c00c43418ffe0d021a3c7ff068d0d163ff8344901f1fe440748178ff2205a40ac7f91029489e3fc922690631fec41845878ffa161a2c5c7fd0b15160e3fe85828b0b1ff42c245898ffa1622327c63d0c9d194631e8650858b1bf416253998c8e4e629c4c80327111c5e401871694df1914537539589724e52977c70325dd09e64008278a64f0874993495590062552984c80126114b8e40192e2a527014c94952239002488a923c801248d171e40085c6a52f201494b527d81f249f2935c20b24d5498e401926283c301540f043fb80ae0fea420c803108120fe401883e9087200c421483d900620f2422c8031089486640192188b3320142cc4597900a165a1aac80706a91676402859c8b2b20142ca459b900a166a350c8050d4149262dd9248903f200440f41af8c9206ba1e6c647079919a632286688253014c09440d580a20352062c0410189199e32286668ccb191433246638c8a198a330c6450cc106ee02181ba8383010c0e041bd808606f20dfc043037d0f8602283e0869b) (q (ReplayFast.packedGroup 6 0x3762b20c12f023d58fe027804b1b4158f60739360ac771dfc3c5854309021502b1ccec11d621f2c72a56378efe1e34322864903c20e2c18d56358c9258ce10281bcac63175c2c2c4d90b09253e4a78878ac5f1914323852b07f558b613782aaac573ac475386031bd158a6230962788360f8215fc2bf04161d52b12c66d2c47380c6c582f11ca5588620d80f908ca1352aa9c0f92aa5587e9fb82a8ac3b4a74149561b840606f2b0cc13503d65592b0bcdd11b960bc46b656159d2a3ab428b8da8ac271914b08c08501061a8ab07c15f02b600d263ec70b0f524af2639c5dd0bb231ca638cc710bb631f297fc41925fd582e025960b1ea14a869508554ac1b1b143668296ac1701347b883051f0201347b8929d1eda0bc47a352ff83fe4bfa29dc43b093114de29b853b0f2158260d181baac0f07ec1048666a9fb1364a7e560585b21f1418d560385be08ac1a656018e06098aacec7972b3957763da95dca93b1edca4e8790abff3c8c894823722e557f607b80ff08e557ee1dc8751076957e60779402abef1d243a086e0886f1e3c21b55f58dbe08ac11689b2abe713642c555f187124862af7c2c30ea95656aca8994abdb10d42ca55eb84060702af4c50908d6141aaf3c7bb06354fb63d884d90eb94f0e9e185a527d9579637a95e3a84a20a23aec5a328591d6e3ae86c50eb5578637d84cb0ea5577e0a08128a5574aac2c455dd86fe576e425883eabb31eb42d1854b2baf203c9ff87ccabab195c3e683e30a9214f2ae9c5e71089255e4ab89a2aba326ac4b98730886f16742208436ab9f13ac29e53798f624de29b2c87b26c952c63dd94b0ab9b19f43e655cb85da193aae4c5cd2445571e1b394aca503191494055c590ba1a444b454b1900e52c2ae1c9b712ba1f32acdd59b0c9d570607182a9015e4d2c46c55bfab361f32adec7cf2b7725744c155b985b20d3219fc6bd067e262a440c1b7110225e432755b7a9c24af241ec5e3107925863268455123e2582adac205038156ce20f83e0ab63250c4d68814ab5f1c2c37484a30e6156b61098340ab5719acad4c29d0e65569e3e28790ab4b1c2c3d4867d2b164af2ad1c435087e0f82acbd5971371256e4ad8980a9ff53fc4db55a18cfa193cacd87ceab3f138c2ba559d8cfa1932acdc95b132d5666336864cab2f25cc3995595a44a20a2ac9c79d06b62042961d2c31051564632a9214ab1f128c2d38604ab1b13aca20558ba5861cc2ac4c69d003e0222ac3c4d501e61272ac2c10f02221f563ee87d50f21560e13981c6ab034a041fd557f8222043c3c8548f88621c9ca47557d9236225aabdc0df0162221c48183e4aaf31c841495577aada21ba23cc1450a6204a2238c4790d9611c26c7c0e91b1e12b2abac8ef1141552e1ff83c10232552c1e941c98caa0722ab9c0e9124612b2ab8c65503920facab7c91b119155b6452811caad7099c06a55698072039443755678cba14bc1fd556581c200e4025810310f91cee21184d50e8a1cec370556380ce018c02f9367a6ce1552ab0c7e9084a1a920dac9071136019c0318119002a06d41ea555f923622ba24dc3c107a5125624a849aaabb1c7442242ab90f2237c155555b8c06483aaacc3d3121e222aaabc0830ae9555607f84d4a42301f42ba5159a2b24842aa9c46709a90c7e18f84d4aaa3047400981c6a89316f4a2453dd886a4f72aa7c7730f02141aaa6c6c50da611d2a47c703291d552e48788a2aa9305242ba55478e5e485aaa2c0951119542e373950aaa87101443d55418f8a1c840ef8662aa7f1b2c36f825c863f117423486e0862f0c7c3c18316aa7b082c21287e90d5154ee28b811eaa7315d43d187b70f2154de27b84ff0f2154ce0968103023254cc0645535886211d2a82c0ed2a0954ce44e8890aa63044c3c8552f811a0322a96c103023154ae0819520aa53069c0de5527815e223444142fd86120bf43c85525a99e0462a91c105023154864c9951f914e547644d8118aa3706840e55515811a5452a8cd34b111d545e04680caaa2b0324447934b0161544e3c6877f0639544695e950fa4720d02a86c2010379542e963880eaa13080c0dd55078f760c62a38c5a30bb251c2910c0452441359e206860301d2359aa82c0990189540e21895018b9250baa7fc95d0f9d50fe2ee943ea9fb1eb42a585d70a3953ee8e691c30bf6435266ec5db0bba3372a7cc7fd0ff633c2a7bc87f132953d69ba864ca9e71dac1a054f1820e0472a77c0dd01b642faa76c09501913d5e07480df1ead53ae454811c896300ec01f803d1fad12ae2558061096153a62068ea2a9cf1aac40754e5a7661502a71c78f0a8149e62099278a9c325744db5345849a06ea66acd8b05e6380a667ccd5268a333aa6fc5cf0a0d537641792450c11493640382d92499536e38f81dd0cd153663898830a9af0b6418d54d583e24c12a69c7951025534616c837b069d533e444889ea9934c14a6454cd8f5220b2a65c14f06a5532649a8556a98f4ed41a654c585b20e1ca4254c38f6220b2a60c1df064152fe3798814a97b043409454bb8ed21adc2c15485844e52149f954b9937626b4a5bc82f105a1aaca5ac75f101d52ce3e08389107d52c616c8790a95f1ea4a3f481d8e020dbc40e54ad85b20dec1a654ab8e3e1f0c1fc8660a953109435454a7836e1e7c32754a58d82) (ReplayFast.packedGroup 6 0x14c48b583c12af509967f38e291c5609940968139026e41748b7915f2b0a5dd4abf42659e1e3f9c0808023003a046413280d701c2039406c90bb22da3dcc2119763011245bc29bc1412e16417444c88a5020254ea132cf0f02023f9cbb983070052008c00e802f006238a4715887d07fa0994b66840322da45ac2a297451c5238ac3c1865d07f614dc241905d1ee60234a9942659fce3c3c132977302020c1c43e83fd02322264452916f2ace45a4b9284fb22da5d8c0c1556787fa00c47148e2b07fe45acab3957f2ec24172132d77302020c1c43e83fd0232227c44480311c5238ac0588011011e02348478f73021a0454089905d0f2209948b787d52ace45acaa584012efb45a48b686a909720f82132c101060e0464b6682652e1645b2bb9c04b2ee64172baac4252e850996201975484b7096c3668264aef7552c0729779889a3c3cbbbc17322e15dd62999746aee700c4027804d22d6451c09384190cbe0feabb8c04f10f95dbe07481350202180cb4c576d9ee6012443e576b87f6130ca9c57699fce5d9e09681012ecb547cbb05763829203f4b7a576182020472b90c0e501b25c82bafc0d710f95d7603e96c101fa3c3c227916caeb7036cb90575981ca45b2babc3d52ea62412baac51711325d4e48883e4a71303a406d938922d9557eaaf83e8aea3047c455891707c95d3e927811cae870524b604307805e0c1c8af81ef2e86442aba6c16d022d569e01781e105ba569aba2c2dd0f21155e2ab951d12615cfe3f291768fbf180c2fc916d090245ca183c0290046007401780311c5238ac16e9745221607940f8914722ea0c1cb9f865f2e924ecc3c887df25fd5cfe197916b2e8a442c0f29147060e07c48ba82dd2e7e4174033806303c604040148023003a00bc7148e2b2e9a1094ba3850f2766047c3c888ab09fe245c8b483c107d2194c352574da2d65cfc82e8063020245bc28b811f114e226c08c8fe6ae970f041f2574988320feaba3c14b084a0c0e1818574ae8b00bcba1c1e30379592eb258186ae7f078cba1915f060a5cfaba1c1e903de451c94e910aae831f84abf573fa28e5cf40f2910aae7b00bc0de573b81ca113c058573983fe0c62b98c7cb2e615cde04780b0ae6b04d4b7f57338f7e17aca285731ae46457ab97c40107c95cb62bc8b94ae57082c04457298b725c9e272859aae4b1144227917109f645a2b91c3b122ed55b6096956cae4345b4b8fc4831ee55c7606c9514ae371134aa55719811a03640645717811a5c5606c9532ae2755fc0945711891e45aab87c1032e1d23ae0c388eb06515c3e08c970d913622dc0c3556d823255b444c5707829649ea189c30b06261e429c4c4871ee521264249388ae0b22dc0c856ff82065a62181d6ff21765c14074916d0c5245da17cc30305f21e42b82d6ff21765c142f7970703115c2e241916aae13223445a5707916e226c2ad97050ada3f9c08c8101020604a482e5705adfe42ec09a8fe6912f225c9a98927116a12b40328188ae0713942cb5701943a286404456ff8c5a45dab7ec2f122bd5bee210862b0ae95be644894ecadef013caa156f5803a008c04456f38036008404456f1802a0034229955901615bbe22980b0addb012c98356ebaafe5aaab74c3c707c15b9e3dc87b707f55b9602783c1281d5b8e10586a4adc349e4b6fc71f0cc55b7609a9522adb7027404f86e0adb314b4b6256d78076064445b88b911365b5643d800902313d6607480df1eb15b4e13980caac1307e4b0456d19172061ab67c083010e04a42ba87bb2afd21f601d887cad9b00ec09c840d10f95b2e1e0865507cd5b262e196c78f4a207ab62c14529795b0e2718546ad83010407a8088ad7f11fc24486e0ad7b108431484d4ad770ffc1e083e52d730f4cb5bc90712255ad624a843109265534b3ac7272ce95ace3ca881085130a0414486e0ad630414aa5445d81f2117404f80c4ad5f00cc1fa81e0ad5b17fc9b356ab828a14b40945371825e041c9b8811cad530414939c139023249cc2aa56a78a6a044409456a58876166ab51c1e100560352b50c4e30abe1e8c284569f825a54aab4ec917260a00141f2569b81ce4d92b4cc1892536046292fc0ff24bd5a5e01f840926095a5604a80caad27145c6d556918e5e58f2b47c03f26095a3675785f91d755a2e05092caad1337043018dbead0f014c02a9512acd759ac6f88e4305e635d2b42c0db1ab55a0e3978ddcad0319545dc567f8272377a919c7010eee0dcc919567d889e039405a5665825a040c08e4cb78cda32dab30d6611d12101c7514e8dacca3a34701567b8e9a1a7ab3cc13d026a360ab3bc0ed2ceb026406a567380860104131567181c259be04780aeacdb1924a86566bacd635e41768d6eacd70bbc1788df4acd31894aa956679cca180c734566583e207ac6f65663807e00f46fc5661881e102c741565f81c203a469b565d90f62244064565b8d9e1b5c24956599d46180c757562d8e5e58b2b2bd6551c76079c70e565583ea07ac704562f882e58ba756cead1d3a17e47504ead8c0617ec75656539b06180c6c0565192f623dc1a255a58dca56929a4c11f26921552b27c0d9260959369a980caa5334a640c4564baada22d2b24c6492c35591e72787cb1d55591667b8cf50cfa33ea67bc66f0cea33da6d9cdb71b660bc46b556438c96)))) (q (q (ReplayFast.packedGroup 6 0x13fc18185332afd55c60fe96fc8fb33f9c00b87d9228e559e0fe915f03f2559aab4c919118e0732ab3c2f12215547611881bea5ff040408c47d99fce005c3ec83eb0caa423e8ba8537840a082c29b47d980ca3f9c080951d12250196bb4905d1fce04348478017010601fc0438307005238a4715806500ba04e409b916f22be07f497f87d90406082c8a3916b2afe442c8ba865503421f84181850f2ace3dcc04a80c92afa0faaab3c0d504ce55c2a98d6df07f5045608a9530aab31144aa2c08d2a89547e139951eaa8b03640585533848e1b82a97c1a1038d548601f8407260933de0c4954511691f7694c80b08937105c04443d9825e5bb2132ccf71771005e1838101004600747f3801722ea126c3ee916f0822548413283d9028254bc8b680fd01121054bb8916aaa5f54841ec814104ca005c8ba87dd22de104424d8fe7060e0404011801d10fa04640278049000e002c44f916b1ee6222448580ef0112104c8b4973b2ef20f4a1ecc265002e45d43ee916f0822126c7f3830721760f648b686032dad4dae02793648fbf249c25643d99fce099400b91750fba45bc208849b060e040443e804f00925c7c8b5426584ca45ac06b9521002e45d43ee916f0822126c7f38101004600741ec8089028605048af90bb0f9603a406d855722da3dcc289848722e50f6600b91750fba45bc208849b1fce04041ec916d01d2039485d8f0f02e645c42fe8119114624e4b98855887b3106c8b48fe709361f748b7801722ea09948b583c1020200bc08c8411113e242c1ea864b037a442a132c49b1fce040408c80d72a42005c8ba87dd22de104424d8023003a228c49c826522d2104c04481430282457c85d87cb0fbe1562132c7dd22de3f9c13290bb2ede5d6a132c8a31272227c48589252a4251848b980d7002e45d43ee916f0822126c0a096f5082a45b407285f71e1e4dac13283d90cfa12aaa90c01722ea1f748b7841109363f9c183810120ba012c43e95210a2a145c8b9946122d551968af87cb0aad5186240848f22da037c7b947dd802e45d4a97916d081e1f7485d80e928c245ac20b849b1fce00ec183955920ba04340a2908f2dea54cc7b9804928ca53b2aacc0e9060e0404025887caa6703b485d80e91fce00ec183848f22e617eca99905d021a05e2a99c04b26c954bea30916b09063f9c3ee90bb28c245ac20b8023003a3dcca979533011154ee2059306aa673f9c0a2976720b954be7158e292a5e417407c8f0f011a036ca99552f80fa105c0188111021e14c4bb5546180523f9c3ee90bb2a5e45b42108023003a00bc7148e2b28c2035c07080db01123c3c7b9814b22be0bc4885927d0376091cb5f552f8936005c8ba8fe7060e1f7485d80e9080a013ca9d551f8caa07323edd1770fb61f4cabf5461809e0c1c00b9175080a126c7f3803b0fba4c1c85d47dd8936005c8ba8fe7004600740a4951f22da1f7482e804b2a5e45aca308101083a45a4bbd840f060e54ee080887caa5f1f7482e804b002e45d4a8f916d081e052424d83070046007420b96c101123c3c06b80ef2ad23dcc9a9952eaa73105c0a4852b0c3254e41fd47dd8292008c00e80311c5238ac088810f0fba45ac20b853101120fec0cc95388fbb005c8ba951f22da103c0a4849b1fce0c1c0808023003a013c3ee9169083a5d7c04447dd809e0434847840f00760c1c3ee8f0f011e039472b973a8fbb043484782652d61126e7f3812b00ca04d40968139026e42ec82e916f22be0434847849b1e1e023c3ee916925fe45ac1e0873b22da547e2109762a5ff38a471584170a621f64ba083028fbb043c7148e2b083a54dc3ecc7d70a660c0a39dc44f2ab25cea24dcfe7025a417409b915f027245bc09a90bb00ca04ac00b917500465b0420b841d084245ac8b4916d07820994b5c96cb060a451a132c44d2eed005e7f3802304ca005c09a813921765d548b7401784ca5dccb9e910b1fce00ec1838101004600743ec801722de109424d80890606035c07680f90a1e3dcc8b6951f132641740868531211e45ac04a84012cb9126e0a596fc802f1f641328fe7060e040408c8899113e2304485873b08861f748b4840909360f4c8b5801708324bfc35291470ca6072a39dcfe72ee609940808549060e1cec8b696cd01d242ec0b991712a76106420f916b2e3645a2a9dc26502e6559c282473bae7a09947f397732a7600a4062953f0202046444f8549060e108cab391690e765a5a3a2c7450d511cee01480c51c5238ac28281730b8a42ec39d80db043a03547b9556780620f82a9dc3070202035c07c96cd22d91f760808119114624e4bb98307004611ac232917122da5b3420680df0bfa035c0748f730aaa488485d814120ba145428b971122e51f66b9e973f0cbb3f9c29bd6fd2215099613285370fb245da29bcfe72ee63c3c132865d22de04e4a9d81010232227c18380310fba14dcb6696972ef914deb7a916f0272038407280d9217645b429b8f72aa770c1c08083fd08465d6443e47dd820204e408c889f2ee60c1c01880d72d9a5a5c8b691690d52133c1f0465d82021f7427f91690cba417409697648cbb1094bb983070202008c00e81450112035c32e887d07fe45ac29883028cbb0434847808f003a109401181450112019409a81372176457cbb1975d01de5d1c8b68f730a1e) (q (ReplayFast.packedGroup 6 0x5eb6021804104b55eae392838b243132ce37486e519655ea60188162af4f04540b152758df649d2bd2c0f701895e8e0618182af4319d4399579f896e1262afac22706a110deafa843706a55e7633e8d12af37117c23686e0ab431b94ad057998d8a1b4c23757978e1a1cca331c7b70cc55e560c180f7275942ee1c390ba8fbf1f7c034579380ae0fdc01a579183fa0782bc7c66d1a2d5e363938292a8171b5436c86df28155e2e0a28128aaf3077cabc54c18f8a5302bc4c6751a155e1e0ec8290af0b052c18b57838dd608fabc0d5f5086e0d52a08d37909b21774a0889b4aeff082c20c86a8aefb0b0cbbdc6fd0eb15de64bc89730c9e08d43995777828604a2bbac1df0f8a550418c866b06461f3aad5c721052656ac33141af844a07640d754558dda1e6c32744f389e2583c2cb859909e6110401a44f189e210fc2ca4435886a030c3818476899b10ac2d294552875131e26684c6aee719f4bb1d4ff18f959463ff9650ab2f1c2c3728c7d0cfa565aa59d4b30daa5d8a98ac7212a82077c3359314aedf1c6c10e82b50dfa0a4c94e825caebf268c35c975ea71f0884adc537fa6fe4e3abb6c21d0dfa1b82a81c4b72a05543638196012a1a0982aded5bd0e655daea708c7caed30d7c108829f247a5d9e9d2942591a226ba269d4252579134626884d2ae83564c98b94a0ab5b0b3c1ac95acadaf04d4b6b431f81f20c7aac4c69b2b11531e40394c6a4571fec91556ad827a5ab2a9cd62f2a71155e09c8556adcb0ffcb72569d809e5a72b4cc1352d31359e09e8d66a76b201c9da53b980ae4ee2b92c13f2e81569e2089724aa2b0364a8a551f83d6547aab2d2d72b4d14de3d4853698e717d4b9a4c7198e631c235fc12f2ac90cfe35f833eaac3082cab045c790b2171ab8fc4112e3d5ae620d96b8a683014c9a0576581be53b2b7dc0df01915b2e20596ca857f1bf415f5675826a04620e4c1eb03914fee3d593faac9b0524b7d559d8dca5672a6dc7c529b5582e06c9516a68b08049a254ef81be53ba7abc0eb1ead51ae1b6946a933f1ebc4cf4993825a264a4c8c7af13210a0e0fd8282930f1eec4c348d781ba0ab4b2688d6a4db03b4b3a485590aa49b2ae4c0492c1555763de955c8d931bfcae442798d9209e2915c63f24564b7abb1c3892b71524e15a9492aec323ec4d78812aebf49641a0575d886a16f42cc549d86e24c2229ac6ab0d625442277c7c50cd1033e3e2871f07f219a40eb94db29560b6440386450fca527434b831b09de14d49d9812525c2127406796f2a657081c995575b87c200b40625759840206eaba7c2090d515d1e20680eb10dd5d1620f86a4ae831f2c19441b9834206e2b9fc6cb09315cf63938496ae63041409c8118ae4b07dcb91c13f10f55c8637e8756ae3f04fc3e58558801700fc484887b00160f4ab8dc0f128055c4636a86df09395c2e137808d2a8a546406557098bea5bf60c49699111b22d4006888caa2b114ca8a56e7a8321a7ab60c6c50daa0972b5cc04501f21194044802707c15a5e15788dd11751f6607c87d8a4bf082492f40a98152029c370565d81fe08243a782caab330f141f0557b81fa1352ab8c46507c155b6b848188aacf1c6421886fb0dc15196379842b0b4a11529a0c14126811c5e3df8716a8c305740ac92caa71303c405152ada58a1cd2936c6f925594916a7681072e9d48469a988a50192003408e429981024842148c2990daa0a428b6c63f0e1225d28b5c9bd105d457ea28839f24d9451e16c837b28851f6e16c837b0fb542ee16c93f2a11f1b94acc460ba5f24914305505d89d6179c2ca4fe78f020c6a7b9c77b063538ae37d82090e9e488423747db865e0c6a3eac6e72b2514de3ca95e288f71c543304307820655b2181c12d2a59091e29c812880cb213c38b40179c5238ac00b808701065da482e87d50a1e01948b787db0605019603284032af645aa032c7d500ca3f9c00b83070202091c8b5804f0a2645cc08c887d11424e2447790bb0656457c194973105e245d4102910a848f01947f383070202091cbb68247002e01947f383070202120c247916d22e617dc08c887d1146013449c91470ab207f40ff915f0f9645d2123c017010e00c43ea850f07f6194c0328fe700fe0c1c0808029048e45b406f8f7301aa075c08c8267228e226446081cc848f00c400b80870faa143cb908f0f07f61c7c014802f1c5238ac23d84831ee614dc93e86e1048e06fa29bc53701b642ec00b8fe7221655c400b972304191f567f38017211e51948b4965d22de1f548b5957b00ca3f9c01d8017010e0c1c08080310232155c44f88a30f9624e48af855503fa451c026930528c245cc2fb85f122da45c423083e0a8cb559cb2e916f1fce1f548b5957b00ca005c080820328c9559e7f38017221655c43358017041a442c32587d522d65da482e95670a7245ccb2e916f079e45dc28283b1217617e42e28ba2aacf5974bb4905d079e19ac3ea916b0222005c04380312ace54c43b98508aacf3f9cab38016acbb1f548b5976920ba005c0418087006238a4715853106065b9c3d1957eaaf75da482e810f002e020c04380311c5238ac29b91750822102c8b791690a620c0cb7395368a6f3f9c29b80168fb3119406247d5aed241740878111002e020c0438e291c561f6420183ff080a45bc8b491750faa) (ReplayFast.packedGroup 6 0x64a63d892f89167211c9e2410b82160b44216842f1165649e42e934eb24b04ec9835923865e1eec3f759218ad618e2c8fc5dd279564761b886c8b237168ca1d52358df248d2c8cc6f910ae48d2986c2252619645e1f68494b22b138c2af8540b22717b4249555191522314aa8481b8f42206a9a8d3512cc9644620e804500a203c4995590f8862643625c846e8ee31ff49ef84d90ee122ce43588b302a94bf625c871925f94c2e113930aaffb250cbfe590b8cd66426a2a93752875641e2059464b20b10242069464b207395cb3858ed8df663b2c80c10310f963fe215897ab0531bc4c1457f18bc65fc293ac80524e95c960fb9724a7db17649f654358bc250d2abcc3812af1609e3d79826afdf1becbf74cb38dce32caa53c6f1294d63f60d3961ab1f70134abb589b8566626ac7cc07f0d5163de21585a108b163d62e8837331e71c0491158f1826a21f2bf2c7bd2fc963be1b68c1ab1db132c3ac46bd927e25144c688fb0d7a0d12c75c4b9092563a60a78178857f0b0c15f46ad8d5a564ac73c3591835639625b8634a89b17a4a2658e3870a600ac70d2d112f9148e027804b0a45637e4a98604b1bb1c2439858db870a5ccac6ccbbd0cea2f0ac6bc19b25e7178497954f78c7a53dcae658d5842a0d02c45c7c331151a8635098d38d96488ac68d375101d529647992d12949633e44e8302b19b1c6424b58cb8eda4f62c64c4a30dd21cd2c63c70b0e6163160709306b18752ac5c45277900a19143909276b18312143704be78b46169c5f358bfa48615d2c5ec14f317710ec2ce58b98b725c0a986c80526194d260999348b16f10149b254a5a94a162ac5ac80508764c342cd815b259562ce0d19632b163173c0be58af87c2142ac43c19b310d62b621d85df0b3962ae3b6858131531ffc10986eb12f5629eace95cd079e152428155cd8f2e5732bbcc7972ef15b2642c96c8b14b107428558a384262f52980c5c52601621e2609886b1430f3c285589f8ab61784317589d8f4a4c22c4dc21d04b952463939490b133152c3025897843a1c6c15a8292b12b23ec4de88f9128613642ee883131271adc2c558918dbe0a52c43c5b3310d623e2ec93d8b11b128cad2588b87f2151ac44c6f910ae25dac43c5df0c69621624686e0b1071a4c3e1871507e21982c40d4ab16a961fea558b68ab571f3439885492b555f660b097d8b0fb19d44c8587b8b66490ac3cc53509a561de10a9872b0eb1bf43aa587386824c5c40b57798cfa5de25eed23d17b961c6bc98668a8731b9c40746ff8dfe50e2c37c07d059551a631e9469287561b61f983ccb0d701140208476831b05440a9818cb0d3612c63e56c18b7e619a15fc2032d820afac33c371309d0636435818ca8fb26a44d1898d25d651f20c6c8bb0317062c02e818ca5cb1c241b692e483b708940ed58658b7a50bac31c67d2b7e5672c30c6750cad617e3d492f8a4ab261492a9378b0bb1c2c9bc57fb8ffa20a44db97fb1369616e322869f1d816166372829f294e4b6696c93a4afaf1f14beb585786ee31f24afc1b7294e257c17b45bb8dfe16ea97bc2bb25ed615616787a92a230ddc38982152a21614e26b944cb0a3263449f858291031ea43fd863d0cfa2202c27c6f910ae2082c26c3452ba749644ac505daba61b4c82e584b936a23ccad65849865a064c1de584785760a42c22c2d930870d94a184121a6a20482c20c0e903ee4c1ac1fd24302d248fac1ec5bd248560ee36a8260b0731c4c29b583783b20c62c1ac78f2f7e10fc2ce58338dea14dac18c15f08821672c17c66f133d60b637e8260b057167c92158298cde529ac13c70f0cb560962ee8b86afeb0ddcbfa582390ce244c1f2582182c2607e1b294d0b03b0b3c10a834499eb19f467a52e58cea5f0c9728732886b16f421a576186b65d82c0dc2cf28d2564aabcc21d056655e2c0cc6e512f5605e0be81830136058ac0ac0fb302707ec165581187065ccac07c7c107060192c06c1a70f215efe16d97beb017473c8ed87cb233960263df8790b00f16540b7859cb00b058491f58038bd25142ae9c7bf2ba560060a7923eafff1c3c91557fd935a4f3a2ddc5bb10455fee4c692d128f95fe638c97f789721d5abfac713257929be3e28a6eaec35d844cc576d8e365db2bf9c6fb008a0104bf7524986d6058492455358df612e4a9a57f18bd62e1abf7c4b92fdb10c423957eb843a4bb2a17c4b9086250babf4c6f3194d57c639195f0981330243378c0cafcf06140bd57e58e3a1982bf1c18502f1115648e8454afc31f1418c54998c7e5262befc66f19715f763e393b4afb71b5c3c857d98b661662bebc71f0cc156ae24f863090cb219444141db83b656aabeac40f26c95f4e3938498afa3302c3368c12af9f1edc33057cd8cd65502be5c05500ae19a2bd0c7092f415f260e1865aaf8f49e424946598e1219d43d58658af8b4d540c447dd811e03843ee57c38cea1eac3e757b58c7e5ed2436c8c710d95f060a78598835f0b6c0d745998876177c2cc57bf85ba00d2bdec7c50ccd4c36393930caf77077c18c577faa825dfc90d57b985fe0a5abdbc72709254dc60749370a67f021404186a891ff1bac0db867d2b42193c3b5933e915b23fc456495b92b61cc2bdac7b313195ece391979eaae721ecab957b18bc65142bd7c6cb0dbe098abcfc4312f3d))) (q (ReplayFast.packedGroup 6 0x306ab12cbc50db21b1c32286e72c4a0c8c19796490d3e5e243ce97d1295a39cc1ad835f16d232445f287090f56097414e95bcafa3589419786450d3e0e94d075625b45658947298d8b2c4619240df836d05de39cab12cbc534565894b43877f0d9e1b5c36c878d0d8e191432486470eee5e24d1089692fa259b40de81bf253a021c03f836d04c20c6418e92ed01720e04b5e803501aa049c1fd8496afa32f14bc48777345625a4b3583a907560db4b0b97d1176e5e243e486450cda19fc34081b716222c546f88def345b04ec07392a2ac4b19140218aff2c4a2c4ad15da2b0f1a1dfccff83190702191434f87770fde1094d119a112c261b3c36b878b0c8e652ca4a974902525b1401480d5345a51042f6849cb45b1b3c36b84d5092d68ae322869f0f16191c3bb87e30a12537cad95a2981a60a5ad13c39d0631683e5e2877712d2683aca5c85f3295689667f85a319d54c3e3248647261d6346c68864cb4471dfc3c6831b2a260e04d095a21978a1ddc33592a52f11687e7478e81089e34d2d0ec3cf0a11686e0768088b43304f49b242f5859e0d6c17a5a179c0a38f411b8d40b42b381472a82f11b19684e0ff92d6b4231914040807f0d45683ec2d97898c8a5e22987d60f261d5f4632297d099cf175c6735a0d86d62da2bc4d7890cfa19b468a57898c8a5e246875a0b8e5e38f2d04c64904965d62b41cde72d06373a472c2cf0f3e084c0db93a511ca0bd2d03c41d0a0d640e6ec8d331b76038409a9902b40b0034b3a5a038fde10949bd5a019bf63a5c3258e80ad170434b4559ff8efe19143bb869f03fe1fbccfec4250d4567eeccf966ab3f30d7474d59f785de0bc489359f587020ef2c2cc21130b167ce195832f0d8e1b6436794ad07421d543ac99f18846669a9fcc4e30ab61e949fc59ef8d9a1b543aa59ed81c267ae09a8186a65b108499659e9ae3a09dacf3d101240a17ec90959e5a20248343019204ae7f1b14b9f59d189c66742cf1d47b26ea60a2cf0c6010bfe4802cefc55f0fd567761b89324a87f1364a1f59db8de61e5433a95d1279d1a7634d869d011167663ca9950abdb13acaf654a588765292cebc72308621272c6fc5a331be4b4443893d90ec66252967c71900ae014421892cea46f1eac91b47bd8e3a1ef4be559c9882e108424953d5870a178c9ea57cf8d225f3ac02c85d12d12c765b59805163965b602980570a8d2c76cb68b6b163a67245c685db174d6726bec8b6a963b175458e8b1b3391675625b8470b3a71f1c16d8790b2db2dac1bf996d16d567463d1924cb2db1754a28843b0f0265b2216c42d0b15673e3dd899ab39b144c28b9084aadb0234ab6449b80ae126ac35c6df0d9a61aace5cb9d0bb22f22ce4c16106ca10dace3c701104567162dc9242b38717a4c5c59c189ca1672cdfc143297966f64db88e31372233c4bc86f104260b3c1ac879f036e529ccddc23d05ea660c17b8651081607d447859b989b25ed2cdbc5cf030566d621884b7092d66be2f199aeb3670d74109837724571c4c41546f78e1e084c37b922ab363081c16558958b4a4f3ab5bd6b707d151be06a940328dd5296391849c9063177426c9895294a0d1c4da86b9106166be4288842afa710c4be959ad882a0feac39c2cf0f3a61cacd5c5b9289b1394a2657db900a5f6c2ce59a98f5e20c2c0cc63d30314b4e31e86ed25a64e4243ac8750689116e2cf818288af116c3578456b34f1914352550f92f2529a415c82b334e1d94a8759a7a57a1d7c41559a5a63e0782cd1c84727cd66863738810a633087498c599f840a06eac49d22525d613642ee989326f166762ea95e2b33717743d8942cb33307fc18b53198e4a4c62ccbc09b006961e61c0829327c204941968316aebf049c19045358a6a61e4baf8810b32b486c0ef848f052163ae21898eab3270dfcb9958e5b01e2f0a1a1c35d06864c5c9c8531d8f5a4c722e4c5c931c9524e37e9492b323664423755d58f565752cc8c17708e557be37e95eeb31f1b7c237598da302192c88953ffa7fe5acabb5c7a92ed5662e1f199898cde2642cc3c37716b55daebb595ccb30b0ddcacb59838482038c11e5429a5d650a2259c13d01d212cacc0c3f30925656e43082bb32b565fe2f0853cb2fb2374154597b8a9a0f9c29359798f52617ca7095ccb2ef550461c5975b1022d32cb9c713105165c61bb882eb2df622c1fc943329b6049c97054f3905e20b435c94f2b2db05842ce596b86fe01929f5c4cb27d565a63368bbab2cf1c2c41759658b7a5132cb1c71b24e965864289262b2bf0e14032595d90c25df2bddc77b0ee65eeacadc4c10eb56566027804d304d655e4b58656b2ab21449df59538eae1b2c24959518f561b9c33a95d6b29f1b9c32c8957101d65365ad829f168953fe3d494ff30bd343633a866d1a19652e2b587a30fdd253e4a7868eb2931c8c24959478926651620b83fab2870f7421a594186da0b0c976582d858660b2c9fc36d2edd64f69f781f303ea1f3a9e4c6f30b421da43af93c927b164ee42993e6b2731684a5cd2c1297220b44a18769311d64de4a9895125a24894c478769105951c605497a6a82b533c181493d927a4b34a38882f12861d7c3559414b26b0434c99c0a102c51f7e07587deb2630e0c421572b88465caac72c19b31c964be42c93e6b25b1c2ca08592b8bb6) (q (ReplayFast.packedGroup 6 0x1fb2a30c0db01964ffe9a9936d916a061a65cc16d0a15324e65c98e719254ccec858756a66337946c38d3d0d7e36a2958ce9b1d1d39fe73f8ddaa43b4874208840f1d394876a748eae9d57191cb144e9b9d46195470b4e7f9b9a19546f34e459c8a3b02734c40b08223a12730ce810c9637ea722ce210caa3a62707cec11d16192c7024df7ac4a379a6ebc6d90f1a51826b3c6cf0dae4cc268bc5c50c710aaeb0982ab0eee527268ad4a72ba656b2688c42519e133fe10599f099e30824cd34c1b8c925d62591cd3308a23a0a306cdcf046a3752155c2ab0c1a082cb0987290d9e1b643638645065e1a94cf88c0b2c921064212966319e2306ca568b23197237d47328e691cc2013c67f92f70eb2684c1d68e0f1baa07946b34cffac9233c46fa8c1b10c20ec46ea966719f206dc6034cf18d9e1b1c1d083a50eb12c8e15596492c261b6460d94ad16451836155860d2c26683c675c6cf0d8e0e841d2875499730d7c9b64c1b8db21b1c9584c0b8c8a082cba24b2fabd20f82595cd311cba113c7324b279a4a373c11b8dca96274ffc3e74a41a94e25344d4923c947b5a1c3bf878d06360c640a08a3c8557584c1558b1314812c8ecff8c9296271dfc3c6863b07360c62520c2ab16265a1cb09877f0f1a064c5208319147a0eacb354a4185562c4c1c8966a947b1b3c36386450eb21d5421180fd03fe562435242ab8c1a0aac51e923d135625e4a538bb6947b584c5938a3d055608c4589860d0efe1e343228d1116562cbcbe894a71c0637c46f78dcb12b21c4409d80e724b20d9464995ad06ea0c641de930703fe21741fe86a4947b1dfc3c6838f0c760c62388c1ef03e637ba31dc6450c921c42155cb2706ca63bc3ce8b270c1a584c3bf878d0c8a19241558375063218ec1de8711858e0aec0f0463b86da302c376864518260d5c3c5877710ba4e4460c89ab13521eac4bc895d0f9a19342a49a1c85572c9c1b682aa88930e4cb9c99a685571e743fc8b2706ae1834b0986d70c761b1c3228c0b18262f9437682ab147a2f5c38894a1042a23dcc39897912f6167c32683cf089264345f84a3d8efe1e34322838105760c6473f83bd03fe217435242ab948228f458996130e520ff4591826707020aec6eb8df71c8a38b407381ef02760aaa593cb132cd52c8e6058c1b17ae2f9458ac6ed2e812c4e30696130efe1b3c3c686c72cda4a74b1a83191ca61d541c998588c1b584c3bb866b300a1832588c1d30419239674986011d1d1a0e324804304024ccc0dd46738c8a191c29883fa8ce337b43258e128c1b2edc472866b2c261914338860d0d0634543bf878d058e0aec33992d7344e58e2341c8e50c1a345c33796130efe1e343228649058e0aec16181bb25ae5ae418c837b071e67e4648467385060514b43877f0d9e1e3436382c705764ca496b842106320e743a9460d8c8a19c447296871a2e19acb09877f0d9e1e2c3c686c70c92191c3bb87570eaa127c4308eab0a9218342cf943b135a21cc339866f175218142ea99cb2c1e5f6a339c645177d19c6589866f164918363c587770c1a0114285460d8a9219ac36396130d9e1d5c24f96870d0602b4588866f0ce619c45918b27175233c4a1d8e4f1c6e26b44399a2d0c192c4624f86ed0dae1e2c3228cff2c8650ec4d589ad123a21cc30285d50b2a33acc7b84b919711a0e2a4866b0d8e584c3678757093e1e6cb4386d70c8a591c23b8e9b243a19bc341868516222c5467f964327a2393c69d8e37135a038c43999250c1948763cd86451a2a2c8c5938ba90ce619c49e885a7135a393c69d8e3710e6038c90e860cac8f584cb4387290c8a0f3cb238d1516462c9c5d486730ce233c47278d3b1b0a38dc07188f0ac8f1e6c37686450cde1a0c3428b11162a590ca1d8e4f1a76361471b89ab01c604dc4bc9361046e1942755d6130cd61b1c367875510c21d5cb4386471a16011420d83e108c21194755866f2c8e590e322930f34493aae3228d1516462c9c5d486730ce23aac678c5a3261e33c2755ce4f1a763aac71b813f01c64a8a74dd7df1981342e3c587770a11239668b88e51a16590c33586c72c261b3c3aa86d90c8a192419583a5037a0974b5c835f1d355ae660c866f1825342e33596130eee60144728d170c8a342c68787ab0f2a19ac36396130d9e1d543ab83230f161b64324877706560cb41d281bd295a09746468c0b06b648f46fa8e29135208dc4ae8d310fa25ae42a4850891cb0c8c68b96130c8a0a74b2183af07420b0ccf988e518160d7c73b48e5af1219bc5b488e518255e2660c8c9111cb0d7c47256438cd6584c3bb9804a8c351841a94d17ac261ddc3358d110c8a345c33798051a310a0e3bf878d0c8a192418d82832a255896b218dcaac2719143bb8bc52c4a584c335978912d2214cbc78d10ac27688432496131ca6684491981bf1c060bb41b88e72b4236884b098e532c4a1dfc3c69a1106324a7470197d105da0db47395a11ac2668441c98ec0b4236884b098e5330b339cc1778d8aac276884b128bc50efe1e34b1a961306320e04c2c966ab3ff5f4460d83591be961661ab836d06e2306c688985918c9584ed109a112c26191434f96870f161ddccff81ff0fc648842845a21978a0cbcbc486450d3e68841d28ec0b4431914197869f178a5e24d07d64919aa39cabe8cd11036e) (ReplayFast.packedGroup 6 0x237ea3b83b31a810ab61f1841f055a036406e88df28ee384469548df818e39f231dc3031a3d0ab61f180c70f161b6436386490eee38b4156808d012a39f475594771a46059c28382612c7667ea156c0c707c638b46f68647083e0f8422180cb112a223c46f934b016239f4a3b8d2b27fa1d2c39482ad0c76079c69453fd883e191435193fd040a4dee6968d2705e2347a73ec6cf0dae125a716c41f0d9e1b5c70884969bdb099cd098ded1c2e09bc1398e33073639f26f6c41f1bda3846322962c9bdb38b41339a131c1209c470883971c1635c417896351bd938b6137827326f61d3c7169647072e3892b23c647083e0f8436c86491ae60bc4ca0999f1bdd59162019722a6f7107c32286a327fa4dec1028e251bde0bc46b956438c8e377420d947707c23494221971cac5b1d3c9bd548387c6031c36786d729055856323841f2c27173c1f055718f16191c3bb9a0707c1544e75580450d9e1b5c3c5878d0c8a015c93c93af093214e408b53498a2e4d22a3bc647083655c297bc79b0dda6342935cea71d7a17dc7584e89ac2a3a2428985151b413a26748851b1b493a160a094bc914f014c08688a69d071f8c34f4e69811a549a72ed519015d35f636b86cf09312fa620b867284ab09546be4be797de2f9c5f44e479aae2ea2717c84b0ae9384e02894769bf304bc083964a9bb322949b64dbb8ea2555246bc27111ad367e21085749aaf1914b224d338e961a7a1fdc6450c8e66b212ac25507f6391c0f981ef1c5e59b46fc425584aa0fec72382f11bf24a74a89425587f6391c12a8e68914f19243238041332d09564538e831bb2367c12a8d5707f659b471780491c8e04dc01d8649253a58d40df8e131d1208c4b164255914e3a0c6ec8d9f00a60fec7238137007619247428e2f24d637e4021968b1b760bbc94e9635037e39747098e8904620954b9c8d3326962582935c3fb05e2391a742c3fb1c8e59b47344dd981d603a471796671bb13a060fd828525ad39a61788df89b3f0ff420684012c8e3a124b0c08f01c602ba453c8a71b760fec7238961026e00ec3bf878b0f1a1e14324877705e20bbc6fc8e5d008659b4b1a8025037e4a7412a8e2f1d1208c47098d3301c60134b37888710f65bdc7348e8109064eda453c8a71b3e3762453c3fb114e039c0708e2f1a663a2eb36816b2cd5229e1fd8e47026e229c0c349618c8a078c0fb81f31d1238bc3a784230d45229e1fd8e47117222ec46e82f11bf20fec723966d1c5e07cc09b803b0c9258d40df929d1d1208c470996f705523a0413784831aad1a0e4cb87cc87f7191445397411c5e1a0c6ec81352c2622e41fd8e8924d63a2a454c6ef12c10feeba08e2f03ea1a0c6ec80e7026a5ae401d88a910f639a41fd4e7b83ea5bda341c6831b3f1e2c3bb92f696470a1ca01468396463764341934b1b76367c6998e7b075a38ba73dc0e32e8a59ba6cfcd9f2c860bccbc44d9f9bb22c8e6dd868311365b72453c03b114e384c02696632e8238bc0f38b231bb204d473d826704de355cb3b978f1646229c70997411c5e079c0268d9f007634ccba29902af1f5d0471788a71c2600ec02686832cc6079c5918dd9026a39ec1378d5700a2099c44d86490c8e500c0508075006a0404b3a4e7b9d0639ec6cf93ee9cf739ec7454b23ae8238bc341966326961e2c3bb8b231a663a1e0b9850a964702b4ba2966f016a36ec59181691d0d5d163248231046e54246fc42518dae1b1c128817708de5412ba0d6491bf20bcc1d08e5cacc73a0c32480eb01ca03a47178d331bb205c49a28e5d05e637e2453cd9f1d0607f496b88a701d6037c71782851aad367e1fe9662914f229c1828d9f025a5ae4c8048a783fa4b5c13397451156224c4538e2f050a03346ab48a783da5e22341c8a72e8a1a0a97bc1690a150fee6cf86450c8e0ff4b3192f72c763a242028e8107f6143c4c9563b84161fa4cf852f787fa1dfc3c687850c8a1ddc74284032c764bdab31c6451d061034b308e850fd25b8a73dc6450e521cbc74487e50d3d1a0e70988c32e820c0434196631d1207ac73d978f038d39ee73d8e8b04da0ebc717567b81d20622b31c6cf1d161b5c32287e524d65b8cab5c41909251a0e1808e7b11861e2c3c687850c8a191c3418063026a04e46ec8e852a725aac74080292ad65584744556baa3e19546ab81cd01de55aa341c3011cf6230c01d967b0d063a24b31978f83425e26b248df8acc7560c0e58d570caa123c74046838d060c0473d8143009a230c10596491bf20684ac181c71aae099c13680d51c5e006c04c96f31a660ff4b318876acf7079c0f58e2f2cf63a22341c14300a61914040978903ca079c0f58df91c5e3a2434193fcaf13035c04083011cf60134461864510ee39a474496e32c921fa46fc8e8503421034ac18e8301e6355aba0c8a72e815d161829741acca367ab9cc04d03d621dab5cc04d0096384c1828d9eacf7191474587e52cf5599e1d98e8aacc7039406c8e831aae014492f4e6987fa39a420296478ce63a02b21c1711cb958e6104874d0d454bde9dc8e80947b036c0738d4e8c771b3c363863b147a684c3aa4a3d947a1b1c4bb92f703fe67c251ec2bb10ba0cbc1c083bd076e0dc451e56298cde19b45e0561381ce061aac4c6cf0db2014402a829aa9d31ccc96299a0a93b1dfc32287773406))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc443889b2cea0bc40068dff2a3a02ba758c2ad04aa302475596592ca63ab4070803915ea487402286031c9607dc758915f1d1e013c43b889b0d9e1b5c1818da300a65a2c24b515f855a095432292790a721afc6d14eb1855a09546048eab1d5a038405696891c5a3a3c24795129c5b0414bb84e15801e071a4e3c20b24410bfe36786d90c8a19240fe81e124f60bfc07f941e938b145c2aa467b808e271c337867b138a01a24e3c0470c8a2bc44e3868500d1257e3cf895e9bc7103425693370aa9377e07380e11a553686027804d1c292bd609e813b1c9928cebe29694922b03a4b4248df807600f46b7468f9d5e5a4c74b42ad84aa237c3478915055a28cc57a4d558826457a57acc0901de014402286d90c9210740a4957101120eac1d983b125da06fc57a8b1101a92cbe6d584051b412bd604c80a1030128ce34788df04aa13ec324817522be021c1d881bd2cd50ab634788df055a35141d583b11aaa0bbc6a8491584aa0ab446f868f122a38b420f8a331aa2191c1f086d70d8e191427d87e31a8a1a7c3a5847502e20bbc6aa491591be095420f894f0c8e0f8434786cf0dae1b64363805101de2bd459784fb029211d4910809903fe245406a4b2f9c5a095257ac8df04aa1e2c32287771d561d2c34f87e30a0d24561cf82928d1f237c15682551a921a3c48a8a338fca302a4a7c6452c71245612a88df055a35246b68dd10d1e0bc4b1a8dca8d1f253c34789151d561e2c3bb85073222585a48ac41b28ee3aac4a78dcb0f161ddc59389150a0d1a3e6f38ddd081e35b43478d2501ca28cc57a813702723744c888dde95eb253c6e58e811b9a01346f381f1007a011443b889b15ea548c6d84af59d02373402886490c8e0284b4580351b260404c7d4a339bba1a3c69280e51ada379c207894f1b9607c401e8051008a1b3c36c86c72d061d5c593825f14662bd4b4588951b252bd65198d251ada36c4b37888702f621ec27d967e8d1f35b46ee8051008a1b3c36386490c8e03b404c803502022bd40958137025a04e46e88d931bbe107427d99110fce0f846f18dcf2d061d5c34785ef0be615d42968de495eb37744a78af501d6373c1d79616960b0bcc6ea4af59bce253c6e581f11bba103c57a80510c8e19240228099006a040443e8d6c95eb1e2c3238777009e012c6ed8d93082619cc597494f9bce014402286cf0dae1b1c32286490c8e3ac46ee840f2c9237440fb92bb1ada59b4ab8803b026e373cb41875708ea03ac0768099006a04049d48ddf129e1f2443e8b052c522bd24a7c41d1bba373c07596831bce103c022864524d6157c2b892790112376c0fc804f1cfe253a9d4cdd11bce1dfc3bb85490f961fc493552bb9bce59246e88eb10efe1ddc27d8ddf0fe21f2cb36926b8d9e1b1cb41875717813ade02880450dae1b1c323841d09f6052c1f09a1b08e93ac6b2486492a3a37440fb84831bb61014027864708360f8422194771a4a35b4b3681371b9e038c7034c098f161ddc28348df855a237c6f449159ada191c1f084431a4a011448a889f111202d40718dcf05e264446e849159ada01441818d932d1605ea347c4431bba379c20786d70c8a03ac0fa84b51246227448a8119060604ac09b8d930112374433981fd040639fc6e58d0519f61a3c0db9501181137b6d058ec091bf09540228ded083a237c75880fd1d6e1dfc3bb87ed24c201446b24eb79d6251dc27d80450efe1e2c324964d1aca120c24380510a8e5a2c0c0836d074606fcd0a4eb191be107427d9571008a1b3c36b86c70c8a11d47588eb70c32156cbe34eb78d9e1b5c3c5878d0c92191caa48d6500a2026401a8165022e19cc29684929d631b1c27d95710dae11d407a841d008a1dfc36786450eee157c3f69279092e014493048df89f655c420e80450d9e1b5c3c586d90d8e191475888df08ea15ac2af80f524f2125c028809901aa62d493299129d6358ec27d9571083a191425c86a31cab0814d0a4ded84aa37b4716c41f22bd37b66f68d651c5a066c2478eb702d205cc74c8ea71d623b046a08dc91b1a013c07281052d9a07dc0fa8e55075a38f275bc6c70d9e1d4c9d48eb11d4e3b0475b85fd1c8d457e3c586470eee537c1f04e2d83361b1c367875327523b049358e469bdb09543c587771d56141a46fc6cf0d8e191434f8cf10eb118ee0f3823904de5702156c2550c8e0ab431d8ddb08260f8422188df28ee5c7469248df8c8e104c1f0864524f2031c36786d70f161ddc24c962f0a72364caf484431a4a551444398cf1ad918ee12a86470c76106ca3b83e10886237cb8e8d3491bf191c20d83e128ee3aac06380450c8a49e424084b70972237c02b877f0f161e343c287770a0e19cc9db48df8efe1e2c363877702ce208c28386730abe457c43188df011a350246fcdad1b1a5c546a0463b84aa031c36786d7092e1b3c36b878b0c8e1ddc209849907c258bca6f42ad84aa520cb2182ad0c761b5c1f186cf257518ee323841b07c2110cb8e841b28ee01240228d3f080a237c69580dd03ea18ec6f693411a3e059c1958d3105de34b26f6d4771a42347c44ac12d320118ee06e841b28ee011469188951a4253b4448889d0c752256691809503ea037420280fd0092031c029934102824ebc0808d1f10fa04dc696927b040634a4693826f0342032c0e488c71129) (ReplayFast.packedGroup 6 0x2c8eb6e94cf2e6d2bd612a800509f611acbf382ac929f0ab42fa88e504aa001427d95710dae11ac221841d0d9e358469e9545110e127444e8673060636a2481c8e504aa001420e86c709f655c436b846b08ea384407f82ad008a58bcb6c89031a3a358c6ac8d47080a1afc0fb81eb1aa25c1c6a6490391ca095400284fb2ae211ac221971d060e3482472c6c704aa001427d95710dae11ac23a8443055a361468f85f51b0e121c44bd71d1a8911ae12a800509f60ab4a3b889708d636143008d8088d7225c235816b04aa001427d82ad120623943008d5f1b865b7444c93532ec92396156825528ee240c48a8135112e11ac0b58649268a001427d841d1d3e37f46ad8dbf0bea01247508ea72c5e253c4728ea303e210149354903855a04d444b846b02d603dc12a9477000a13ec20e80450f161e3402880991d024b2c0808117028a19cc0448da111ca078c104890310fa10042028ea292070ab412a8005322219249a2947701d2237e46f8dfc912f19249a2825528ee0014156889701d224546c08dfd3222237e1788e4a912f11ac0b5825528ee001427d957108860ab44818d811ad6237c6a2889729d9237e324934504aa00144818d6f28ee3604235816b11be13ecab88443083a0ab4022878b0f1a014404c8e8132224b2c6b88d75022e01340f2813b0ce635fc20095729207095415680451206014404c92cb02025a62481c46b02d60ab44818ae71b220954002841d28ee1b3c36b8673092d2b9e082969892075cd4156446b81ee0954a3b8005083a011436786d708d6644475c932a88d719249a2966a80d310049824063913622dc0c5400598120954b0a8af5000a018cb24806880c7001457a825518123aac90e82ad0c92191c03181f503e2240c23583e1082624d41828ae7268a38cc6cc8e310c06145cab14ae79ade37f46ca8dfb0c06040c9a449358c92595c9a28e8c9207001457a8903000a018c0f88af503c607d456e805f060a24d256ed6491bdd24d6322864903c2099c74096491ade349c6ca8d4b2a2e493cb324903ac923a32031c00515ea09546048eab055a59646c5964900c519ee0788b2280c7018c02f82ad1d1a0c14b7f8daa80d33abc0f88dfe800b00146aa8e9100d20ab412a8c091d563a740748eaf2cf2360c01d96f7120501a6002825518123aac90e82ad0c8a3ab449a8d3900d249e429c8da50d7e594a034caf5126a19ec0028d39055a09546048eab1d3a03a490e83eb1d2201a4221825518123aac15696792ca621dc9a580b1001a21f2034c2ad04aa30247558e9d01d2191c1f080852cf2594c03486bf24d6246c43e8da52d120054a5e850f2e5d24d6156825518123aac0028e9d01d22bd490e864708d659e4b2983e108260fac935816d2d11001657a825518123aac1568185000a58ac301893501ce0ebc7194935855a00143018af504aa3024755921d1aaa0fac09e8935007621dc034889b123636dc935968915ba05b469b4add9d1e59d435f80151b460fa418292b0950f68140584935855a001412a8c091d56594a002caf504aa3024755921d1aaa0fac156813d000a110c49a8a870cf64d92543cc0904aa3aac90e8d55000a110c49a864707c201cc57a82ad008a05dc2e285d11bae5b5c6bc8a8715ce29a61ad8a68950f0facd0c493584aa3aac15680e901ce2454b2f8e330d1f59dc1599504800b302412a8eab243a2bd43478d550009240e45c8191055919ee01d80391a3d0fae6d083052c7d0016156813d04aa3aac02283eb126a36dc2568923124e22749ab85590cf600146bf803b2dba01a46de80492c7e5a2c6ac400592065bdc00283e70cde2b742e08a869b6f143c156813d04aa3aac747804f0a2e368c0a194bd1b7e49ac6c0493584aa3aac156864901d2039cb2f8e33268a05dc6c08dfd05e639921f5c13d0aaa24bc488893501d2039c48a8e8f1c660fac7408e9a926b155449a8de32d3a3a3a6aacd5504a91a3e156813d04aa302475586450c8e3a8cb2c80e90d1e104c93c83e10a1e110c6f1468f855a04f412a8c091d5659643478d3f1d4603a490e8e97009e00e49b2468f9d2e013c156825518123aac75180e92cb204f490e8d8b00761a3a57ac25518123aac90e82ad0c8e2bd48af8eb11b6e3abc7518d3f2cb203a42358d8b07c200ec2098e97009e1a3e95088770d1e226c45396dd1b8d36de12a8c0922be3ac41568af51d5648743238dc11c9a392c6968d750c0603a4235803b07c2104c724804f254221dc28b889b1b365b744538db69b83302412a915f1d621dfc3bb87f1055a2bd4755921d0b8a4aec9b58e9d1b0634e4074816d10fa04146e0536b8f962ea430196531a6e05dc1778e64a5770954323878b0eee3024a6f83e108263aac3bf87f1055a013c7488e8f0c064aea935c10510f9457e8af81f503ee07c4712966d1be1457e72981f303de38ecb368e029d633ac415680e104aa3024755921d22be5b5c6c5515f84aa3024755915f1d620ab4070803915ea4874935936b1c91457e758877f0eee1fc4604915f2576360a99bc04f1afd457e75882ad0efe1ddc3f88af504aa3024755921d24d6457c95dc7cb0b8a2ea28afd15f1d2149ae32384132c253ac61568af504aa3024755921d0c8a3ab4b2c96531d6239340fb915f1d2249e429c86bf1b49457e0fb82ad01c200e4324804f2dee)) (q (ReplayFast.packedGroup 6 0x13ecab886d708ea249c49a84b511bf248c027840111bd24d6235800504aa1b3c36c86450c92078cb2b8eb72f72078246fc2ad031e04d493588951b8e229c6d544b5924e237c200804f000a052c363846b039222f412a84fb2ae21b5c23a82ad031e04d4221841d008a030493d893524d6225425a8db5114e366246fc92711be00140a586cf0d8e11ac0e48757117a095427d95710dae11d4156818f026a110c20e80450c8a248c060927b1c8e595425a855b24f238c2491c18f04aa001427d841d055a3ad474b962f0ce6306a25ac03b081e1cbc25a8923113a5b52493c8df000a052c36786c708d607243ab825509f655c436b8475083a01143228e331d4607d4060927b1c2e013449384051d1e49e42ad8e46924f0ab412a800509f622f436395710dae11d40c7813524d622546df88a71b45237e00287e71d4e191412a80050abe49e436384fb0fce15ac0a586cf08d607243ab95710dae11d420e80451bda33ec060927b1c890726002825503921fa460541c9917a0954002841d0c8a072434f86a30abe078c102927911be0ab40c796d70802249a46fc8df031d07262358255000a107436786c70c8a1ca43ac87e30d4a01c40e44927831e37ec1788e48920722f415688e5831e04d40c848bd88d60ab407480e71c650726156818f026a11ac12a800509f655c422181c91172248c2558e33112f039c0c841c98d8e095400284fb2ae21b5c23a82ad031e04d402286cf113a0a540e48496852b22743638255000a13ecab886d708ea0ab40c78135008a1b3cb1784990393026497f92ca831f11ac12a800509f655c4221841d055a19146c28d7301ce072493c962f0ce6157c6c38d690bea04bc14a869f0e5212e46c0818f1b5e12aa14ac255000a19140e492790abe156c15684fb1b0a58bc6c385f5175211acab886cf0d8e362cbfb8d568393095400284fb2ae2110c156846b1ae6039c6bf81c91b0210046c28601052a12d449388bd03150a5623580051ae61914394872f1b1a3a0c6c541c9855a11ac12a80051ae6039c27d957108861924a3b8d1f0392362cb1d8d7502760a540c888b7269602d41188237333e35ba14ac255000a0ab427d94771a3e58ec6ba813b052a35146c285f5090e361a14ac2ad08d609540028d7301ce13ecab8844326ba55120e4c255000a51dc68f82ad09f611ac6b980e72ae2110c20e8045052a35d40a582ff039235c4079970b1a890a56202846b04aa00146b981f528ee347c01c82ad09f6013c0738d852ae2110c09d96f726ca221c2fa95451b0e121c6a241c9880a11ac12a80051ae607d4a3b8d1f055a13ec02780e72ae2110c0c28045029607246a28051265a080c6b782371c0e05ec097968b1ad1072612a8005083a052c022927b1ae2195468f84fb08d635ccab884430d9e1b6432280c72a8a09bc14a888714aa231404481c9040606846b7446b84aa001427d9571083a011436b86c708d611d407f8e111206362c44b8d7f11ca07dc0f58d752e0e35c244bc46b04aa00144818d1f0d8e13ecab886d708ea110c241889691cb0ab44818255000a253c6ba813b08d6347c0708039083a1b1c27d95710dae11d47088d8b11ca013cc5b494f855a11ac12a80051206347c0708039083a1b1c27d95710dae11d47088d8b01fe110c022991126563514029804700ae55146b48d7f110e04bcaa1490384aa001423582ad1206038406d8d1d322259b469682f11a4d240e4a789030559253e47286c704aa001427d95710dae11ac23a86451aa22c8c4a78d3515eb49e425c84b70abe391a4a7cd5116462bd41568135129e0954002841d0d8e13ecab886d708d611d47088443008a34e4aa280b10116001c006887d1aaa31cc59780530ce64b2c0868dbc965f2cbc2418d469aab00146aa8d592c5e35826aac483090e3a526a8c94f04aa001420e86c709f655c436b846b08ea384422182ad008a34fc69c95451b8e358c02884872d16306e75d8c731b552c8e02782ad026a1b1c12a800509f655c436b846b08ea03fc221841d008a101457a889510fa00340588d212cda014c693932b05e234b257ac6c704aa001427d95710dae11ac23a80ff083a01140fb81f103d62bd469697071a512bd612a8005083a1b1c27d95710dae11ac23a8e1108860ab4aa2948d0462306c7468e811a95253e12a8005083a1b1c27d95710dae11ac23a8e1108860ab46c28d3b1d6a2bd409a80e11d26013c202894f2a8a02c4a468d5f001a08c4740887d18363a324a7c255000a13ec23582ad1a7603846c28903826a4a64472c46b04aa001427d957108860ab447289031a76038457a8e93129e2c8c6e14af584aa001427d846b1a761b1cab886d708ea110c241971d1abd253e1568255000a13ec23589031a76038420e86c72ae21b5c23a8e111d6a239409a803b088610144a78d5f2a8a221c9a5889d2dee5ce418181f71c32369c1828e4e929f095400284fb083a1b1cab886d708d611d470889031d6a34ec47282ad008a0144740968b1c3258646d3490384aa001420e86c709f655c436b846b08ea38441568185008a17d4481805109063a04b368e8d129e121cb458ebb1d2a1014998494f84aa001420e86c709f655c436b846b08ea38444818e812cda3a3424182ad0bea239409a84871d76371469e8e9501c210147164903929e240c57a4d3981c2) (q (ReplayFast.packedGroup 6 0x142269ed26500ee011403d87a5108e498c69dc7810f7e34e62ba85089a6f0eac0c04d358946637a699d8db0ae934b685282f3218d34a63c7850a9a43011468ec7730f02142a35fc1f108161afa685c70304bd33ee1b6895699a719ac33e8cb9aa822bba60dc7952bb1302e0cd8182965f023406c8e5d2a2d2c8e2e2806a960b2ab42ee8ac492eb29ec2ee8a7e919718f44ba88cb2749172e2e5885927c52b7654185d914fd275ea53835925b1255e15997ac926b24d44a7c5d527d124d656e85d52f56253c044838113d224d4b8085d913e2255c4eb822725ea56e40b78af5808a156c2824957a5d227f450887c7008a5a842ad84e3141214f41f189f733120d6c4ab939095bb1754bd5894f011227a449a97010bb24fe44f84a8786e608743809672929f1754bd5894f2e01295602a80510dbe1b4c14d494f80ae014402985d524b610ec4a78a3d8f8e5b0a4a7c9e50bba27b249ad701124f27a42ee89e0924703c4c0949198826566248ac0390092593a481c26f0551237e397840f27dd22f606f9520914f07ec1cd83168ce70b7408b446b8f824efa143c2f1201d0a0e33e870b0dda1ea497c89b90a6e53fc4bc95ca831f063c00283cf0f161ddc65c818f02461e2c3c68649022e0a0c1438d6d1a9203746e793451b960ac40bb8b04856300141e7878b0eee142a143c78b031e00141e787771d0d0a0e02086490c8e384a0c7c18f01ca0a0c75380e50246377407183b31c650a0e0028283031e038c06c8d4f090638c41e08d9900c2121c71c851b07ca244c44d83031ae50a0e14383ad05050a1e0c780e301b2048c6a48dcf090e120c09182ad1d0239fc6f38ddb1b2600141e7877f0f1619146f285470a36334cb369624831f063c69a8d2100ba0a1c287952b1a3d0a1e00283cf0efe1e2c3c687850c8a1ddc9dc84170a11063e6908d1f0206063c28d8005078211aa0c7c18f1a6e03ac69581231a4a0eb41d38251acda59aa0c7cd3d031e121c68e418f9a3e00141e08d2100c2037c06e8d371a560ab469f818f0c9659b4693418f800a0f5448788a30605048e03080e101b6063c091965f1a3a0ab47408d3f1a52120c69a865504a2348400284831a6a0f042438d1f1a7a146caaf899284a30384091818f2cbe0ab469f80db1a3a3a0469484831a6a195414380512d160942143c0050c8a010c577864b1a4d09460708123031e036c68e8e811a52597c1568d3f090634d432a80050c8a5f8cd048d270c962eba091c0e90c92063c9a281231bfa245400283cf04a239941798d808247001406d8123056235641e0818f055a358c32493451a96192c020806101ae0a1c02986710842051404483d503f624146a689112d9519c600283cf1a150a1e06d8d59000a063c1568d630c961dfc3c58d47050e10846ae85430a2e2e22143c0db1a8e00141e0818f055a358c3258061050e357428b9756850f036c002818f00be035c1438d4d2d96195448c88c72a350a1e02a828688d7017403097508563063c06d812301ae1dfc3c583fb082a1204158846b0a82187caa987511ac911ae0028415079e1e2c3bb86730a110ac602b8005079e1e2c3bb82b10ce6140a158c0410efe1e2c2a08287a6560a0a091c1230eee05b400283cf0f16142a091c18f055a048c6c58649268a380c1799623074239ca091c649031e4d14156809900a201049658487090611ac3c687770efe1e2cbed8e8100be035c00283cf0d9e229c14388450556035413381230ce23984b6586552ad1048e241848700a2010404c92cb0efe1e2c5cb85dd0bb22e245d1853d024612dc99682b12a090a1e14380d4914f1e2c3c6811688d7063c74080050c8a386c7008e951d76192c32a8bae855b108c70842558bea062a0c7c0e701d2035c3c5878d147a377c719805101320104965818f02360954ba68e3684ab039c6ef8a3d01d238cc06b818f00a2010404c92cb020209542438e3884ab17d40c588b5114a5904287851b07f638c20c7cd731b32229c6da818f00c65b720c7cd99090e38e44538db500a2010404c92cb1ae6001436c86c70bf217d471a8e371c7a10840a2867308ce237cb7a8e312a0a38ec0bb928d1c125b74b658917113d001612a82ad08d600146ef947711790016156818f026a00140c348e583ea07dc0f88add1c49237e3228926839319146994005916e0954002818f055a226cb6e81c909f655c422182950606237ca3b88e5114e368c3008da691cb072412a800509f60ab46df86011b85237e0e48255000a13ec1568d3b1a4634842fa96d91a790726156818f026a00ec2358255000a13ecab88443039251dc6ef88df1206239445b88b9052a34ac73d8d3491cb0ab412a81c928ee11ac6ef88e49207237c0e48255000a13ecab8864515e9237e1568255039251dc2358ddf031e04d448188df12465c12493c74b1d05248e1568255000a13ec2358ddf031e55c422182951a5a0bc4b1a8d2691bf0ab412a800509f60724a3b846b1bbe063c09a95710886237a481c2ad04aa001427d81c928ee11ac6ef818f026a55c4221963b11bf34fc25ad705052b4d2c44d8a86839311ac12a800509f655c436b86c708ea22f40e484b5052a3a8c71d88df03e6394a14ac4b508d60a5449181f703ea389214ac40f080a240c74788b900ae0a52491c8bd031e5b5c15644b58d8e072445e8255000a) (ReplayFast.packedGroup 6 0x2ad2549c66b0b9a288c2c5995b15252b9602284e30ab61422549cafb0cfa2c5a514c5cd15264cd45148cd30b16288c549933514760aec2e68861023601e403d85a5287e1304513875b286a1a922d8c04509ca16c42854a938b9a2a4c67d8a29a48228a2549c07900f61aa45018a9319f628b2549c5cd008a334c08d858b144629cc543c5490b8a1412539c67d0e161bbc3cb87a9008265e4ae698630bba26744cb897310e21cc4c4a844f157a156c7984a23b25e173242ac5dd2785162e2e685c515ee173457a8ab90236334c02080450c7a1bbc5118b1f0f4a21546a5850b17822b4426b870b08562f7c2ee9379136a4b442c58a87029e28d40c0821306d629ca511c11b0b9a2bd455c8cd30f364904c8f8ad093fb10ac2d294108237173402080450236357454c411b8b9a046c469cd5f1511046e2e68041008a35743cb863d19a61ea437b85490ab6046c4ca89a32b9a2a4c99a8855144648f454f411b94f6334c3fd92251252490453f897509b24c0c416931110fe046c1ba8a8f059a530237bc797008a14142cf85b10b8629fc54f943f0dda203c53d89ab09c625ac28494350bc21dcc547998b0a791736022807900f6173457286f711a619ac35486a5266a288c4fe8a9f160e14142cf8da4960f01dc03d8d7e93fb173437b807900f62b9446986a9266a288c3358a83160e1e5c66987a9008a1e946a58d4f14fe2b742cf89fd0a1215246c387cc93fb1ea426b84e3285229ec4ca931c91a7173437b8a8315ca2c1c3cb8cd30f5201dc03a804500f201ec49a9541151e19bc98889b713fa257454f87cd263a1e942a488d314f51bde37b8b130cd62b94583866f1b2201dc022807b0a0a34f42ba94ab159136465838ae5162619bc33586f72a8216e45644d3f8082011479c91ef089e4822589cb130dee334c58387a915ca01dc03a807900f624d46c88d3f266a3664988882d06ea27a42728d4b1a7a167c6d18b0b145e36960db99089b4701dc00e804500f64ba42ba85090ef604a4a604d999b32360c5144d9993fa352c6c18a3a9a7f01e403b807500f624d46698b070f522b943548acd2a82352c5dc8b1713fa4c42589c6f71a7e2b024fec797008a26dc4da895d10e21f34a1d85490b3e141237bc9f113fa0dd41be86f693fb2c4c5728b070f2e334c3d4804500f201ec4fe866b0d4a361c3e687cf0a920c8c6cc97bb0a11366666987a90f1e5dd26c3cae52a1e26726bfd2e90ae927f65898cd315ca2c1c2ec8d9113fa35fcc47894313764c44aa08d869aff334c57284d92a8235fc6c193111b0f361c5dc4d83aa1e26e26bfcb0715ca19bc6c38d828def2c4c6698ae5160e17646c889fd08561ea441689b9136a25e496893df0dee529c335866f2a82361a37bc07900f61aa45388ab50dee35fa6cad2f505b24ba40ef87c50a19361e03c807b0d4a62245854b1399a62b9458385d91b2227f46c39335162628ea6c3cd8714613646377870b0cfa128cac5985e9b0f2a1c58b49fd95ca334c2ec8b070f2e4b0498893cb13c24ba44fe4b0795ca17346698ba915322c4c58f85a70f3650ec4d192251a7e2b442ec93cb26222ae49748b069b0b1da497c4ae595ee2b9456f4cb989465742572ccb90b9a334c03c807b1512361457286a51b0e646457d4d878f2a517c4d4895d263a4ba45564d859512209403a807900f61aa457984d50e161ba425192090e62218c4bf8d4b244a2b146a6c5d930bd32e63358ae595be2bdc2e68a8915ca2bec589c7a51a992b96a2f89a3244a01dc03a807900f624d46699311197117366698825008201142e68ae52fde218a572ccd30b9a2c4c3358d6315ca2bec33e8d85162d2b966698b131ac619ac6c38adf0cfa36145724d8799a635ac5894d858df625da6b5cd630cd6010402297ef1ad635c42d1943f1b062ab457994ab0cea2bba6c1c66b0cfa19bc55a8d7fa9562ee26b8cacd0cfa2b126b5c5b51a79358e33585cd00ee0104022807b17522bdc58f879b2fde58a458394ab157215d49f685050b6a2b42589c041008a5fbc5894d6186be14da589c07900f61aa42e68077008a2c4c5d48b1f0b9e141490a85750b46490c5684b13808601e403d86a9228640e42e68cd30f52358458b8af30dda2c4a6b0c043228640e42e68cd300ee01d4022807900f6358457d85cf0a0a152449a99789ac3334c3d486e716271e5417982f11625357e02080451abb1704cea4d4f80ee011403d8d4e8b9b01dc020804500f61e942e693c50a0a142c23884e30c5215d26a7c5052b3e142a6a6c077008a01ec6a784e31a99353e0228d4e9aab3554899913f089e185489c4d55808601142298451226a18548984d518082010c0228f071e063c2422686151e09352e27280450f4a354269fc5b91a7b01dc022807b317e141269dc63d26b1334e6698a189a6708e48874cd3a4ca28249328d3f1a76355427189e113e2152c27289e9008a34cc282859f1a7a657c5088a031a961e54ca88cd32bb135560228d330a0a167c69f92651a7627c428487930f4a27dc50886ed101e26a44ae98db13c2152c3d695cd1aa934ce9328d3f00ee01ec6994d3b80ee011403d87731a75356e2a587ad0fa1355e99a8af29aab657c5014d518b6e142a6a7c5d10a1535362ba85d10a09352e37686e715e5351e37388149a7f0114428996127ae1dcc3c08d210c1e)))) (q (q (ReplayFast.packedGroup 6 0x26e44da897310e21cd45148815053a0d5cbd68a51053e28b237bc06b13e116c603583d10e522024412807700ea01e403d85b10886135437b88630d5234fc4ba88d3175125d62d384a324091bde2d880450a0a152403583d10f465a8428584e513d21bdcc948aa91a6a2a9237bc9bb258221ccac78ac08b6301ac02285b115061bdc3d196a10a1629ec2728a7f124f1e749f646f780d616c41e88d4f15321e4c54482831a7a2b722d8c06b07a21c2c3948809104a01dc03a8041008a01e403d8471093e16c42ea93dd13d25a844318d4f0d521e4c37b8d631ad6234e33e8ae08def1b9c02187312072450c4c082f310e266822d8c07b07a21ca40358045008211c428285491012209403b80790b621e8c43185750d52143c37b921723de1204b5d91fa8def01ac1e8807700ea01e403d8d631ad665e457045b1808a0104238849f00d60f443738d4f0a165a8427286f7318e19ac2d846f787a21ca44c0897f10e24894c948acd1552646c55245b1808a142c272806b1a9e5a841e8804108e210c423b87030d8a010c69085050b621bdc3cd866d11a6198424084831e1244fc89a95151ed11bde03a8729023601e4165804315be2b145288a2d0b460a7c88645b180ea0f44394811b00f20b2c02085b10dee2b7c5628a51145a168c14f8f128def0f4402080450f3619b432588d31e52120433045b187a201142d8879b0cda192c469866109021bdc80d48d395c62ac49f68ac88def01148f687e705e246922d8c3d10e162b7c5568ac5145a1ec411d86c280d7010402285c533aa01142e285050a92249c37b85b115ca25d403583d1153265e454446f7924e1e8c46985c109fa2a6437b8a8891a749043d18793124e0f440208043008a141457a8549138666841ab897511a62a64c35923d2c0228d2469d97911a525d6020804533aa25d24e1c3d11352268c4ae922513861ea4ae68b0530bd270e1e8870b15724de4568492787a2249c4e18793334250e41ab859f1525270e49383d10e1601042d889c313fa290ccd0943906ae167c6054a438f2a2c8c56849c38b622b9455289bf8f3a6252493c79d0bde2c8c4df9241135225744d5897307a21b9c3858729023600dc5258ad11386249c6b887a90a1e1ccc39887cd0f9e0a8415184a1027e4a824dfcb230b8a0f4438589fd00f21ca403d86a9101201142828af50a922ae45398aac924f268c91283d115a2249cc2f43d187a2280a42ac7b115d10f463ce8b1715de046c02283d1137e287c528835f247a26ac4bc94a70cd6290c5258855148e5a84a558a593052294a521c0410b7205841b28180937f2c5c4e589f706be08443898aef0ff64e4496989ab12f226fc2259230937f4e444d588cf15de084437981b704810f4657786f307a2290c51089bf14d9290e1ad8eb2937f18f438986f30ff6084491e89ab12f2233c4bd835f036e48c4225824087a32bbc379811b006e26fc50f8a5114862f7c1af923d036e084c16789ab135225e446788e312ba48c4a53823d33060bd417b83d103ee04dcc9e92a297bf046c02287a90f622964b508a46962f0104021836d131d2c4e3d885db2bc52c2e38a97ce960f0884b394b03842a48aa415c35d10552bbe50197f313b52ba62ed882895af0d94a564abd86ee528200fc85d003d2ad61b497ac951f4be4543d2b92871298e225897a94830aec42e934c92af3f2c81286032055216e4dc8973318d1fd638587328b170d941dd411b8236334c0228a872d421e8c2c58abd0f62216c4dc89b512e621c44ab87f515d2290451d821d266a2c5c38586e514c619ac33695411615298e02080430e621ccc251829d1a162a7a520c9b912f2046ca53866b2a822c2c3369805162d255e2c58afa90b701e403b807500f624d408d8cd3262220a4585870b27022c5a2c5ca6310b6162c373804502365a8442d8a4112ae1e744084a6390b6046c02296a10dda29049c8895786ae42ec4ab835b1441290603c807700ea01ec49a8cd31356268c4b9922526222904531870b3252659c5138375043a4c52531c11b270255e45184a4199a628bc558933532522c0a42dc11b0f460114b5087bb00f201dc03a807b126a334c02086f514822b5c9888ab10f6264a43ce923d06be20a458189ab135a1ae4bf78979119e21cc5778a8f2462529c0db93cb0cd6090455a885b089e13945318ae29483046c03c807700ea01ec49a8cd3270255043358a4115af26d4438923c94832904566caf332522ab255ac11b19a61c2c3878acd27022b222e1c5c300d5225602588949527010460547f58236334c02296a10f4601ac3fa85b10b3e17042e1878128762b5c55e8a9f08565044385870f162e2c2c348885a950f64ec08d4a298f364f424f4c9e9155217645524a2390ba1faa4f4c5db0bba2b0242dc7a30ad6216c3f545cd8e161b9caf1458b9aae28b208dc07700ea011403c807b0b9a046c5118a290b162bec0db893513d217146a8850493d3010c02285c51aaa14122c5c5cd0b8a173457a858b248227a22c5ca870f26334c2c5811b312a26ac4bc85a5287e28a42e68aad156a529a543ca2314222a4c2e68a290b16046c543923d152617342d88a29135625e4a538ac4950f334c3ca87a9008a62544d4895d150e1f32549c5cd15ca16c408d858b0cd62a4c55a995b1ae12ad63358cd30b4a50fc556867d32b6) (q (ReplayFast.packedGroup 6 0x22b6a4385ec86f30474456837893131eec3f8497589c61ee451548cd862e525c18d48cb8f46141a41fc4211b751fde203840f23cd1dc63d6854b2b991c063dc87a333bd1bde37e826104b61b540d893328b63128c9ef85d725d62544c4c44478dd6084414f823c85eb0d6410982cf036e1e7c37889ab1352268c4bc88cf11c64964918823d33060bd417b8345081607cc09b926a817b1c0c11180bd04bd111601e94d485d305a40b3810d1d0a57e405090bb2486058a055c22901a602aa113c2270525046e12d8261034a06f203dc01b01124cac10487ec80f3006c07f925f26561fb203bc01b00a64dca03ac01b2f2a0eea022c03f089e101ca0740438d8a1b5413140419ec209bc85a40378f3a0d6cc3b401f8f3a50e200dc2e90086007c00d8b2d163616c453c87d5003e006c1748b1b0236298401b8a3f053e16c453c821500862cb41ad89ab119e4e9457f4037806e0a7437b4037803e006c2d88a7905d22c6c00f8043165a1b9c1ad870115da00dc021801f165a1e7402088170b3e0db46054037803e1c0457680371546046c5308215135625cc021801f165a1b9c3fc811b14c21c3403b80750082011403c807b0e6a1ccc99798190cfa111c2228b2510be3caa01bc041008a12dc01b47018086007c59686e7023629843868041008a564c4d589730e6a127c2518aa3006f10c401b45b1803e0ba400d8b1b00862cb4373879d0236298438687710e022bb43fb8a3f0b622a8c9e884a325591fde021801f165a046c530976915fd1dc600f811b14c20a7414f8ab5147d1c06021801f00362cb408d8a6100ee01d4020804500f201ec3808aa3096e16c42388a3f0b3e0d7c108947b2ece4cba380c01b06ca451c00f82e91636010c59686e70ff2046c530870d00ea01040228079059628fc1af8211247a389c8b48f0f14c626aa342c16f23190076391838306e5006e08d89d10ee2006c342829d053e2ad44e5401b8e46010400e801b0f820e0ccaa9733107e600c3808163074a0ec40bc477185d2280a342c3832e661a14391807700f61f04bd8883f0e020dcc1d283af0aea5eb44f88a0913c2272c2a5835f22dd1c063e0883f003a01dc094831b0ef61e3c4258077008a01ec69c4685808628421b9c7b52bb50dbe3e083890fed0ba6c07801f1431010ecd18042850f45dc78b823b2225010e1b8801f15fe4f9c4298b250f2e215c58d867d0dca046c530870d00f201ec3548043147e0dbc14e83af0e66260c4a6864f00d70a1c8cd82f32001010e08d8075008601e4118829f036e0b2c888401f80d663d40358373003e28d44298771248d007e174801f119601ac1b98701053e06dc5e088530d09232e03a801f023601e4165837300d6010c4658a3510a6444c7f982f1065e459a465c2e9003e01ac1b9870100ea046c03c82cb008606dc889885314111dc61b8806a8e0301d408d80790596010c5798a2d15ee0a7c429911312ea0dc48bb437380d60dcc1b387710e022c1a3b8c77100d60dcc1b38079003e01ec3e486a90f520ba4389811b00ea0b2c46588cd13ed25d6020823b05e63b42466c0430f2e1b9433e91112b7a0bb48ba48cb803e280a3b8c01f140601ac14e836f05d20a7c4e5437380f2007c03d806b0f921aa43d482e900861dc41b9829d053e0dbc5168a210f2e19f41bb85c32ec60bb41778fde86df0dbcbd647718f5201ac00f82e914e2170c1ac98f514610dce03598f5003e0ba408d807500f20b2c1b98a2d330a28821b9c079003e01ec3e486a905d20dcc536837730d10dce021867d036e444201bc70308e5007e0358037003e010442b83730ee208dc1b88f248ee3007c01b88570d0b0dcc021837122590dce0208043277900de01b8357313a01ae0358a10806f01acc8c8afb00d664644e482e9003e084438987fb008200dc02186f1036e4e9446588cd129a48c4a53840b06e61a148898fe11e1a0e841d3911d216204dc0fb98c48d0b01ac4e48041006e010c42e83a507560ea458f910921463bfc342832731890dce214804100860114896910b1e021d443a3844b08e62a7a00fc01f00d664640208043131e28ea00fc06b06e628ec37e8771003e2c7a3b8c06b0082010c3b8898914e91dc63d4835705d2170e167951086e70dcc37c835705d21c4c42b836714420ddc10a82cf1332544447b87a90f5e235451a937f145d0ba608d82e914ae01ac52e989d023601ac1b88a5c85d3046c0358a5d14a20ba40db89c285d32f7c394806b0236297403a80410086011403d897506ae1b2452282e91d9e3f5c7f0844f08a63f647ee862509a90ba608d83570d9229146a58a4b14a21e7c31e804505de0ba4ad08a592d42170c5238771149d25d608d806b12ea29724e1d8f5143d25d608d8041008601141b886c91e02448452284530ba2449a143c2ed050d20763d088531039234e1ad83d08def0db4bd645b18082010c11083632c010f461bb8b0280d701ac4ed85cf0b6101ae37b897500d626aca2f8a2915ed01ae03a807b00d60f44394844309aa010437b84a3101220944ba88631e5e01148f4844b008644f4752870b0b62167c46986e70ff6046c4b9897b0e621cd43258af714a209a463e49758dee0f4438585b10b3e234cc9584a30dce046c02296a1148e1e74a1c89ab134625cc92c8735157a0a7c5339147144d234e25186e70236) (ReplayFast.packedGroup 6 0x58241af911f036e2eba1b5c7b10f5e2e2a0d9c7a90f621ebc5dd82d90f4e0dd49ad81b30f422e2c1b58ac08367209c3d487af17761d9c3fd8987228e2ef459f81b3177221745d79609284506ce5de9147167e2eec4c381c305b206ccc218b54836748f44d5897311aa233c1af86e704225da414f844712f61cccbc1873504ee06cc049840f0d1a0394064935312d923e62ec876b105a20bc4a194ba91bf07d446f482181b25f14b05481d86ee53623b5c5d9137620b42ec89bb105e352c2ec89bb1a7e659c689882117721ec49748cd90bb2352c4dd8d3f32ce344c4108bb9299a2f0438986b90f621dac47c8a5118ea0d041ac881c9a9717644dd99671a2620843898b569a2726ec4d685d90b4652da410cd4b1aa2344c41089bb0bb2355434894c332ed35566a888210bb226ec9d0882c9aa3344c41085d9137634fc4d88bbc9a9717644dd949e9a2720842ec89bb299a354469f8d131ac620bc3898d4a9aa317644dd94cd135a168c6aa482190ae1be46a785d9137634fc47c882106ae53ccd0685d9137623e4a668d4f105e20b43d886f910420d5ca79996706d635426abc7b70d2e48ba6a7c5d11a9d355641687b11aa9353e2ec89bb298617644dd94cd1a9e167c4d68d559a7e20b4417875f0d561c4c4078d549a9f167c2ec89bb32ce26b46ae8d63105a20bc3af86ab0e26203c6a78d5725d233626b1c5d91376530a6afc7b716161a441f187eb0a9214726aec5d9137620bc2cf89bb135a17643558d5d296a20b26aec5d9137634fc5de4d578e261a444d899769aab352c689481d903a2d026a8cd511aa931d663a8c229aa34e046a84d558e26307461289b1184535469748c7698eb4ba463a4d4f987226c462f4d4b99b64ba46304d3f8e1e66a269ec38328a134e69ca96772a6934d621598950b4a4aaa690c38319a5342eb6d80c494df075c34a8a6e99f7124c21195868e8b108c26a443d8f8a1c7cbe592dd07f252ac0ee81ff15de1e1c55e843d2866127421180f30112028c9c3874495df52ac96e81ff03ba0fe43e2871f2f962bbc29e988b024e051454f8aff0939334e391921890db01344368a4e981708ac01a4bdf853e5e5a596c7fd31fd2c96a588ac929592c8e0cb81930d392c0e01e803f0dda2c0a58fc7b50fdd131ec48973c866b0dd4a50419f866a0ccc42f819f098e18e258dc7e9077d2c5e42f8b078ad64d3a582c56b280d2c0e3cd865085ff00cc0d2979b07c1055608381548037006c17f4aff80364cb257dc01b1bad2bde00d930e8d3b006c34e449b8036126a57ac01b2f012bce00d987895df006ccb74aed803661c221bc01b086d2ba600d97be95cb006cc1a4ae380365f72570c01b2f25131e00d84c689e7006c27944d18036134256fc01b2681033e00d80ce95bb006c99542e180360b82568c01b2c1d2b3600d925e9593006ca1b4ac580365392560c01b298d2af600d93b29573006c9f0419f8036067a55ac01b27692ac600d93ac955b006c9db4aa980364dda552c01b1c452a8e00d9328953f006c9704433803610ca2a2c01b0a892a6600d92ca9367006c4d94a93803649ea544c01b25052a0e00d9270806b006c01a40898036022253fcf25046e44b253dc803301129e614c96bc8e4b1c9438e81e094eb526ccd24a738036108498d4a7182620472259c40d096529b6378977891031bc44404069809e01a214ac0e1052900de167803694cf013cb224a638ff24b4a418c7b1106129862ec993694871764c9c4a3b8f36290a4afc6f112bd1b7636e8a3a8b6316842d84a5d900e4c2a45ec0491179275e10989d694b31924ce94a578f2a653a518c7971461294e1ff974a815710f40554923850a248a528c3871b29293e0f2952e885b137c2164a4b90a24f52276c4ed30d9291e2f494a4948b0e1498c48818f322202521c7f928d128fe3fe947c94771b34a0548ff8f3223fa51ac79730c528ce3ce976094631ea4bb94a21807e5b923aec5d90eb902c600d842504124d1a022d6fb0bf65f12005c44f0016221c058800700220112034c0e900d1206e43888f3059e564c35883408b770c8418c81112eed11be0288057092a287440d85ed00ae014421d84970e3e1c64383973d144e27d44f289d5140e28043d8992b137225e44b98a2113ba11bc1e78a31142a28cc3c987650b760d5ca88924913b128ce21d805100ae289c24b87070e32281c38f8a01325626e44b98a2113ba11bc1e78979211e27e2518c6e713f219b43cd864c9443128c37487310cda27e240dca1d00a2015c51384950baa490c51089f513ba27b4519881b142a4f24518481b90362832519c9ed13ba1ea4518943d142928c696093111052280438387c32f9528862718a210862015c02884970e3e289c23783cf259e287424a85d513f2281c5008a0d27265672517c4e30abe232a429c05100ae289ccee481b90a6206a516c05700a61ee42af8a2b89c6150a513c6c50d96125a481c1e727ee240a510c05700a6157c3dc8542943f04f409d87d0943327b42d18a14942317f48794a09896e4f9424a926d2a9912462489884940709b40f3955093ef2d945af85a716dd27c60a196a705f927a6248938892c308e44b049e1803649824edc01b2e55274606d8ae6922f036c51948939126245c064801107c9272e1e083ff07a9272601c80d910dd270e07080e91e5d))) (q (ReplayFast.packedGroup 6 0x4f409f8fc299f71b4436d849699df00a406a4ced80964844064800110dd33a609e93669117246c4454ce5aafe577a671c7f930353386041986e99b31c9cc894bf9a13617ec8444bf5904a2fcc5fa8bf897e733642ec85db17e5336660085d717ed3346301909a999b0ddc6164559881a1562665c5ed19931c8c1b94c9b95b2326c5d64cc781de03c41de4cc588621c7c24b4cab80a6015418b4ca180aa07fc0444c9d834e06fa5fac5dd17e912f626184bd0111326ec128b94847757fc64d823504763c5264dcd331e113266aad9206992f08ec64ac64b16792ffe040808705952c263dc99149607424c84d872f21412b6656c8ba10bae2e4a56cc5db0bb22e1256ac5fb0bf24802543c03f007a00e47814a3bac12070415b829291c31bc44704a23a1c2192c86e480b851e11fc3704587885616842c347638d5e1d8c40585828a771c6429d49bf8b725a924c2c76b1286623a49fc14f125316e4432c43b2e4d1fae88f919305e24012220c377146510fe21f844100691d762ad92f28d371764a5c465f83e64d9232bc14f2e4d149e2ad98d68a3b19b4a5345118f5a4adc4ae94990cae14443e643678ba20d9cae386cd24450de6050829a85d70214a2742e5944e1d6208ec6e909466372084c1090ba204745e542d38de656c49ef411d85a6047408485b90b9e2e845c193df128626b44df42d3821217145d642d188120f5208ec4e31726042608e893f021216e42e88cf309c61e3c26b85cf0b3e1e7416889290fd6332c65285db0de64f44a3f89a913460dd491288290d661c4c4c68c45059e521464142d1823a24fc2dc85d119e6138c26b85cf05a20b4c3d88cc50bb24f2464b42d38f3a167c3ae82d30bb60b9c65093d11352268c912931110521acc389898d059e0b9467186912a8230fa173ca8732550b4e3ce875d19890b4608e879d127e138c26b85b90b3e50ec4d1922505a264ac169875d17090b4e49f811d0b3e50ec4d1922505a264ac4d589730dda13d427187790b9e16e4169869b19290b4e2dc85cf09ae138c49f811d0b3e50ec4d192eb244a0b4417384f50f021e3c3bc85c50bb223e42c1837508521c7c39492a5065e0c6432f85ed19f50b4608e859f127e50ec4d192eb0b72174467984f509c6139c3c084d70b9e0b443d8992705a50b9e3d887af198e623c64c42d39992623c64d42d18b3e50ec4d19225135224ac376879d0eba28ec16782d305a22e142ed947f262220a4383871305ca19841f185270a3a04cc1bc42e5988253145b442d18b3e28ec16982cf05a250ec4d58979160626a4376879d0cd6642497b94a705ce0bac172898502ee05d40b7886519020da45fd48658d225d2451190231dbe3f3c7de804f07820384b37808f10c9288e3f2874b1f863fec3018ff8930b40443f28ff4927f04742dc84e309ae171449f42e785ce34ea49fc59f170e1e74ccd8b9492531d7c3d88ccb0fd71764a1693ed27923272290d7cb161113e61678d3a823b17442e784e30b7217143bc84d70212047429084f9170114862ed85d9199913e62dc85d10b8a173c3bc84d709c613d4084811d0b3e13e429093d91282250c4b989bb1a9e4c441ba89290fd6336a494c7810f1e4de4c9587131772317c0ef85ba8fd73364374869b8946631c33592a48a43333456a8ad919da1ec437484a30e164be44dc89bb12e621cc39a98c70c12181407381f5082204f498344f9821216e42e885c50b9e1de426b878109c613d408e85211286623c66684f9137225e46778ce512521fbc3f5866b0d362b6c4f082c5294e2ffa494c5b90ba217142e7877909ae138c084811d0a42250cc47885d19dd148627a84e30f021de42e889bb0a4213e63d8942709f114864dd931119b6148466b44f9a62213d43c087790ba216e427c8cef19d214863488a2289f31ec498884d70ef217442cf897d127e24ac5e3885d1abe2ef208ec59f175233446708cab0f6235542158d4b127e250c49589bb28224c443858cfd1a0221746af41098b7217442e281090b9e135c2718b911aaa1ea427a84f90b3e24a44db89b5137624ac4ae92d110e6352c2a586070c0a1484074811d1aba37e44c24d5d9aba4c743378ce49abb1e5c6724d558bb61774670411d8f52352c2a586070c0a147429080e90239354609781869a9733849e08caa92532eac2cf8b9f0f52176c41486b72622152ca14858312a224fc3038605125603a4a7e8521023b10040978187116a22dc488889b07ce0c0c1e09018821316e42e88cf309c6352c5c285cf0b72167c0848795136a21c4a1d93cf194104263ca87a909ea13e426b859f023a176c08488291346539a08ec5c50b722e52084c9290f2a1ea42a585db0a461484a15851d1052181c30286ab0d6604bc20080e9101e21fc4d4810912ba0c1c08e931d0fa2406445581f72d1d352e3ca87a909c6135c2e2859f287e1d745c34d138172060263ad8a50a0d2bd62af855b1751236e11b9670855303846fc400f84da03840f395c10552003c46d88c5038d2b06103820304b5280e50196d0938b04cc20189c4956b0394b9b496d8f521764414481b86b6206a413c4eb0bca2bba3d0c6b70d666142223d73302510dae0b08af4834701540d184f283671ea43d787a717760dac500844703662ef2223c2d90f422ad4ae341b38f5e06cc3d48bbb228e2cfc4c3837b06ca) (q (ReplayFast.packedGroup 6 0xf7405d846501820a2caae92792d693a762548ea11f8136be7258e90851f2ea45c387ad051d25be696896e851f2ea451a8ba285170e741bf9291079e00144018729107220d4bcd8791035a08bc1458035051e329c6d781011e363b9c7ab887c816f214420e884b07063b5c20e80b707060db41e780051006052c77a83b4816f212c79e80b705325ccc27f84f710960a640368f30922f3a7448b4dd99bb2590279ec41d2eb53a6e09a8e9a824304bc09081869e631efc1e7800514f620ec2a383c515d13c161c99732895312a414e872f1e363be678282f1215d392e0758e4a9deb091412996e90e461b82779c1f503da07cc7a4911a9dc34a549aa971893934a4444a89c91d8704c47e149c9912a012c394800b1f925af407989c91e79004601f887b110e114cb778011281d2726046803910f62724443829f015d3a5606b80e701d603740718ec31de63b8477b96bd0886121c2418ef91d2a3bd2344cef1217a41049458689217d3b9624f8f311d6222547ae8ee49e573d247954f5d912a002c82f4de59bca10048754f5b815200d27aac49f01ca3a827a6c6490f213d2e89b9079007a0f627a4d29d1b553cc6203840f22fd3cae0f781f722213ca65bc84a317453c7e01f93069e373f043978fcc9e333f9439790009e2b03a482d910922ca423402581f1081e49aa782d0b90e5e433a35fd0671ff246ac8d191170d7e3c62759c13b1d650e2e1c583169d67414c7ec8f05226244ec025810301c2102c0fb887c93933acc4e44f13a51622548234eef92320f14ac0427f90061b8413f8316994f5884254cfc921920bc4856405d80ba3c4486781f12149017624f928b1dde01742548ca69ddf127c9458de51d5e3b2c700889500164112653ceef2156039400544a981ca12a42528efb1de6192c6534f1183de07dc8574f0facda0804c0681bc9dff012c77f4a23944642a2786cf5305da3d6a784c05503f60222783cf07209e0bcc8324ee7893e4a2c20784012dc243aa696cd2d1dc70bbc17890a69caf395c80081f11fa5395e0f781f71fbd25be4b78fc305da3efa222c445094e103c72b82f11e3e55b47bf4e579e1655b47b544459cae016c771844520da07c482744458606227c7738f7f088a3d92773c89b116e06246db86011e353b8e0f781f7060e415a72bc03b112a3b8c17890691e9a3b9caac80491cad3b8e44a803b1dc63d2c82a845100920a5443b4f0785de0bc48284f03891e461264cd4bd21252b5656a8c989e03089410e81ba9dff01247a44edd8e4651c276cc4a901d233d48614ed7ae6615d2769c0e501d23bf267accf517513b4652a973c9d2703a47494ecb826e04d409690429d8f384c7da92451f413aee20383d49bff3fac8c3917d22c237fc83046898262002a33cc6890d0219e46834eb9a9da3de275bd6f301893ac67f58ff11da23f947588fe89d6b3a6c7698ed71d963b740fb803f08165bb26ffc1f71bfd3ace9a9960a9d6304ec0fb840b00153abe7e4928b1f863e847668fcd1f8e04c40fb800a9b6f36dc44c4ead9d5a03840748f109d5b3bc407290be9d573aac75680e501be3b0a756cef701b23d72755c0e101d2036c7634ea58af216a2751d03f20fa5d947a84ea1a17e430c820840f11293a7e813860120613a767d486011f593a6e09d812f1f453a5628d96ba9d27036c7c84e91a9de3d5c7ba4cf58cea33d2701cfed1fd618047e041998836380a0cac1950332022239cc4250ae91cde39c86ab0e6d3a1e30091889d071b9c3ca94e89cf73de48628ff313a2424a701c0f91c050f1e1e384969ccb0e5ca314e5d95c20f32728c5a32425393e9c8879b29e9386688b8f19046e3fe478c8f7b1c32419a726c1311f65392e06e8f5c9c931c146854e3d80ae104c0444e399db23ea480b8039009604bca9d4e379176061a2acc6030ab102d611c80b49c6b039c07590f49c6719f43368c0e9c6308dc05a4a03825e280a510c0e71f623f7c80e9021025e07b451048db9f763b747ef8f4511b65464a764c95846e3252716c0dd01c63b0a704c0e71dba3f7c7a28e09046e549a48bcf3b122e3e7a711c3cb0a15386e2f585749c3302346c84e178e460c0490c4e13a7fe0322708c12f027a3eaa704cf45011a3b72703d0391bb6421a701d6f30fb138067708ef31bff102c44a4dfd81e635aa003d34b000e02ba6fdc0f909a937b6aa99621084214226f2cfcd112a412a6efc6fb321d25de4bb82bb2c19376e2ba850f2d3d375e20b85311b8f05142ba4d899cde39441778d889b8b1b6c36884989b871134b584dc1900620142f6473b880e0f0439d4dbb8d8e1b5c2394db7a6a65c626dac24d2f4936be02680491ea936ae6d58daf03ea079c8a64daf9b5645140f591649b5707a40fb81f3229136a68a781e722cd369e17782f32229368e0a2849a95c70b645714d99a2c646a439791b49b2b1f0c2a1496d8bb252044b64bf997f2427a6c8d415015d361e09b887c9aff35fc6c38f35089a3caa6c3c44f08a247aa6bfd1e91e5e114c9024a7f83de07cc8894287850e4ef453f4d7187ba00d26b5c41b09a9358e06d8f829abf0f3401a4d5d81ee66c26aac6330c5e051e0a380fd13b520ae109882a85eb26ac4bc82f5294d353e37a99b29a97138c2ae85089a671ff4251842b0e6a260496898cb24512bfe0288afe9a0306940dd4cfd8272) (ReplayFast.packedGroup 6 0x19dc443868f1c6255147a9468f9c023b32344c5cf09fe118c74f44458e52212c1e4861704fa3ab424097e507522a246d743d98c2e17ac53c427d8792185c42587291d5a09f2145cecb1d863e8213ec3a9079202dc13e868f0b9e05bc34486791ac611146d78ec71de60f64247828b11b511166b184451bfe3ac477281f71e290f6654387f71e96002c1ec8ee88d1f0f2413e883310761a3a222c1f50e5e1afc71c82f11d6509f61b283c9106602dc27d84ff04fa3a7a147cde5116d09f61d480b704fa358c33c84fb02f60f2441984ff10060f3c0028115083a0d941b699a3106e185c42585490e521b346f78443335617acc998163011611140c3828f1c2622dc70182951d89111670c8ec7088a382270cc72f1c32384c7b382f11e813b1e81391ab05e244ea756c4250d525b9c04189169d3f66ac40182b11dba05ea71dc80333563b721e4c3c919a5303e33e8c0e87930e641e44e35874a060a6f7c3cf000a5ba4a0e4d639bde358a714cef31e5537be097813b20b61cbc836467981ce3ab2254cead01d6038c77b427d895209f233bc6790cee21ea0d6ce9b1d56061c45b88bb1136044c72b9027035a40721e4c3c919a5379644d829506063ba26d7d16522220bc47f849c9807600f401c8ece906b42bc86782f11f991a2694588350d121cbc8738ef7208e038c4e44839805a5ea23dfc0b710961ca46d785cf09f605e41d487bf2e6629e23dfc7292aba1a7c41c87290d3e2a243df828b1f7637e47d84daf816e05ea1e4d9a307911a269488ead0d1242e241cca89106b4a2c86190e91df6412c71a89c8879320d441c80b710061ca41ce839306fe096c1e44d2b9bee2c9c59e4d07800a096c6958e291c76325c6f743c9830605e42dc85cf09fa1c14b35947084fb4a4453d90bf1eaa3bc205bc3c9107620cc13e80b7035f63f494e8320816f212c42883c904fa052c48b872910763b5c1d283af016e06bc221953d1a0e379469e8a2194423fc2683d7e515133c1c5d98675175d245e20b93c6889b10c424b41af909621441e4883b04fa052c76b83a5075e20cccd180b71006152448b80bf017254fc683805503fa2a24549849b0aba506c17d928f04ba1b1c6d79677035e15141e6879109fa05f456886691e0e379469e90311d3e11348134de594f60c1c8254dafaa7e20dc24b4d3d860e41cc17990569a0f09f41d283af122e54fc05c884b10a20f2441d814b106602dc70d8073082e0c843c783cd15d1245e394884b10a20f2441d827d075e20dccd18803122e07f43828d070bd60a62683d505018a342c04e896f852e4b5a48bc3c9106e20cc41d88513346212c40187290e0a17ac14c8d0b0f1a0c8213ec3c9106620ec05b827d02da1a3a3fbc4010fed19de33f86870cee341a334c669174522f674d9307030e395c4b788b684fb0f24419883b016e09f41da81770d1f34a418d427d90a21ca41d4827d0842554c0be4669976a2ecc5cb8baf0b466762245cb771dc62e52226cb77089a0a3a13ec3a902fa173c347884b016e0f2441d8837075221440be85cf33461ca469e85eb117a09341228253057a52a424589171d3619a40c388b7113609f47a08fb7012a3b1a245c4b11e5212842458e9b01d2061c45b889b0226395c983804b00923cea245cdaf100637dc370848b2fca3a446f28f078cfa65a269ec0f710060acc15b97a5013a0a6cb1b8e48879302dc1e4816d1a3a34f2694c77b1a513bd61178ee7805e058a771c5a517550f261e4839919a53b5e2108ed69db316842d38b9e9d3b1b34cc74e918e521a7c7888679219d36be06f8f0d1eb1358e097813b20cd32763e088cc8cd3036c1468f7b05da3d9a1e4c66907923272653c0951c25128625384a116ed25be44d8112822f045c54c43c992de1ca4334817d09fa214427a8ded073a0accaae96770e46126424a9733079265124b7c7290cd205f427e885109ea37b42e7896f193b0e0c1da496faa0a5e9404f944a922f43247718fc8917b2ffc67085748cd302dc0bb83931a3a514222fc16b12dd0a2ecf588b711360c0cb6e903c84ff45fc8c18ff12d62424213ed6dd060640ea0d6c8bd1e89044e1818f06819b03a4bea40b7909610741458617016e052c70d40b7816e030c05d83cf000a200c14588372f3613fc27b88330f2206b427d8ed9045e20ec08983dd08da117c232841d10963a6c13e83b502d603340288ae8819b099c41d86170a921ca4148866900aa00d40c38101116a22dc9a988a51136046448b811f0a1e15d414780831c061aa40668f450e5e3d0213ec27d04fd01a6300872f00d247d23dfc0e701d2461a334c0e71d210a360748d62851702dc1ee80bb08ca13fc27b84fb05160e0caae927901825ad2145c3cf000a1efa089c0b701760f3c00284ff083a13dc27d884b10060a2c30b883b106620dc3c8979b1db2044c0a583a50aea05f482e97a6822702dc06180bb10060f3c00284ff09ee0a2c4198791106e5e6c0d684fb1db208bc64e861707ba119420e884b1c3606b430b841d09f61ca4041806f0d5200d4089817d07523a746d7828d091e19a47508ca69d3b4a4474e4ed986ca0d2c0be4ea181d63b6253dcf1b1f910a2e42880b707ba02ec1e7800509fe13dc14587bf8f7e29eccb68ae8851702dc27f841d09ee13ec42587290aea020c0a586a90186020c0e0812b00de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c66e8ce719f11c963928cb69a6f34dc0bd4eaf8c8e191436b86cf328d3ab636286cd05253a86b04942106313a7e57497e09d373fbc81a872f20493a568b991d70e5e471a748c6c9338e5412740c1610bd939f68058ffd05da3f7221fc43f2e4d23c601d88f09c9303f4b5e4e3ba5861cd271cc6e50dd62cf271ac0f3280532de65b8cb09c6710949544e3181be03ac7bc4e2f9c324d92405ce331679028e40580a29c5b04d40978fb29c5304d409d900292df1084238465d92de197270dc3650305386606d80e11d91312e2d385a1188d30ae6258c3d0b4a30aa70bd063060e3fca704c36d19c1327698f99991939380e1b6818294f73e44797808d14f53806096813720dd36466c8919092df25bc7f282ed1fa137fe384870d16a91a3e3bb878d0f162ab2239c7030d1e13ec2394de58e0609826d7c12f027641ba6c8d14b0caa4612436c72f23c906860d0886c9ac73e64b8e8f349abf34f455085a115b534f65428aeb0b4a2b0a03dc0f700f53276a4d8c9c9a5b01cc03785749a433fcc81c872f205134360f993069a1348148c6872f242932b621084d4982f002ca45448b89163b645c085a316e92a1e078807a94f741f48148d911e5d29e634c8088948b49bc86247058e0a13f427a84fb1b761e42382c2b10e090b4e2d182d29443026c062498b8d8e1b5c23b4433886635c413f429b861a0a6a08bc78d0f16045a4b7c65d05e60bbc88449179c523bcc88481f122c923ae043955691b743946e88d871ad922f6b178e7c84c71b1c36c826289e3139427893dd315d20d612282530dc120ce36386d904c1114eb7884532a951fde365945c8f7f1b14c1d46838f32262c34147258cfa19d4656428b9d360a2a382d53708e11afe20e83e08d1f1c0c23a468984265942316c1a5037d005e37287972b365732005c00b0762005c005839f2e65179e18d8ae907ba34a21e4d6f52de6058a00bc84b002d0a5e54f8496802f0a5c005862d073e5524a0d841d082e021c0398017079213d40b487230f8219cc90c831b193a0b6c24680d304fd0f261cf82de852f002c316839f0766005caa4941b082e021cb268723092e1b7c14b8c9c85bf34a468e831a84af0e24a6b406984ae54ca00bc84b0016052431680690a5a1a3cb55810f2d4e200c01895392fca20cc41d8319005e5b64aa4964d0bce021c1d583b3334653440f080b7002e1afc16f868906be12c4a3583c88d7f01ac7ef82ef22351a2616f86750cf30d6c5b443c99752128c65f835b18d9005e00b872f079101a6005862d10960e7cb9980688cef2ccc1ad8b448963305c1ad8be280d35524aef80870f824864017810f0e4a0c62005c8030016051403487e7060a21446eb84b12db220cc2968575053210841d296ab005205f40bc85cf09fa0314b758a4519de39f2258c0691c2e002a1e6c135260d09fe01a8545079901a60058d210a5a185c034884b0bcd01a600581451a42185c296868f2db220cc41b86771076200c394884b3346245c2ba82992fca0ff42108689076a0db43fb84fd0d7e110c0348a891d8d01a675084b115121c1433c827f0f7e01a233cc1350cf101a66c7827f030e01a445d47f7add62a24b1147bfa522395c0f981ed07b2422a382cef914f51afe1588e4902f51a266908617001605144258917106e20ccb6c883b10060ea4223810f02fa0c642e784fd0d125baa347c7e30e711a2636b8e81107e125a33cc13b1e3119de0a2841d1c5d179e0a28575010e12a60de802f025111166968fbf1f860bb47e243d9b3d64a6cb6e40b787b202dc80382f12245103e1b68aa907690f6605b82ef05da3f621e4c06b22550bee37395d1035d0b7e686979d1a110a2609a926a835f1e74cd041ad827623aa05bd1171ff20bcc8ca4067809e01340248f6e8017002c03387c1070606ba033c803001606b441d883300ce13f427a80b71e1e0ed205bc1ad001620ec1444067909602dc00581ad030605ec1b2836d0c2e019c0df85e7051f00ac7734289862e0db4b0441ad90a20e0c00580b710961efcb9981ac84fb0db41da41ad80ce06b41da406786da019c04381c0835b08041d481bd030600ac01796030b72058a041c1bd2a523d32033c57501060db40e0405b8842386a005c84b0016052c1e48617122e20cc41d80b710061ca403385b909fa13d427d83a52a7a05e4bf281ad00a2052c48b87292a7a016c08a8a891a7a362a0d6c84b00ce0f2430b800b029620cc41b80b7074a05e427a84fd0b9e17441d7883b1c36021c394825b0e0a200c0d683210f1a0b6471d41ad85f61e4436c896e80cf002c05b8e3480bb19e4254400b879202dc425872904fa002ccdb83d880b70284c99848d2c06357a005c27d079220cc41d8617016e212c3948ead02f2060c2e784fd09ea13ec40185b9051e01742e889c900ce123c02d8e9b05123ad40c381ad117638e4207800b122a3cfa144d70d0225019e1da88030e525f94033971b091a0acc382966b0511019e4e482df00b7016c03388bc85bf3a6c4e48187035a22dc45c889b2dee19dc089804b1f4d01763948ead00ba3abc8648f111e250a3e0c78eab0f22045402880a1091e64cc16f848d1abd09f6222872910960f2430b827d07b23ab424097e508860d941d48833016e121c344868f1d2a3a6c5448187051e2882347c9c91d2220d41458eff1c5a) (ReplayFast.packedGroup 6 0x31b22d6d5b32c4e1d5a1b0d84f1e620d845e585a706b631ba1b0c9a5100a164cbb68719029e21742ea85771e721dcc3c98505079e24641b081830b4e203405f8a110dba1d2c33085ad262219e22d6c9b9136e25e44ae865106b60bb45b493fb18d90d863c98773041e1c6442e82c30462613c1e78919030602fc36e874b0cc24e849cd8829137226dc4da897912ba23cc5da836106ea3c541da83230fa24fec2a58cd686c30d8447e89010b5a1bbc32693d316d219bc6474f3989ca141a508c35b18d10d869e98360899f133c50844f98ffe13e2273c4e70a0a516c5584f2b9e56679278dcf1b1e713cd611299629e53472c86b8603238928465088f3b0bf217ec8fe4a11a1f243fc2fb90f0899f3cd450844c9899e132404446019e5217fc30091c29e7b087c01a4f3ba406180c9054f39a20248342fc92129e63139443285969e57678487e85fd21ed28467988a1121f5269640289a49e373c6c7954f358be217d42f990ee9e6317fc30091fe994f036c6534f2d81f2342a795d1030bfe483a794d0d50bfa434a78dc5f10bea43f2638cc71190d3c665b78bcb24a22d6a78acc6106ee323a789cb8316be2d2cc2a8b7e9c8f391cc2d4f11b14248c2787d5ad24725332625d07b210e195482c4c31851e20e40868f5a9853312c61485a318613bee37a8efa97bb20b44da88f310e22f7440d95ad18092f765ee8c849e1b109421087569e0f2eac5b28b3b0f2a1bd41678efb842621d277ccf5104de416277bc71909393ba621284210eb525be20e896e9d9f001420583ff1d2d3b1e0e9831695ef16f457b4ec591f645aa755c05100ae1252751c1dd006939168fb959122b538e65b5837716ad1d8e40a8763102538ce38c99529c5f1fec3d794052621381e96093109bff1ebc5b44ddb8df65fe26b1d2391039331e3768b3c960717645cd4af1a71648c2543ce4515e111ce1009420824340a48d682f12279003e1b8800e823f5514a8c960a80cf0144543405d886211ca007c00f075201742ae80510ac22ae41d0838f198e0354015836d0e52248c2af92dd1c663bda02ec00f07520e9c1d080670a1e01742ae855f0ac2358c29685e50916047c8418f992202481406f8120823f05bc0bb828b16063aac0c3811f1169358e007855f0ac2157424a853107f21ca471983a91c0d0176033800f06da0ea4394843100ba2ffc670855f1dd252ac6b1852d1c0d358ea55855f092a14c47034ce789d6601a4e4d9e7139243dc2fa9206939317cc300910292b71b9c9638d468cd31b9c97d40678ac2019c00783a919cd019e3348ddb0e52003c21095550a5a57b40a2805314e608040f180ff1e122b34298816b074e0ea41d0844306ca64d44e480671ac6256c7638ec50bea38a476784051c5d19a6334800f07521584673c729084203fc78492dd0abe38cc703466986e2003c0a2805308422ae45548ddb07520e9c1d08357028a014c53985330a62581c210852d0e5248fc9d595550886127c14e817b1c7259dc6738dff0cd21cd496281ae9c5b1c2c3848bbe9bb71ca400784210b9e5552347c4830d1d199e9cf826d04e23dc2007c55f0cce003a690c0e107b1047e7169353114a3a8c08f8993020e3ef2581cfcf1bb64132522c0f3195906ae54f97b680bb5cf429597d2801f1ca402e81ab29563bec65680f301ae003c27d85610abe1084aa9850f148a375c5448ef8948b108470341ab8b9e003a02ec00f02ee06ac0078d2102de05d45818a4500ba0f62782d7191ef13bfec6c8bc69df7157c394800f10323c1443148939326224c4554ef99e7247ec8f78f9d14a60234779d57d01913b1e7638f389d9f3cb4b8e8f8e95cb60c45724d09943665644ff4669a7462f2a007c00f0abe199e3948ee8801f003c0b8800f09c615742af81ab06ae1524779852d1bae05ac1b885970cce34247678eb08ccf138c2cb87290a1e199c6fd400f86e2157c7798dd70a5a138c0d58357001e059c0cb85970cd23424b5a848a8cd31574271852d0b2e375c39485490a1e55ec333d4ab088619a4544921723f6428490a96bb0af2393c5cf400f9de605ec1b2836d0abe375c29981ab24860a3c77c83bd060a54243338a89001d3be61c6830f0cce3bde0df8a89237240e417891429de7157c0d585610aba52ac7034ef1a486122a767cb030af229142fa8b94801f44148c88f3923ca4574767800e9c0f2a247034ee98d3e52a40ff92dc9dcf2ba418d4ee581b60622022c0e9008916ee3c785ba8967180c2594e918f4a3a42727c6ed1c9d156609e855897bf1bac5ef48a78656229a771c1e52a3522f645e8d7c9dbb178cbd942578f82095a725c0e71c95384609a8e10837307940dc483f8e3263aa314c629107d13b621c84ec920701344814079884201e276bc79729ed237e07588de85071e641414aed8e12676a3e1c7c315d93b3e8a182371e7121b643691de9d9b013c0248f8c9d6b0e4c4224917a06e3ad48db41ab8abe1ca400581aa841b3d2448b41ab86e2218a0d3c1ab034e0832765d581035254c2763d71d1f3906b60f981ac9d8b3d8cb8e8efc9d871804b3d4eb585e24502759d037060e4212758d2072a8e463a673d09f206e46dc8fc81372d62256cb1091ec99bb0c5c650896892b73e6cb8e8f3690cb21942f6464f92b6193a5facbf517e6301a667c057006a15141e2850a996f)) (q (ReplayFast.packedGroup 6 0x50c4b3b8f9701b6064417788b72366226ccdf830321011176b7488388317024c0c5818302ba056440380750a0a1f6422e80c107be11b41ee803504565604b5a445d85c2122a0c5c18301260b84061848a812705f4231845d029e0afc049818b18e22fd41678213068a23ec4d7845f247a340a22fd23d26bd062e15f8463012601d486c818b11724d5c8e6845f095601d486c91cd09621f242ac880d238d12c643191d889571ca425c84b3238d117e15f846308ba01d464d809308bd118e22e8c9b00ea0afcbd184ab08bf122c8e8445da8a601d60be80751c2617b21e3c7970cfa1c2cc2f94ff13720c8c4b995a9076904ae33e8d8280eb17b409582e100ea0afc789886309564752095c2e100ea0afc39483c7025605fcb93809308ba472c86b84b3238904ae15f83c705c2053cc93812a878f18044028075057e164cbb6845f175250bc16185d51756118c1e383b506ea23f45d643c7a85e1cf4b3b8f29078d118e37697e880eb01d40be445f8e322174258977c888b0ed43a383b886870ed43fb83ba851b118cc60412b81263c1c5d4407580ea060a089c7bb0fb501d603a85ec8127024c1af936e812730141ac8c8480eb20142bb80931d020afc282954f1e262ea40958863051a01d4a2480c108da0f741ef8ad1261a500c65f974f271a35746708ecb301652f408940759e26218c5d48e810a0a053c2ea844500ea0dd422f8c871a0633e41a18c06888b24644318593100a3a0405f84450e3e1a7c2558ba719ea476a255cb6506b62eaa089ccfd27e23a4c0c888b71172226c4a381130b56408c8018e5714d2299a222ca21092e0eec1c09402851b480487e91cf205a03a409a82ef032246c445b99bf11360c0c83f412b857e3c4c5d48e812a9e14142c988050aee024c2ea87290e32111433c8443018211b4bcd83dd0b522b444a589471e6a06a449288b728061b7425589a12dc21a5471e812b098a434c1468190898b324c508845f8f522f72222c805018602fc4d2976d12321b72049c0930bd90a2e3ce82cf10e9024e2428593100a03e404d82bf0f26141439484bf09721f64267823100d232fc3a5828b1e52024c1da8cfd061e36ac32e88970889024e262845f1c2208c41cc809303c6197444bc89701ce5a5a145c0f9097e32fc3a582310e52121c66388dd1e7632dc1cc90d522de449414581ed11752376a5e99bf02560ed41878dab08be22ee0c888bb11ba0abc32e4cb781f212fc65f8f3b07320a2c65b819108bd32de45b889b196d3cee79495fa996f0e640898ffb05da3f6a5f9ccb7036e2fca79cc7731ee5288607b8835144133b6126938c80074844676886f1122000ca75400180024c1a2d6c2c90b593ca607c84bf068d3c6690690830a2e47da15fc2bf02f93bde0748df89ae31df43c4831a899f1d241618f2c898b0ed40a68aa8857f060c15f84c5099e1194282498fa4224db22d6c4310e32377c1638e3d092d131626282bf0b5a133a15fc2bf0bd916b663c8182898b0afc26285ac8fef0cbc43144c5898a203223bc3772625087e38187f725da11dc111821f1ae1131615f84c50b5b17b426743c785861c64b9085052b6624641e344c5898a16b239ec2c30dfa263c1308ac1043e06f2262c4bf098a0d1a2d6d7a3057e17b416183bf0e7a1bf42d6928508fe3bda2d6c2c3077e1cf42d64ef79dee141420d96e89def141441cc9191ded16b637e88390b5a141278ad8d32e4d3c4e27288ca90b7216ccb34ecd810263e215fc2bf1e61384e2c892e699b70d7c5f04cd783be0c5a4acce391789024e05f814d01110246049809112f50afe4ac84cf0b22232c4ac84cf0b223cac15f92e710c5331e66380e701b63dda663d0c101ba3d7a65fc347077d327e10f994315a1323e06d8e1298f303e45104aa59bf6060a4acc2bf101b060c3c9d6210a090afe17082be8963131425f885d09611d9637a8cc68c031c6421d86fd154912c64f087f308af1d2c3a783be868f0cb41958088857f0afc272984f100a115c37d924b27ba053c2ea95671bbe54d425c83cf07ba03047958ad11196141caa78f3503521e4c36e89a12dc21a54335874d15060cb41da837509623ca4649834725ee31e2258c60119260d1c406835f167a19344ac9225299a12c21a3c3470ec931e61af8b3c942326ec1ad835f166526eecc38b6e91fb1e54a574457857e115a3b2c82d299a1ec466d4347936e26d44ae88f311fa1d941a38799191d23f647e8c79263a323a47ec2cf068d115e22b8719087619e21a3d31331460d1a33cc1830a0a541448c849688af131455843618f5256543e742c58f2e1f3a15fc2c327d250bc16282bf04621ca4402843b1e625db41b0917121ae472c301813d01ce47143a58481090e474c76681f508224d8401d900a86c321742ea83610b4e3c4a1b0c14f309e3c62162d3e9057e0b14272984f100a10ec4d2836108ae2f2a1b0c9a508761394402836108af141cbb6871910ba1dcc3c98505079e24640c180ad017e1b7424f874b0cc219e4508845727a119e697b943b0cf2115e4d5891d08ad0d864d2880508765db427285070e3221742ea984f0ee614141e78919030602b405f86dd093e1d2c33093a1273620a44dc89bb123a21cc22b8605193e152c65f42bf85860afa162c2c306c20afe79583bf057e0b1425f832d011119e61ad8b690cde) (q (ReplayFast.packedGroup 6 0xfecb3682070ce21fa40a587e70092001401f83cf0efe191432387770c3e5a842b7994500ce0fac7678c791a62362c09180ff003601dc7468d419ad24c1a64bc0051cee3b046a08c971c09362e45e867098f303dc75b461f87f619c43f4814b0fce1dfc36787772bde187c2b780671179187e210861f2aa92a9673b8d8d05e638121fdc2b10b9e0ac433883fb009231e42108649154a06fc419885d2cd13606002803f024635d4c7893611ae531e633883fb0fc600141e796611ab201243f3803f0c8a1924323820d2d42651455281bf037a00940fc82311066368405c80350202236cc788d751ae6362cb488d809637001401f8e2e954b19c41fd87e7009259aa1fdc0490d8e19c43678e5708422c6c3aa8dfb154a37ec338877f0eee2c6c3f6814b0d8e395c02486d70db2158c30a817d030631e412e83fb04062bfa6fdcb1b0ce21dfc3bb87ed1cae108436386cf0eaa012436c861f1bf6398211ac2350472349a72bcb1b0efe1ddc3f686c700921b6472b8e6184c237746da4e578ce22c6c3bf87770fda0124b2486c70db20974712d50511792c6e0248b1b0ce137de00283ff080e3a3a6b4c135025e35a2024c04905612a2e2b5867080931dfc3bb832f151601241568e2480931b5c02486450c8e19c4545861f0abe65146fb84210d9e21742e795869c9b1dfc3c587850eee020a024cdf70ce21f8c545855f065e05dc6f886450c8e65147678005007e0f3c324848700920db410681bf1a5638be6ba93069bef0cbc3bf87770fda58d4d0a4a8b865e2a2c3bf87771bee38961d487ec9c4700141e781050512236a545c005079e1b5c363999102ee35646fb86450c8e19c4197855f328a19241b6820d037e34ac711804f1d2e687c7308a8a9c4735d400283cf2cc23c7a6bac1351ae938462c785ec9aeb04ec6ba4df78ce21f8c6fb86cf0d8e1914b3682050eb267f26fbc32f0ce21f8cd0a4db58db21b1c12f8005079e36d26e4cde91b1a0a246e4460f8ce2158c3078eae9bcf3c7c002460d9b9637dc3068b3c9a63098c6f38004992b00146988df5192a39ca6f8c1231b9e038c6924dbf800a59bcb3e8dbe9bbb1924a844d59824637740758dce8e23384438881ed1be1012602780491ab1384e10299fc9bcf372c6ea8d25192e379a708c7111c49365e026804b1b2d131e39384c69c0301cc03684d49b9b3ba42ba4dbb8e1e25b26dace0f342e2cf26b1c6cf0d8e358a6d4c6cf0d8e36a43aa4dab80e601c4cd34d9b9b9a063c002803f2c7e21e44638e7f1dc5364e6cd8dd10262364a6cdc12f0276366a6a4c8d71a9136a667f875889930b1c2644da7826204ec8264cc58d3e3b343548a83084633126c3cbc10a962e326c1c13b1b05358e2968d62910b22146d44d83826204fc8244d639e1a371a56acad50635357618b960503c119e633c909c9a9709c45ab45fda3aa473c2fe91c89a3320ec1da4d058ac20532584c3f91b2925d6584870112ea106403b4d038f5256dc3e84cfd9c02393267ac03b007e407a41cce1910723bf2663c4e3082a106c29e87731a95109e2ae83ed084d32fe3668ea8958b1f1c46645098ce214243ba96da94f304fc09b900884b304dc12c4663a9f6331c65f425982623e92124c24904b21b8229fc53f00ae2b122b3ca790cc510f6322843c8acb159c2b2808894f31a5c53c4ce39b4e3f541768ff6989b19d433e8c4c99a310349504cc78bf217dc869490381ba240a08dc7030235288e8708a2321be42cc32a8d04848306dc3788240997f471c30190d898374c7460d89970d5e638265bc3771d8a635251fc4d90bae28fa649c54b33b132163fd871304224b5263bc7a90f2a2a3a327c6e50c9d31c63e297d72dbe0fd4751447589961bec23a4c098f461514a584c058f2a1e7468c4bf58dd60a7c108823e802f19f400b47618c7e38ba2c4c7610b1107560ea86990cc52f762ee99788fdf1eb451a47678f2a1f3235ec7a90f6231da2c4c76d0ece1dbc35e85888d070b3c34144db8c82136c4c647838f061fba56ad79106412a4e33e94a68d7b1ffc35e46938e2a1f143499721082a11ea53ad39110221bd459e4a698cea3a0a533c6e70f2a1c2ccd095e3135626a44b5895d0cea264428987cc94431e746714a11879e393a15ac71b056a5dea4d7c3771ac6266240ec81d247211da1fdc6cf07f61272350c5b70d4125863c187ec929716dc78a4265975233d4132486d90da45ea47ed94524f2388a46ed4011942029245dccab1dcd225e3e08383076e0c640fd8a748c77023431d418ba1fa062c84e488583d207cc8a548399c3203647b1480d834a58ca3fbcb9f06b62d8a3edc1f301ba361a3a3c7a329620b643a34793800a0f3c6dd474795920d523a2c203062d1b4e01d80391da91a560538ef48c0357d4a3742bf857e180233cccd1211119de10e961c857f2b5415f460195aa43f22acc0e303e615622d5c05313c116a604a88d68b2740dc8ec82ef236d156611c888512c1139e5499530899f1b2c3698756898b0b6caf344b3883e3282258c26d03ce587a255c2bb2e35117e07f874f0e890afe88185f721ed0aa66da824d00565d620c5d07f05523cca049c67706b20d7c5b74075981201d4c7986c909ce4b9a03ac09300ea0b8464d407582fa024c03a82bf0316117a231c2213059117e87f8183205e482c09e91d125e2) (ReplayFast.packedGroup 6 0x34b47448abb15562abc559866f2d1a39fa003c00b000e006c02d81750766031202dc7930017174400586d90d8e006c130805b07d6341c0418c9480b7002c36c86c7003609840038649333e016c1d883fb01072bec049405b80161b64363801b04c21924ccf80490c8a1a7c6d49a14803705cc003400b82ea001e02d800704a2006c003800b00b60ebc04180c5acda098a02dc0073412016c3f3408380921b3c36b82ad2ad633c202dc3a1000d002e00381770c924d14b358649268a0ebc5524007800a00fc36c86c70392048c00582611be20fac02d8d07192a08d459e8cd508162394307864b0e52349c6b782af026a2364003963c8017048c0e483cd0b8a1dfc3c587850eee097c10683a507d6020c94e82312466021c0b680b91532045c338810117d23b3c6d0800b0e523604062400b9d9e19c40248005079e218caa9800b1ab2360446d43a584be048cb35425fac92072436786c704be1d5c07c867108420d1a12fc6d90d8e048c12e83cd00361b3c36b825f2cd2119c20a95050939097e1e681230db21b1c12e801b0efe171402486cf0732211443185d30c8d048e0e483cd0036171400283cf0d9e1b1c40c84190eae05dc0b78df1074a048c2248d2b0e2219c412f88bc8893048c1f5425f8efe1e142244123874a05dc6f8816f00361e2c36386cf039217141e6881908321d5c024877f0db21e143bb823104be020c94e820d0ce223ac287812308932fa434741239d9e368409184491b62388c6b64449800a00fc6ba887b10de221c488967114a636f21d2c3a507991066024877f0d9e3ad443141c9879a006c02481c90892115c32486d90d8e0984ccf84192cd5115e024864508ae081435284250ce1115e22486d90d8e097400d8049079a07242e786468833012432296e30832596a224c049079a19143bf878d0ce21094ab08448879b006c2e286cf0f161b1c3bb8705079a115c3aa8aa507d637b441944578092191422b869e879b1d640bb8df1000a00fc6f48ec11b1a36d420588e5253a388402683cc8eb3171400d8705009233fc72a99f08e0b1b3c36387590092391c75e8ea70bf637a200dc01b0e0a1fb4128483b80525e923f6c70500360ebcb368aa48e0b006cd0487050fcf0ea4d0a47938092344433847058742006a091cd251a46347c09182888c3f03fc2108adc8c1f01243228b3d2c52303c606460d8db21b1c1308005007e0f3c6838711192a08d459e9361009e680222bccff08ad016e36c86c704ba00141e7860c8037174433885c500921dfc367878b0f1a1e1436386450eee006c02d816902e6183c6b18aad090e1d5cab09a228c1f1b64363817304c20124322869f07d636d41d8966a80b705d400dc6710b8a01243c9805b1ac6006c1f588330172187a1f5c649037d006e33885c50092016c6b186c70d9e1fb43ab8f0d0f262becb17963f031e3b3c00d8711163603166ea8d6d05de374200dc6d90d8e0974b17963f031e3b3c0a5801b2cae024c6ea8d691bcd016e54587930b8a01243f39649009217143388a8b10c61e4c3f3814b00b61fb436c86c704ba03140bc8d070c1e08d459e858f029e012443185d50efe1e343c28705001630545f584cd17f5031633885c513161b64363879304ba19c4b1780490b8a2a2c3f383eb10c620ec3f68ecf000a00fc1e786451ab22a1c29683050b9e002c14c96572a0a031404588d7079a373c6a48a2291af35cc6bd88d71a892a1e5438e2495171e4c1df87ed0d8e1b3c3aa87930ce258bc76785c50db20fac5528ddd10664bb405f816d195a4a746ac96571b91262e21095528fdb1e4c33880490c8a1094cd396e3040a59aa3c9c6490f260db40df47938f2619c43f683a502ee37c4b178005079e1b64363871104be34ac0b788bd9d9e21de6d98b1b07b24cda3f6c1771be205bcb178ecf1b6a4a74b2b8da11b911e4e2e280490ce258bc002803f0efe1e2c3c687850c8a1ddc212869f334e5b8c6b181e3040a07fc0c78d931b2e05dc0b78aad090e37dc43b934b0f264c1c59347e79a32218a3c9cdbf26f5191ea828d7c8c1f1e4c0248005079e191459587ed1ce61c9465742079a7a357c9b185a71501012615882070ce21b643c6804902d20d4c3078251075a0122307c04902e61b64363864904c2183c0df83fb3276024a307c6d90d8e09843f387e91bba325a1fdcd791bea0bc4721420782ea01261fd82070ce2183c3f1804900aa191c02b80531b2659b445e8ecf0c8e364c6cd8dca917b015c7678005007e011c029818f260d1fb60028df50c9639ca323c64703ee07ac70546479ca607a470e4049840e0fec024860f0c8e1fb40be86710c5200141e78e8b13151fb630783fb0ce2191c2e786288c8f0ac42e786710c1e00141e783fb00922a2c36786d70c8a191cb50856f0ae265144258aa9117a124ca828e1102f1183e1fd877f0eee081c3f682ad1ace183a543c0bb0c3f05b408b460f8ce215c41fd877f0eee081c3f68671084a2a8ca4e4565800a0f3c3228e0f150d098e1318c96840f0ac41fd966d040e19c43f4814b0092001401f83cf0dae1b1c30f95fd09360fac7678c790aca1084233801b00ee34c4746818f1a81159633883fb040e052c00283cf0dae1b1cafe849b0fd21f9c3bf86cf0ea60b2c93183952b12183c57b856519b131e61fd861f2cda012406182628c3f)))) (q (q (ReplayFast.packedGroup 6 0x21162f18c171079210626085e30c6920f62e286328fdf19d43368c8a8fdb4ceca008aa28fcf4e5c38842ff8f522c04260866b0c7215243b3423d8dea0bfca12823c8eeb28744ea89cd1a9e27623aec7232bb91c960758705864e334234fd9c716791a563848a6888af0b3c1ac87990e161ec433e81b713ae23fc440895f002e193c0f982a708ad172e1b885cb2d922dda2e5c37116e664ec2e587a526122df22e5c5cb0a96176c3d892f9136e2574cbc837131ea4c9459e86cd0f32571c3e68c690cd61c9478795411999172e3d88a9b152e1e94c7a85d106e2172c411930917da2ea43668bc11962176cae392f90c6366f46364623afae015c63845c98b8a18c22e3c37f1096332c3f34527a6222ee223ac4e309b911c64a18873125a58c430386051dee4c0a17fc6f5102106763f68bc482571f14b6f40c19c620394b3b8f168177171c2e084b70862067405d847108ea04ac17f836310be49040cd818306ca030460f43638b82149a17fc431096e170405d8471025611d40ce85c70b9217542e08b050336386c1b1412b8bc66524428883d275649e205dc5c103361d74a8182ff10b2214442f819d248202ec6298c4718be31945ea8c3918c204acc2e446da47a4dd454940c1984e30742ee83628177066c17f885110be06742e385c12cee03042ea80bb06c60d940be43639842308c6138283184903062e084b70862282424c973f250e1b4436a87052f3102ee06080bb2a06490417f885110be06742e385c1096e175430b954f0a0a0f3c1ee846d0a0e1a5493c86230dba0d8a34ac71f25025f2c34a81591815141e3ba87870a0d0d8e1b18c4f17a20d7c72743638eca1e7446c87ef0c9a4e2c1b14623908258a462b867d18b10bfe0ce92410b8212dc2f796771dba0bfc36286d10daa5e6438f83df07ba188c2ea85e1033618e42a4856b0d3e224c4229039241244147ce89d101d24284b9a96c5210d188e2e084b7141218bc2ad862285ff59dc76e950303364f1425b96772f3e17842ea819d0b8e170431c85490ad615a445e82ff1d3a23643f78b5932f22d5a3f7cad7184d0bfe9e288bd079e236417f88d718c61fbc61d48d7b2f20d8c5788bd285ff308c46b880705fe06fa46cc76518aa313c59e8c510e16358246bcc2328462f4245ecc5318be3184cbc8c64912730fc6218c4532f2312243bc7ab14cd2116420962918ba315c62c8bdd186921066288c4d189d171e42084758b8e2d6a0cec5c1086211d443085c108621bec38c92cf26fa578407b8e2b0ada06749f5484190820d744e98b5305ea4e42420d503166120d664f921e8447088c79e429b86260a6a099c1332a5520ce301937090571e54aeb47ed8fda2e3240ccab933e91fb62ee8b9a8fcf0dfc42047a18ef60c623c9ca9f330200d215ac2b50f23192c23f932681230244ae0478d826a4d923c5c3f30a791e1633598c315111e0e19787f28e0364ec5a142ad8e4e089a124c701273a082c1564005800a09223bfc00518111d1e002874686270014189428d800a0a323bbc00532c51d7e00288348eb300147964755800a26923a9c00518611c460029712814700140514705800a3bba034c00500d11b860028ce485ff001417f46d9800a342a36bc00516491b3e00289f08d8f00144f44491800a124235ac00514b90bf600282fc8d370014ce740a9800a02a2347c005291d19c600292748c970014bb64649800a5baa323c0052d9d045600281148c8b0014b5f462d800a57da314c0052afd188e0029580863f001418f460f800a5612306c0052a6d174e002924c8b7700144cd4565800a4a7a29fc0050dc113760028790894b0014ce84473842a4f4a231c1270a7d11761e083e888af1374b6644498d9a1b543a94399a97e0e6217cc00507760be41df44198e1e19bcaea43fb972217745cf43cd8f2a50e44d4895d135625cc37399d914ae2bb4bd097c3009a079c25283cc87931eac1e443eb96aa0ddc5b443cd827e33421e4c70930c10e96aa08b688733534c5bf4363b0be64a461b43538f521ec45c742b18f521f3a157c77b0f050ab64ba939c85170d6c14542ab8e2632da131d33b11b909869ca845c84bf1e3c57241ab9d5606aa128c421198d092e1918cfc846b0364734420d81ce280a0eac7810b7507261b1846283771c840ea41ad849611ca0d0c5a525824be43af842b0ed25ff42c1418f865e3372091c3b11cc9045e3748d328107020cbfd40c58c5a28ea041c6b50f41016e07381ac809332ac74f403d985230aa005c6f51055001e01e81a0800b0ac4003800500160ec4b43400b800e00143388623009201cc6d5805700aa1b3c36385cf010655ec3aa966d0ac900162e880070b8a01246d580571d9e014c0c7806f00da01c403986d90f1a1b1c32486710aea173c2dc805b010638043148729000a002c0b683c904c20d340dd83991b261832005c0050b8a001c039804900de19c42ba800b0b9e020c2f582ab0db21b3c02d8629274e16e42cf878d06a627644f689f513aa28544ee83770d35001600385c500e60124338806f0aea173c02d808300aa36ac31496571c02015c7678053031e01c400283cf02ee05bc7268ceb06da21dc69540839ace001a02dc50f009236ac02b8ecf00a6063c0288dad1aca3a644498d8c8037173c700400b809236ac02b805500a61dfc3c5864532da) (q (ReplayFast.packedGroup 6 0x45dc5118301018111767f9810508ba0184939445d95ce3fca229cff3020a0384b4c4439915e229449c88d8882b463c004918d02664a5cb96909287b35b74849434993263fca184c135194d073609794f0838f013c0f1930508060ffc8c584fb230106f61ec8ff282af013c01f83ff26c9022e0838a70810f0024b1087190871017eb878ff2805700ac8c480fd1fe6017c0b282e902d2059c78b8f79231a036404383fd0842106c20a918b2302461409c8452810f45dc02983470181017e01591891fe6017c09c81372316459c210808a80bf3fcc8498105005646240a0805300be459c0a3919101161084043408b8056462407e8053068d021e8c584111fe6021c20d84152302461408c8899113e244448589cb331a12a428785570cde117202fd0930056462402f88a111de022c210842323165c948c8408ba126017c44c89110056462407e814100a6002471f8089011646040ab81c70a1e14c4529918482af0504029802b231203f4044909300be228447781571fe5022e0a080530056462407e80892126017c45088ef1fe6022c0abd18b05e25c9488982052321022e0a080530056462407e80892126017c44c88b1001238fc0de81c70a6614a42988ff32126041402980091c7e4f9c27d84ff231a165c52c862902ae022c219848a838f55243d18646837b14b427f864682af424c8c7857902ad017ea918ff280573fcc02f9093020a00ac1d19167026e05c40ba8f17231a1144a928ab4805700ac7f9818512ca459c17791768057017c849917722f60cec1db8ff30282014c71f94d1060a0cac0cb8347037a0bcc88981c7005600245b2918f0bee15748c541c7a29645ec7bc829104e62d22015d61b0056069406a8ead092106f6094802f05e606f4889405f9fe6059c8bb805f01830bbc8b3405f85d23de40b28f1702d24634aac888326a60234072830524d25b4c8a5401384b61efc33b40098012066c4e690c48013282483180092316004c84981450ab652f2009c009231628248318145002617bc0cd90c50b8a18548c7805f1ef22bfc0f1918d0af2053c71f847f0b3212dc241848913ce27ac8c28975232210149b280e11476271478b405f81b633da009c5c5033643148c691891d8622d49a985ef0fba3c5c0748635029e38fca768f79091a0d249368d8f02fa110c002950480133fcc2a485c5231a282483185ef0012050c00990c50c6618e44f489d12d325ab40828a56802700242e285491412418c02985ef00be463c3178d5523221044060850f2d521554849893712620c04463889b060a45ec8a581eb0232004c0e3958304ce38d47bc40c1a322104407e8a0920c617bc74290932d52144c8c284150286577c018830909cd017e5049063001200ec2f7861b2312103449290932e620414b5488991136143c46083012bbe00bc182914b009a017c43e973903ca4644b19911280bf452c71f805f018238c41338ead091e293c0e68491222620346c84009a2ce12ccb98909300120bbc0b39176924b282483185e11d09002625991670b8a00ec2a485ef218a18cc31c967513d22744004818926ca22e645c8325126512ce2a485c50bde226c45b84b3218a18cc4f481888967459c2f788a312725c7c8c88a0920c62a1c2598a0920c6459c2e285ef114624e4b8f9191113e249401d8549231218bc20685550a1e3a14aef90930062257cae49305110a4a7453f495f8b8a46342f7848f230a12b46e184432b664602259d16714ba3c5c07a8a0920c605042e2918d0bde228c49c971f23222264460854900c215542878e852126257c8c4862f1c62123cb3b91852bbe099c6e1802f230258cc2599113149e452a4afca0920c6108c4af8ade94bb17bc45189392e3e226c45b8a5d14d2018407080d90aaa43147bc861b0906463c289918494d346442118a0920c617bc0c48a6921892a1e2118a6995be0814178911294bb228c49c889f111215242e2918d1412418c2f791890c72103422881410aaa2ad452bc50f193128ee07080db1e2e54147bc4a23830a0eea504c19b141128760b69092941343142f78ff300c704bc031952c938b00140be498b89063de2446c50f19d1068e09e8f1701c2062445c9357138a461445a9353091e3c12099d18b231e068c831851502663fca0d1cff3021a0614978888d1ef2068c4c58f172cee05ac9f993e9302d262e8c6918b0bfe0614319888d1ef2141409e80e1096a110c22891891bfa4fa491a848a911b462c8c6918f0bfe04f406d898b111a5a62501d35133d50d262008f0283470c044e68ff30076459c086918b231e17e417882ef222645dc0b5834902de3c5cc9981a301c2452c442804d26ca4f6c28283fd2b4527c60b783be93d303a406d9189090e3de24e8c403090246124e6c1351fe526960b6918c887303e4232841b2eb661d44d284392b65269671f80f908ca106cbad800500d245dc88982f31fe5266eb3b847f0c9654124c5c5f51dc9257e102895f222525d610482052226082c8b3895f85e23fca496c1250f8e15842a048e58c0646ba46dc5fb0bf2469a1b4c36911b6580c977839b06d2030ccdb48dd9e6e3bf42fc8f3291b708841b480c32a191f7622887dc91b322d42aa80610311235e9a988c11c2a032a0aac33b02a909c61389460917b59dc0bc475f8ebe5e92449c56d0ad22a8a440c6d902f1) (ReplayFast.packedGroup 6 0xa7472584c708ba100c52489c10cbe010222ec79512ba1ebc33a97c30e1e1fec53382e30a21116e98889b912f22b4c0d08a9d2a0628e428e8af888af3aac21a843d0baa4c4422b85d50bbe178455b8aa7259e4b0453e44579d5610d421e870f08a627f42ef8861159d114e503844fa59e277221ec851087301bc036807100e65c0221aca0100ae015438f84ee882b21645904407941a27741ad922687ef4b742f643c78dca0f1a1ecc05700aa1c542774399887616540b498ba871b0584c5c4349aa9e141448c853c863f1ea4ae18c7c85a765345e142a5973a19f45cb429580a2015c75599d71c010a362d18a3e843716e432b420d88764fa44028435289220d414641db8b9e50ba0e3c5d9128226e46c28582837b15b428241a381c2036c79196771f0d05fe372879f0c99040e0f981f70e65026ec9780878ba20dc43d28823103e1b2437c809b0a561574043817f1c92040a043c7a510461be436686c510023a440434133a5ba52ac7668ca082071e94ce386c910461b1436584972a0a060204dc7a528ad021e18f8a2680bf4ba421e4017810e017c5b289f313de0dc4c9d92471752215c42398f5174e2eb459d8ba30e1619f43d4879713ae0d640db88ff08ae0a9415380170e0a193a043cba300be2d9404d8bad010e2d441bb8b151755021e5d18bab02062ddc379808700be2d944f98381327e564c17a8b3a82072e8c02f8b65175651ac59d86ed13e60bd4ac9409bb01e021e04385b917562e9ca268bad0136490c5c3409b80be2d943739593134648944a79928810f2e9c5d5809b07062e5402f8b65059e1e743739593010e2e9438e955d06e62ea4bf8805f16ca1b9cac989a9172a0b3c3ff84d90f5a34ec5d1408793521ffccdc808681372e5402f8b6506b60b3c37387ff13e627bc4fa8bad0e16564c46989ab13462d4448e896b12e648941c0985d170e03045d2863f0f5e4c4451084e109be15ec2be872712f61a24107821b04322cec433946b0566244c5bb82930136070c1f2982681831f1c98a81df24361c840ed822907ee1f0c57481272981026e250990705f5021eb998b8680c70b64a21405fa28e2cecc0f815d02c205644fa82d906ca50c456b8b510d9a08ac5649325006a1dfc5d5879d06be1bd402f980f174e5da45d1405f97522eac5d687a90e26578c2ea8c9b0ba61f1c27683f309fe14f2001c04b01be000a015c02b1f12017c0318f80805700ac1798f4680c70e8c7b1805f1f0201547b880531ea20e341d08f8b041a001202fcf4705e200ae0128f6c801301349fa4005800a43140158e16800b0614043806308b64634060918b000a424c7f9805f2312021c78b80e1139a002427d9181080e113c25a82950bf624848c7858f026617b460b84ae80c7017c002909300c63a1c3424063800a424c7f9805f2312021c78b80e1139a05bc8c684510969017e7f980871e2e03844e680631ef2121c241918f230a017c83181030a36376202fc0052126018c7bc80a109064614243918f0182462c07980d500be10840438f1701c200e44e68145126a071c71b4063810e3c5c4e68ee080bf03048c580871e2e03840029093139a463403185f5231e5b6402f906280c73fcc0438f1701c227340029093231a03048c581850012060c03190632d8a003c5d384b5246a110c7784087800a424c060918b010e05b47f9918d0136490cb6290630346121c8c785f500c5068e060918b000a424c0b6809b24865b14831918d1fe6462474380e92e69026e0029093010e05b48c68ff302d659dc04d81a323123a1c0749699020242ec0b141a3800a424c71f808702da46340b580ed24da002451196c7014611a42454087810e3fcc8c68f7901b627340d19709231d068e00290931fe603048c596d920c63de406d8a02810f2874002c14f0182462c4e68185001238fc0de80e901c2036c8c48f171ef2108423f926d010e068c0be8005090646047f99505230a110cb5841a388ce266caa941338182462c287852d082903067f981332126041406089e92d32180c8c4813321263fcc06089e9069104ce0d189a505a63fcc06089e9026617fcb9a8a230602418a0d1c2d31e2e068c1cc9188834704cc060860314460c040d19062873303047f984871ef202341cc83d9082b5a7c83143d9939a0c04182917b229609cca3043998a1e66fc83184810a2e4612169d33d02673fcc099835700120f645d485ff231a05bc2e885b90b9e424c5e38b9d16fe04141cc82d31356155c48e990487b30f6478b80e1082a418c081969f0a965a6220ac3d91e2e038401c80c1139a002420a89f32d3212d4082909302de4634228918913a25ab49b2850f064a66fc8b344158bfe46340b790932dba0f6478b80e1139a5c321ecc3d9030a05dc0b5918d0bfe39ea1ecc0c113d215240c2817702d6121c8498ff31e562b9a099c0c113d20f64099909302ee46347f985ff15cd0d261a480c087b33c5c0708133212603047f984530c0646241a4d6dd11324d4c2438eb88267152471f816f231a3fcc2ff973520c6553c51787a30fcd0306060850f231e145483185f90a9206141a48f1708a6424ccdf89f102650d268c785f9139a030428991850692062445b889b1fe615241ec816d02650d2607480db13164622060c549231e17e40048b87082a273421c834920c63fcc22e909302de))) (q (ReplayFast.packedGroup 6 0x9e0018001093e181401389510e1648944168a07010e2762011c54b0006176c3d88001093e008c302802712a6254435b87130e164b44912897d105a2934567837508ad008e000859f00460dc436498671c01008e011854b0006176c037806d00e201cc10392cf159e65e456340238006008400085a30b42008c10384b90a96000c2ed8b1932f22bf2011c3710d92172a010c05700a628f4011802100a2011cc1e816306ca1b2402085e1012e000c4128a2d10c5010603985e1012e011cc1e805525ba01c40208a2d0d4e173c0918a19002d048e02b80551c8a280204bc0010972011a043c00306ea0ddc22b89d4808f17840008e01010e011c50a408790ae0102028c00100da01cc2f080510f4a0dc498486ff09a9014600b85d50006285402384432b1a28642298c77145a2832023c5d5000601544ee85e525ba27b47038a00808300049e287a506e24c24700402b810e2192013d2571051009638f805700aa51ca00dc20702c229dc53285a714d5000e21c800300ae01443de884710a2213c4258295148e17ac00b8a01140e279450a8a0d1432324a001c00308d610e2001c439301e000c3de800100da01c4039801b2756009c26a88b3161e2c6455f8c17004a2bf2013c01b30ce285200dc01b002d0096351866d05fd006e9d589e50002015c0288025148e014c841805723ee146c24f85170c0a254c438943b00de006c60b806d00e201cc50384b9158e637c4ee40259012143c000806f0b4600946cf8c17254e17a410392cf159d00962d1805700a6009c83d907f0bfe67342a580252099009e2d18809004e146c28b920f0f7a015c02a807100e617a41038acb259e1a8c8ac402780ae014c8f985f10bfe152c8fc9409004b17a456987b50f46048c58f401b80ae014c78c4003803600060128a07004e00041c089d48003009c02081e51d561754028802b00de01b402b805500e201cc000800322aa455cb8080df0802387c38683750ff6659c4dc89b511aa25ac023800504d61cbc396899f24520f0c04b8ef307cd011e1ba829d073609d485b82170679000e000804100a200ac02b826f000a0e6c1ca804721da43dc868840103d204c40014047808201440158e93025e263a000c04100a200ac02b8055008e014c83e905920f63be406f8401000a0e6c1ca904d20de36bc0f48001191d009e02080510056015402983f707b2009c83b827320b10fde0f28438804f009c02880411d561754012806d00aa01c438583d90cce00141658cab08fe0c8c1d69147141a27643d48799059e0ddc40e91df21c620cc68143d9804e275219ec12f191d0796012804100ae014424a8a0703ca17ac60b801700ae014c39183f713ca277425191f120fa145c90042ff80ae015402991fb22b2145c62541e58bc63aaa013c05700a23b42012c041004e0bfc012844f0886079438b884912aa17542f483d913c9079602b8051319a1b7c56b89d900a2015cc668a5500de01b403880732e020ddc4ea4025804e01048ef805723ba1004028802b01be01548a9805320ee009489781e5112a405217fc041246a2852172c5c53241009e02b8051004e175424a4027804e0e0c21c40278082009c91a8a1506ea4b3c0288057319a10ec91a871905ca289c19e94cd0f2a26d4438841505fe081ca3a82c314490bfe0288057144e0dd4a6689b712ba171417f4415936a21c44db895d0f2a517c96093cf1586167c17fc19b05fd0cf65698a9d25824c4441687a70a41009e9678057161620941ba806f00da009c028807100e6633421486df08760f84c9d8a2d067a10d44da92d110e2113420a8207258250ec563444d8b8a4e0a21ad311105a1ec4559433d95422a445408a8d16e61ebc38793110f361bb426c89b509a61d84bff92d106ae0b3419e95f32996299220ac43515410fde02b805108990f6650689dd279a27b2020c3d90082212c50640418872010422d880907ee218c7558a07082a173c2374415882a11a223fc32f195511a62ea870b145a11a44da992910522aac5b993c9154d11a6404820710e2007a1fbc3d908b6010475585d5109e21745948ba900ae014496798cd153a10ec56992c12792290c41483750e26115c52d43d988b6010475583d910121f2443188370f2a175402b80510bd217ac24b8431040e0fdca1c89ad10e611a45428ac3279a2aaa234c7bd08d22a446498b7288d3128c576989915650fde54a8acf279a2ada1ecc45b00823aac1ec8457109e11a41fb877488d301b402b86dd15ad115e02a8051308d0fde427805700a211bc22b884f00aa0b0c3e4807100e60fdc38c86a52e41117610a828a87b30e743e4805700a201c403983d9144e1c64352875688b7214c50a44578b1a633221ec2cf055510d65168abf15d64f7c56d84158b7211ba020c041082a21644308b18882b217c02084151d5617842ef8071086a194c21e885f00e61ca435380410baa4c444dc897312d61c3c30b85ef30fa196433a84572f421cdc35786e90dca2abc200845b01be12b449089470b5e50444f6445780ae0154028829d098e115c22d826f10b2297a22dc05100a63d3c28b8f9288af216455f40419d5610d421e885f0baa4c444db895d137225cc4b587af0ca6187430b85ef00ae0154023805100a601c403984570e521b9c35385df0bc2116c3ca987d2f8619d4bd08d830f9a) (q (ReplayFast.packedGroup 6 0x246c0cc8203034a389c0dc8e63081a21e406b8e3d062906e620d80ff00ed069605981990406190c31f830d1c1a072c46088b51aee00ec0e78e5b009a02c473385572e8e398c20d8adf00ee374c07c99ed1a5d0666321863f061a38340e588c3117e073c72d80b3028602c4733863d1be606e411881a5081a10447318e710112082c7138199046e34ba0d2c6430c7e0c3470681cb118622fc31e8df3037202cc4648971118e35dc01d81cf1cb6050c026855710f2035c1b98e710d160a9c0d241cf9aee02c4733840901660c0472c830d1c1a155c321863f04aa243448788c71146072c0e781e704ce09cc7138d5301e2500c19a40b3861a38340588e670c8618fc72081e90396230c48380b305a2396a059ce41061a38340f486430c7e072c4618d7705e237cc0588e67119225c41ea8e7111364d2c2ab95b52c6608c401995b30886030c08c8d2f001a02ca104c209010d0b46320863d05a10c36182830c87ab18fc31e87cb03ee1044346431587ce397a186cd7707d2390212ac6410c7a0f52058cd771a36190c31f80b11ba60c5427f84fb09ee0bf47358e4107ae0bc46f9825503960c3470698b31ce1095646188c1113622d4b6e8db92db2095473643158162374c6bb86430c7e18f472d8563060a383418a84788ac7396c0588dd31aee190c31f863d1c820f5c1f48e0d08f3072c461889b120e5b744e58db91cbe14c4b6243e9a53a0bc46f943d783d207bc706929d1be50c560f381a59c4e0ebc73a40b19aee346c0d28e71062a243c1eb8e5b09fe13dc0584315834a39c46bb8d1b11460c546dc8e850a520fa472d84ff016302c417e8df305e239021f4c10d08f2397c742850f0c8218fc1eb83ff2d6d06961f48d77061a396c1eb8905121e228c18a89111b72069474243158aae548a186cd1b0c8618fc27f84f705fa39040fb81cb1c1a0c3418a84dc87d335dc2ab8d1b1186232444d890712360f5c72d84ff09ee0bf472082f11be602c473881a51d0a0cd6a918db8834b190431f850f0a62397c20283e88163107405896332b6a081401981a5066a3794ad943d7828a190431e83d507ae3aec4e583fd0816110c7318e5f1ce218ac07e957b0a620b84aa445578aae374c09a8d768aaf155c1d88e748aaf390409b8d76850b0a14b8d45458f6e217434880a48a5714cc3dd8d9e8a4f08140434521836e2d1a28dc14f303d145eaa087c52efe335c974933f2f761594094443188621ad228ac4ef1606337a279c22d02ba0d42277c5d9002d0456c0b811502f9139e2d283cc89a3168c3b144c98b8a4b6a263c85f0b8a497225ec32f0f76217413c87a3273a1f9cae29339119912d62b185c8896713642ee87608547175402f8c9a8543096ca9f81650b35045e38684a3022e181430482a30542154c2a8930683e307c414444af8ed2160a256d2430b9512a60fc874489432b0412d81f9062d125e2f685393199009e01390cb219217dc866435587e6025a051c0f3014508f61ae821304790cf665f814733dd098e2ed931d29c24c42089c113130e0cbc1bd914706aa098c1de81fb067a1fccb2e80890e9e077cb084263865e1eec07e826286ab0d5408994a30282261c197837b228e0d940cb90bb076e2ffc7844355a946044c197837b05b20d54742855f07b21fca1aac355069e0e9c65f433d828a0cf2248c71332e112161ac89ae88ff184431286270c4217220cfc85f0ad61edc6ab819f32950336b4d80cd0e6911c6430819527d511be2d19630841b168c3ca8c1a8003000410640c180020302234c0010fd9116e000889284470004111445780021e4a229c0011031113e000861e889b000426441478002051a14bc001052d10fe0008566887300043bf443780021d1a03ac00100e90d1e0008346843f000410f443580021d4a12fc00104bd10ce000843e80f7000403d44158002179a13fc00104fd103e0008432880f00042074195800206521fbc00109790f660008b2286d700041b543c380021b5a1b9c001138d067e000819e867b0004539433580025d0a058c001016101e6000807885ff00044ed42e180021a7214ac00115e509de000843684d70004574421780022b8a103c00109e5079600084d0819f0004067416380025d52091c00105c1025e0008ad081130004566408780024882039c001157901c60008ab880df0004554406d80022a8a02bc001153d0156000854480a700044d94035800200d2028c0010111011e00089e0804f236c47291a8804b1e7428793cb004a603c5be40258b46007c4d1879d27961c8c4d692590aee17bc01285c724ca0dcc5af8335169500965bf80238a961eb42384021838609da00dd5d12d65000e3858e3a8003008c012801b000212dc26080210006281c0d089dc804b2854c97801a8043008400180230bba2792011c9ed2482006e01089e50006005c011801b327627b44938a148047005c00180270876008c2ed801b004a280498889b510e25ca40b089d9008e1ca42298a2913f1011e3ea8a068083176cc958526804f006cc9d8a14804700844f2401b8042279400b8a0d0006176c3d8802100de00046cf882500da015c02a807100e6152c01193e90b7212144328161004e006c26a991d10c61aa433291591401006e001882500424fa42dc886500025b0425c801b0082268c2038a148083000c91280871059) (ReplayFast.packedGroup 6 0x59bc1d682312a120a1a008c111001200448ec4015913a040409b811880233a14c9881730b2e326a004ce7900120504b538015233a004402c86190a5a5aac8088031005e040408781372a72470402780612392100405980691e4a05cc44b886480d3039443e40618a5a367c295860f014901660348059039e3c9202cc015233a004403490972022041402c917719da0bc48964059a022016403087db01d606e2034d1cf00d23c9400890972022041400a919d027e02548e0804f080621f40f981ef22ee33b489640958022425c082800901ea00548ce813f0282123c0f695c910fa078c0fb8a8323b501a600a919d239e04fc004814100d247040f682470202404410180b310f901a600a919d239e04fc2018039009e01a4982889f0022425ca91901080d300540594011802a467400481411d0a5b642878539239e29e480891c1009e100c0b28f2505d205a47c491d501b201a407e809511e20044c0593850a4e46fa04ac1e303ee014421191da80d347548e791c90bfa11446f1401580120c148a88397237a00547c48069212e0254139800901ee032c44888c50286572473c86cf01da3c948088105028e476c46b88992e62547c8e791c10c321f846eb40f781ba03da0a3d011028e082c0b191c9239e037cb6641438012079c07bc3ad22ed03b61398b2f2c1608c444888c5149e57ac8964069802a3e240048e852db2059429c8305239e40448e091510272100c79280d90da60eb419580f7000a240c11881c0802b0024077848d1cf20ba484b80152bbe00bc6779011060a099c393915101da184c30c8181239e5cc444c88c1149e44b4034950881db002418082e9091a5ca4456401580120ba484b80ef1cf21b3c3bd81410a5a14e48e791c1075a0e5c0278005237a0d3c00a817320221b4c7928139011e121cb9991c901da0dcc8ed875b11be1cbc1338958802b002429691cf0a724704201850f05d2425c00a96a9202103b639d91be802b121c2fe4009a1b6002400a8143239e4ec407699bf0602425c8de8487027a3e2404a946104e6055e182915081db055c84b919d21b600542f781432762473c2ff91d501da04f40e5901102f200ec24384672b9234348bb845f23b607dc1444157a1b600540a191cf0bfe47542f780090b1e22b41c185ec828700542f7800921b6072c0a296d90286123cb5596a7238200a40ab919d009e436c8088135007639e40be817909f649b4b3b91bf091a526c1ff85ed1a1a51043af917682af5b6473c86cf09fa05f20a1d6d9212e436c7c48309202103e620b87e90fae0c1417e83cb2a61005600490db039603e48e08015337e425c2478f8904aa33da00ac0f92382123c07c91c10286473c0f690db0396572400a4143a1b6467409d80f92382072cb6c9097031222d49a9848f29da3e2207cc0f92db2425c808810521b6072cb4c40f9a39e100c86d804f0012072c8088015337e2b9c84b4015a02200548e740b3a33a07bc07c4015a1b600ec09e9365233a436c09e88b90321002686d81cb0a1e14b429c91cf238204f40278403202200ec00480151e4a02ccab192a081f307a489640b3a39e100c02790db027a17bc9d885ff23aa050c24380f91f12110c2309545237e221c48480b282874ec4243815681f34674808803b239e117c8ed980b03ee532200ac009233a404401d852d239e14e48e08403009e436c09e81cb002a17bc9d885ff090e47547c4846702da425c686917708be476cad396f8802b473c201888d21b50026808852d239e14e48e0840321b604f428780090aaa49cc49780152ea500260048143202214b48e785392382100c02790db03964ec42ff80f923aa0bfc233816d23b6425c08281a5000a07d4c7841a5828603e417f91db20220aa40f8912c80133c9429681a52762050c808803b0a5a473c29c91c10806436c09e81cb0602121c8de83051f12454404696d304e222448bb80090112476a0d2d0db0a5a473c73c86cf03061dec792813d02f20c040868253237a0c147c481a522a1094e2c79933069a42ec36686c7077507b620684812391055e7c490db233a023405680050276039c0c39461116e09bc9a59151015e08c4b04828681db100c2fc91c10902476206ac107009603a4abb4099813203b406a8245000a541407682530dfa120c8e0848723b2055c6b596270b8a00c48ea81ed21b64c0431980e72f164044639907483db17bc0b2862b2022425c8e784030a265aa20abc2532a0a1bf407691bf02ae436c0b985050c5632b20abc253048a001404c927d225a07b4a8286fd090e476424191c102ae005c52285f9239d055e00280e70bde055c12ac1352021094ea82821d1cf21912122d5051cf2091211bce7901d2039c06d91c922ee3e2411b9505048b09141298644846f036c7c480e92392119c8ea85f5090e47620f4d19d03d207dc8a898b323b5080e02795c9091e47020e7c0e501b206e20e5c0e901b606e68e484871f110666201840923820f148df40f7809a0eb41cb8005050e12c48de40b387820ffc1e940b189c60d22043cd77010e0c1c6ce40878aae02c4733830d1c1a02cc0a183011cb2073c72d819903c607ac0f38e711c4e021c04480fb01e203dc7318dd31aa634bc30181a584e620820cccd770076073c72d80b302860c34706804d0162399c2ab86430c8218fc0e588c9118e))))) (q (q (q (ReplayFast.packedGroup 6 0x61241ec80c50eb61e0c4bb8b1115fd03b6197854501ea03e40778113327603b4c0787c9179626ec5b783571332085447b88f511f625e4467896b137a03ec5da88e306ae17bc08087af1a7e13e42ea93a309ae10ecc0341018f3e0b3c4fd8c110de206dccdd8d1481f7656458640f581f203bc08980ed06ae603c19787bb0eca1e7407d87a3324e15c405284bd267219ac1ba80f50df60404082803729420b3c2d3925917e2238465a4105991a2f9463785a71b49040638983d11bfe134a07dc32f0a8903e619780f90a8a03ea07cc36d01f2044c5a4835b001103ee0898b4932762d6c1ad800916a61d940898b49301e18f43ce835716ba2d54598870f0f5e084c53186c32bc628842148b4f0baa135cc0340f9b2762d6a07bc27907020ad207ac85d00b63ba4883805081df0db4076c85d065e1eec02d83bf07b20292073c77b12c10256061809481cb1e5c91b40db909a210206cc6bb0b11035e271892c81ab0edc02183b881971ffc34140a3a67e331204cc44d0b5902562e7821e811f1e8c1e1407b8ade15c402840698dbe126202dc32f10ba1eec23440438766522c1d6804307363ce445380fb0326014402d808f07360eb402d83b327ce010c45380fb032601441d38067062e35c479c8009033601ec94e9565012601a404a8ac5137e22b464d8916812b0c5c0ee871f07de5f5c044829680d30144b3b96a30e3e0fbcbd780692fae5ca44568089092501ee1d993e707360eb41d38043114e019c03d8008811f05a463a407b8566024a033d60321763572021c08f05860acc04c804307660e9c004806700f60eb41cd829d014602cc04a89bb0b4e168c1ad8b5f243e1fda04ac3b3074e00241d6839b0129028e04a8959014602ce5b8835b1795028e04a89bb0e160d6c3ce801f05ce542c4d589a316c219ac4b9922531922d7cc3f958d262217645b140998336005a04ad1a105de4052021c141074e01ec1d6839b011e0acc15e806f0282504c04a814128263a14021983f051d010e07d816902ca07841f8855d253a141402182090cc102560b4804f06321e3c63a408f87660e9c0048067012601ee0a083a701f60eb41cd9603303e42ec9c782d91d0a504c18c81fb1e126054c4181e080f332441ac8c1880d3138c2ae83f11b29019e1d993e680c331941af8bd680b71de43c3878f0f02138c370831a80b3338c3f5404f8ee61e82026c3832431011642593ba807704bc06a40158912028a008c425194100260049075060e4042004c03b2022004486d8015239e04f403080092dfa3e22004c00923b2004486d8061202200ec5739097002a0164022863727d264d4a598c9a808b00540088009107a03cc00a80590022002402285b90b9e02640bc99352176500a022c50500ea060caa792e32c4100ee00a801121b603a407080db23923c947c4809908ca119c28240158022436c02c803b008a371c00a80610166062480888b71136016400890db2dba5b1484b404580c2004486d83fd083a105c2108425237e47048e491db007e013c074806904aa4d9201dc56f00c2016400890db1cf2011418287e9008e1f848a891db01ae03e402681eb23824044202803b0f1901163dd87c90022436c8ce813b00b645dc3d181450022436c00491d900f2019c03d91c91f123c94046804480c3016400890db0012476473c85ef0bf617d42fc91c923aa473c21081451b8e1e8c27a852b05fa01848ce406983ee07ac0ab919c802b03a400a91c880b3002402c91d90022436c03491cf0bf2005a034c01121b600248ec8069239217ec04a40698abe051402c801121b60024059808f01ce038406d806922ee3c947c4805f011209148ed84b904c902ce008825521b5023e04785312382013c29485330a1e004486d800923b239e404a85f523aa13ec27e9011237e33d426e8a531226244443781e3036a54a4896409580b2005a047c531238214cc00880091cf20ffc8df84fb0c1a13fc16c82db040e0452034c0e1046e3c92030c7c9028a004486d807900b6001202cc01100124c0200ac0e701c2036c8bb8f251f1212dc1224011802a473c808813900b24724206800923b217dc008850f0aaa24c49a58061212e059417481691e4a3e24aac91d480c3473c808850f239210348ec85f72d51016600480fd0022092403090970336143c00a91cf0282476480882510272041402881e300b20464034889f02e6173cc5c8f252af64eacce5806d0aa2001448a80e31f125a7424191c080d349cc2e784090332589c8df4059a022425c8e791d923aa17c402c4061833600548e7800923b205a48ea85f1002d0166b9888a3016224042218ea48023066c0084015833600248ec801502e6475402c91c90be6005a02cc009002214a48ec801501ea05940b9929715de425c8ea8579202214c48e0842115be0d1c8ce82f1225a07e4102915123b619545cc4015a02200442948e79002a475402c91c908422b7c195919d05e244b410083b709fa0c4a02cc059212e3c9404780110a6247042878061237e294c445973a80c3005427d91d480b300540b491d4802b3c94008859f0302490c2cf800923b2005c17485f31f124724b8e842108863b64c27957a802305040948e85212e00248ec81112022004400a80ef19de526c1cc8c9a802b3c947c497191e4a3e2406c802f1122223c00a934b233a) (q (ReplayFast.packedGroup 6 0x2ea40018bc70f3a2e3c373880f13464bac40199ab173a4f7c5bf81ed0d1e2d0c0b08b6d00062f1c50582f5176507b65c7803f1752000c5e3879d0dce203c4d192eb03da66ac5ce93df16fe053c5ac85cf018a2eccbb48b4283db2e3c01f8ba900062f1c3ce86e7101e268c975963103d366ac5ce416180062f1c3ce86e7007e2ea40e58161101d072e2cf85a302462e720b0c37f02c25ccc5c7416193464bac0018bc7007e2ea4c0f814f02c211bc5ce403f839600fc42c8bc6807f49040e08bc90dce07a45b6803f11a60e045ac41e986ca451c85d8b4317665da45ac403f973a07045e481e90f3a66844d1922530ba2e3c2f78af5135625cc0e5880903361b9c23f870b16da00fc4698b5901822eec98885d5022a605a050c365308a52b4c0f92b32c061b7c1168159014200d41f9849c83d307a40f5c35f168507a61ad914716d9072e0018bc703962db41ad8009007f2f1c5b68729007e2e742d9836d2f8201e201fc1c117920db45e38b6d0faa268c912985d171e49644d589730dce234c5ac82cf06b61c2c5a1803f070203045dd863f0f5e28820e5cbc703960d7c8a38b4283cf000c5e341cf86be072e1b28008833313b401a413d8b8212dcc4f41338336162a07cc19b10790316061836d0301026e01a80731cb9021e1678799131901e65e08b430dce03e200dc6e7003500ae1b38371323a17440018799010e63d4c4e801700f200ac2ec85770f522094c9d8801033216842158133027a32245f086ef036e32145a4932507021b14062913f0136145c0a78dbb16d1066609e8c6a810f63d4c4e801700f200ac00187a50d92174404383590d3e2cd42d0842b16821c2cc46833b12d9021e04380790056000c00b93250d8a174436498f5313a17643d485c316823c3c1ba8b7d17622d5c2d081b7039d021e04385d10f4a00ac0018079002e1ea43fd870b1a9a26e44db89b512f225744798799059e263426b803f314e1a7a01fc21331560d12015d89d002e01e400198f500561b242e88799007e32045ed8c67039631fa01fcb9b167200fc5cb402bb1ea16fc0f3802b264a1b8c5a082cf00061e641098359176206dc0cc402b8b7e63d4167800300f21ea441287a509ca1a8401585d5029e4be44dc89b7136a25e44ae88f3314e511c59e41e7b1ea005c5b5813d0baa1a8209ec00300f21ea4c9d870b25f226e44bc897303ce2cf43648c69319256bc14f813d1691079e03c80030cfa2a4cad786c917b107761518b98839f031489341cb8cfa06dc38584a30c9d04ce3b6876f0105026e04d85ec80f3072ccd1807906ce000cc7a83710ba25b240e7813319f200fc6034133b3462edc03c81cb0006668cc7a85d10f4a64ec0ee81e70cfa1e5c25187292486300421585a111520f3ca0b85490ac215740998c13023a56ec07241e7b34663d40ee81cb000619f431e807906ce0dc4b6481cf0ba21e945fb87ad0a96032c51a84d7314107760e5800300f20d9ccd198f506e25b240e785d1007f084c1ac8a93007e258c0a788d1030202b412041cf97ca323464387990cfa06dc54984a30c9e25e43868709133a2d245b4877125d231ea0e5d91933462f120ccc7a509ca252c285814f079e0d14ae9865080f30dc436499a3170500fe1678a9304260d64c264003b2764f9c423800306e200fc3648cc0807f4f9c423993b000600fc68798f518320d9c64888571782216403c88cf12f218f410983592462529c9d282410e56112cc544079992263d460c821311ee00ac03c814f2889000ec7a8701007e16fc921837106ce0664c9d93e710ae2f0442c8ba90d92172c00185db171d000e3758003053e2d62001c4a30e166324001897f0f621af49128491186d0666c8e993b27ce215c5e0803f10b22ea40cc866b2a822a220ccc1cb03322eca0e5c5bf2b5e12b20ccc983129a529a09ec66b0fde0e9201fd93b173a04f4c9d93e710b22ea442b8bc1007e211ca7c836731ea0dc42e893250f4a64743718b7f0e16128c21585a1038e24744b98459319206640e582333032322a0e5c359010e62a20ccc9730e161a7cc0c870b0d621cd413498c7041e0dd4405931517a504f6c9d93e7108e2f2201fd3e7108e64ec5e48367327600fc09e991d194904f6c7a93e73276215c5e0885917521764cb3813d32760dc43648cb1152e2a6c318413db27664745f6403fb2764f9c42b8bc10e1621645d486e90946072c2ec876b033210ac53085a110b6250c48f803f081650440e384590b061814a6e8973015a1db4070813d31922cb414e81f5041e08cca649253146d072ec9d93e710ae2f0442c8847039663d45fe81cf3096659a0e7d9cb1751072ec9d836719050706428819b108906e636f822d045609fa0dac2e10eb506964e48635002d0676337820c833310ac2d084a308aa071a015c5b700565c0a0c8c2db306d06263e394e30635058e148926d0525055ecfb911905e6465a0a3c16104ed02860508e35330200d20a1cb1d033904fe2b0855d00d904e61fd8bca826f2dcc2ee8b74825f0b6c26e40df9f0a037c8e14115805200bc3e38462820b03ac0718f2e8203218c00440fb8e32657207cc2130515008e4d685d7004503de3d884d92852268c40a86ab0d5e5042076c85d01d903d6a5e817881df3cac31c801681db4d3c07780ed0ad6005a077c0f70e3629041c0805b065e) (ReplayFast.packedGroup 6 0x9c400b8375003a0b44153992b06de26d416988f306fa032a052c113057a4d3c00e82d1065e03541ab855f05fa1ec4052877b0f120b3415780e703da19ac18b81ff02225444173411183864d3c197855f05fa03b4153801d05a2077c15a899f256e26dcc9580170ae606540f040a5803a0b449a7832f01aa157caf396c52f160444198950705fa1ec41ab87bb01da26bc17381df03a667f405243318baa62ec01541c18b72232a065d5ad0579013634c86970326065c028401d84d200740f383830f82070400b804d12e60cc4153833505ce1c3431e86e50cfa1ccc16997333006451c17e82e1057a13643d683d501950136026801703830cc40e082a6809b0cc415387230bde26743e0804d0706600c2f58ccb05fa079c3b88268866b636c19a827906620a9c17e8385335e005c93281e70b6266ac170433594960cd4c6d82fc866b0cd4170841f0f02638a20fc33532ca0b8219ac33102820cd415e441baf9a0ad219ac2cf09b21ff4287801706620a9c93281e707aa1eb476b826886631ca419a411b8186046a023c7b9329617842ad84e30f7265fc1f68047096a0cc40ca40478986011a208c55b282e61ec1e78ba128ca4b24c4a419f8b82067a206d23d2a062cda1b4c6e72b2648f45b383691679102637380170b4e2e0cc108b1306b60d22203cb5730aa2daa157c2af084a039a200c3bd17c50ffe2dc8f3087f710ec67343f1897e645a1f7c4cd167904d687e8f2b057e05bc0bb8679205a3ccc09a848f1f2a36dca9143e99f9e3bf4b8b8f62806700ccb1343e78046534a1ecc7970cde098a1ebccb927a1089e4b589730cb25e840e1829d044d0ef640d89b506b653cc98b923a87271db43b492d4845b2b5cc0f822d04560564207438988fe0c1a1b7c38f07260012196c5e101410cae3e0996a86434b4443884d084af173c062424780062f020f0c071077906e65cd85a516f90506c22838905b2510c3ae948906ca607c959804d2c0605640a083af19c22ffc12b836f048e07eca0c81e0828305043ae8ad706ca607c0ac8257065606e20f7c22d15c2103a0a0d81f02b20e240a0832d088d0506c0f836502b20e240a041b98f820b641c4960315aa0c8411681b9006905061da8141088d06e6b57862303de06e21eac54b0006361a1e9c5710ade13941978317080e4a7409c43cb934648944d5897312d625e4287870b0dce4be495f85d500be2da4336908f1322267ca2a873314a609b4ab78a4e862750ec97b89ab2d76655a145c5d90b462a3a120d54900863ba207cc5e101f105ee2e2817a821f13043ad845b0c7102ae64d824080e704a42d5810f19de074ca834029806200a409388ba80170c4c2ea883d002e002c78d84ef0b3e0b445a386e700e600246a3836513462dc4109828b0afe45b402f8bbe80e7607c059400b80160db4004981f0735002e59c800b27560b84039835f001101ce5d0870b05c2005c2ea8357001e0afc24f82fb03ba19ac33a87833395002e2ea93ab17421c2c1708043000a0f2c59c829f169e4bd45b1800b06ba0dd400483a3001e05c43e38191022a02ac01a80730f150f2e1b68009228e0e6a1b9d2131e6e481c228823906e50d3e16c834e878745e484c919f0ab23c9a144c739036a3ac46548ca31ca20a221e0c7bb046d09be5fd8c030b4609ba0dac1b51b990c7e12d8d7f050e2faa13bc25b0a92305c6bf828717da09dc5f88795063d0ee64308d16876f066c0be43b38fb214121d6d78b0e2200c436d9946874f10940a580508543198c00b413980860a82015c02b02710406015810080c300ac03042d380560b4a1d2c02b18090e6e01587f6873300ac4dd434380560d0a1bfc02b1dfd0dce0158be6807b00ac01e40938056024a1b8c02b1bdd0d9e0158ed886b300ac2454349805627da19ac02b31c90c6e0158cb2862b00ac9d14313805633ca186c02b14250c260158a0e860f00ac43143018056311a17fc02b18b50bf60158b9085cf00ac5ad42e180562e7a168c02b17950af60158b6e856b00ac5de42a980563182153c02b17850a460158c64851f00ac6614289805632ea13cc02b170109de0158bee84e700ac5ea427180562d12137c02b182909a60158bb484cb00ac62940b3805602ca084c0550212344a12ac2cf0ff226dc4da898d10e21ab20abc1571cf9094e0158b9f172e2e6c1418b9c84932144422411f9e6e047c7cd4245894e19fc39842418bda440a11bc0a5245e011a0f6c14503d908ce8f091e30bf2438a01bc6f30b4e00da10fc5b90d360b7416d8432841355d419442078c7e1c3c59642058ff64894a2c887e8407253478841f78f8e11d2097c15f0b2204bc117402bb25e00aa0f8c7992b7e529a0f7c41f2dcd07b63dd8710839728c4acb95a52ed60c94392406986a2180436a806882c30bd45db4079a482005a01fc5d506ea0daa001c07916da000cc108b9c800701e45b68003178e1e7437381cb101e268c9758161179200fc5d485d90a364b3203cc003178e1e7437381cb101e268c912803f175205845e482e7171e01e4ce5931109222eec0f4d2e916b101e60b08bc90e52000c5e3879d039600fc5d482e7171e0d6c080836d300201e20e5c16100062f1c01f8ba90e52168c2d381cb173a2dfc5b684e52882053c1ad807906da04020b0c003178e00fc5d481610b4607a20b0d811007e))) (q (ReplayFast.packedGroup 6 0x332c432864902be1052018c19b029200e4008954900f6001406a885d032e5af42e7805103c61e8c3e4804500d6326c6c481ed006240348cc907104b208241814031808a066c01c95490292065c028801110ba5af42e7806b1936110c0f187c9008601ec0258fff1fde3ebc05c832911ce23a4452934b00623b6c0b2808b1f71012e022819b007255240cb801110ba5af42e7806b1936110c3f18005008601ec177919f20d6458c8da83031132227c4588889121600c478e81652c4242548d28155081649fa018c0e3016900460cb8149007201440cd95490f460114002804300f603ec008816902ea05cc2dc80d51996326c3e987e3016e00c403489590376012c7634031878646ea008c197029200e402880310022066caa487a3037623f402c8494802300c4022819b007255240a4819700a201640358c9b008603ec3d1807b00e600440fc8969075602dc022819b007255240a4819700a201ac64d81e3000a010c03d810902ca08ec082825b04dd0426084811105e20bbc8944111a0263fbc6a58f428213467c7be91630b52425205bce951b320bbc74d4073833600e4aa487a3000a01ec18b807b03da1e24a834031833600e4aa48149032e01443d1800500e600c4afc96771a6e063a018c039032e0524028819b2a9202dc02c87a3037623f40d596b5006213a435f850a816f052401c80050336552403d802f02521312035c7a309e101660cd8149007255243d1819700a20114002804300f6332c432815f02b6059c06a87d30fc616ec0d38ccf0336052401c804510ca0014aa48ccb02be056c03d8043032e01440b380d50fc61f4c2dd81a700d61e8c272850b02ca37040f680fb016e103c5b9982102ce010c76384a9094204bc1b8870700b22564084879d081104261cc828e816f01ec002819b029200e40cb80512a921e8c6e081ed008a21940b380b680d7066c0a48039000a5524665807b008a21940b387a302ca37040f6819700a201ac05bc4a902ad01ae0cd80392a9201ec00280d50fc60524c108043032e03ec02880451d8e12a402c89590cba02dc397845100d63c2a082d1b3205e0bbc8e8404b83da1b446e083ac807310742108425008a00140cb819b008601ec0a4856f00960c1c06a817502e2059c4328d7f12de0ffc01c8289026e32f2025c41708421094022819b0086133c02597290bda38ca025c41d000a01ec0824045833601142b7804b109e0902022c803000a066c03d954928f2212c3da87a3008a192464e404b800a01ec20e804b020b05a474282de8097066c60b856f1782506cce18017003a2e345cd8bb9033a2ec2002c383000a0e441cf819b001204140b9804b10ca0bbcc5c8c9b206d012e0828173000a0e7c0cd807b009504160cd839f0722001403d81810b7217b464d859280972194c5c8c9b236d00e660b815d0b72305c798815c800b066c03d81691d0a04140029549083a34a468e831c800b1f240828e85033605240b28391073e065c021807b0012042408887bf087e00147d982ef20dd00160028009026200e4442804b0272400c8a7812d0c763e04a01826729265fac7098cad2372237c8d641398472038c12582ef1fc618ec7a38329280623b4133997c82633b7c1778f2082230e7c1c8800906f6024a084c39f07220024021816506f6096c04941058702065c0a48011073e0c4411b819b073e05a40a495f91d0a05941c88375008655246cf8241083a25bc94e8005050e0c7c0828a7b0e5e09da07ec5d5028e326a07dc85d036903ae5db8da5168d02e6098812d1ffd01ee0cd807b01fa10841a3407b872e052407d83b100861d6c0ca8005017204241d1807b05325524475849b07fa04448ef91e510da40548ee80eb03ea225483b83052f7a5a0493341118292002447582990936050caa4841d00861d6c088809302ba13942dc81391a3a34a4b52929d0a1905762f68c9b1d61050e0218005069e4e3cc10822d02ca05a42f68c9b06e50446021800512b20cdc1a7938f304208b40a1816502d217b41b9407b866601ea084c3970762521a05cc3b129360e8c0a483b1032a0e5c004811105325524475849b083a42ec0498043002608740b280b902c64a7418281d92a7e0424339827e82230ec40048043072e06647568333055a04440ae419983fa01ee0cb807a832b065c2ae8346830b034c0cc415db136024a088cf012f19043e10b95b881f7082c0cb83a681ef580c21b815d087103a600e82d0814b03b4065879501da02942d293cf13464bac0cd91010bde130431a92050baa03a49e084e12d3240ca077c0db033603dc38c8b830f5213043ad80ef2ef619ac2a48b3503e22de206dc19b01b503de07680db019721845e480cb171e130407b80fb03d503de05285c50bba03dc2d28b7f25fa377c3358a111765032e43080ca814b029406584c124822e143d680fb1672066c2e2810f01de19ac2a481f1172d039e1ae8efa819713042e2989e8187490417040a5b10e2e7204ac1e705a209c43d4848480df2d9c6d28b3280bb029402e80090226024a02ec0ed014a2c1c00b934f0a92007416882a70e16525417e87b10bb664ac4dc89b512e64b4402e8279094663249ef860b053a0b840c287a3100a139417c405da69e02942b8856f00de030c04a805d04b600bc25d96330781029658380a5269e157c1b682fd01da) (q (ReplayFast.packedGroup 6 0x326c1508017004f009c1778956809700c42dc85c50bd9010601885b90b8a12fc2f68043057e005a018c2c3058e0b24006804315621414aa783df00ca11c403a4015858e0b241d783a7089e1124a56400d87060e3c1ce8375008600240188041001a0e041bd8015012602cc16082c3049a03d40bc8e03010a05140a7859f0b8a005c025805907362b6449e40598b8a163c2de84d5057d012e02e82bd05ce0bf417183530bb6207200ac04119da0dec1c0838f073a00241c1837500860a7404980b3058600540259495048d012e1ad8b6b2b2e2d9a00ac05d057a079c17382a70f52085495f89b511e663a49e9400d80b20104025824d0462010c1ce80311b4e005441c800d1dfa08d47b1400d849a08c46a888b5001a484476440158082012c127824d073a016c02f80e11386350c00a405f873a0104025824d0086016c7698243049e37ac32290f680b719ec02c8041009609341188031073a010c02d8efd2112041cb37934314e1016e02d8df91dd9016e6a8800d916e4d2c45a88a5015e003453840598082012c126823100860e740188da7209a3bac0708187116e4d2c0579671011a40fc33d8f5080974e34020c031071e0e7400482ed05de3f82018c39d072a00c4790838f0012400c179837b223a09340494031872a0e74056838f00860104018817880830e741ca804321a238a477040318cf63e02017c02f28de03c4b3b80f300fe0eec1da8323228e56e4af892b3065e1b34680823b166209c45a38b430e261e743d48361105219ac4db875712ba0c1c3e885490b9100be45e80312cee38d4b8d9403010201f466983b507760cbc020802f030611fc1c480170aea198c39e8092805f0b7401787c700be2b52020d3e9326500c6b3b88bd280664d403e80f5087616e4991400f96e22d1c3ce80e6801701640258365001e00c415d805b001617541ab8041087a0aa2020c2bb0586016c2ea804117a60ddc200404180b60aec14e8d4f0082314202cc00f0f52012c01882bb0586002c2ea829d06ae26bc1738b3100822d4a025c365001e00c400583570baa016c16182bb16921c4c022cb3316da60cc15e400f86ca003c018805b058603a41d2829d16e22d1c0228bb680831e6c02c4031801e002c2ea83a906ae00c4123805d009601cc0208089130221c49c88bb68113003c5df8e2d07520174373829d0e6619b45db4041875200c4123805d06ae002c2ea800f002e012c03986e707420a7404489ab134625cc91287f500824c443358b8b0abe1fca044c3a900ba0d5c0d7407397722f1498889b510e24e445d8404b875200c4123805d00961b9c034c6ed1761012e1b6804b075200c4123805d002e0a741ab806900e602249c8836516cd02264d589a312e648943fa992b0cd652ac0898b6080e70d945b54069875200c4123805d0f3a0d5c02583a90062091c02e83d10ca6005c14e88111356268c4b9922500d21fd4c95866b00d75504cba406996822ec402cc1b70479012e1d48031048e0174007829d176e1e6c0898b7106da2d1c022c521047900c600587c906ca0db400785d5053a00c40748271057a0a9c375809530be0b9c4dc89732f42106c3fa403180160d941b6800f002e175414e83570f2a00c40228bc5168e2dc437399a1042626ac4d488cf12ba08fc025870d16ba5504974866b263a2e4a025c795334226ac4b988d51d066324335971d2a8204ac0108b5c808b0d5c14e800b0baa003c1b680310f2a1ea42e6800b0f920d9400b83a907420e3c0218357080e0adc15c8cd7243614e46d184811b0e04d2018c79500622ee45e28b410f561c3caf240319c5a1b9c34a8537177d003e1d4948a80170ea41c788430752010c0058017008a003c78d817711ba00e4881909f1a4240da007c0430752002c00b8031008a00e47598145001d01160b78f1b2d8a3acc01cd3e915b100c60058017008a2b6421d99c1002e002c01c83a9008600c2022c00b008a00e2018d6c5006101161d49037074246dc1c782f106da4504b048201035a5d647509507005e1f1494982472f160214954928880730e3c1d4804300160e8418b8039209a02ac21d804502d60a141f440458b3a097c7f34039871e0e8479c83a90086005c01c80451e360afcc91814d02ee091c044818b0bf24a22022c043071e0e841d48039062e002c02581a501fe32b4b8180c519360112025c043071e0e841d48017007236bc18b81fb00160db40bb89232c1238640c388b5114a012c07f8cad0596110cbae82671936047a025cbf9024207342fd908480730e3c1d083170752010c00b800b00620db40b781a500722b64022d609122d00e607f93dd195900c60b78f1a801f62e4161800b271a01b400b83a90742010c0078bf3122d003e8a090b10bf612fc89e400b802e0fec1d483a1071e010c018800b001e00448f180390aba07841b2895880731584005c0310752010c78d82bf0016173c175400b8752010c15f800b04a201c2005c3a900860e3c11982bf1e3600c41fd83a1007202243f9836d06ca05bc4ac800b2512091a01cce0900630ea41d0838f008604fc15f825100da04940c440118a2a2f12002c19b008a00441d5817502ce0ffc4328c9b1d7e066c0a48039002255243d18197075600140f6818e802300440cd80392a921e8c0cb8045000a01ec06a87d310ba5af42e780311b82) (ReplayFast.packedGroup 6 0x1541e38265187e068461640558552311462884cd185d010e1488c491866133462a402f95ae0d9401e800b077621841da832b02b2608403f86df069600bc1b2800b077621841da814b2c0613cc02a8035273215d440380430f8e1832021c14b2c0613cc02a8035273215d413f809b1bae14bc56a402fac06088427981590dbe00d40219603044254242798159006a053c0b685cf005e01ec03a84ed0bd901ee27680fc80eb08ec1398bcf07de2f32017d60309e6056401a850107b6043c2f680fd005e0982021c055030601d4aa785052cee0ecc03e83dd092e02c201ed82100fe0d94279960303360184c0f815902d2059401a81c9037e010c56b834b00f614141ee803d02ad01ee36f80432c06201c00281f709fe3ce4298827e8087010c1d8807b067a4bc41a6407f86ca03da03ec3f30a8501de2d188f880e72184099406d802201b403b807f00fa01cc2ea838c80e701cc61e407f805a01b203ec5d909de273c173850f017650d45a5804716aa16941e6800280ef05045ae406d82822d740a0806d16ba17745a6406d969e2d34031c5db2fb2005a030c0630022000c03685d502820c1c030870b30be26dc4ae836501aa0c8c03b879930420d84be185ed0cd652ac17f40778baa0044001985f136a21c44db895d0f521c2c0a0879528720d84be1859f0cd6048c2f6801729560a2c620406182820182036c14105b2510c036806186ca0184080406d80220dac16c94430006005c039985f136a21c40368bcf247a0c02039c5d9169d01b60a0830700221c2c16c9443002e01b4154827330be0d944dc810114da0992036c5a30342484c63b85cf185d01a63ce8254802b005412340298f8e00a2032c77b0535012e0a782568067169437984d90ff20b3c1ad88171352136c4c686431bc2063406c4011802200cc428846a806700cc5b58bc500960a9c8a38b41247a268c0328b8d0a36624a032c069054e00cc5b59147168248f44d4895d135625ac008885f17821e545e284e30bc250d43e3806480d30a9c0198b6b228e073c5a0406580ca2ee2019cbc50022012c153803300d204f45d88b8d0c7a1bb426c87b1144101a60198bc5009615dc15381b900222c5c5e0943f171a156c07c4033978a00440258577054e217c5e087950f5200cc5be81b90de64f3cc8f89ab13462e344b5922509c6156c2f094350f8e035cbfa853d17722d5c1f183ed040e609c393838100e2083c9b44033854e004442f8bc10f2a0cdc5028bb12a0600cc17a8b4080471764a368321134626d497584af10510046011804b0aee01a4c08801080d30a9c025801700da0c844da85a3004601a440989a325d660445e288f926224b341ba8bb9029e01cc9748e3880e70d941a7406d802e008c03989a300da2f14153999306b62daa039c04b054e646c5d8406d86ae0a9c02585a325d6489496688f9029e0cec1ba834f16d501a603482a68047012c1538b8d002e008c03940698f362ec2011cb8d002e008c5b582a7009601a40368bc080d3005c0118b6b054e012c2d18cc924ca0dd45198b568047005c5c68069054e012c0118073924e2f12034c069054d008e153804b0b461d745e0879d0046203a036c5a306b60f9a033c7950b4613643d6820d0a9653f46ad85230c0e1814202813b3081012e02599c51735019620c8bb08097012c5cd405f86ca023a02dc14f043d012e920804a80670a9ca81803314e9012ecd582a7171a2f143ce87b130420ffc5b5814f059e0d6c2e180e700962d5a02cc2290529012e0098b408083053c073400d877e003406a4039935251b2019c35b19b500b61bd832c80270e041b682b3005a004a018d8ad07fd00b60b28342804f1b9c00b94391022168c1cd40158196079a005c2c305760b1c021801500160ea422d83b9099617143a4874103ca18cc0138365037a141c23e80a90c5a00cc1174027802a002c021845b07721d043a484cb058617140bd85070eb10056006804101aa1d3439f8015005a009c02184452bf604fc01882c305920fb42138a2b07be1df4440402780620b0c01383af29a2024c0044027801a0354430873f00861114afd802d00620054013813f05860aec16484e302f205f4b3b85cf0b725e9436c809f0a121df424b84130a7900b60188015027e138c16182c705920034021803900ee0354222873f02f205f42e797a5005a0f84284403980da00e4020c3af00620034161804302f205f42e797a5013a00241a88092807300540218d048063005425582bb058e0b240068043006200e40368d0500720b241a34039802a04fc021800d05920b1c15d84ab00620fb43e38a2a806300c41f683f10bca0102018c10d0e3200e403b85e50a7257ec222829719f600c2020c719097e289c67d86dd295a10d201cc719021a01dcafd8445093214ec6e280570063580c21a4027909e1c5a00ac00d004e603c22d82c305760b2402180150062012cb8d80390bda16e40af8719156219c404c822f03525e1201cc017012600e4020404b80860b0c0138031002a603c22d82bb07fe326c2f680930083436480690710346280a018c1452d8a62c40254015858e003400a80672d8a5342013d80f006216e42e28041193617b400b804300b20ebc3a8802680b30034164834701a9009e0138662809704a441d80f4808301043a883af006216e42e280430096)))) (q (q (ReplayFast.packedGroup 6 0xad44c8899f136e071400c814f0a1e03a400281e70f521fec1868309247e0b840a9815100ab25743cc80870f9a137c20198228063053c4db895d137225cc46a802b003203a400281e70f52007402a8377286a48fc96e94ab002e0a8c0e181d7256a269c06e80c729da224401895af014609e2018c019286a005c1fc80e9000a079c3d4830d061200c413485510aa60b140f9887a80ab006497482e68057006407487130e1e0b9c97482b4803303a400281e70f521fec17e8019029e00ac35987130e1e0b9c15a92f52a820af4134866b0f2e01544db895d263a005c92082e109b2021a02ac01d0032053c074802b00ba1c4c17392f5057a1ae4167809100b500c63e280e9000a079c3d480cb0cd61e643e6402b8032053c494802b04f203a400281e70f52007400c814f00ba20a44da92d105fa0b8426c93df2782005c2cf8799303e0af419f82cf00b60d5c1db402b8032053c17e80e9000a079c3d4801d061a0c2422182690f2e017441489b9136e25cc495895d0056573433e87710dca153c2a687cf318e1fd408187de805700640a7921f05c20bf400281e7003a010c00b85ed29fa0f8c056401985fa00140f3801d010626e44db89b511aa4b4402a803105c200ac2c295f3085a1b0435b86bb085610bc3cc80e90ff600140f387a9057a0b8426c895d12560c34184898d05ae0b54434886b003222444a488ab1236017c32987c500da19acaa096df05ce0e640e1827504f60374064406d8f9e1f34538997a80bf09e4074800503ce0ad402f82630b5d017e002866b0162016600580b480630bf4041805500b21f1415e89b511e626dc4ae80e9000a079c3d4801d0f320b3c23b82e72a82077c90d87210cd613942dc80310f9e1f3419185490702013c990809c80b30ad42bb805f00b1018e16780930689017e00281e701d20f641344055b0420bf4041805500c601e407482b50e1e26d4968801d05c24954af9859f0856017c13c40639372018c8a3827080bf017c03680d7011e01d42f689a12cee66d2031c2b512e600140f380b10dd62f7c17383870e4e089a02ac2fd01d20074031837b010626d496882fd30420d94c0f82e109e6580c0ac95f30856015413c408381d200140f387a901060af4053931110520ad43898a5105cd029e07482fd003a018e031802a81070b3c0418079012303a400281e70f525fd4173833726220ad4abc8092810703a400281e70f52020c4a288fb068a1ae403c882881070bf4074800503ce1ea4a8882e70e4e0244041837500f24c4415a87c503be486c1fa809c80f30bf400e80e900f200aa041c0e91062020c17080798bb601e204ec50d04d6029c1bc409181d20bf400281e70f52007402e882d262220a41ba82b50d6e0244af982e080b700740a7805b068223ec4de805d010703a400294cd03cd01762ea98b90055016e0a7833705fa03a400281e70f5200741ba839900ba077c0ea83310f32024417084d90106016c102859f0a92265497897748123077c0ea801d006101760a782fd01d200140f387a90ff6007415a870f0122017426b8331105226dc28880978cde09a2048c0050f32079a02ec2fd003a03a4259876105c21394198405b8f5255040ef866b03aa1f341988205132901660618016800b03a402c8091000a0d5c071805d06da005c13882cf042603d417e992b136a23cc02d8344800b03a4048832f013a0cdc1cc837500b2025c17e80af076a001427281c0815f03a4071870b00ba005c42a80910f920c3418482b304e266f4134409781d20244197809d00ba038c3dd8375066e0e640c88059003a00a491f85e5307a60fc393815f012e02dc22b84ed057202ba04ec09d01eb671402c409d813a1e3c02e801701d2038c38580f50122016417e8855136a23ccad682710b72087c0e096c507a503d604e830b05b61dec02c838105ce03d417e87bb0b72087c2af9417012e0f1451540f580ba005c04882cf00b203a43d885db00b6207204ec69b00b1024602c98210579017e036843080b30b84074805d062a024402f82bd04f203a4071870b065e1eec3d1809d0abe1fc433580f3092220bc98882e706ea0ad40ef81910e4200a434b80590f8503ce4dc897909c6173c2818269079e05fa04ec0e905fa1ec4c2e84d9136e13e4134409181d2017418a801701c60b841b3842b038e64b417e8091094a0af2048c0e912e656bc38598c903ea1ba4251891d31ee10ac3fd809d05ce0e0406082b50c7e62a4048409d88561fec1bb82150726261202ec85f00b9010e005807500c20272008c0430021004e394801281df03bc00840db81b60042052c0a50021002e005801081e31ca412940ed8e520402071c0ed00210386c32801081b3076c00840d79a72004206ac7910021028e39480a2819711ec00840c58d26004205dc777002102e63aa8010816f1ca41a140b59bb60042058c72906fd02be3948d6a815b20fc00840ab94de0042054c6f70021027e5858010813b63b40084099b12e004204ad80f0021023ea9a8010811b192c008408baede0042044d721002102164d8801081034c9c008407f90ba004203ec74b002101ee3a1801080eb1c6400840738dfa0042036c6fb00210186430801080ab00d41fa840e8087002c039403d86560502017c36529a201fc017814100c201b4008814f007a60841b280bb0086) (q (ReplayFast.packedGroup 6 0x13e39387c7009e14f424e854709260514ce48aff03a60a52027c72707c60fb432d81c30529009601787af0e1e18fc011801d000a1e7400b88250ff200941cd8b63059e544429a8b4f06ea0acc10e804d102626ac4d489a312d6263491284d72622175456c872729221f1c14980d30386074c0ec865b07c614f42a38145024e2bfc22b404da8d60d62012c02f0f5e00740028017004a167c2d3803706b60b3ca888041100a10ec070808d16950106002835b0f5e18fc3ce86e70b9a28842ea9852806f00045af4025805e0074002894f262226d4438946d28760092017c023003a00143ce8017104a2e645b48805059e00bc2ed8b8b087648fc921814f0b3e039c2208b3f16aa004c046402f803a2da41678023173200143ce8017077a00bc2d38b7b09ca00dca208041167d00be00e800516d20ef41f5802317321e74412802f167e087402687b100ae2e2c009923e809b001454780b8805f00143ce801d16d20d6c00b8813135a21cc4d4895d059e27ec4ff80231732039c0a7802f151e038c91f8bbb1716356c2a5931d064e0c9430294670c0d00be002879d059e039c0a787b1247e2e2a011c01d000a1e7400b88250b4613bc9f680230126204c1908967136a4c44017804d1a122da459f82f5175d0136002879d0126204c4d589790063550433592e9166e529c5c4402f800a1e740498813135625e40178441166265d433594a716a500be0028b6130fe00ae335806e8047005c00e80050f3a4fb427785a30056203c4d192252622008c0178b6d171e2eec22081e8805f00c43358017000a168c277801d004600bc005879d0056203c4d1922500ee0dd498889a912ba0ac4191836d04fa064c0cb808b07d6031405580508063005c00e80050b4613bc011802f00ea002c018879d0056203c4d1922500ee0dd498893ed01120134c1c997501020354243836d1cdd01360028b6d171e2eec2209579310100be0178004804700c400285a30f3a00ac40789a3244a01dc1ba931127da008c220836d001201fc38581a1006e01ac01fc00900fe19ac3f2895b053a01341da403787d651ac5bd4023806200142d1879d0056203c4d1922500ee0dd498893ed16c22da4c3f83f925ba0214335870b0342256c5b3929d00462d7c14e8e4f085202f4a6d832f079e00a404d4031800a168c3ce802b101e268c9129311135225744d5897327da0d5c1ad8b6116d261fc1fc92dd0cd607fc5b3990905da0ac45b6809f0e1606843998b5f053a046a017cc77000500ae00285a30d561abc3768023004b0d6c5b3401da28e608400b800506ca009459c837b21761bd41af923d169e00244d18713244a21545c280a10baa60e400e80cf173900968a38365002e13bc85d80050b4600943898005303e053c916866912761ea407186f5168500961bd802e803b4c445aa81b332e50066002802516e500460028b83006e2d72003c2f516a500160028011005a0062002c01101d200140f387a90056001c95e83751052175400c83990ab6138c39381150f8e65fc2a083ed07e60494038801d006a08a4d14401d80e25e1c0e880d100a10046074800503ce1ea40158007257a20a400c8315100a48fc413843b029e0ad400882bd0732007404682710426018c47b8979305209a200ec0e9000a079c3d4802b000e4af40088399003220a418a843b247e13ac2ea801d0026024cc0380ec802303a4015800503ce1ea40038829062a00fc95e4007800e0af400281e701d200c4138837b009e26d496889b912f20064c10981f15ae00440ac82e1062a053c11580170b0e09e40f7826930520ad2027c007057a0b644db895d137225ac00c87c7000a079c027838714a20ad432c81c306320c8c3cc97c2809f001c15e89b912e6006400282e7228e09c45ef866b295602c2018c007228e0af2003c9b511e603a419b800700620b9c1cc84728063016c00389b511e626e44b9805d002e013c01893d2809f03a402a805d062a26d496882e1000e005c2c3827900b626dc4ae89b912e625ac00c800503ce1ea41ba805f056a02c432c81c30f325f0c3e683230a92013c079405f80560064abc80c10dd609c202ec9b5000e015402d805d06ea0b8447989b712ba26e44b9802b003200140f3819b0f320b3c02f83450d62084c060827125ca0ad202fc0e9066e0ce4049946b2af209e415a831b040d017600c80e90bde143c00281e7061a0c240e5826880b7001c19b89b511e603a402e805b07324f4a02dc05d000e0cdc4da88f300c60e044dc896b01d2001402d81e680bb26e44b580e9000a079c10a821305ce09c41c0805baaf2026415a81c3305e09a202ac007066e26d447980e9059e11dc173805500ae09c4109806280af087405c4055936a23cc074800700320b3c23b82e7000a0cdc4dc897330f6005c018806328d655e413c82b501620472018c3810056006400280e90d62084c0608271016251acad78278800f00140f380070cd60064a5580970569001e003863d04d1001e0a789b912d603a401882b5133e070c02d82e700ba0b840a88153066e26444db895d11c600ac00c87c70a1e00140f387a90ff60c341848799059e021c3e687cf09be16042018323064e001c1c08319032200a43c4872700ae01541f28219122625ec44d86e3023214fc17b821d0125017691f801880b703a44dc896b0062) (ReplayFast.packedGroup 6 0x2f24012982b004100460018007004e02cc5b88025000a1e7407199a1134649640088023247e053cc0e801316b9008e0018007004a009c0598011000a2dc41679801001d004600280e30f3a66844d68873135625cc4b589a90006001c5b882cf0ff22e4cbda8011004600045a340118f46000c0038b930f66038c3848017000a0cbc402879d17060044204811d094619ac4c4854903da181418b85192f91009ec1080258006001c00b80051742168c01280e31792009c8a38b4733c62eda013c003000e00140148b830de6009a014c02b004a0362013c025005601cc00b8005000e000c5d085a301c602cca3689a912ba26ac4bc8b71004e13645c98bc90f56002c0088bb70cde5034a2a82c5079e06c4191802909da088c95740118006001c00b837507020042015c017000a001c0018ba1003b168c059946d16e200745a34027800e000c01280e317921eac00b80051742168c31f87f9004e2dc405980870071009e0018007004a038c5e48005228e2d1c91e89ab12f260a45db4025802e001400380031742168c31f879d142e286c373801f13464bac01284d90f660a344be96311442042a012c003000e2e4c00b80051742168c00f89ab00422f244bc80050f3a000c00396a1079e423c5db4021802e001400180070e121b9c3ce87ab33b219d42a583d706262eda00cc35b0035000e0108005012a0e0c66480030f2a005c373803d19a65ccc2f485d5004e26ac4d489ad12f225ac4b9892b12ba21cc01580252af200bc4ef8b4d16c2278c5c2821508ba168c08b804b003100be0108017000a02541c18cc900061e5401e8cd30bd2009c4d4892b12ba26b443997330baa26ac4bc896b12e600ac012957906da305c37387ad0a96356c98e83270cd65f5c1f1848f090253f42928b4f16c60e6c22e8f8501be4912010c005012a0e0c66480030f2a005c373803d012620444d589a9135a25e446788d512d625cc495895d10e6522c66997330bd217540158025005e008498e866b2fae04ac1f181c329fa2d3c59c82110e1a0a7c5fa98c933d1008600b8005012a0e0c66480030f2a1b9c40889ab12e6522c4d4892b12ba26b4439973319a617a42ea897912d600ac012802f11aa233c4ef8b37169a278c5c28bdf04221c3414f8bf50b46045c335971d004204aa015c0050f2a19d41e4811d00564c74b5d959c805f0e0cb998cd30e461f04401921b332a077c24783f5075e0e2c0ea831900ca08a4024402b800a1e5433a931d171100960028b8b13f6019c5cc402389ca16d43d18203176d007650d81610009001e002879d003a008c012802f000e0e6c5b18813088226ac5a789792af2550459c866b294e2e5a003c02f004a0074002879d002e00dc40989a3244a00d4015804108822cc44e9800680570074012802f006a00c4002802b2a8100c60028017003a00940178037006a1e7440989a324b248944d58979087600c442a86b90436018a01ac025104e0094002802f006a110402295791699011600b8005005e00d4167879d006e204c4d19259244a215435c843b04360d1201ac0050f3a005c012801d008a00d45af4045803a00143ce802f002e00dc40989a3244a009493b804196921c4c42a882716c100de012801d000a1e7400b809306b600dc01ac805000a4f444d192250876209c5b0992b10aa02343898b48805f0074002802f006a024c1ad8040806b00bc00280170b4e009400e803500820114abc8b4b30aa234c5bf86e701c501160178001006901060008348806b00bc002801d006a2ccc1a4923d27ba26ac2ea8b6712f2529c335804116921c4cbb480e300890106aa08024806b00bc00b80050b4e00943ce82cf006a2cd449f80e6806b0b3c002879d27ba487c2ea8a750eca053c1de82ab135621d4073837512e6083c35c8b31262a02ea017c005004a194c011801d104a0e6c5b189eb059e07741558b4f009a00d2012c023000a0094027802f13d600d659c923d05ea2e5a017c017000a00bc012801d012600d42d3804f059e167c387879d008224a40a780e7166a038c9ee8b430baa1d9429b404f800a00d400e8025012600bc3d7870f00461e745998b6306921bd4cce93dc806b00740128093005e1ebc38780050f3a005c40989ab1346233c4b5922526224b7c42a85d5006a10ec0278051247e053c0298b3300aa1ebc002807507962d9a02acb49042201541f1865b04da4e945b34055893a38d42494053800a1e74167951101ce2cc2028cb610b862d32027c017005e00143ce801d004a024c40989a3244a4c4401a843b100a175438788550f5e18fc39380510a7e1b8c0278b61166e0b3c51080e709ae62f2027c017000a0074017802501261c3c3ce88131346489442a9311006a014421d85d5135625ac3d784eb009d014621d80050f3a204c4d192252622175492c820f044a08a4029814f00c62d841aa80050f3a204c4d192252622175421d82250452014c39392df06ea5c4414080d109d610ec3e395cf0a8e67241748347300e0ed201ac017005e00143ce801d004a024c40989a3244a4c4496f83750baa26ac4b5897913521ebc387863f004620943fc8b6316722b6416795110dea084c4c68b4f12f6135c214804f044a08a402887c707c60fcc32d826b006a070cbaf40518e1e1ebc02782250f8e008cb888547024e06141e79231172d))) (q (ReplayFast.packedGroup 5 0x14742368b8b033e0052001c0010b8a0014001800716e6002c0009241026e64a44da887116ea13643d88069247a2d7c8a38b34800f000c000800b008e0054000943516f619d42f0870b000a066c264802d093e00645af400380024904005870b000a003442f80150006001c2f09435173219d40cd84c9005a127c1cd82fa800f002c0028001001a217c00180150f2a490438586e7170a002400899a110ee006c4d589a3173219ac4b992252a821cd45a7829f30ae001a008c00b000a1c2c3738013002226aa009c00b00260012008c973054a1cc2004c00124820014006885f002a1e543d480030016005c38586e7093e00443b3800930be14dc4da8871002500262a480010baa002200bc00b000a265c43899a100270d7c3ea80068023002c00092410549000e000800d10be00543d480050f2a002c38586e7323e0684c4a85d5135626a44b9895d000656ac33e8784801b00040068b17002900363d480050f2a0004920800b0e161b9c2f7819b002217549808633034a15242b4856d09860fdc0f1800d0b4a647cc4a91011056277c4f189ab13521a1c4b9895d143e0332006c00103360d1c006845306ae0d945a7985516c5004600580050f920684078400b8002001400580610086003c05280ee801f1714000400983361722003cb63228e2ce2001c19b0003001c001800100222eda000c017000a00240718003000e003c5d085a300022efc2718013094a157c97494ab25ba02cc5848b5d061e1c341b6803e8023005c002800901c6000c003800f1742168c00f89ad10e6268c97589a9125626ac4b98001177e1c7c37387a3065e0a8c3ce8a17172617b426c93cb12fa58c45c184290d6e091400887311b4a4bdc24f8b47079e1264abc87032cee5fb2008c66b0d025f5c4c483e30a92147c302803b0c0d0026003800300022efc00782a3174200143ce8017179200245c9820d279619ac5c18bb70cfa0162004c003002e0014003800f1742168c0008bbf25d252ac1fc92dd0cd60044059801306da0024076807b001601f45db929d0152097405f86dc8027001c0018001177e003c00b8ba1000a52ac335801d0023005c00280070006003c5d085a3228e03aa007c007000600045df88270006001c007982116e1003e0018007059e0cdc0008bbf000a00440a7800f2af22d7422e86ed176d004600183fe800300140018007002e009c059801117920004a3689a912ba004c5c9854b01ca2eda009c003000e009c0598005000251b44d1925916e20b3c0128013247e053c0078345041e02e2000c003000e009c5b882cf004a005c00285a71706487c0a78001001d004e00380030022) (q (ReplayFast.packedGroup 3 0xe0018001000e540c5a3819b000a12dc5db80090019001e00085c50336000c0028b83000e1e745e487a3098e00242ea849f082249045c993cb1741001e0018b830016001400085c50336285c50d85ef0f2a001c9208b9317421eb426c80331a6a146c5b8400b8002171400280610149001e28780031706285c00085ef000a4904a1a8ba109ce2efa001c0010006002c1b180068017000400184b72482002c0028b970336540c0048b39001b11b400a40078016001c2ee985d136a21c40008003096e002c002819b06d2002414180148013217c17240078002000c002840d0002000c5c4800b000a26ac4bc9503166e) (ReplayFast.packedGroup 0 0x40cd80050006092400040058002000c00780da8007001c00180430001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39160 : (runProg 6 (evenMask 217) (s39160,get4 s39160 0) p39160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u117 Z3136 117) 121),(R Z7126 u74 74),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R (R Z4104 u15 15) u79 79),(R Z7836 u64 64),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z5171,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2469,Z6390,Z2469,Z2469⟩⟩,⟨⟨(R u68 Z170 68),Z3359,Z7287,(R u68 Z170 68)⟩,⟨Z1158,Z4484,Z1158,Z1158⟩,⟨(R u103 Z2008 103),Z5562,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2679,Z6602,Z2679,Z2679⟩⟩,⟨⟨Z387,Z3613,(R Z7485 u64 64),Z387⟩,⟨(R u91 Z1373 91),(R Z4692 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2179 106),Z5848,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u117 Z2788 117),Z6796,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z3827,(R Z7666 u64 64),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5000 u15 15) u79 79),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2313,(R Z6146 u74 74),Z2313,Z2313⟩,⟨(R u121 Z2937 121),(R Z6991 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3208,(R Z7156 u74 74),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z4134,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5229 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2492,(R Z6446 u64 64),Z2492,Z2492⟩⟩,⟨⟨(R u65 Z212 65),Z3418,(R Z7397 u64 64),(R u65 Z212 65)⟩,⟨Z1189,Z4508,Z1189,Z1189⟩,⟨Z2042,(R Z5681 u114 114),Z2042,Z2042⟩,⟨(R Z2714 u114 114),Z6662,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3690,Z7523,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1393 91),Z4724,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2212,Z5962,Z2212,Z2212⟩,⟨(R u117 Z2845 117),(R Z6838 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z814 1),Z3868,(R Z7704 u64 64),(R u1 Z814 1)⟩,⟨(R u96 Z1643 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2350,Z6206,Z2350,Z2350⟩,⟨(R u121 Z2973 121),(R Z7038 u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3260,Z7190,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,Z4187,Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z5287,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6493,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3498,Z7429,(R u78 Z269 78)⟩,⟨(R u96 Z1222 96),Z4622,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2064 103),Z5706,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2735 53),(R Z6710 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3738,(R Z7565 u64 64),(R u68 Z577 68)⟩,⟨Z1469,(R (R Z4917 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨Z2895,(R Z6895 u74 74),Z2895,Z2895⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z3938,(R Z7753 u64 64),(R (R Z916 u90 90) u114 114)⟩,⟨(R u1 Z1663 1),(R (R Z5051 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 Z2385 106),Z6274,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7070 u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u96 Z3310 96),Z7232,(R u4 Z154 4)⟩,⟨Z1126,Z4250,Z1126,Z1126⟩,⟨Z1961,Z5310,Z1961,Z1961⟩,⟨Z2660,Z6542,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3563,Z7459,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z4652 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2752 117),Z6749,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3782,Z7637,(R u78 Z635 78)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z4970 u15 15) u79 79),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u106 Z2272 106),Z6090,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2916 57),Z6944,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z966,(R (R Z4086 u15 15) u79 79),(R Z7790 u64 64),Z966⟩,⟨(R Z1761 u114 114),Z5111,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u103 Z2432 103),Z6333,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3094,(R (R Z7094 u64 64) u74 74),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R Z7132 u74 74),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R (R Z4110 u15 15) u79 79),(R Z7842 u64 64),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R Z5179 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2478 u64 64),Z6402,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3376,(R Z7306 u64 64),(R u68 Z174 68)⟩,⟨Z1165,(R Z4490 u114 114),Z1165,Z1165⟩,⟨(R u103 Z2013 103),(R Z5573 u114 114),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2684,Z6622,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z401 1),Z3635,Z7501,(R u1 Z401 1)⟩,⟨(R u91 Z1377 91),Z4700,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5855 u114 114),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u53 Z2807 53),Z6803,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3833,(R Z7677 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨(R u91 Z1592 91),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2320,(R Z6160 u74 74),Z2320,Z2320⟩,⟨(R u121 Z2941 121),(R Z7000 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3232 u64 64),(R (R Z7162 u64 64) u74 74),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z4158,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5250,Z1871,Z1871⟩,⟨Z2497,Z6454,Z2497,Z2497⟩⟩,⟨⟨(R u65 Z219 65),Z3425,Z7402,(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),Z4594,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨(R Z2718 u114 114),(R Z6672 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z541 u79 79),Z3716,Z7528,(R Z541 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),Z4728,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨Z2859,Z6860,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z849 65),Z3876,Z7720,(R u65 Z849 65)⟩,⟨(R u96 Z1647 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6222,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u57 Z3000 57),(R Z7047 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3295,Z7197,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,Z4220,Z1110,Z1110⟩,⟨Z1929,Z5291,Z1929,Z1929⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6506,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3506,Z7438,(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1228 96),Z4630,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2068,Z5792,Z2068,Z2068⟩,⟨(R u117 Z2739 117),(R Z6730 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3745,Z7576,(R u68 Z590 68)⟩,⟨Z1476,(R (R Z4923 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨Z2901,Z6902,Z2901,Z2901⟩⟩,⟨⟨Z940,Z3967,(R Z7758 u64 64),Z940⟩,⟨(R u65 Z1698 65),(R (R Z5055 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2389 78),(R Z6290 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3052,(R Z7076 u74 74),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3321,Z7244,(R u4 Z158 4)⟩,⟨Z1131,Z4393,Z1131,Z1131⟩,⟨Z1966,(R Z5526 u114 114),Z1966,Z1966⟩,⟨Z2665,Z6550,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3582,Z7466,(R u4 Z352 4)⟩,⟨(R u26 Z1294 26),Z4666,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5830,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2756 53),Z6762,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3787,Z7644,(R u78 Z682 78)⟩,⟨(R u78 Z1534 78),(R (R Z4974 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2279 106),(R Z6102 u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2921 57),Z6956,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4090 u15 15) u79 79),(R Z7807 u64 64),(R u4 Z978 4)⟩,⟨Z1789,Z5131,Z1789,Z1789⟩,⟨(R u103 Z2441 103),(R Z6346 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3098,(R Z7110 u74 74),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3180 u64 64),(R (R Z7136 u64 64) u74 74),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R (R Z4114 u15 15) u79 79),(R Z7848 u64 64),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5185,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2483,Z6414,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z181 1),Z3385,Z7341,(R u1 Z181 1)⟩,⟨Z1176,Z4496,Z1176,Z1176⟩,⟨(R u103 Z2023 103),Z5585,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2697,Z6634,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z428 65),Z3642,Z7510,(R u65 Z428 65)⟩,⟨(R u91 Z1385 91),Z4705,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2191,(R Z5862 u114 114),Z2191,Z2191⟩,⟨(R u53 Z2819 53),Z6823,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3840,(R Z7687 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1635 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2334,Z6170,Z2334,Z2334⟩,⟨(R u121 Z2945 121),(R Z7026 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3237,(R Z7168 u74 74),(R u65 Z32 65)⟩,⟨Z1076,Z4174,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5256,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2502,Z6466,Z2502,Z2502⟩⟩,⟨⟨(R Z250 u14 14),Z3441,(R Z7410 u64 64),(R Z250 u14 14)⟩,⟨Z1209,Z4602,Z1209,Z1209⟩,⟨(R Z2054 u39 39),(R Z5695 u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2725 53),(R Z6686 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3726,Z7540,(R u4 Z554 4)⟩,⟨(R u91 Z1429 91),(R (R Z4904 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R Z2880 u64 64),Z6876,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z864,Z3880,(R Z7726 u64 64),Z864⟩,⟨(R u96 Z1651 96),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u106 Z2375 106),Z6234,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 Z3011 57),(R Z7051 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u96 Z3300 96),Z7205,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z4230 u114 114),Z1116,Z1116⟩,⟨Z1939,(R Z5300 u114 114),Z1939,Z1939⟩,⟨Z2585,Z6524,Z2585,Z2585⟩⟩,⟨⟨(R u103 Z317 103),Z3534,(R Z7443 u64 64),(R u103 Z317 103)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4638,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2073,Z5800,Z2073,Z2073⟩,⟨(R u117 Z2743 117),(R Z6736 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z618,Z3758,(R Z7596 u64 64),Z618⟩,⟨Z1497,(R (R Z4930 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2259,Z6058,Z2259,Z2259⟩,⟨Z2905,(R Z6916 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4054 u15 15) u79 79),Z7763,(R u91 Z945 91)⟩,⟨Z1724,Z5069,Z1724,Z1724⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6306,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3075 u64 64),(R Z7083 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3331,Z7254,(R u68 Z162 68)⟩,⟨Z1137,Z4406,Z1137,Z1137⟩,⟨Z1972,Z5551,Z1972,Z1972⟩,⟨Z2669,Z6561,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z366 68),Z3589,Z7475,(R u68 Z366 68)⟩,⟨(R u26 Z1302 26),(R Z4676 u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u121 Z2126 121),Z5836,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2760 53),Z6781,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3799,Z7648,(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z4978 u15 15) u79 79),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u106 Z2284 106),(R Z6118 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z2929 57),(R Z6970 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4094 u15 15) u79 79),(R Z7822 u64 64),(R u4 Z986 4)⟩,⟨Z1799,Z5137,Z1799,Z1799⟩,⟨Z2455,Z6358,Z2455,Z2455⟩,⟨Z3102,(R Z7116 u74 74),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3200,(R Z7147 u74 74),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),(R (R Z4118 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),Z5191,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2487,Z6434,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z202 65),Z3412,Z7367,(R u65 Z202 65)⟩,⟨Z1180,Z4502,Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z5675,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2701,(R Z6650 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3649,Z7518,(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1389 91),Z4716,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2200,Z5872,Z2200,Z2200⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6833,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z799 78),Z3860,Z7694,(R u78 Z799 78)⟩,⟨(R u96 Z1639 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2345,Z6186,Z2345,Z2345⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7033 u64 64),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3246,(R (R Z7172 u64 64) u74 74),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,Z4180,Z1090,Z1090⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5283,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2506,Z6482,Z2506,Z2506⟩⟩,⟨⟨(R u78 Z262 78),Z3471,Z7423,(R u78 Z262 78)⟩,⟨(R u96 Z1216 96),Z4610,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2059 103),Z5701,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2729 53),(R Z6700 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3732,Z7553,(R u4 Z561 4)⟩,⟨Z1449,(R (R Z4913 u15 15) u79 79),Z1449,Z1449⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨(R Z2885 u64 64),(R Z6883 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z887,Z3884,(R Z7732 u64 64),Z887⟩,⟨(R u96 Z1655 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6253,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 Z3028 121),(R Z7065 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u96 Z3306 96),(R Z7226 u64 64),(R u4 Z144 4)⟩,⟨Z1122,Z4242,Z1122,Z1122⟩,⟨Z1948,Z5304,Z1948,Z1948⟩,⟨Z2635,Z6533,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3546,Z7450,(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4643,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2748 117),(R Z6742 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3775,(R Z7626 u64 64),(R u78 Z631 78)⟩,⟨(R u26 Z1505 26),(R (R Z4934 u15 15) u79 79),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2268 u42 42),Z6074,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2909,Z6935,Z2909,Z2909⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4068 u15 15) u79 79),(R Z7767 u64 64),(R u91 Z954 91)⟩,⟨(R Z1738 u42 42),Z5103,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2404,Z6318,Z2404,Z2404⟩,⟨Z3089,(R Z7089 u74 74),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3352,Z7270,(R u68 Z166 68)⟩,⟨Z1153,Z4418,Z1153,Z1153⟩,⟨Z1976,Z5557,Z1976,Z1976⟩,⟨Z2673,(R Z6568 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z373 68),Z3595,Z7479,(R u68 Z373 68)⟩,⟨(R u91 Z1368 91),(R Z4684 u114 114),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2167 106),(R Z5842 u114 114),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u117 Z2781 117),Z6790,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z3805,Z7657,(R u78 (R Z699 u74 74) 78)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z4996 u15 15) u79 79) u114 114),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2299,(R Z6130 u74 74),Z2299,Z2299⟩,⟨(R u121 Z2933 121),(R Z6981 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7831 u64 64),(R u68 Z999 68)⟩,⟨(R u103 Z1808 103),Z5165,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2461,Z6370,Z2461,Z2461⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7122 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u117 Z3142 117) 121),(R (R Z7127 u64 64) u74 74),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R (R Z4106 u15 15) u79 79),Z7837,(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z5174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2472,Z6394,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z171 68),Z3372,(R Z7289 u64 64),(R u68 Z171 68)⟩,⟨Z1160,Z4486,Z1160,Z1160⟩,⟨(R u103 Z2010 103),Z5563,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2680,Z6606,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z3620,(R Z7487 u64 64),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),Z4694,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2183 106),Z5852,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2789 117),Z6798,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z3828,Z7671,(R u78 (R Z704 u74 74) 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5001 u15 15) u79 79),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2316,(R Z6150 u74 74),Z2316,Z2316⟩,⟨(R u121 Z2938 121),Z6995,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3209,(R (R Z7157 u64 64) u74 74),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),Z4142,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),Z5231,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2493,(R Z6448 u64 64),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z213 65),Z3420,Z7399,(R u65 Z213 65)⟩,⟨Z1192,Z4510,Z1192,Z1192⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨(R Z2715 u114 114),Z6666,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z523,Z3691,Z7525,Z523⟩,⟨Z1394,Z4725,Z1394,Z1394⟩,⟨Z2213,Z5966,Z2213,Z2213⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6845,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3873,Z7706,(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7042 u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3261,Z7191,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z4198,Z1103,Z1103⟩,⟨Z1924,Z5288,Z1924,Z1924⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6494,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3500,Z7432,(R u78 Z274 78)⟩,⟨(R u96 Z1223 96),Z4624,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2065 103),Z5707,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2736 53),Z6716,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3739,(R Z7566 u64 64),(R u68 Z580 68)⟩,⟨Z1471,(R (R Z4918 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨Z2896,(R Z6898 u74 74),Z2896,Z2896⟩⟩,⟨⟨Z917,Z3943,Z7754,Z917⟩,⟨(R u1 Z1672 1),(R (R Z5052 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u106 Z2386 106),Z6278,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 Z3039 121),(R Z7071 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3311,(R Z7237 u64 64),(R u4 Z155 4)⟩,⟨Z1127,Z4374,Z1127,Z1127⟩,⟨Z1962,Z5311,Z1962,Z1962⟩,⟨Z2661,Z6545,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3566,(R Z7460 u64 64),(R u4 Z346 4)⟩,⟨(R u26 Z1289 26),Z4654,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5824 u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2753,Z6750,Z2753,Z2753⟩⟩,⟨⟨(R Z651 u79 79),Z3783,Z7640,(R Z651 u79 79)⟩,⟨(R u96 Z1528 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2274,Z6094,Z2274,Z2274⟩,⟨(R u57 Z2917 57),(R Z6945 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z970,(R (R Z4087 u15 15) u79 79),(R Z7795 u64 64),Z970⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨(R u103 Z2435 103),Z6334,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3095,(R (R Z7106 u64 64) u74 74),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3175,(R Z7133 u74 74),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z4111 u15 15) u79 79),Z7843,(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R Z5182 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2479 u64 64),Z6406,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z175,Z3380,Z7309,Z175⟩,⟨Z1166,(R Z4491 u114 114),Z1166,Z1166⟩,⟨(R u103 Z2014 103),(R Z5574 u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2689,(R Z6626 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z404 1),Z3637,Z7502,(R u1 Z404 1)⟩,⟨(R u91 Z1379 91),Z4702,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5856 u114 114),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u53 Z2808 53),Z6804,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3835,(R Z7681 u64 64),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u91 Z1597 91),(R (R Z5024 u15 15) u79 79),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2321,(R Z6162 u74 74),Z2321,Z2321⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3233 u64 64),(R Z7164 u74 74),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z4162,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5251,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2498,Z6456,Z2498,Z2498⟩⟩,⟨⟨Z225,Z3427,Z7403,Z225⟩,⟨Z1205,Z4596,Z1205,Z1205⟩,⟨(R Z2051 u39 39),Z5691,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2721 53),Z6674,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z546,Z3719,Z7529,Z546⟩,⟨(R u96 (R u91 Z1425 91) 96),Z4729,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨Z2866,(R Z6862 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z851 65),Z3877,Z7721,(R u65 Z851 65)⟩,⟨(R u96 Z1648 96),(R (R Z5040 u15 15) u79 79),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6226,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u57 Z3001 57),(R Z7048 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u96 Z3297 96),Z7200,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,Z4222,Z1113,Z1113⟩,⟨Z1931,Z5296,Z1931,Z1931⟩,⟨Z2576,Z6510,Z2576,Z2576⟩⟩,⟨⟨(R Z304 u39 39),Z3527,Z7439,(R Z304 u39 39)⟩,⟨Z1231,Z4632,Z1231,Z1231⟩,⟨Z2070,Z5793,Z2070,Z2070⟩,⟨(R u117 Z2740 117),(R Z6731 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3746,(R Z7577 u64 64),(R u68 Z592 68)⟩,⟨Z1490,(R (R Z4925 u15 15) u79 79),Z1490,Z1490⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z2902,Z6903,Z2902,Z2902⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4050 u15 15) u79 79),Z7759,(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),(R (R Z5056 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2390 78),Z6294,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3072,(R Z7079 u74 74),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3323,Z7245,(R u68 Z159 68)⟩,⟨Z1132,Z4396,Z1132,Z1132⟩,⟨Z1968,Z5528,Z1968,Z1968⟩,⟨Z2666,Z6553,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3583,Z7472,(R u4 Z353 4)⟩,⟨(R u26 Z1296 26),Z4668,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2121 121),Z5831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2757 53),(R Z6763 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3789,Z7645,(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),(R (R Z4975 u15 15) u79 79),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2280 106),(R Z6106 u74 74),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2922 57),Z6957,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4091 u15 15) u79 79),(R Z7814 u64 64),(R u4 Z980 4)⟩,⟨(R Z1790 u39 39),Z5134,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u103 Z2444 103),(R Z6348 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3099,(R Z7112 u74 74),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3181 u64 64),(R Z7142 u74 74),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R (R Z4115 u15 15) u79 79),(R Z7850 u64 64),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5186,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2484,Z6418,Z2484,Z2484⟩⟩,⟨⟨(R u1 Z182 1),Z3386,(R Z7342 u64 64),(R u1 Z182 1)⟩,⟨Z1177,Z4498,Z1177,Z1177⟩,⟨(R u103 Z2024 103),Z5586,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2698,Z6638,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z430 65),Z3644,(R Z7511 u64 64),(R u65 Z430 65)⟩,⟨(R u91 Z1386 91),Z4706,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u53 Z2821 53),Z6825,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z3854,Z7688,(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1636 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2336,Z6174,Z2336,Z2336⟩,⟨Z2946,Z7029,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3243,(R (R Z7169 u64 64) u74 74),(R u65 Z33 65)⟩,⟨Z1079,Z4175,Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z5257,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2503,Z6470,Z2503,Z2503⟩⟩,⟨⟨(R Z253 u14 14),Z3446,Z7414,(R Z253 u14 14)⟩,⟨(R u96 Z1210 96),Z4604,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2055 u39 39),(R Z5696 u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2726 53),(R Z6688 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3727,Z7542,(R u4 Z555 4)⟩,⟨(R u96 Z1438 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨(R Z2881 u64 64),(R Z6877 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u26 Z875 26),Z3881,Z7727,(R u26 Z875 26)⟩,⟨(R u96 Z1652 96),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u78 Z2378 78),Z6238,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3013 57),(R (R Z7052 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u96 Z3303 96),Z7209,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,Z4234,Z1118,Z1118⟩,⟨Z1942,(R Z5301 u114 114),Z1942,Z1942⟩,⟨Z2613,Z6526,Z2613,Z2613⟩⟩,⟨⟨(R u103 Z323 103),Z3538,Z7447,(R u103 Z323 103)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4640,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2076,(R Z5802 u114 114),Z2076,Z2076⟩,⟨(R u117 Z2744 117),(R Z6737 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z619,Z3759,(R Z7604 u64 64),Z619⟩,⟨Z1498,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1498,Z1498⟩,⟨Z2261,Z6061,Z2261,Z2261⟩,⟨Z2906,Z6932,Z2906,Z2906⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4055 u15 15) u79 79),Z7764,(R u91 Z948 91)⟩,⟨(R Z1734 u42 42),Z5070,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u78 Z2394 78),Z6309,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3084,(R Z7084 u74 74),Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3337,Z7255,(R u68 Z163 68)⟩,⟨Z1146,Z4410,Z1146,Z1146⟩,⟨Z1973,Z5552,Z1973,Z1973⟩,⟨Z2670,Z6562,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z367 68),Z3591,Z7476,(R u68 Z367 68)⟩,⟨(R u26 Z1305 26),(R Z4678 u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u121 Z2128 121),Z5837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2761 53),Z6785,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3800,Z7649,(R u78 Z693 78)⟩,⟨(R u78 Z1546 78),(R (R Z4993 u15 15) u79 79),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2287,(R Z6122 u74 74),Z2287,Z2287⟩,⟨(R u121 Z2930 121),Z6972,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4095 u15 15) u79 79),(R Z7826 u64 64),(R u4 Z987 4)⟩,⟨(R u103 Z1802 103),Z5157,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2456,Z6361,Z2456,Z2456⟩,⟨Z3103,(R (R Z7117 u64 64) u74 74),Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3205,(R Z7149 u74 74),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),(R (R Z4119 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),Z5192,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2489,Z6438,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z206 65),Z3413,(R Z7387 u64 64),(R u65 Z206 65)⟩,⟨Z1181,Z4503,Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z5676,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2709,(R Z6652 u64 64),Z2709,Z2709⟩⟩,⟨⟨Z493,Z3651,Z7520,Z493⟩,⟨(R u91 Z1390 91),Z4718,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,Z5914,Z2207,Z2207⟩,⟨(R u117 Z2836 117),Z6835,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z3861,Z7695,(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1640 96),(R (R Z5032 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2346,Z6190,Z2346,Z2346⟩,⟨(R u57 Z2951 57),(R Z7035 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3247,Z7182,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,Z4182,Z1093,Z1093⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5284,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2507,Z6486,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z263 78),Z3472,Z7424,(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),Z4612,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2060 103),Z5703,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2731 53),Z6702,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3733,Z7555,(R u4 Z563 4)⟩,⟨Z1450,(R (R Z4914 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨Z2891,(R Z6884 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R Z911 u90 90),Z3885,Z7738,(R Z911 u90 90)⟩,⟨(R u96 Z1656 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2382,Z6262,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7066 u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3307,Z7227,(R u4 Z146 4)⟩,⟨Z1123,Z4244,Z1123,Z1123⟩,⟨Z1950,Z5305,Z1950,Z1950⟩,⟨Z2639,Z6537,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3547,(R Z7452 u64 64),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4644,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2097 57),Z5814,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2749 117),(R Z6745 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3776,(R Z7629 u64 64),(R u78 Z632 78)⟩,⟨(R u26 Z1507 26),(R (R Z4935 u15 15) u79 79),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u106 Z2269 106),Z6078,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2910,Z6936,Z2910,Z2910⟩⟩,⟨⟨Z956,(R (R Z4074 u15 15) u79 79),(R Z7768 u64 64),Z956⟩,⟨(R u106 Z1740 106),Z5107,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2407,Z6322,Z2407,Z2407⟩,⟨Z3090,(R Z7090 u74 74),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3353,(R Z7277 u64 64),(R u68 Z167 68)⟩,⟨Z1155,Z4478,Z1155,Z1155⟩,⟨(R u103 Z2004 103),Z5558,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2675,Z6570,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z377 68),Z3596,Z7480,(R u68 Z377 68)⟩,⟨(R u91 Z1369 91),(R Z4686 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2173 106),Z5843,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2782 117),Z6791,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z3806,(R Z7659 u64 64),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z4997 u15 15) u79 79),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2306,(R Z6134 u74 74),Z2306,Z2306⟩,⟨(R u121 Z2934 121),Z6986,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4101 u15 15) u79 79),(R Z7832 u64 64),(R u68 Z1002 68)⟩,⟨Z1815,Z5168,Z1815,Z1815⟩,⟨Z2463,Z6374,Z2463,Z2463⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7123 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u117 Z3148 117) 121),(R Z7128 u74 74),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R (R Z4107 u15 15) u79 79),(R Z7839 u64 64),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z5176,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2475 u64 64),(R Z6398 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3373,(R Z7291 u64 64),(R u68 Z172 68)⟩,⟨Z1161,Z4488,Z1161,Z1161⟩,⟨(R u103 Z2011 103),Z5570,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2681,Z6610,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z392 1),Z3632,(R Z7488 u64 64),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),Z4695,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z5853 u114 114),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z2805 u114 114),Z6800,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z758,Z3829,(R Z7672 u64 64),Z758⟩,⟨(R u96 Z1588 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2318,(R Z6154 u74 74),Z2318,Z2318⟩,⟨(R u121 Z2939 121),Z6996,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3211,(R Z7160 u74 74),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),Z4144,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z5232,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2494,Z6450,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z214 65),Z3422,Z7400,(R u65 Z214 65)⟩,⟨Z1195,Z4590,Z1195,Z1195⟩,⟨Z2046,Z5684,Z2046,Z2046⟩,⟨(R Z2716 u114 114),(R Z6669 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u91 Z529 91),Z3692,Z7526,(R u91 Z529 91)⟩,⟨(R u26 Z1409 26),Z4726,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2214,Z5970,Z2214,Z2214⟩,⟨(R u117 Z2847 117),(R Z6847 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3874,Z7709,(R u65 Z843 65)⟩,⟨(R u96 Z1645 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2356,Z6214,Z2356,Z2356⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7043 u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3263,Z7194,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z4206,Z1105,Z1105⟩,⟨Z1925,Z5289,Z1925,Z1925⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6498,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3501,(R Z7433 u64 64),Z277⟩,⟨Z1224,(R Z4626 u114 114),Z1224,Z1224⟩,⟨(R u103 Z2066 103),(R Z5790 u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2737 117),Z6719,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3741,Z7567,(R u68 Z581 68)⟩,⟨Z1472,(R (R Z4919 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2240,(R Z6030 u74 74),Z2240,Z2240⟩,⟨Z2897,(R Z6899 u74 74),Z2897,Z2897⟩⟩,⟨⟨Z930,(R Z3950 u114 114),Z7755,Z930⟩,⟨(R u65 Z1689 65),(R (R Z5053 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6282,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7072 u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3317,Z7238,(R u4 Z156 4)⟩,⟨Z1128,Z4376,Z1128,Z1128⟩,⟨Z1963,Z5312,Z1963,Z1963⟩,⟨Z2662,Z6546,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z347 4),Z3568,Z7461,(R u4 Z347 4)⟩,⟨(R u26 Z1290 26),Z4658,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5826 u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2754 53),Z6752,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3784,Z7641,(R u78 Z680 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z4972 u15 15) u79 79),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2276,(R Z6098 u64 64),Z2276,Z2276⟩,⟨(R u57 Z2918 57),Z6948,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4088 u15 15) u79 79),(R Z7796 u64 64),(R u4 Z973 4)⟩,⟨(R Z1787 u39 39),Z5114,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2438 103),Z6338,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3096,(R Z7107 u74 74),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3178,(R Z7134 u74 74),(R u1 Z12 1)⟩,⟨Z1018,(R (R Z4112 u15 15) u79 79),(R Z7845 u64 64),Z1018⟩,⟨(R u4 Z1836 4),Z5183,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2480 u64 64),Z6409,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3382,Z7332,(R u1 Z176 1)⟩,⟨Z1167,(R Z4492 u114 114),Z1167,Z1167⟩,⟨(R u103 Z2018 103),(R Z5576 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2690,(R Z6628 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z424 65),Z3639,Z7508,(R u65 Z424 65)⟩,⟨(R u91 Z1381 91),Z4703,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z5860 u114 114),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u53 Z2810 53),(R Z6805 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3837,(R Z7684 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1633 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2323,(R (R Z6166 u64 64) u74 74),Z2323,Z2323⟩,⟨(R u121 Z2943 121),Z7018,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3234 u64 64),(R (R Z7166 u64 64) u74 74),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4166 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),(R Z5252 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2499,Z6458,Z2499,Z2499⟩⟩,⟨⟨Z228,Z3428,Z7405,Z228⟩,⟨(R Z1207 u32 32),(R Z4598 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2052 u39 39),(R Z5693 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2722 53),Z6678,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3722,(R Z7530 u64 64),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z4730,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨Z2875,(R Z6868 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z854 65),Z3878,(R Z7722 u64 64),(R u65 Z854 65)⟩,⟨(R u96 Z1649 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6230 u64 64),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R u57 Z3002 57),(R Z7049 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3298,(R Z7201 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,Z4224,Z1114,Z1114⟩,⟨Z1935,(R Z5298 u114 114),Z1935,Z1935⟩,⟨Z2581,Z6514,Z2581,Z2581⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3530,Z7441,(R (R Z306 u15 15) u39 39)⟩,⟨Z1235,Z4634,Z1235,Z1235⟩,⟨Z2071,Z5794,Z2071,Z2071⟩,⟨(R u117 Z2741 117),(R Z6733 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3749,Z7586,(R Z595 u74 74)⟩,⟨Z1495,(R (R Z4928 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨Z2903,Z6906,Z2903,Z2903⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4052 u15 15) u79 79),Z7760,(R Z942 u27 27)⟩,⟨Z1706,Z5061,Z1706,Z1706⟩,⟨(R u106 Z2391 106),Z6298,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3073 u64 64),(R Z7080 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3325,Z7246,(R u68 Z160 68)⟩,⟨Z1134,(R Z4398 u114 114),Z1134,Z1134⟩,⟨Z1969,Z5529,Z1969,Z1969⟩,⟨Z2667,Z6557,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z361 68),Z3585,(R Z7473 u64 64),(R u68 Z361 68)⟩,⟨(R u26 Z1299 26),Z4670,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u121 Z2123 121),Z5833,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2758 53),(R Z6778 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3793,Z7646,(R u78 Z687 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z4976 u15 15) u79 79),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u106 Z2281 106),(R Z6110 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z2926 57),(R Z6958 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4092 u15 15) u79 79),(R Z7816 u64 64),(R u4 Z982 4)⟩,⟨(R u103 Z1796 103),Z5135,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2450 u79 79),Z6350,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3100,(R Z7114 u74 74),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3182 u64 64),(R (R Z7144 u64 64) u74 74),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R Z4116 u15 15) u79 79),(R Z7851 u64 64),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5188,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2485,Z6422,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z186 1),Z3388,Z7350,(R u1 Z186 1)⟩,⟨Z1178,Z4500,Z1178,Z1178⟩,⟨(R u103 Z2025 103),Z5672,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2699,Z6642,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z431 65),Z3645,Z7513,(R u65 Z431 65)⟩,⟨(R u91 Z1387 91),Z4707,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2196,Z5867,Z2196,Z2196⟩,⟨(R u117 Z2833 117),Z6826,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z797 78),Z3858,Z7691,(R u78 Z797 78)⟩,⟨(R u96 Z1637 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2342,Z6178,Z2342,Z2342⟩,⟨(R u57 Z2947 57),(R Z7030 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3244,(R Z7170 u74 74),(R u65 Z34 65)⟩,⟨Z1087,Z4178,Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z5280,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2504,Z6474,Z2504,Z2504⟩⟩,⟨⟨(R Z254 u14 14),Z3469,Z7421,(R Z254 u14 14)⟩,⟨Z1212,Z4606,Z1212,Z1212⟩,⟨Z2056,(R Z5697 u114 114),Z2056,Z2056⟩,⟨(R u53 Z2727 53),Z6694,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3729,Z7543,(R u4 Z557 4)⟩,⟨(R u96 Z1439 96),(R (R Z4909 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2228,Z6002,Z2228,Z2228⟩,⟨(R Z2883 u64 64),(R Z6880 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u26 Z879 26),Z3882,Z7730,(R u26 Z879 26)⟩,⟨(R u96 Z1653 96),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u106 Z2379 106),Z6246,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u121 Z3026 121),(R Z7053 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3304,Z7211,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,Z4236,Z1119,Z1119⟩,⟨Z1945,(R Z5302 u114 114),Z1945,Z1945⟩,⟨Z2623,(R Z6530 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R Z328 u79 79),Z3540,Z7448,(R Z328 u79 79)⟩,⟨(R u57 Z1253 57),Z4641,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2082,(R Z5806 u114 114),Z2082,Z2082⟩,⟨(R u117 Z2745 117),(R Z6738 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3762,(R Z7617 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1499,(R (R Z4932 u15 15) u79 79),Z1499,Z1499⟩,⟨(R Z2264 u42 42),Z6062,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2907,Z6933,Z2907,Z2907⟩⟩,⟨⟨Z950,(R (R Z4056 u15 15) u79 79),(R Z7765 u64 64),Z950⟩,⟨(R Z1736 u42 42),Z5071,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2401,Z6310,Z2401,Z2401⟩,⟨Z3086,(R Z7086 u74 74),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3341,(R Z7256 u64 64),(R u68 Z164 68)⟩,⟨Z1151,Z4414,Z1151,Z1151⟩,⟨Z1974,Z5555,Z1974,Z1974⟩,⟨Z2671,(R Z6565 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z371 68),Z3593,Z7477,(R u68 Z371 68)⟩,⟨(R u26 Z1310 26),(R Z4679 u114 114),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 Z2163 106),(R Z5838 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2762 53),Z6786,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3801,Z7650,(R u78 Z694 78)⟩,⟨Z1553,(R (R Z4994 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2293,(R Z6126 u74 74),Z2293,Z2293⟩,⟨(R u121 Z2931 121),Z6976,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4096 u15 15) u79 79),Z7828,(R u4 Z989 4)⟩,⟨(R u103 Z1803 103),Z5158,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2458,Z6362,Z2458,Z2458⟩,⟨Z3104,(R Z7118 u74 74),Z3104,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3206,(R Z7150 u74 74),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R (R Z4120 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z5226,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2490,Z6442,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z207 65),Z3415,(R Z7391 u64 64),(R u65 Z207 65)⟩,⟨Z1182,Z4504,Z1182,Z1182⟩,⟨(R u103 Z2029 103),Z5677,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2710,Z6654,Z2710,Z2710⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3675,(R Z7521 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),Z4720,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨(R u117 Z2843 117),Z6836,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u96 Z803 96),Z3862,(R Z7696 u64 64),(R u96 Z803 96)⟩,⟨(R u96 Z1641 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2347,Z6193,Z2347,Z2347⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7036 u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3258,Z7186,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4185,Z1098,Z1098⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5285,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z264,Z3475,Z7426,Z264⟩,⟨(R u96 Z1219 96),Z4614,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2061 103),Z5704,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2732 53),(R Z6706 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3735,(R Z7556 u64 64),(R u4 Z564 4)⟩,⟨Z1452,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1452,Z1452⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z2893,(R Z6886 u74 74),Z2893,Z2893⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z3886,(R Z7740 u64 64),(R (R Z914 u90 90) u114 114)⟩,⟨(R u96 Z1657 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u78 Z2383 78),Z6266,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3036 121),(R (R Z7067 u64 64) u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u96 Z3308 96),Z7228,(R u4 Z152 4)⟩,⟨Z1124,Z4246,Z1124,Z1124⟩,⟨Z1954,Z5306,Z1954,Z1954⟩,⟨Z2647,Z6538,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z340 4),Z3548,Z7453,(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4649 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2099 57),(R Z5817 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2750 117),(R Z6746 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3778,(R Z7632 u64 64),(R u78 Z633 78)⟩,⟨Z1509,(R (R Z4936 u15 15) u79 79),Z1509,Z1509⟩,⟨(R u106 Z2270 106),Z6082,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2911,Z6940,Z2911,Z2911⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4076 u15 15) u79 79),(R Z7781 u64 64),(R u91 Z958 91)⟩,⟨(R u106 Z1743 106),Z5108,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3092,(R Z7091 u74 74),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3355,(R Z7282 u64 64),(R u68 Z168 68)⟩,⟨Z1156,Z4480,Z1156,Z1156⟩,⟨(R u103 Z2005 103),Z5559,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2677,Z6578,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z378 68),Z3604,(R Z7482 u64 64),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),(R Z4688 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2174 106),Z5845,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2783 117),(R Z6792 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z3823,Z7661,(R u78 (R Z701 u74 74) 78)⟩,⟨(R u96 Z1581 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2308,(R Z6138 u74 74),Z2308,Z2308⟩,⟨(R u121 Z2935 121),Z6989,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4102 u15 15) u79 79),Z7833,(R u68 Z1004 68)⟩,⟨Z1818,Z5169,Z1818,Z1818⟩,⟨Z2465,Z6378,Z2465,Z2465⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7124 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3149 117) 121),(R Z7131 u74 74),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R (R Z4108 u15 15) u79 79),(R Z7841 u64 64),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5177,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2477 u64 64),(R Z6400 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3375,(R Z7292 u64 64),(R u68 Z173 68)⟩,⟨Z1163,(R Z4489 u114 114),Z1163,Z1163⟩,⟨(R u103 Z2012 103),Z5571,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2683,Z6614,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),Z3633,(R Z7500 u64 64),(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),Z4698,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5854 u114 114),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2806,Z6802,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3830,Z7676,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u91 Z1590 91),(R (R Z5022 u15 15) u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2319,(R Z6158 u74 74),Z2319,Z2319⟩,⟨(R u121 Z2940 121),Z6998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3229,(R Z7161 u74 74),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),Z4154,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,Z5234,Z1865,Z1865⟩,⟨Z2496,Z6453,Z2496,Z2496⟩⟩,⟨⟨(R u65 Z218 65),Z3424,Z7401,(R u65 Z218 65)⟩,⟨Z1198,Z4592,Z1198,Z1198⟩,⟨Z2047,(R Z5687 u114 114),Z2047,Z2047⟩,⟨Z2717,(R Z6670 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u91 Z535 91),Z3696,Z7527,(R u91 Z535 91)⟩,⟨(R u26 Z1410 26),Z4727,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2215,Z5974,Z2215,Z2215⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6853,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z845 65),Z3875,Z7718,(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2362,Z6218,Z2362,Z2362⟩,⟨Z2999,(R Z7046 u74 74),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z3294 96),Z7196,Z88⟩,⟨Z1108,Z4218,Z1108,Z1108⟩,⟨Z1928,Z5290,Z1928,Z1928⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6502,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3505,Z7434,Z281⟩,⟨(R u96 Z1226 96),(R Z4628 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2067,Z5791,Z2067,Z2067⟩,⟨(R u117 Z2738 117),Z6725,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3743,Z7568,(R u68 Z589 68)⟩,⟨Z1473,(R (R Z4920 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨Z2900,(R (R Z6900 u64 64) u74 74),Z2900,Z2900⟩⟩,⟨⟨(R Z938 u27 27),Z3954,Z7756,(R Z938 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5054 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2388,Z6286,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7074 u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3319,Z7242,(R u4 Z157 4)⟩,⟨Z1129,Z4386,Z1129,Z1129⟩,⟨Z1965,Z5524,Z1965,Z1965⟩,⟨Z2663,Z6549,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),Z3581,Z7462,(R u4 Z351 4)⟩,⟨(R u26 Z1293 26),Z4665,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5827 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2755 53),Z6753,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3786,(R Z7642 u64 64),(R u78 Z681 78)⟩,⟨(R u96 Z1530 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2278,(R Z6100 u64 64),Z2278,Z2278⟩,⟨(R u57 Z2920 57),Z6953,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4089 u15 15) u79 79),Z7801,(R u4 Z976 4)⟩,⟨(R Z1788 u39 39),Z5130,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2439,Z6342,Z2439,Z2439⟩,⟨Z3097,(R Z7108 u74 74),Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3179 u64 64),(R Z7135 u74 74),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z4113 u15 15) u79 79),(R Z7847 u64 64),Z1023⟩,⟨(R u4 Z1837 4),Z5184,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2481,Z6410,Z2481,Z2481⟩⟩,⟨⟨(R u1 Z180 1),Z3384,Z7333,(R u1 Z180 1)⟩,⟨Z1169,Z4494,Z1169,Z1169⟩,⟨(R u103 Z2021 103),Z5584,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2691,Z6630,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z427 65),Z3641,Z7509,(R u65 Z427 65)⟩,⟨(R u91 Z1384 91),Z4704,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2189,(R Z5861 u114 114),Z2189,Z2189⟩,⟨(R u53 Z2817 53),Z6819,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3839,(R Z7686 u64 64),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1634 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2325,(R (R Z6168 u64 64) u74 74),Z2325,Z2325⟩,⟨(R u121 Z2944 121),(R Z7021 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),(R Z7167 u74 74),(R u65 Z31 65)⟩,⟨Z1070,Z4170,Z1070,Z1070⟩,⟨(R u53 Z1891 53),Z5255,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2501,Z6462,Z2501,Z2501⟩⟩,⟨⟨(R Z249 u14 14),Z3430,Z7409,(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),(R Z4600 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2053 u39 39),(R Z5694 u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2724 53),Z6682,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3725,(R Z7538 u64 64),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z4731,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2223,Z5989,Z2223,Z2223⟩,⟨Z2878,(R Z6873 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z859,Z3879,Z7724,Z859⟩,⟨(R u96 Z1650 96),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6232 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u57 Z3010 57),(R Z7050 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u96 Z3299 96),Z7204,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,Z4226,Z1115,Z1115⟩,⟨Z1937,(R Z5299 u114 114),Z1937,Z1937⟩,⟨Z2582,Z6518,Z2582,Z2582⟩⟩,⟨⟨(R u103 Z311 103),Z3531,Z7442,(R u103 Z311 103)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4636,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2072,(R Z5796 u114 114),Z2072,Z2072⟩,⟨(R u117 Z2742 117),(R Z6734 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z599,Z3756,(R Z7587 u64 64),Z599⟩,⟨Z1496,(R (R Z4929 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2252,Z6054,Z2252,Z2252⟩,⟨Z2904,Z6915,Z2904,Z2904⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4053 u15 15) u79 79),(R Z7762 u64 64),(R Z943 u27 27)⟩,⟨Z1712,Z5065,Z1712,Z1712⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6302,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3074 u64 64),(R (R Z7081 u64 64) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3327,(R Z7247 u64 64),(R u68 Z161 68)⟩,⟨Z1135,(R Z4400 u114 114),Z1135,Z1135⟩,⟨Z1971,Z5531,Z1971,Z1971⟩,⟨Z2668,Z6560,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z365 68),Z3586,Z7474,(R u68 Z365 68)⟩,⟨(R u26 Z1300 26),(R Z4674 u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u121 Z2125 121),Z5835,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2759 53),Z6779,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3795,Z7647,(R u78 Z688 78)⟩,⟨(R u96 Z1541 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2282 106),(R Z6114 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2927 57),Z6964,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4093 u15 15) u79 79),(R Z7817 u64 64),(R u4 Z984 4)⟩,⟨(R u103 Z1797 103),Z5136,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2454,Z6354,Z2454,Z2454⟩,⟨Z3101,(R Z7115 u74 74),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3183,(R Z7146 u74 74),(R u1 Z17 1)⟩,⟨(R u53 Z1039 53),(R (R Z4117 u15 15) u79 79),(R Z7852 u64 64),(R u53 Z1039 53)⟩,⟨(R u68 Z1853 68),Z5190,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2486,Z6426,Z2486,Z2486⟩⟩,⟨⟨(R u1 Z188 1),Z3390,(R Z7361 u64 64),(R u1 Z188 1)⟩,⟨Z1179,Z4501,Z1179,Z1179⟩,⟨(R u103 Z2026 103),(R Z5674 u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2700,Z6646,Z2700,Z2700⟩⟩,⟨⟨(R Z436 u74 74),Z3647,Z7516,(R Z436 u74 74)⟩,⟨(R u91 Z1388 91),Z4714,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R u117 Z2834 117),(R Z6828 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z3859,Z7693,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1638 96),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2344,Z6182,Z2344,Z2344⟩,⟨(R u57 Z2948 57),Z7031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z35,Z3245,(R (R Z7171 u64 64) u74 74),Z35⟩,⟨Z1088,Z4179,Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5282,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2505,Z6478,Z2505,Z2505⟩⟩,⟨⟨(R u78 Z256 78),Z3470,(R Z7422 u64 64),(R u78 Z256 78)⟩,⟨(R u96 Z1213 96),Z4608,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2058 103),Z5699,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2728 53),(R Z6698 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3730,Z7544,(R u4 Z560 4)⟩,⟨Z1447,(R (R Z4912 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨(R Z2884 u64 64),(R Z6882 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u26 Z882 26),Z3883,(R Z7731 u64 64),(R u26 Z882 26)⟩,⟨(R u96 Z1654 96),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u106 Z2380 106),Z6250,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 Z3027 121),(R Z7062 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u96 Z3305 96),Z7213,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z4238,Z1121,Z1121⟩,⟨Z1946,Z5303,Z1946,Z1946⟩,⟨Z2634,(R Z6532 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z334,Z3545,Z7449,Z334⟩,⟨(R u57 Z1254 57),Z4642,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u117 Z2747 117),(R Z6740 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3763,(R Z7622 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1500,(R (R Z4933 u15 15) u79 79),Z1500,Z1500⟩,⟨(R Z2266 u42 42),Z6070,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2908,Z6934,Z2908,Z2908⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4066 u15 15) u79 79),Z7766,(R u91 Z952 91)⟩,⟨(R Z1737 u42 42),Z5072,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2402,Z6314,Z2402,Z2402⟩,⟨Z3088,(R Z7087 u74 74),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3351,(R Z7264 u64 64),(R u68 Z165 68)⟩,⟨Z1152,Z4416,Z1152,Z1152⟩,⟨Z1975,Z5556,Z1975,Z1975⟩,⟨Z2672,(R Z6566 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z372 68),Z3594,(R Z7478 u64 64),(R u68 Z372 68)⟩,⟨(R u26 Z1313 26),(R Z4682 u114 114),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u106 Z2164 106),(R Z5839 u114 114),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2763 53),Z6787,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3803,(R Z7651 u64 64),(R u78 Z698 78)⟩,⟨Z1568,(R (R Z4995 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2295,(R Z6129 u74 74),Z2295,Z2295⟩,⟨(R u121 Z2932 121),Z6977,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z7829 u64 64),(R u4 Z990 4)⟩,⟨Z1805,Z5164,Z1805,Z1805⟩,⟨Z2459,Z6366,Z2459,Z2459⟩,⟨Z3105,(R Z7119 u74 74),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3207,(R (R Z7151 u64 64) u74 74),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z4122,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z5227,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2491,(R Z6445 u64 64),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z208 65),Z3417,(R Z7396 u64 64),(R u65 Z208 65)⟩,⟨Z1186,Z4506,Z1186,Z1186⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨(R Z2713 u114 114),Z6658,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z515 u15 15),Z3677,Z7522,(R Z515 u15 15)⟩,⟨(R u91 Z1392 91),Z4722,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2211,(R Z5958 u74 74),Z2211,Z2211⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6837,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u96 Z804 96),Z3866,Z7702,(R u96 Z804 96)⟩,⟨(R u96 Z1642 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2348,Z6202,Z2348,Z2348⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7037 u74 74),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3259,(R Z7187 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,Z4186,Z1100,Z1100⟩,⟨(R u117 Z1914 117),(R Z5286 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3489,Z7428,(R u78 Z268 78)⟩,⟨Z1221,Z4616,Z1221,Z1221⟩,⟨(R u103 Z2062 103),Z5705,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2734 53),(R Z6708 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3737,Z7561,(R u4 Z566 4)⟩,⟨Z1464,(R (R Z4916 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨Z2894,(R Z6893 u74 74),Z2894,Z2894⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z3907,(R Z7747 u64 64),(R (R Z915 u90 90) u114 114)⟩,⟨(R u96 Z1658 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u78 Z2384 78),Z6270,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3037 121),(R Z7068 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u96 Z3309 96),Z7230,(R u4 Z153 4)⟩,⟨Z1125,Z4248,Z1125,Z1125⟩,⟨Z1957,Z5308,Z1957,Z1957⟩,⟨Z2649,Z6541,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3550,Z7454,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z4650 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5819,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2751 117),(R (R Z6747 u64 64) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3780,Z7633,(R u78 Z634 78)⟩,⟨(R u26 Z1518 26),(R (R Z4967 u15 15) u79 79),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u106 Z2271 106),Z6086,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2914 57),Z6941,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4085 u15 15) u79 79),(R Z7786 u64 64),(R u91 Z961 91)⟩,⟨(R u106 Z1749 106),(R Z5109 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2429 103),Z6330,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3093,(R Z7093 u74 74),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3357,(R Z7286 u64 64),(R u68 Z169 68)⟩,⟨Z1157,Z4482,Z1157,Z1157⟩,⟨(R u103 Z2007 103),(R Z5560 u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2678,Z6594,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z379 68),Z3611,Z7483,(R u68 Z379 68)⟩,⟨(R u91 Z1372 91),(R Z4690 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2176 106),Z5846,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2787 117),Z6794,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3826,Z7665,(R u78 Z702 78)⟩,⟨(R u96 Z1583 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2310,(R Z6142 u74 74),Z2310,Z2310⟩,⟨(R u121 Z2936 121),Z6990,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4103 u15 15) u79 79),Z7834,(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5170,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2467,Z6382,Z2467,Z2467⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7125 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39160 ok39160)
