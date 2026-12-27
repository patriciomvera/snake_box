import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s36124 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260685) (lf 8191075026037589147668) (lf 90117)) (node (lf 86441664369572614550798350) (lf 1135002772669693998) (lf 990900775847247934) (lf 86441664369572614550798350)) (node (lf 14161600707) (lf 9297978762848117375020) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 1130522264061280282) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1812045835) (lf 3309881) (lf 8117414151631694954518) (lf 1812045835)) (node (lf 127005338427555) (lf 1144031962022789206) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458639373) (lf 9371972905825460846638) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307766132901) (lf 1022435875822960708) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3422724115) (lf 3506535) (lf 6125057710773940551712) (lf 3422724115)) (node (lf 91277957943849737030778894) (lf 1134993975837704220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836819) (lf 9372080998813587701818) (lf 14832836819) (lf 14832836819)) (node (lf 1941733) (lf 8191075021639542636556) (lf 1941733) (lf 1941733))) (node (node (lf 32437539397651) (lf 138547391594524) (lf 990883183661023270) (lf 32437539397651)) (node (lf 1405189058262794264) (lf 6420241643651337650206) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711950553) (lf 9372063008604333998182) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 7969687072256372719630) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3227927) (lf 936830091722735636) (lf 1204363)) (node (lf 999887088878010510) (lf 1135007170581987382) (lf 8191345275000580702288) (lf 999887088878010510)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1130525562998865952) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3162439) (lf 6125039693076896153626) (lf 42333143965709)) (node (lf 3825606697) (lf 1144034161180262490) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 8265105215404137693238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108013067185963206) (lf 6124958620587021942796) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1220755) (lf 3424633) (lf 999887084515098656) (lf 1220755)) (node (lf 1532083) (lf 981880382318559260) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 9298276018015710412876) (lf 52232775721031) (lf 52232775721031)) (node (lf 15839592656) (lf 7969822179145682452492) (lf 15839592656) (lf 15839592656))) (node (node (lf 981886983751221386) (lf 1008893187010068510) (lf 101159230963760) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 9371729702649489375262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350219) (lf 1022431474018287628) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905708208312) (lf 936826793187737614) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 122887) (lf 3195173) (lf 7305604289999667413014) (lf 122887)) (node (lf 15100813465) (lf 1135009369605242938) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 9298276000423524368428) (lf 7047028805) (lf 7047028805)) (node (lf 53332287299617) (lf 1130522264866586662) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9961376916589078724614) (lf 3408215) (lf 8117315074638915878938) (lf 9961376916589078724614)) (node (lf 12550774955) (lf 1117018059967332357) (lf 12550774955) (lf 12550774955)) (node (lf 122059750949006) (lf 9298276005921082507318) (lf 122059750949006) (lf 122059750949006)) (node (lf 15638241481) (lf 7969660049559096819724) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782145171) (lf 3506559) (lf 999887084515213344) (lf 118209782145171)) (node (lf 12684927125) (lf 1035930175722176540) (lf 12684927125) (lf 12684927125)) (node (lf 135804250415303) (lf 9298194958719975735382) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 8191237151226128269324) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 1008900880973791237) (lf 999917870841004080) (lf 51131384602653)) (node (lf 1548475) (lf 9371864810638310735902) (lf 1548475) (lf 1548475)) (node (lf 51133398229021) (lf 1130524462279262222) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852565098911132447113276) (lf 8191291195521168441358) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1253511) (lf 3457327) (lf 738672806421889046) (lf 1253511)) (node (lf 11611218085) (lf 1117004866700378188) (lf 11611218085) (lf 11611218085)) (node (lf 12175256454401242972170) (lf 8043744282121173909550) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1013431976714698912) (lf 1130524465097834552) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2214731789) (lf 3195229) (lf 936833390257618970) (lf 2214731789)) (node (lf 95119232770189) (lf 1135043454465704056) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 9298140900131284402234) (lf 15101206733) (lf 15101206733)) (node (lf 2056429) (lf 6789095450437302304780) (lf 2056429) (lf 2056429))) (node (node (lf 5972959257) (lf 112159246352412) (lf 828752495550857252) (lf 5972959257)) (node (lf 101717107957911) (lf 1135026961187029020) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 9372081016405773746266) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 5903633721598635327502) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121431) (lf 837765197128482862) (lf 990895278289043516) (lf 34636831121431)) (node (lf 69823216607263) (lf 9298185920734395400222) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826911) (lf 1022424877619511318) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 6789095454835348815892) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 747678906165018644) (lf 155659)) (node (lf 122606352326811) (lf 918834384642424837) (lf 999913472794427454) (lf 122606352326811)) (node (lf 11953832472922519257092) (lf 8412553061706957799468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202833862815) (lf 1130531060154433562) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10403029131) (lf 3440955) (lf 990874387568115734) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 1026940568519524357) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114897932) (lf 9372080992216517935150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1062977070778040484) (lf 1022438074980466758) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 12013707411) (lf 3457387) (lf 738678303980027936) (lf 12013707411)) (node (lf 11745443982) (lf 837764092583575580) (lf 11745443982) (lf 11745443982)) (node (lf 14832787605) (lf 9371909871923351961676) (lf 14832787605) (lf 14832787605)) (node (lf 16980484325) (lf 7305649320498383061004) (lf 16980484325) (lf 16980484325))) (node (node (lf 85232590957989897410068490) (lf 774706006386376734) (lf 8117396146029278461990) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 8043555122140730982430) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930377) (lf 1022398488668962828) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131097) (lf 720654008926339086) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1597587) (lf 3244315) (lf 8117450179329202356244) (lf 1597587)) (node (lf 18144022470673) (lf 918836583665713157) (lf 18144022470673) (lf 18144022470673)) (node (lf 127008023060679) (lf 9150566939844758159404) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690051105) (lf 1022424878559035428) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 720660606935629850) (lf 81000834017446539126980612)) (node (lf 12416524455) (lf 1035951068658057312) (lf 12416524455) (lf 12416524455)) (node (lf 14027415751) (lf 9371909859828724056118) (lf 14027415751) (lf 14027415751)) (node (lf 1908841) (lf 8117206980551277395980) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3375485) (lf 846764695037116448) (lf 47830836387863)) (node (lf 12282388643) (lf 1116988373152940060) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 8412697199984778100822) (lf 47834326425623) (lf 47834326425623)) (node (lf 974965) (lf 846753699920838668) (lf 974965) (lf 974965))) (node (node (lf 51129505521691) (lf 1116979578067157022) (lf 103358254252080) (lf 51129505521691)) (node (lf 103916399648923) (lf 9150404802561591132190) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1022439170599796748) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 8117396132835138928654) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1171591) (lf 3162407) (lf 8191048005539336503318) (lf 1171591)) (node (lf 11208532131) (lf 1144016568860000314) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 8264961095818015064110) (lf 13490512069) (lf 13490512069)) (node (lf 123710025212121) (lf 124807723647024) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 96217938927759) (lf 3178841) (lf 990876586591256602) (lf 96217938927759)) (node (lf 11745452171) (lf 1135032459483644004) (lf 11745452171) (lf 11745452171)) (node (lf 1513262256791027728) (lf 8486421110491804434490) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9150634525732254580904) (lf 5682272791614206427148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7896026202252887867526) (lf 125353386082309) (lf 8117504229121800667168) (lf 7896026202252887867526)) (node (lf 103366039732372) (lf 981896874993221660) (lf 103366039732372) (lf 103366039732372)) (node (lf 122609976631447) (lf 8412724223781565628506) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 8117540246923703418892) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569869) (lf 1026915279751708679) (lf 990893079265787960) (lf 51131384569869)) (node (lf 2072765) (lf 9298122870339612098590) (lf 2072765) (lf 2072765)) (node (lf 68725987057693) (lf 1022420479438716948) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548160517701820) (lf 5682272796012252938260) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253509) (lf 3244337) (lf 747680005676646422) (lf 1253509)) (node (lf 1368103) (lf 1135019265344110668) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 9371909855430677545006) (lf 13758980235) (lf 13758980235)) (node (lf 843875) (lf 1130524465366270012) (lf 843875) (lf 843875))) (node (node (lf 5436088337) (lf 3408225) (lf 1044919782925123610) (lf 5436088337)) (node (lf 1062952877763674276) (lf 1144050653250650119) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206673) (lf 9150593969139103825978) (lf 15101206673) (lf 15101206673)) (node (lf 1859755) (lf 7969687071156861091852) (lf 1859755) (lf 1859755))) (node (node (lf 12416393367) (lf 119855827861532) (lf 846766894060372004) (lf 12416393367)) (node (lf 135801968320663) (lf 1117015860944044060) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 9371972933313251541088) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800631) (lf 675618013592076302) (lf 8523800631) (lf 8523800631))) (node (node (lf 52231030448159) (lf 981880385204600878) (lf 8191246184813662093372) (lf 52231030448159)) (node (lf 12685090977) (lf 9371981904228622581790) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701911) (lf 1022439171270885398) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 7969687075554907602964) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 990873288056373268) (lf 1138821)) (node (lf 87421577519247) (lf 981884783251111990) (lf 999920069864292414) (lf 87421577519247)) (node (lf 15369543875) (lf 9371783753541599313964) (lf 15369543875) (lf 15369543875)) (node (lf 17114587355) (lf 1130506871300915232) (lf 17114587355) (lf 17114587355))) (node (node (lf 11476787339) (lf 3162431) (lf 8191246163922941165590) (lf 11476787339)) (node (lf 1384489) (lf 1117012562409111557) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9150422830154240180278) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731273252903) (lf 1130524467245318232) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 3482023) (lf 747685503234785312) (lf 14161207443)) (node (lf 26941189365777) (lf 1026915279751708700) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564237461) (lf 9371927886321861476428) (lf 14564237461) (lf 14564237461)) (node (lf 16980484269) (lf 8117315066942334484492) (lf 16980484269) (lf 16980484269))) (node (node (lf 120407194820747) (lf 819742002660163614) (lf 8191201136722760400934) (lf 120407194820747)) (node (lf 1515673) (lf 9297933719155262193694) (lf 1515673) (lf 1515673)) (node (lf 52233044189211) (lf 1022405085738827788) (lf 52233044189211) (lf 52233044189211)) (node (lf 8120901689) (lf 8117288046444081840142) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 172037) (lf 3522845) (lf 8191327227616722354196) (lf 172037)) (node (lf 10625756950164884652056) (lf 1008908580172857402) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8486466154191170060422) (lf 9150593961442522431532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338129) (lf 137999849750566) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552868493) (lf 3457357) (lf 8191075029336124031002) (lf 112711552868493)) (node (lf 15637881001) (lf 1135030260326170720) (lf 15637881001) (lf 15637881001)) (node (lf 14027382927) (lf 9371927874227233570870) (lf 14027382927) (lf 14027382927)) (node (lf 15638257893) (lf 5903624713299868942348) (lf 15638257893) (lf 15638257893))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 8117414157129253093408) (lf 84023517438318590189256710)) (node (lf 12685090995) (lf 981884780365135900) (lf 12685090995) (lf 12685090995)) (node (lf 103367511432038939215052822) (lf 8412724221582542372950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974947) (lf 8191201122429109239820) (lf 974947) (lf 974947))) (node (node (lf 33537051025421) (lf 1144001175226662919) (lf 108856349278256) (lf 33537051025421)) (node (lf 1126003273486385306) (lf 8486340030305348829214) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029609626) (lf 1022408384407977998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072827) (lf 8191201123528620867598) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3326247) (lf 6936696430122569564182) (lf 204817)) (node (lf 12013854883) (lf 981896878013235276) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 9371765740242601426990) (lf 14027399365) (lf 14027399365)) (node (lf 123710025179297) (lf 124809334456368) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11745222795) (lf 3293529) (lf 8117396139432208695322) (lf 11745222795)) (node (lf 1417261) (lf 1117019159478976517) (lf 1417261) (lf 1417261)) (node (lf 1712333) (lf 8265105217603160948794) (lf 1712333) (lf 1712333)) (node (lf 892971) (lf 6789077436038792790028) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 95666437472284) (lf 8560262115688654241824) (lf 1677910037)) (node (lf 34638441930791) (lf 1144026463994478620) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 9371954915616207143002) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 8560280119092047478796) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663780156267462668) (lf 1116987274514333740) (lf 8117504242315940200504) (lf 85837127663780156267462668)) (node (lf 34638576148511) (lf 9298140884738121613342) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890977997) (lf 1130488178931875862) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523735135) (lf 675621312126959636) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1384593) (lf 3424567) (lf 990874387568001046) (lf 1384593)) (node (lf 88858040197222780681601030) (lf 1008923973335646294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 9371927869829187059758) (lf 14698504387) (lf 14698504387)) (node (lf 1859747) (lf 138002668585022) (lf 1859747) (lf 1859747))) (node (node (lf 14026940559) (lf 3391845) (lf 8117504225823265783834) (lf 14026940559)) (node (lf 1062952877763625100) (lf 1144052852877934716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794259) (lf 9150611983537613340730) (lf 1794259) (lf 1794259)) (node (lf 1126029664382959786) (lf 6125039685380314759180) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 14563877013) (lf 125351036682245) (lf 936838887815757860) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 1135032458745249820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297584074776) (lf 9298276029010826690656) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 8117243010447808053262) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696870927) (lf 1026916379263352837) (lf 8117540273311982485564) (lf 34636696870927)) (node (lf 1540256) (lf 6715398563727063498796) (lf 1540256) (lf 1540256)) (node (lf 52232909938719) (lf 124804904910874) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 8191183112428646236180) (lf 1138823)) (node (lf 720663361889681550) (lf 1026920779524898870) (lf 8191291225207982391364) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 8043744281021662281772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 1022425977802244128) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 8191327228716233981974) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 1135026961791287386) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805324288199) (lf 5534662810227242549260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220629) (lf 3473779) (lf 846764694902800416) (lf 1220629)) (node (lf 1369121227708629008) (lf 819750793317302300) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 118761350267028) (lf 9298185946023162839116) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523735087) (lf 972854491231944716) (lf 8523735087) (lf 8523735087))) (node (node (lf 837756402512576650) (lf 963857190736281630) (lf 990883183661137958) (lf 837756402512576650)) (node (lf 16711622809) (lf 7895990176750040891422) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 1022420478901846028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 8117315068041846112270) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1220741) (lf 3178785) (lf 693636809208578070) (lf 1220741)) (node (lf 10805829785) (lf 1035930177802911802) (lf 10805829785) (lf 10805829785)) (node (lf 5973286983) (lf 9298185928430976794668) (lf 5973286983) (lf 5973286983)) (node (lf 53332555800609) (lf 124805710331942) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 918828891447050372) (lf 3244369) (lf 8117306067439661121562) (lf 918828891447050372)) (node (lf 3959791659) (lf 1144037459715145824) (lf 3959791659) (lf 3959791659)) (node (lf 14966907023) (lf 9371954895824997842998) (lf 14966907023) (lf 14966907023)) (node (lf 15638257865) (lf 6789068428839538032652) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171548823) (lf 3383707) (lf 891800691847708704) (lf 118208171548823)) (node (lf 12013838485) (lf 1144014369366392860) (lf 12013838485) (lf 12013838485)) (node (lf 119311441748119) (lf 9371954913417183887446) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 990868890009976844) (lf 811091) (lf 811091))) (node (node (lf 33537319477269) (lf 837764097616855084) (lf 122052099424304) (lf 33537319477269)) (node (lf 33539064438813) (lf 8043699237328807100446) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817037) (lf 137998239252494) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 990869989521604622) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3457325) (lf 7969714098252183502870) (lf 598057)) (node (lf 88255274378863047984037892) (lf 1026932871938015237) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 9297996778346138517550) (lf 15638077641) (lf 15638077641)) (node (lf 123709890896033) (lf 124806918291512) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1140973581) (lf 3440987) (lf 8117414153830718210074) (lf 1140973581)) (node (lf 33538124849165) (lf 1135033558995271782) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843409) (lf 9371909862027747311674) (lf 1843409) (lf 1843409)) (node (lf 811051) (lf 8191029985643268849676) (lf 811051) (lf 811051))) (node (node (lf 2214797333) (lf 102263507337244) (lf 90164114620452) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 1135024762163740700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 9298194960918998990938) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 7969660050658608447502) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454287) (lf 1144008871808172037) (lf 8560280143281303289912) (lf 18144022454287)) (node (lf 69823216705567) (lf 9150593953745941037086) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 124804636475414) (lf 15101305037) (lf 15101305037)) (node (lf 140204511772894) (lf 8191029990041315360788) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1646761) (lf 3178809) (lf 8191183113528157863958) (lf 1646761)) (node (lf 100617059377319) (lf 1117010364392734806) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 9298167915131978907694) (lf 51132458688581) (lf 51132458688581)) (node (lf 107598678076773038304280612) (lf 138003608223806) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 936836693155233932) (lf 3359079) (lf 8560262112390119358490) (lf 936836693155233932)) (node (lf 26941189316623) (lf 963857187447488540) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 9298194943326812946490) (lf 14430134467) (lf 14430134467)) (node (lf 7315693613) (lf 720652910354235404) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 126452897726492) (lf 8191345250811324891172) (lf 7969822190145161576596)) (node (lf 66524279136297) (lf 1144040757645852700) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 9371981942711529554020) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 693632411162066958) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882882575) (lf 1116988374025961518) (lf 990899676335603774) (lf 52228882882575)) (node (lf 4765294659) (lf 9371729710346070769708) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1130506870898262042) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 720657308400746516) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 8560009907512451268628) (lf 155653)) (node (lf 86441664369572064459407374) (lf 1144009971790233646) (lf 999907975236206654) (lf 86441664369572064459407374)) (node (lf 8338874188302428700867) (lf 9371765739143089799212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 1022438072027676698) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1812062219) (lf 3326265) (lf 8191201127926667378710) (lf 1812062219)) (node (lf 127005875298467) (lf 1144031962157006934) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344237589254090412032012) (lf 9298194936729743179822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474179749) (lf 1022438074846249028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 3539303) (lf 738678303040503840) (lf 1812127763)) (node (lf 96218744414351) (lf 1144001175226662940) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 8265105227498765598796) (lf 14564352197) (lf 14564352197)) (node (lf 2072813) (lf 8560009903114404757516) (lf 2072813) (lf 2072813))) (node (node (lf 50031738724379) (lf 138547525812252) (lf 999890383049981990) (lf 50031738724379)) (node (lf 1515703) (lf 6715389548831227346974) (lf 1515703) (lf 1515703)) (node (lf 15101272217) (lf 9372081023002843512934) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 8117261024846317568014) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3277079) (lf 972858889278570516) (lf 1335435)) (node (lf 999886538786652302) (lf 1135007170716205110) (lf 8191345279398627213400) (lf 999886538786652302)) (node (lf 12027736550504451858438) (lf 9371909854331165917228) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690051161) (lf 1022408385884373028) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 42334217805837) (lf 3211591) (lf 720660605996105754) (lf 42334217805837)) (node (lf 7046832169) (lf 1026943869269082208) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 8486466144289054965814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108013067185963174) (lf 639588116121894924) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1253525) (lf 3449251) (lf 828750296527601696) (lf 1253525)) (node (lf 1466531) (lf 1008901980485435420) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 9372062994310682837068) (lf 52232775720983) (lf 52232775720983)) (node (lf 1933520) (lf 8117396131735627300876) (lf 1933520) (lf 1933520))) (node (node (lf 18143888236565) (lf 1026907583170199557) (lf 990893079265738800) (lf 18143888236565)) (node (lf 94905178124558541550600218) (lf 6863008537417445982238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350171) (lf 1022435872064864268) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531562716496056) (lf 990869989521489934) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 188423) (lf 3227941) (lf 7674539171474529533974) (lf 188423)) (node (lf 15100813457) (lf 1135009369000722439) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 9372062976718496792620) (lf 5973352521) (lf 5973352521)) (node (lf 6510288929) (lf 1022438072832983078) (lf 6510288929) (lf 6510288929))) (node (node (lf 9961448974183116652550) (lf 3424599) (lf 8191102050933888303130) (lf 9961448974183116652550)) (node (lf 11611234443) (lf 1117018060839911524) (lf 11611234443) (lf 11611234443)) (node (lf 122059348295822) (lf 9372062982216054931510) (lf 122059348295822) (lf 122059348295822)) (node (lf 15638241449) (lf 8117234002149041668108) (lf 15638241449) (lf 15638241449))) (node (node (lf 118209782210711) (lf 3539327) (lf 1044923081460006944) (lf 118209782210711)) (node (lf 103366442500260) (lf 1116994970222805020) (lf 103366442500260) (lf 103366442500260)) (node (lf 119311441649815) (lf 9298276023513268551766) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 8117459182130410602508) (lf 2023651) (lf 2023651))) (node (node (lf 33537050976269) (lf 1008900883457245228) (lf 999920069864292400) (lf 33537050976269)) (node (lf 12685107373) (lf 8043744273325080887326) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605853) (lf 1022401787740766228) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105000063196) (lf 8117540248023215046670) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1384583) (lf 3522863) (lf 8117306065240637866006) (lf 1384583)) (node (lf 15369314469) (lf 1117004866834595916) (lf 15369314469) (lf 15369314469)) (node (lf 1679563) (lf 8265105211006091182126) (lf 1679563) (lf 1679563)) (node (lf 1013431976446263456) (lf 124807186726972) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288473613) (lf 3162463) (lf 972862187813453850) (lf 3288473613)) (node (lf 103915460059277) (lf 1135043454599921784) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556881) (lf 9371927876426256826426) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941707) (lf 6936669403027247153164) (lf 1941707) (lf 1941707))) (node (node (lf 5973155865) (lf 117656670355484) (lf 7969822192339821985828) (lf 5973155865)) (node (lf 101717107859607) (lf 1144034160575987740) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 6051207674188580175886) (lf 8121147447) (lf 8121147447))) (node (node (lf 52229017165847) (lf 837765197262700590) (lf 999902477678002236) (lf 52229017165847)) (node (lf 11732696719070832541742) (lf 9371972897029367824414) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 53332690034775) (lf 1022425977131155478) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849825) (lf 6936669407425293664276) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 8117315071340380995604) (lf 286731)) (node (lf 88521357582479) (lf 918834388467810358) (lf 990910671452045374) (lf 88521357582479)) (node (lf 11953940561512800755716) (lf 8486340038001930223660) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 14967070935) (lf 124805307564064) (lf 14967070935) (lf 14967070935))) (node (node (lf 11476770955) (lf 3473723) (lf 999881586957074454) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 1026940570734198874) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301387) (lf 8043618185729653817398) (lf 121510062301387) (lf 121510062301387)) (node (lf 8707908163813707907236) (lf 1044959921408114758) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14161191059) (lf 3506539) (lf 8117306070738196004896) (lf 14161191059)) (node (lf 11745411214) (lf 918828887084204060) (lf 11745411214) (lf 11745411214)) (node (lf 14161584277) (lf 8265123241897275113548) (lf 14161584277) (lf 14161584277)) (node (lf 15906676941) (lf 7969732107153134878732) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008776339) (lf 783713205506916382) (lf 8560118003799113007142) (lf 102815008776339)) (node (lf 16711622839) (lf 8264916051025648255006) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930329) (lf 1022399588180606988) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131065) (lf 6789122473134578204686) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1597603) (lf 3375389) (lf 8117459186528457113620) (lf 1597603)) (node (lf 53328528793629) (lf 918836587491065914) (lf 53328528793629) (lf 53328528793629)) (node (lf 14430036163) (lf 9298140892434703007788) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018385) (lf 1022438072698765348) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017453136398098436) (lf 3342667) (lf 7674566195271317061658) (lf 81000834017453136398098436)) (node (lf 15637749927) (lf 1117015861816655968) (lf 15637749927) (lf 15637749927)) (node (lf 14966989003) (lf 8265123229802647207990) (lf 14966989003) (lf 14966989003)) (node (lf 66527500755045) (lf 8190993956846249820172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47832447000599) (lf 3391869) (lf 7231970441589584003104) (lf 47832447000599)) (node (lf 12282388627) (lf 1135002771930857500) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 9150566962934502342742) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 7674692288364302270476) (lf 958563) (lf 958563))) (node (node (lf 15944730714125) (lf 1134993976442454046) (lf 990895278289027120) (lf 15944730714125)) (node (lf 103916399583387) (lf 9297978755151535980574) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 1130525561656688652) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 8191183109130111352846) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1237127) (lf 3211559) (lf 6125039690877872898070) (lf 1237127)) (node (lf 11476967587) (lf 963882476215304197) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 8412535048407959912494) (lf 14027399367) (lf 14027399367)) (node (lf 123710025212113) (lf 124807857881136) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10671497359) (lf 3211609) (lf 999883785980215322) (lf 10671497359)) (node (lf 12550758563) (lf 1144039658134208517) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 9150503897146556252218) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 909421) (lf 5903633720499123699724) (lf 909421) (lf 909421))) (node (node (lf 7896026205551489900678) (lf 138547525812229) (lf 8191291205416773091360) (lf 7896026205551489900678)) (node (lf 103366442385556) (lf 1008918473160097820) (lf 103366442385556) (lf 103366442385556)) (node (lf 118211661586583) (lf 8486511200076538052698) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 8191327223218675843084) (lf 2056403) (lf 2056403))) (node (node (lf 85835946946058649289785356) (lf 1026915282100977708) (lf 999900278654746680) (lf 85835946946058649289785356)) (node (lf 16980091053) (lf 9371909846634584522782) (lf 16980091053) (lf 16980091053)) (node (lf 68725718491165) (lf 1022424877485293588) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089087) (lf 5903633724897170210836) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3260721) (lf 8117315072439892623382) (lf 1384581)) (node (lf 30239724216359) (lf 1144026463994478597) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 8265123225404600696878) (lf 1663171) (lf 1663171)) (node (lf 1876195) (lf 124807723647038) (lf 1876195) (lf 1876195))) (node (node (lf 5436219409) (lf 3490145) (lf 8117450182627737239578) (lf 5436219409)) (node (lf 1062944631225090188) (lf 1144050653854679160) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 2056395) (lf 8117261023746805940236) (lf 2056395) (lf 2056395))) (node (node (lf 14563877015) (lf 123151744991237) (lf 8117414159328276348964) (lf 14563877015)) (node (lf 828762948696850582) (lf 1135030259721961500) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900407449987498056) (lf 9150621011627589025888) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 981880385338818606) (lf 7969930291925018607676) (lf 17044242358287)) (node (lf 12617973920) (lf 9298275992726942973982) (lf 12617973920) (lf 12617973920)) (node (lf 53332690001951) (lf 1130525562327777302) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 8117261028144852451348) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 999880487445331988) (lf 1204357)) (node (lf 122606218076311) (lf 1008906381015384118) (lf 1044956066809086014) (lf 122606218076311)) (node (lf 13758963909) (lf 8412634126500250615852) (lf 13758963909) (lf 13758963909)) (node (lf 14967070879) (lf 124805307678752) (lf 14967070879) (lf 14967070879))) (node (node (lf 13624270987) (lf 3309887) (lf 8117504223624242528278) (lf 13624270987)) (node (lf 2751782949) (lf 1117012563281772634) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 9297996782744185028662) (lf 121510062301325) (lf 121510062301325)) (node (lf 108203214782563847118798918) (lf 1130525567025397852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013756563) (lf 3359091) (lf 8117315077937450762272) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 1116987273641295900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832672917) (lf 9150593979034708475980) (lf 14832672917) (lf 14832672917)) (node (lf 15906480301) (lf 8191102043237306908684) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073901723) (lf 837756401035460638) (lf 882796790993633318) (lf 120409073901723)) (node (lf 2039993) (lf 9371720695450234617886) (lf 2039993) (lf 2039993)) (node (lf 52232909905995) (lf 1130491476795719692) (lf 52232909905995) (lf 52232909905995)) (node (lf 66527500640313) (lf 8191075022739054264334) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3408159) (lf 8191345242015231868948) (lf 303109)) (node (lf 10625756950164884652048) (lf 1026922976333217797) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 53332689952801) (lf 1022418281623388198) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 774698310208405636) (lf 3490125) (lf 8560009910810986151962) (lf 774698310208405636)) (node (lf 1044936279962468516) (lf 1135030259721961479) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966988943) (lf 8412724203990356328502) (lf 14966988943) (lf 14966988943)) (node (lf 136904835916005) (lf 6051198665889813790732) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 8191201133424225517600) (lf 84023517546404981246148614)) (node (lf 12416606357) (lf 1008906378532012060) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038389123694614) (lf 8486511197877514797142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974931) (lf 882782497342472204) (lf 974931) (lf 974931))) (node (node (lf 51129237069837) (lf 1144001175831429150) (lf 114354578505776) (lf 51129237069837)) (node (lf 9224218816401005428890) (lf 9150422816960100646942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1130494775464869902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 882783596854099982) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3375405) (lf 720658407912374294) (lf 335889)) (node (lf 12013887651) (lf 1008918473160097797) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 8264979110216524578862) (lf 14564270277) (lf 14564270277)) (node (lf 123710025113761) (lf 138003473989680) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11745353871) (lf 3342681) (lf 8191183115727181119514) (lf 11745353871)) (node (lf 33538393350181) (lf 1117019160351539302) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432081) (lf 8486466146488078221370) (lf 14027432081) (lf 14027432081)) (node (lf 909387) (lf 675616914080448524) (lf 909387) (lf 909387))) (node (node (lf 2214797335) (lf 95666571690012) (lf 8191345248612301635616) (lf 2214797335)) (node (lf 34638441930775) (lf 981902372551442460) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 9150612001129799385178) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 5903624714399380570126) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736230924) (lf 1135001672419213317) (lf 8117540271112959230008) (lf 85837127663781805736230924)) (node (lf 69823216705591) (lf 9371927861033094037534) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853197) (lf 1022405086409916438) (lf 14832853197) (lf 14832853197)) (node (lf 8523735103) (lf 7305586274501646270484) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1646737) (lf 3473719) (lf 999881586956959766) (lf 1646737)) (node (lf 88859811084653856798556166) (lf 1026938369496236037) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 8412724199592309817390) (lf 14698504331) (lf 14698504331)) (node (lf 1876069) (lf 138003205521470) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3424613) (lf 8191291202118238208026) (lf 10805715085)) (node (lf 1433647) (lf 783713199668314140) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 9298185936127558189114) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 720652909414711308) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 125353251864604) (lf 972867685371592740) (lf 12416458905)) (node (lf 1107986675685179542) (lf 1144039658134208540) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12691900407449987383320) (lf 9372063005305799114848) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 8191029986742780477454) (lf 16712130791) (lf 16712130791))) (node (node (lf 52228882915343) (lf 1026916381478387758) (lf 8191327249606954909756) (lf 52228882915343)) (node (lf 1507488) (lf 6862972516317008347180) (lf 1507488) (lf 1507488)) (node (lf 69825364451359) (lf 137999044444186) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 720657307461222420) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 846758097967349780) (lf 1204359)) (node (lf 8191075032088930599054) (lf 1035927978913873974) (lf 8191345268403510935620) (lf 8191075032088930599054)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 140202699579551) (lf 1022431475360464928) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1155085) (lf 3260741) (lf 8191345243114743496726) (lf 1155085)) (node (lf 3288670245) (lf 1135026961925505114) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 9150503894947532996662) (lf 130306960629901) (lf 130306960629901)) (node (lf 135805324288167) (lf 5682236762817187397644) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10182728842672787832836) (lf 3506547) (lf 87965091364896) (lf 10182728842672787832836)) (node (lf 1466419) (lf 837765192095219740) (lf 1466419) (lf 1466419)) (node (lf 120960373522580) (lf 9371972922318135263308) (lf 120960373522580) (lf 120960373522580)) (node (lf 15906709713) (lf 990868890009862156) (lf 15906709713) (lf 15906709713))) (node (node (lf 981871590588432522) (lf 981871586225405957) (lf 999890383050096678) (lf 981871590588432522)) (node (lf 1531963) (lf 8264925058224903012382) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 124803965501452) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136904835801273) (lf 8191102044336818536462) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1351813) (lf 3211553) (lf 6789095455934860443670) (lf 1351813)) (node (lf 10805829777) (lf 1035930177937129530) (lf 10805829777) (lf 10805829777)) (node (lf 7047028807) (lf 9371972904725949218860) (lf 7047028807) (lf 7047028807)) (node (lf 6510321745) (lf 137999849865254) (lf 6510321745) (lf 6510321745))) (node (node (lf 918828891648401540) (lf 3260753) (lf 8191093043734633545754) (lf 918828891648401540)) (node (lf 3959808043) (lf 1035953265466703877) (lf 3959808043) (lf 3959808043)) (node (lf 122059750981830) (lf 9298185933928534933558) (lf 122059750981830) (lf 122059750981830)) (node (lf 15638257833) (lf 6936642381429482881036) (lf 15638257833) (lf 15638257833))) (node (node (lf 118209782161559) (lf 3408255) (lf 936836688792502304) (lf 118209782161559)) (node (lf 12685090981) (lf 918836583665713180) (lf 12685090981) (lf 12685090981)) (node (lf 122610110881991) (lf 9150611998930776129622) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 999876089398935564) (lf 811059) (lf 811059))) (node (node (lf 51129505521685) (lf 918828887084204037) (lf 127550328651824) (lf 51129505521685)) (node (lf 68723570860077) (lf 8265060166213724373022) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 1022424877082640398) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566557) (lf 999877188910563342) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 79791760605869320014184452) (lf 3506477) (lf 8117288050842128351254) (lf 79791760605869320014184452)) (node (lf 10773348921001831055364) (lf 1026932874152804428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 9371783754641110941742) (lf 15638143177) (lf 15638143177)) (node (lf 123709622460577) (lf 138001057824824) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731791) (lf 3473755) (lf 8191201130125690634266) (lf 2214731791)) (node (lf 90673421238059478307651596) (lf 1144040758115811430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206673) (lf 8265123232001670463546) (lf 15101206673) (lf 15101206673)) (node (lf 614443) (lf 5903651734897633214476) (lf 614443) (lf 614443))) (node (node (lf 3825410069) (lf 102263641554972) (lf 990882084149395492) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1144031961552699420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 9371981937213971415130) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 1144008872278605868) (lf 882808885621538876) (lf 34636831121435)) (node (lf 34638307647519) (lf 9298167906335885885470) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980386013) (lf 1022418280549646358) (lf 16980386013) (lf 16980386013)) (node (lf 17114808566) (lf 5903651739295679725588) (lf 17114808566) (lf 17114808566)))) (node (node (node (lf 7379454317793767374980) (lf 3211577) (lf 846759197478977558) (lf 7379454317793767374980)) (node (lf 127005338443943) (lf 1135024762163740677) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140421) (lf 9371954891426951331886) (lf 51132727140421) (lf 51132727140421)) (node (lf 107598382910851810972958756) (lf 127558583386174) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1204243) (lf 3408231) (lf 8191345245313766752282) (lf 1204243)) (node (lf 34637904994319) (lf 981871586225405980) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 9371981919621785370682) (lf 14430134419) (lf 14430134419)) (node (lf 8389501005) (lf 7674566187574735667212) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 136348368306204) (lf 828753594659766310) (lf 1269787)) (node (lf 1405154423445192728) (lf 1135043453861691420) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564384921) (lf 9372063007504822370404) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 6789095451536813932558) (lf 17114783959) (lf 17114783959))) (node (node (lf 52231030431767) (lf 1116988374160179246) (lf 999906875724562494) (lf 52231030431767)) (node (lf 13356277955) (lf 6863008545114027376684) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 137999044558874) (lf 15101321435) (lf 15101321435)) (node (lf 3326217) (lf 7674566191972782178324) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 6789140490831622602772) (lf 548869)) (node (lf 88521357615255) (lf 1144009971924451374) (lf 972891874627551294) (lf 88521357615255)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 1130524463084568602) (lf 17114603743) (lf 17114603743))) (node (node (lf 5033287691) (lf 3359035) (lf 936831191234363414) (lf 5033287691)) (node (lf 127005875364007) (lf 1008926169741606917) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 9298276001523035996206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497435301) (lf 1022439174357893188) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10134659219) (lf 3359083) (lf 6789140497428692369440) (lf 10134659219)) (node (lf 11745444006) (lf 783720896249823260) (lf 11745444006) (lf 11745444006)) (node (lf 14564352149) (lf 9150548943038434689100) (lf 14564352149) (lf 14564352149)) (node (lf 1941709) (lf 738667308863750156) (lf 1941709) (lf 1941709))) (node (node (lf 50031738740763) (lf 139646903238684) (lf 1044926379994775590) (lf 50031738740763)) (node (lf 16711622839) (lf 6862963501421172195358) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 9372081032898448162936) (lf 16711885001) (lf 16711885001)) (node (lf 9372063017957162926262) (lf 8191048001141289992206) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597579) (lf 3293463) (lf 990873288056487956) (lf 1597579)) (node (lf 1318945) (lf 1144014369836744758) (lf 8560289170271767347292) (lf 1318945)) (node (lf 14430052551) (lf 8265123224305089069100) (lf 14430052551) (lf 14430052551)) (node (lf 53332690051153) (lf 124805575999524) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 6789122479731647971354) (lf 80999653353768227677749252)) (node (lf 7046897705) (lf 1026943869403299936) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 9150548930943806783542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1044962122311188646) (lf 639588117061419020) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1237015) (lf 3187075) (lf 7969822190140798730272) (lf 1237015)) (node (lf 1466515) (lf 1026916379263352860) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 9372081008709192351820) (lf 48934106488855) (lf 48934106488855)) (node (lf 1900752) (lf 8191183108030599725068) (lf 1900752) (lf 1900752))) (node (node (lf 18143888236557) (lf 1026907585519583262) (lf 999900278654697520) (lf 18143888236557)) (node (lf 94905178115550791936065562) (lf 8043600158137004769310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510733439131) (lf 1022438071088152588) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904768684216) (lf 999877188910448654) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 319495) (lf 3260709) (lf 7969687076654419230742) (lf 319495)) (node (lf 1008894837821472912) (lf 1135009369739460666) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047094345) (lf 9372080991117006307372) (lf 7047094345) (lf 7047094345)) (node (lf 6510223393) (lf 124806918242352) (lf 6510223393) (lf 6510223393))) (node (node (lf 9961448981879765196806) (lf 3490135) (lf 84666556481562) (lf 9961448981879765196806)) (node (lf 11745452195) (lf 1135032458745249797) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 9372080996614564446262) (lf 1712209) (lf 1712209)) (node (lf 16712016073) (lf 8191020978444014092300) (lf 16712016073) (lf 16712016073))) (node (node (lf 6715326495144419672198) (lf 112159246352389) (lf 8117450185926272122912) (lf 6715326495144419672198)) (node (lf 103366442500244) (lf 1135009369000722460) (lf 103366442500244) (lf 103366442500244)) (node (lf 135804250415255) (lf 9372062999808240975958) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 8117504218126684389388) (lf 2023635) (lf 2023635))) (node (node (lf 51129237020685) (lf 1026915279751708677) (lf 846777889176649784) (lf 51129237020685)) (node (lf 16980091067) (lf 8265105202209998159902) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 1022405086275698708) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000063164) (lf 8191327224318187470862) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1646727) (lf 3178801) (lf 8191093041535610290198) (lf 1646727)) (node (lf 15369347237) (lf 1135019264605519877) (lf 15369347237) (lf 15369347237)) (node (lf 13758980291) (lf 9150548926545760272430) (lf 13758980291) (lf 13758980291)) (node (lf 1013430876934635680) (lf 1022424880169648188) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5435957261) (lf 3277151) (lf 990876586591371290) (lf 5435957261)) (node (lf 103915460010125) (lf 1144050653250650117) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 8412724206189379584058) (lf 14027432081) (lf 14027432081)) (node (lf 1941675) (lf 693631312589963276) (lf 1941675) (lf 1941675))) (node (node (lf 10268893333) (lf 119852807454725) (lf 8117396144929766834212) (lf 10268893333)) (node (lf 135802102669463) (lf 1026943867054456860) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 9150612004428334268512) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 675618012652552206) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121423) (lf 918829986595848197) (lf 8191237177614407335996) (lf 34636831121423)) (node (lf 11732696719070832541726) (lf 9150620975343705309214) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701915) (lf 1022438071759241238) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523817057) (lf 693635710636474388) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 81368021598228) (lf 286739)) (node (lf 122606352326807) (lf 963870384741597238) (lf 999917870841004094) (lf 122606352326807)) (node (lf 13490495683) (lf 9150422824656682041388) (lf 13490495683) (lf 13490495683)) (node (lf 140202699612375) (lf 1022418281220735008) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13624254603) (lf 3506491) (lf 8117450180428713984022) (lf 13624254603)) (node (lf 8486322024707362447494) (lf 1026940570868416602) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 8264979114614571089974) (lf 114912724082829) (lf 114912724082829)) (node (lf 1044961022799544484) (lf 1022439175163199568) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10403111059) (lf 3539307) (lf 8191093047033168429088) (lf 10403111059)) (node (lf 96218677297294) (lf 981879282806915100) (lf 96218677297294) (lf 96218677297294)) (node (lf 14832836805) (lf 9150566957436944203852) (lf 14832836805) (lf 14832836805)) (node (lf 15906676909) (lf 8191093036038052151308) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407194820755) (lf 783713205641134110) (lf 846767993571999782) (lf 120407194820755)) (node (lf 136901614297257) (lf 8412490003615593103390) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187843141784) (lf 1022401787203895308) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 720654009865863182) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 8117504222524730900500) (lf 7158066364012550996100)) (node (lf 10625473221738958618640) (lf 1008908577555300357) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503777987) (lf 9371927868729675431980) (lf 15503777987) (lf 15503777987)) (node (lf 6510338137) (lf 1044959919126413348) (lf 6510338137) (lf 6510338137))) (node (node (lf 112709673787531) (lf 3375437) (lf 7969714100451206758426) (lf 112709673787531)) (node (lf 12416524453) (lf 1117015861950873696) (lf 12416524453) (lf 12416524453)) (node (lf 14027415695) (lf 9150566945342316298294) (lf 14027415695) (lf 14027415695)) (node (lf 57731273498697) (lf 5534689831825006821388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47832447049751) (lf 3416479) (lf 7674692299359418548256) (lf 47832447049751)) (node (lf 12550824099) (lf 1144009971319816220) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 9298140915524447191126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 7969840193544191967244) (lf 958547) (lf 958547))) (node (node (lf 33537051025429) (lf 1134993976576671774) (lf 999902477677985840) (lf 33537051025429)) (node (lf 1126003273486450858) (lf 9371765731446508404766) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956933029675210) (lf 1130488178395004942) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 846754799432466446) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1368199) (lf 3227943) (lf 720658406972850198) (lf 1368199)) (node (lf 12013838499) (lf 963882479503720524) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 9150404811357684154414) (lf 14564270279) (lf 14564270279)) (node (lf 123710025212065) (lf 124808529051696) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11745239183) (lf 3227993) (lf 828746997992718362) (lf 11745239183)) (node (lf 12550758539) (lf 1144039658604183652) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 9298077849736501100602) (lf 14027432137) (lf 14027432137)) (node (lf 893027) (lf 6051207673089068548108) (lf 893027) (lf 893027))) (node (node (lf 7896026205551422750854) (lf 86870478536732) (lf 8117540257918819696672) (lf 7896026205551422750854)) (node (lf 1499191) (lf 1117004865827602460) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 9150593986731289870426) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 8560262104693537964044) (lf 2056371) (lf 2056371))) (node (node (lf 85837127663781805736280084) (lf 1035922479140667397) (lf 1044936275599540280) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 8265123216608507674654) (lf 16980091053) (lf 16980091053)) (node (lf 12839492374438441861196) (lf 1022438071625023508) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8523800687) (lf 6124994653782087483412) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1646725) (lf 3309873) (lf 8191102048734865047574) (lf 1646725)) (node (lf 56628003282983) (lf 1144026464464650316) (lf 56628003282983) (lf 56628003282983)) (node (lf 1794251) (lf 9150566940944269787182) (lf 1794251) (lf 1794251)) (node (lf 1892579) (lf 138001863180350) (lf 1892579) (lf 1892579))) (node (node (lf 9731956877) (lf 3514795) (lf 8191237158922709663770) (lf 9731956877)) (node (lf 1062952877763674252) (lf 1144052852273938437) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6107619411) (lf 9371954898024021098554) (lf 6107619411) (lf 6107619411)) (node (lf 2056363) (lf 8191048000041778364428) (lf 2056363) (lf 2056363))) (node (node (lf 10805780629) (lf 123154228576284) (lf 8191201135623248773156) (lf 10805780629)) (node (lf 1107986675685277862) (lf 1144037459110920220) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691792317210438467608) (lf 9298194964217533874272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 7674521152677973508110) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696870935) (lf 1008901982968873006) (lf 8117504244514963456060) (lf 34636696870935)) (node (lf 1540280) (lf 9372062969021915398174) (lf 1540280) (lf 1540280)) (node (lf 69825498701855) (lf 1022405086678351898) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 8191048004439824875540) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 828743699457835028) (lf 1335429)) (node (lf 122606218076303) (lf 1008906381149601846) (lf 1044957166320730174) (lf 122606218076303)) (node (lf 15369576645) (lf 9298077842039919706156) (lf 15369576645) (lf 15369576645)) (node (lf 140202699612319) (lf 137999447212064) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 11476885643) (lf 3350935) (lf 8191291199919214952470) (lf 11476885643)) (node (lf 3288670247) (lf 1117012563415990362) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 9371783759039157452854) (lf 130306155323533) (lf 130306155323533)) (node (lf 108203214782563847118798886) (lf 1044959922884509788) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3391859) (lf 8560036935707285307424) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 1135001672419213340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776290500) (lf 9298167931624653324364) (lf 120960776290500) (lf 120960776290500)) (node (lf 8523735143) (lf 76969975087116) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868947) (lf 918821190502694917) (lf 891803990382592038) (lf 120409073868947)) (node (lf 16711622809) (lf 6715398556030482104350) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 124803965386764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643491687329514818043960) (lf 6936723447322287325198) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 565253) (lf 3490079) (lf 5903651740395191353366) (lf 565253)) (node (lf 10625756950164884619280) (lf 1026922978548154426) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4899528773) (lf 9371954890327439704108) (lf 4899528773) (lf 4899528773)) (node (lf 6510338081) (lf 1130504672680280102) (lf 6510338081) (lf 6510338081))) (node (node (lf 918813498284261508) (lf 3178833) (lf 6789140494130157486106) (lf 918813498284261508)) (node (lf 1400875) (lf 1135030260460388448) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 9150593966940080570422) (lf 13624729743) (lf 13624729743)) (node (lf 128108608659625) (lf 6124985642184786214924) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 84023517546408279848181766) (lf 3539325) (lf 8560136014899087638560) (lf 84023517546408279848181766)) (node (lf 12685041829) (lf 1116992771199516700) (lf 12685041829) (lf 12685041829)) (node (lf 122610110882003) (lf 9150593984532266614870) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 936825693676224524) (lf 974899) (lf 974899))) (node (node (lf 51131384569883) (lf 783720902088310828) (lf 118753161887792) (lf 51131384569883)) (node (lf 1126002723126591642) (lf 9297996769550045495326) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 124804099604494) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 936826793187852302) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3391789) (lf 7305631311597431685142) (lf 598033)) (node (lf 1351717) (lf 1008918475643289676) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 8412553062806469427246) (lf 15638012101) (lf 15638012101)) (node (lf 123709890961617) (lf 124809468690480) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 846761396502233114) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 1135033558256893957) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 9150548933142830039098) (lf 15101206729) (lf 15101206729)) (node (lf 909355) (lf 7969669056758351577100) (lf 909355) (lf 909355))) (node (node (lf 3825410071) (lf 100064484048924) (lf 8560280130087163756576) (lf 3825410071)) (node (lf 31339772698647) (lf 1008923970718318620) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 9298185953719744233562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1126035161941164210) (lf 6124985643284297842702) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1302559) (lf 1135001673023848492) (lf 8191327247407931654200) (lf 1302559)) (node (lf 34638576082975) (lf 8412724190796216795166) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353243) (lf 1022408384944848918) (lf 16980353243) (lf 16980353243)) (node (lf 8523604031) (lf 7969669061156398088212) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384601) (lf 3506487) (lf 828744798969462806) (lf 1384601)) (node (lf 96218610196643) (lf 1026938371710943318) (lf 96218610196643) (lf 96218610196643)) (node (lf 1679437) (lf 8486511175887282241582) (lf 1679437) (lf 1679437)) (node (lf 57731139018789) (lf 124809334456382) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 3457381) (lf 8117540254620284813338) (lf 14026940557)) (node (lf 26941189349391) (lf 819741997224149020) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 9371972912422530613306) (lf 1728659) (lf 1728659)) (node (lf 8389501029) (lf 6789122472035066576908) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 126450682527749) (lf 990882084149510180) (lf 14563942553)) (node (lf 1107986125593821334) (lf 1117019159478976540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272279) (lf 9372081019704308629600) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 5903651735997144842254) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030431771) (lf 1026916381612605486) (lf 8191345264005464424508) (lf 52231030431771)) (node (lf 12617973920) (lf 8264925065921484406828) (lf 12617973920) (lf 12617973920)) (node (lf 69825364418591) (lf 1130504671874973722) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227913) (lf 6789122476433113088020) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 8117414150532183326740) (lf 1335431)) (node (lf 999887088878043286) (lf 1116992772072472630) (lf 8117540284307098763344) (lf 999887088878043286)) (node (lf 56630687883331) (lf 8412679162496524402732) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114587295) (lf 1022438072430329888) (lf 17114587295) (lf 17114587295))) (node (node (lf 24740957888523) (lf 3293509) (lf 8560280124589605617686) (lf 24740957888523)) (node (lf 3825541157) (lf 1144034160575987717) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 9298077847537477845046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608413863) (lf 5903597691702104670220) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1243006692703223812) (lf 3539315) (lf 936836688792387616) (lf 1243006692703223812)) (node (lf 3959873587) (lf 918829986595848220) (lf 3959873587) (lf 3959873587)) (node (lf 120960776175764) (lf 9298194953222417596492) (lf 120960776175764) (lf 120960776175764)) (node (lf 15839592656) (lf 999876089398820876) (lf 15839592656) (lf 15839592656))) (node (node (lf 981886983952621714) (lf 981871589245796382) (lf 1044926379994890278) (lf 981886983952621714)) (node (lf 34638710399003) (lf 9150368773764572102686) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022424876948422668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905708339416) (lf 846754799298150414) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1613957) (lf 3244321) (lf 6936669408524805292054) (lf 1613957)) (node (lf 123705863954577) (lf 1116994971095728186) (lf 123705863954577) (lf 123705863954577)) (node (lf 5436416069) (lf 9298194935630231552044) (lf 5436416069) (lf 5436416069)) (node (lf 6510321697) (lf 1022424878693253158) (lf 6510321697) (lf 6510321697))) (node (node (lf 1171471) (lf 3293521) (lf 747682203760377882) (lf 1171471)) (node (lf 11745468587) (lf 1035953267547095140) (lf 11745468587) (lf 11745468587)) (node (lf 114362766901390) (lf 9371972910223507357750) (lf 114362766901390) (lf 114362766901390)) (node (lf 136904835915945) (lf 666609714825691148) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 100615985488019) (lf 3441023) (lf 972865486348337184) (lf 100615985488019)) (node (lf 12685090965) (lf 981886979388424220) (lf 12685090965) (lf 12685090965)) (node (lf 135804653084887) (lf 9298185951520720978006) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 1044912086343729164) (lf 679987) (lf 679987))) (node (node (lf 33537319477261) (lf 918828887084204039) (lf 990906273405468720) (lf 33537319477261)) (node (lf 68723570860061) (lf 9150503881753393463326) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 1022425976594284558) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389566525) (lf 1044913185855356942) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1106053) (lf 3408175) (lf 8191075027137100775446) (lf 1106053)) (node (lf 11342749859) (lf 1035940071326973957) (lf 11342749859) (lf 11342749859)) (node (lf 1663051) (lf 9298077843139431333934) (lf 1663051) (lf 1663051)) (node (lf 1013431976714764496) (lf 1022424879901212728) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288473615) (lf 3490139) (lf 882790193923866650) (lf 3288473615)) (node (lf 90673421238057828838834188) (lf 1144040758250029158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712273) (lf 8486484160886587736122) (lf 1712273) (lf 1712273)) (node (lf 109412288176133264657432618) (lf 6125012663782550487052) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893717) (lf 112155286536197) (lf 999889283538354212) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 1008926169741606940) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 9298276025712291807322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8191020979543525720078) (lf 2023543) (lf 2023543))) (node (node (lf 52229017165851) (lf 1144008872412823596) (lf 891816085010497596) (lf 52229017165851)) (node (lf 69823216672815) (lf 9371954882630858309662) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353229) (lf 124804636590102) (lf 16980353229) (lf 16980353229)) (node (lf 17114808542) (lf 6125012668180596998164) (lf 17114808542) (lf 17114808542)))) (node (node (node (lf 1138699) (lf 3227961) (lf 7305757412386998288406) (lf 1138699)) (node (lf 127005875314855) (lf 1135024762768031830) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 9150611976940543574062) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1543675923) (lf 3424615) (lf 8560280126788628873242) (lf 1543675923)) (node (lf 34637770711055) (lf 1008893184392282140) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 9298276008120105762874) (lf 14698569923) (lf 14698569923)) (node (lf 8389500973) (lf 7969714092754625363980) (lf 8389500973) (lf 8389500973))) (node (node (lf 32437673631771) (lf 136348502523932) (lf 846767993437683750) (lf 32437673631771)) (node (lf 1405189058262908952) (lf 1144050653250650140) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 136904298930391) (lf 9372081021903331885156) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783927) (lf 693632412101591054) (lf 17114783927) (lf 17114783927))) (node (node (lf 52231030431759) (lf 1135002771930857477) (lf 936857579513495614) (lf 52231030431759)) (node (lf 13624713411) (lf 8264961094718503436332) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 1022424877887946778) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 7969714097152671875092) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155655) (lf 3162383) (lf 6789149498030877360148) (lf 155655)) (node (lf 88521357615247) (lf 837769595174993974) (lf 990906273405468734) (lf 88521357615247)) (node (lf 55530505183301) (lf 8264979109117012951084) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321375) (lf 1130525562596212762) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3391803) (lf 972859988790198294) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 1008926172358901850) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939107644646129676) (lf 9372062977818008420398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1062977070778040516) (lf 1044959921273897028) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10403094675) (lf 3391851) (lf 6936714450018637217824) (lf 10403094675)) (node (lf 96218677297294) (lf 819749693805658140) (lf 96218677297294) (lf 96218677297294)) (node (lf 14832787653) (lf 9298122895628379537484) (lf 14832787653) (lf 14832787653)) (node (lf 1941677) (lf 7231862344203410636812) (lf 1941677) (lf 1941677))) (node (node (lf 85232590831888008332066826) (lf 139647037456412) (lf 828753595062485030) (lf 85232590831888008332066826)) (node (lf 12416639145) (lf 7895981169550786134046) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 1022395190134030348) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 6125039686479826386958) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3195163) (lf 999880487445446676) (lf 1335443)) (node (lf 18144022470681) (lf 1144014369970962486) (lf 18144022470681) (lf 18144022470681)) (node (lf 15503794375) (lf 8412697176895033917484) (lf 15503794375) (lf 15503794375)) (node (lf 6510338141) (lf 1022418281489170468) (lf 6510338141) (lf 6510338141))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 6936696432321592819738) (lf 81000833945388945089052676)) (node (lf 11342766245) (lf 1035951066443415557) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 9298122883533751631926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1108012517094375590) (lf 7969633027961332547596) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 30238650343447) (lf 3219847) (lf 8117396142730743578656) (lf 30238650343447)) (node (lf 12550856883) (lf 1035923578652311580) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 8265123247394833252438) (lf 52232641470535) (lf 52232641470535)) (node (lf 15839592656) (lf 8560117989505461846028) (lf 15839592656) (lf 15839592656))) (node (node (lf 33537319477275) (lf 1035914784774340638) (lf 1044936275599491120) (lf 33537319477275)) (node (lf 94905178124557991190806554) (lf 8264961087021922041886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 1130524462145044492) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 828740400922951694) (lf 2056315) (lf 2056315)))) (node (node (node (lf 581639) (lf 3309861) (lf 8117261029244364079126) (lf 581639)) (node (lf 2617548835) (lf 1144016568389681157) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 6863008546213539004462) (lf 7047159881) (lf 7047159881)) (node (lf 106389051217826615441096736) (lf 16844832816) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 96216999387275) (lf 3539287) (lf 972862187813339162) (lf 96216999387275)) (node (lf 12550791339) (lf 1135032459349426276) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632368042000) (lf 8265060181606887161914) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712016041) (lf 8559955859918876213260) (lf 16712016041) (lf 16712016041))) (node (node (lf 7895918115861830975622) (lf 119855827861509) (lf 7969930276531855818784) (lf 7895918115861830975622)) (node (lf 101167016476820) (lf 1144016568389681180) (lf 101167016476820) (lf 101167016476820)) (node (lf 122609976631495) (lf 9372081014206750490710) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 8191291194421656813580) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569877) (lf 1026915281966759980) (lf 8117414170323392626744) (lf 51131384569877)) (node (lf 1548461) (lf 9150548917749667250206) (lf 1548461) (lf 1548461)) (node (lf 53332555702301) (lf 124804502257684) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104999932092) (lf 8191345238716696985614) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1187973) (lf 3211569) (lf 6789149499130388987926) (lf 1187973)) (node (lf 8412490009117514285188) (lf 1135019265209892940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698520779) (lf 9298122879135705120814) (lf 14698520779) (lf 14698520779)) (node (lf 827491) (lf 990895278759051324) (lf 827491) (lf 827491))) (node (node (lf 3288604689) (lf 3318163) (lf 999883785980330010) (lf 3288604689)) (node (lf 130304812884109) (lf 1144050653720461432) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 8486511182484352008250) (lf 15101206729) (lf 15101206729)) (node (lf 1859787) (lf 7674539165976971395084) (lf 1859787) (lf 1859787))) (node (node (lf 10805780631) (lf 119855693643804) (lf 8191183121224739258404) (lf 10805780631)) (node (lf 100617327796375) (lf 1035951066443415580) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 9298185957018279116896) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800663) (lf 6789077437138304417806) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165839) (lf 918829990421299246) (lf 7969885255928744820796) (lf 52229017165839)) (node (lf 11732696719070564040734) (lf 9298194927933650157598) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034719) (lf 1130524462816133142) (lf 53332690034719) (lf 53332690034719)) (node (lf 8389599329) (lf 7674539170375017906196) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 972858889278455828) (lf 548883)) (node (lf 122606352326799) (lf 981884780365135877) (lf 1044953867785797694) (lf 122606352326799)) (node (lf 13758931139) (lf 9297996777246626889772) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099679) (lf 1022420480244023328) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10403045515) (lf 3522875) (lf 8191237156723686408214) (lf 10403045515)) (node (lf 8486322024707295297670) (lf 1035947767908483077) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 8486340043499488362550) (lf 121510062301381) (lf 121510062301381)) (node (lf 1062975421309026468) (lf 1044959922079203408) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12013723795) (lf 3285391) (lf 8560027928508030550048) (lf 12013723795)) (node (lf 26941189365801) (lf 1008900880973791260) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832836757) (lf 9298140910026889052236) (lf 14832836757) (lf 14832836757)) (node (lf 16980484301) (lf 747674508118507532) (lf 16980484301) (lf 16980484301))) (node (node (lf 102815008776331) (lf 819742002525945886) (lf 8117414160427787976742) (lf 102815008776331)) (node (lf 1515689) (lf 9150359766565317345310) (lf 1515689) (lf 1515689)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 7674566188674247294990) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 106501) (lf 3490077) (lf 8117540251321749930004) (lf 106501)) (node (lf 87046200935750735069642768) (lf 1008908580038639674) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503909063) (lf 8412724198492798189612) (lf 15503909063) (lf 15503909063)) (node (lf 53332690018337) (lf 124805710217254) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835723) (lf 3440973) (lf 8117288053041151606810) (lf 112711552835723)) (node (lf 15637749925) (lf 1135030259721961477) (lf 15637749925) (lf 15637749925)) (node (lf 14966988999) (lf 9298140897932261146678) (lf 14966988999) (lf 14966988999)) (node (lf 66527500755017) (lf 5682263784414951669772) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 7969840204539308245024) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 837769590141796380) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 9371927891819419615318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 8117414146134136815628) (lf 958515) (lf 958515))) (node (node (lf 51129237069845) (lf 1144001175697211422) (lf 107756703432752) (lf 51129237069845)) (node (lf 1126003273486450842) (lf 8264979101420431556638) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 1022405085873045518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 8117414147233648443406) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1630343) (lf 3260711) (lf 6789122477532624715798) (lf 1630343)) (node (lf 11476983971) (lf 981896874993221637) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 9297978763947629002798) (lf 15638012103) (lf 15638012103)) (node (lf 123710025179345) (lf 124809065988144) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10671480971) (lf 3277145) (lf 7969822186842263846938) (lf 10671480971)) (node (lf 6862972516324592599178) (lf 1144039658738401380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206733) (lf 8043744288718243676218) (lf 15101206733) (lf 15101206733)) (node (lf 893003) (lf 6124994649384040972300) (lf 893003) (lf 893003))) (node (node (lf 1253401) (lf 94566925828124) (lf 8191327234213792120864) (lf 1253401)) (node (lf 31339772796951) (lf 1135019264605519900) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 9298167939321234718810) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 8191345237617185357836) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663781805736280076) (lf 1035922481221517356) (lf 8117450199120411656248) (lf 85837127663781805736280076)) (node (lf 34638576148527) (lf 9150566932148176764958) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 1130524462681915412) (lf 15101305051) (lf 15101305051)) (node (lf 8523800639) (lf 6789077440436839301140) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1253521) (lf 3408183) (lf 82467533226006) (lf 1253521)) (node (lf 56628540203047) (lf 1144026464598868044) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663115) (lf 9298140893534214635566) (lf 1663115) (lf 1663115)) (node (lf 1859779) (lf 124808529051710) (lf 1859779) (lf 1859779))) (node (node (lf 10805715087) (lf 3375461) (lf 8117459189826991996954) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 1144052852743716988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 8486529196882861523002) (lf 1761491) (lf 1761491)) (node (lf 1663147) (lf 8559982881516640485388) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 123154362794012) (lf 882795691482005540) (lf 12416393365)) (node (lf 1107986675685277846) (lf 1117018059967332380) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12691900407449987498008) (lf 9371981940512506298464) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986667575) (lf 7969669057857863204878) (lf 7986667575) (lf 7986667575))) (node (node (lf 52228882915351) (lf 1008901983103090734) (lf 8191291220809935880252) (lf 52228882915351)) (node (lf 12617973920) (lf 9372080983420424912926) (lf 12617973920) (lf 12617973920)) (node (lf 69825364451415) (lf 1130491477735243802) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 8559982885914686996500) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 8117396136133673811988) (lf 1597573)) (node (lf 122606218043535) (lf 1026920777309929477) (lf 8117459212916736180292) (lf 122606218043535)) (node (lf 15369609413) (lf 9371864818334892130348) (lf 15369609413) (lf 15369609413)) (node (lf 17114587351) (lf 1022424878290599968) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624369291) (lf 3547567) (lf 8117540252421261557782) (lf 13624369291)) (node (lf 3825541159) (lf 1135026961187028997) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629957) (lf 8043699250522946633782) (lf 130306960629957) (lf 130306960629957)) (node (lf 108203214782563297027211302) (lf 5460875833932270125068) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 828750296124882976) (lf 7748434236364146507923)) (node (lf 1369121227842846736) (lf 1144008871808172060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 120960776290452) (lf 9371954907919625748556) (lf 120960776290452) (lf 120960776290452)) (node (lf 7449927727) (lf 936825693676109836) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 918821194462494750) (lf 972868784883220518) (lf 120409073868939)) (node (lf 16711622825) (lf 6862972508620426952734) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 1022418279878557708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 747675607630135310) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1155205) (lf 3522847) (lf 6051225692985136201750) (lf 1155205)) (node (lf 10625756950164750401552) (lf 1026922978682372154) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 9150611975841031946284) (lf 5436416071) (lf 5436416071)) (node (lf 6510321753) (lf 1022420480646676518) (lf 6510321753) (lf 6510321753))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 738675005445144602) (lf 7527046280383705464964)) (node (lf 3154485291) (lf 1144037459580928096) (lf 3154485291) (lf 3154485291)) (node (lf 14966939791) (lf 9298167919530025418806) (lf 14966939791) (lf 14966939791)) (node (lf 16712016103) (lf 666609713886167052) (lf 16712016103) (lf 16712016103))) (node (node (lf 100615985504407) (lf 3359103) (lf 882793492458749984) (lf 100615985504407)) (node (lf 12685041813) (lf 1135007169977434140) (lf 12685041813) (lf 12685041813)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007667) (lf 972854491232059404) (lf 1007667) (lf 1007667))) (node (node (lf 18143888187405) (lf 819749699107340332) (lf 120952453578800) (lf 18143888187405)) (node (lf 1548349) (lf 9371783745845017919518) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1022418280012775438) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 972855590743687182) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3440941) (lf 7674566193072293806102) (lf 598041)) (node (lf 10773096719422698307588) (lf 1008918475777507404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564335817) (lf 9150422825756193669166) (lf 14564335817) (lf 14564335817)) (node (lf 123709890961569) (lf 1022420481854636088) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1187857) (lf 3391835) (lf 7969840201240773361690) (lf 1187857)) (node (lf 33538393350157) (lf 1135033558861054054) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712329) (lf 9298122885732774887482) (lf 1712329) (lf 1712329)) (node (lf 811083) (lf 8117243009348296425484) (lf 811083) (lf 811083))) (node (node (lf 5972893719) (lf 100064618266652) (lf 6789149506826970382372) (lf 5972893719)) (node (lf 34638307581975) (lf 1117010363385823260) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 9371972930014716657754) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 666610814337318926) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454295) (lf 1135001673158066220) (lf 8191345261806441168952) (lf 18144022454295)) (node (lf 69823216705583) (lf 8486511167091189219358) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103053766861) (lf 1130494776001740822) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 8117243013746342936596) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646745) (lf 3522871) (lf 8117396137233185439766) (lf 1646745)) (node (lf 100616656707747) (lf 1117010364258517078) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921925) (lf 9150593962542034059310) (lf 44535388921925) (lf 44535388921925)) (node (lf 107598678076773038304280644) (lf 138003473989694) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14027071633) (lf 3506533) (lf 8191327230915257237530) (lf 14027071633)) (node (lf 34637904994343) (lf 837756396002066460) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 9150620990736868098106) (lf 14698602707) (lf 14698602707)) (node (lf 7315693645) (lf 6936696424625011425292) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 126452763508764) (lf 999889283538468900) (lf 14564139161)) (node (lf 1515577) (lf 1135033558256893980) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 9298194966416557129828) (lf 14564384969) (lf 14564384969)) (node (lf 16712130743) (lf 6125012664882062114830) (lf 16712130743) (lf 16712130743))) (node (node (lf 34636696838159) (lf 1035923580867362862) (lf 8560289152679581302844) (lf 34636696838159)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756520478) (lf 1022420479841370138) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3260681) (lf 6936696429023057936404) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3211543) (lf 882786895388983316) (lf 1597575)) (node (lf 999887088878043278) (lf 1135007169977434117) (lf 8191327260602071187536) (lf 999887088878043278)) (node (lf 12027664485213765386246) (lf 9150548925446248644652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9371954918371161194654) (lf 1130524463487221792) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 24740957921293) (lf 3342661) (lf 8560289131788860375062) (lf 24740957921293)) (node (lf 7046766629) (lf 1144034161046044762) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 9371864823832450269238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805189808295) (lf 6051171644292049518604) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1243008891927830532) (lf 3252619) (lf 990879885126139936) (lf 1243008891927830532)) (node (lf 1499315) (lf 963865983540641820) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 9371981929517390020684) (lf 1761367) (lf 1761367)) (node (lf 1933544) (lf 828739301411323916) (lf 1933544) (lf 1933544))) (node (node (lf 981886983952621706) (lf 1008893184392282117) (lf 8191345251910836518950) (lf 981886983952621706)) (node (lf 94905178124558541550665770) (lf 9297942726354516951070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350227) (lf 1022425976460066828) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905708339384) (lf 78069486714894) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1105927) (lf 3277089) (lf 693636810148102166) (lf 1105927)) (node (lf 15100813471) (lf 1135009369000722437) (lf 15100813471) (lf 15100813471)) (node (lf 5973286981) (lf 9371981911925203976236) (lf 5973286981) (lf 5973286981)) (node (lf 6510288977) (lf 1022435873809694758) (lf 6510288977) (lf 6510288977))) (node (node (lf 81604190059559036492267526) (lf 3342673) (lf 747682204699901978) (lf 81604190059559036492267526)) (node (lf 11611234467) (lf 1035953267681312868) (lf 11611234467) (lf 11611234467)) (node (lf 122059750981774) (lf 9298194941127789690934) (lf 122059750981774) (lf 122059750981774)) (node (lf 16712016101) (lf 7674512144379207122956) (lf 16712016101) (lf 16712016101))) (node (node (lf 118208171532435) (lf 3473791) (lf 990879885126254624) (lf 118208171532435)) (node (lf 12416491669) (lf 1008908577555300380) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881943) (lf 9371972927815693402198) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 8117450174931155845132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521677) (lf 963864887183458348) (lf 990910671452045360) (lf 51129505521677)) (node (lf 68723570745373) (lf 9298077834343338311710) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605901) (lf 1130522263255973902) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389369917) (lf 8117504219226196017166) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1187975) (lf 3440943) (lf 8560009908611962896406) (lf 1187975)) (node (lf 11611185315) (lf 1117004865827602437) (lf 11611185315) (lf 11611185315)) (node (lf 6107537483) (lf 9371864819434403758126) (lf 6107537483) (lf 6107537483)) (node (lf 1013431976714764448) (lf 1022438074040942648) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5435957263) (lf 3539291) (lf 891797393312825370) (lf 5435957263)) (node (lf 103915460059301) (lf 1135043453861691397) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432137) (lf 9150566947541339553850) (lf 14027432137) (lf 14027432137)) (node (lf 1941731) (lf 693631311650439180) (lf 1941731) (lf 1941731))) (node (node (lf 3825475609) (lf 112159112134684) (lf 6936804524210208047140) (lf 3825475609)) (node (lf 101717107957927) (lf 1117012562409111580) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 9372063002007264231514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 5682272792713718054926) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022421519) (lf 819750798618968110) (lf 936852081955291196) (lf 18144022421519)) (node (lf 69823216672799) (lf 9150611968144450551838) (lf 69823216672799) (lf 69823216672799)) (node (lf 1135030266232520908) (lf 137998776123414) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 140204511772894) (lf 693635709696950292) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1006739467) (lf 3277113) (lf 7969840199041750106134) (lf 1006739467)) (node (lf 100617059360931) (lf 1135024762902249558) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140365) (lf 9298185929530488422446) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307766132933) (lf 1022431477776384068) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812111379) (lf 3457383) (lf 8560289133987883630618) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 1116979577059786780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 9372062984415078187066) (lf 14698569875) (lf 14698569875)) (node (lf 7315497005) (lf 8117288045344570212364) (lf 7315497005) (lf 7315497005))) (node (node (lf 50029859676187) (lf 138546786828293) (lf 91263626248230) (lf 50029859676187)) (node (lf 11511308765289750265880) (lf 1144052852273938460) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272265) (lf 9298276032309361573990) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 7674539167076483022862) (lf 16577781975) (lf 16577781975))) (node (node (lf 86441664369572614550798358) (lf 1135002772535476270) (lf 972886377069330494) (lf 86441664369572614550798358)) (node (lf 13624729795) (lf 8412535047308448284716) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 1130517866014703642) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 8117288049742616723476) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p36124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed46aa87b31afa0edc3d3874d0e822dc40c18d190b6e31fc94b8d3d0bde067c70383d307b232ec5f0838b06de08341f9529798fe1ed46aa87b719e62dc40c187b31afa1d346fd83d307b232ec5f0838b10c531fe3da87b718fe067246ec5790ab1067e3b385ef09da165c46e88ed111a25041d186d50fad06760cf8021033931fe63f9297269a1ed46aa87b31afa1bac73c85e525f2359a9a6cc7f1a32082470a934d0c961c8a9a6c7b51ace177c32284d11ce14a5e3da8d550f6635f43a58741042a084473c85e50bde359c69e857d0ab131fe3db8cf30f6635f43a687410dda0f4c1ec83d719762f8463f838b061208441b74d198f6a35543db8cf316e2060c3d98d7d0dda34646b385e50b7a3a4c7028e7707b20f5c5f08c7f042a0c2268cc7b51aaa1edc6798b7103062b1c3d98d7d0dda4d3468c85c11c0a4d3c6d39297011e39dc1eb830918fd4a5e3da874d0e921d043db92970342041c6e781b71c3e08249a8ce930faa39da9a7c0890e4613a405a534d89c21c8a9a5c2b907760e8a9a4c3a3268216729a3c29b04ad4b1e23692c6a68b1ed423687df0e8a16b23edc7b30fb54d0e3d6831d030a49342cb9341911e225c46f533f8f661de43ed532d8ede4cb2962c7b525894b0e3d892c2a6234c443ed48c39246230a913c4f1244d4a063d781830b824a0299ec897111d21ce439933b922223fa99cc60924714b3636e92cd11154b2e3d783d325954cde3d7831d07a20e7a99ac42f0d414cce9378928a66313b42f18594a65f1b9c3a785b2a65b04b41ae532b835206ec7f252db8f6e4b6a994c4d109794c9e231849ca64b115403d532388ce13c42e985b2a6431fdc02d487d923e21f2468c8d11103239c440531f89da14ba98ec5750cbd4c6e34e86c8a633138498bc7050e451fbe3f78852a62b1c1438e5313847e0fc2988c74707594c3e2ed83c5261d242648486dca61f1edc3e3530d8e0e4b8623686f092571edc3a9832d065e4b842da47e98fd224aa985c0d3097d4bde97b88c291ab24e446a530980e601dc1225307885e48aa475c12d21151fae3f588eaa56f016c95b8380840302f41005305821a0532981c7030f894c063db832707594bfe3db8327075d4bf627984f500590ed63db83b4a5f70f6c13790688fbb1edc3ee52f989b212fa2aec4d90981155e2ae87450aad4bde491893ca5eb11bc235802c8d2f19a434b52f38cda10bc3bf86a6a5e31dec3ec52d58e064b52977c66d0ce20a22976c6030cc54bae0518f3a920b1f0436e892912722412974c6b10e3d0ec63db83b0a5cf1fac46e52e5925a235a971c47325c311c4016446588d211940165267a4ce235a96fc02903354b76967893ca5b70c9c1da52d98cde19c401652d789ee183c2da48b1922222c296ac7b7078a1f12969c0d325a30b1c18448638f06050c1b747ed8fda218a42fc85f259f248c47e523ba4761b72966c9111211498693087d6a5970c741cf52c985760c741d352c789ee16b2962c5d50f854b0e2ed87c2915b165424288d5127222b2960c8d5257f24e449448619222218295ec0ef07e54aee1bf92b980b64ade43f87f7921e1fda95ac9271075042e27b85ae8213042c0848754a5670c841d652b1828a1e0c0a352af863e0dba915c781245514f632987228a6b14d429e8754a55b18fc26452ab807205bc03d52a98d3a113c2a652a78492099a88ad1390876450a887c7b705821bc2880d101222a0a4c887510185320a7c880454d809a1532952c04d055201ea886d10d0b46442a951c2a106f54a862d586f0a53f1ed405980b5057a1c4c94ec4670de14a469488312a53701cc038805f0a9b0a2c01584308a8f15342a38754a533013c227807aa52f06640cf81150f6a1d5294ac66d0f661de43aa42e585ca02ca949c0b3016a1c4c17440b3806e02ca39bc73b0e6e1cd436e8695120e24b447d529190ce21064938840a5130134944528d854e4a32947c3e923514a36026824905154a2e02682a925130a2c00a807a9143249445052878f66221e3b887da84070e9c1018887125a20ca942c7a9250616641d088d50e5e1fbc49487c0a5071ea4442888d0fde1fac49488dd0b2e166439686cf0f81497e3d7845f0306497c3f7888511aa4a061d2873d0b35497e41588ad24be073a93fc7b10e121f1293ec397073201ea368c7ab0ed20f7c3eb46cd8d9a1f0449487ef110a244c1cf86d90e7d1b3636686d10e7e0e7c93dc9171246222293cc5cf24ef160432f527589e2173c923c7b50bf6491a920c7ab07b2494492087d6a4e748f436d8486a4e306340c8802ca4df24e4442427786520e1c13b836ca4db09e4185526b847204dc11052698f6a13c42d652678fd224ea916d22d0b694996215802ca4c71edc16083c3076148f637f923ca4c349041d1525f8c8a121292ec7b10e220f2c3e2525b8286156292cc3210691495e3358686a4ab208448f880aa4a71e0c3aa52518f560f640be83b905720e8a927c393068949360c283a6a49704b40ff52498f6a13dc305924788da16b2922c7b509ee182c23685b4a48719ac20b868ea48324ec91fc92d110d48f605182dc916b201c49288b4a47724b448352398f661f7291bc31d074948d6193832d051548ce3d68185074548c649c8936a45f028c0e7522d89fa13fc016522b8cda0a1435352298efa1f7a913c5d50b59) (ReplayFast.packedGroup 6 0x5ec0c1830b060a0fcc4c78937142122163ad87a9007200f4442893912524eca4dbc7a9144a261448b87c1125224e44429337074a26bc0bd818306160c141f98a9f126f1bbc10785b4922f00e401e93ac91ff01b4035805d00ce01a491a9287149200e401e8d292755149e3d4803d0d0e273c4dc89c713b626dc33487650e2a1d6c1e99385126224bc4948911124624e447f8917126e2a0c39f87d70a4e270c2be89be9c8339045665385807a1a1c4e386f50f521f049d389c2a46b0b1c1829289246a1ddc1c592db06de0fcc10284d9048911e69c1803d0d0e00e402e8015007601ac17a93a5072638d49ad834b06361d1c3a98287076e0f1c3cf93a30d524e1444393b508f24edc4ef83d314054ede1eb83cf14494ed64db89b5079e26e29c2c7a9007200f49c286fd08f20ae41cf8885111624e4488892911fe4edc9da89f2a76f4edc50c8abd120f19a448353b78f5200e401e93b58eb64ece3e093ad8b6e146a483c7170eda4eb223cc6fd0f5200dc01e8a3513c2281c51c86670eb60adc13787170eda1a5447c88fb127224b44778929120e11e433b5385939e26dc4da89b90cd21c5c3b6826f05764e129d8c777269911e63e086dd0b6e117423c84a514554ebe11f83f2a75b09bc34a53ab8fc628ba9d4c15b25754e9e2db939f807200f49cf47ef8fde2212720c7e31c814e961908e34a74719b49cc53a18d6e375a42cc91110b14e7e2c0851ca73b00dc01e84e1094d4e6e0d58deca143428c7f981ab1de53fc68508ef103563fc29ccc6b70ee61a8a9cbc4d90e454e5635b871ea72713b42f78596a03f00e401b803d203e44dc0db8f32a7234e3c77b81ab214d4e3e0d181b71dc514de29b87549c6b00e401d8e34a7071c7c35b938927061c8c0348067007200ec035806d07264d6c1a392890e8e0c2c3d0865b01a609129c6c7af05760f3c1cf538b8eee0e2c18f836ca7130e4c1f95387806e00ec15e82eaa7071c7c35b8ad713fe1c5c354803d0d0e2b1c333803900760e4c9ad834b068e28841db83c707820c6c3b6826f13aa290434a82b70f5e0f3c9c153858d2a4e0e9b1839ea6ff21844455367924613ac9b3527ba4f61cfa9adc039007636ce18f8db2a6b3136438e535789621c729a6c38b06d94afe1c583f28fb3186c3ec4dd787161ddc3cf46878cd61afc34342f585ea375c38f4e3587260d1a718c5790aa9375e01c803b007a1d343a585190f360d1a47ac91111e9270e4ed87e3138536ce1c583469a53160428c4aa98c0e198a541c7150d251fd648f87f500b5286e26489f7a69a016a4fac16900f50bd617a8722922b161c3d0491391922076492881c8b17162c03d48cb925a245439f42f593ea34a438f86b726b61d0417a87a109ba232c1c5804d0dda012418387b7122628ec4fb8a1b079e4d5a489c04d0dda012418387b3122613649be4913809a01243d9935904de136450a48cb8e8249f43d0480f901e046c4658815924e205247ec73f0f824afc489480f887e15ca3d3c83d046d0bd626e82f48b270c5c05f834f90da239c40742f58f361adc36386a909b21d6c37a86670f661e9c3a687410dda15e42c3807b00960124026937f060e0dc49be8a1515521c5c3b6826f0d2a36cc71a8e311bae23ec47e82fb05ea0d3c4968923120e245449e86dd0e7e13b42c987d715052aa656e87e31551285650a87e3144d4e062df85bb14ad4dfe3da87b3150e1f8c550537d940a1f8c4f7537b81fa04c2694c71f0d8e4d6c39183931a514de60b58144a6ef0c5c1bf937590fa21a295acd751a9e17bc69b47fda56a1ff29b9c43109854dc62c5936d89d201ea694c7410f4234a43768e4707e605d407b807b009201341848db91c760be45004d29a6da34a403d817507e54dbe1ee8c589a7b324c69e8cc4a6db1ecc3a687410f6e012c0268af1148a0dd41e98a22a6d71d943b68cc490e3248c438536992464d9e48b873e919b247c4664807924a201a9b2c7650e2a156c2ac85e108361f5c96e8692a6c74cec4455361879e33129afc9270ff94d761e98d3d87ae313a4facd3d13e94d6e3a086c50e3a4a2e22b879c93eb0e4c4fa4dbf81ee0fc263fc4dd00f52b3e07b807a93eb27d463f87410f3e1b1c3628723159e2b1c564807b01ee0fd263fc9f507321d043d0817507e927d63a089f50f42161c4fa8d3d18fe1c8c567c7410f3e1b143638acf1a5303dc1f94acf8f664a5c3f184d9146d2a962f28d28951b2a34545807a946f2a8c552807a93eb34f463f871f05621b1435b879b073228dc1c58723159e1f8c6df928b13ea390626c8aa29b7f1bb43db805f09d203c49ad83091c8e36e41468c7305f238ea567c7b30dda2b3c94b84e901e235a41848643051a32046df8e7305fa390251bc3990e3e1b141588d3d18fe1ecc37687b707d20e2c70a8723146e33d494b8cbd01e20f3c1848c80946f38541c587b50f6e1f8c3ea8e2126b61384274864b146e387c54585bf14b54d6e67283d319654d666d98e3105f638ea4fac6ed060a01ec51b804913ea4d5e7238e3b05f236e297cd23f10dd28de3d98399252e1edc93e92f9146e0f5c4fa53558ae61fde02d87f7119d4d369a687f4a6a7110c0b086410ae6132c9a7c8cd269b247c45c52f98dda4a9403d80490619210e48f8842a52f2b34567807a9a7b1afc38f4d1981e201ea63fc7b719e6)) (q (ReplayFast.packedGroup 6 0x1f029ffc08f01a94ff62c287a0a7f7136c33153f9848649f29fbc5790f394fd6184830b058a0a2a9f9c8c311b14fc616383aca7df4b042cc53ed87b2223c46b53eb8ff221b418b52c1a5821f029f4c2a5052e24b287cc4f10ba6105c28a50cfa19e1e3c87c53e7821a06629f2c46309754f8e3e092c1122124362dc845f12194f862e99268a7bf08ac917470f8e16105c92b45d78e1e175c3e153dd8ef61f6a9edc2bb077a1f0499983a2a79f1c3c3e253cd8a7616329e5c70f0bba1f0a9dec4ed0b7e4eb622f8594a72718143ef538f8b9e16b2482c7a905760ef4482538585424aea9bdc7f926e721b418c53718bf213dc2d653658dea1f029a9c2bb074d4d363b887dea6970fec218534982be4aea9a3c7ab26c9497e2e0925ea687011c9e75331808e4f322c9c0dd0b254c463d79348915b1eb445642038f5e080a366c7a90d9948ce15c9232a59301249e552ad80324dca4e7c32b139d4a7e2739370a503117c940529387a24d0a0cfc7af033d48b63da922ca49b00dc94f5237806e4a4a912c0e926a540a63d993109507110c95649398f5e4932496c6692779249e3d593ac924b1e0c91249238f6a40a2490c1bb2709247e0dc938e923b010c9bd491b8cd22a0a3ecc7b30fb10bc638382f092330c9c9a649118f564e4a487c7af269524363d69330921300cc9a348f9879e4b221d1c7af074519de33386768d2719a434942598066096212dc03304b5095e0198256881300d420440a9805e02a2052c02f0149029e01780a6815700bc0554133808604ca098c043026104d60218134825f010c097411d8062047205fc041017d030e02080c28183010406040c580820312139c04504e509c60228270823f00c408f440b806a102a08dc031023523c63d792368843011c210441f808e107a211c04708451a56334869490ab24b442a48ed925a23c245dc93911f1226e487889a909f243c4274845921e2112400c90f100121ae487886a901b243c40648a7921e22ea452c90f114d213648f884c9043247c4104817923e205a44bc91f114921de44b8876906f225c41b4831912e20c2462c8ed118922ce47688b2906b23b441a482f91da20ba479c9111211239e4918920912b248c4794461912a118244fc895113d234e44a88d2917f225445f48a9912a22a2449c8e7112521b6473886c908f239c42348e1924e238244cc9271131209e493882691c724944714891924a2242424c92510911cfe48e873e9217246c39f48ab92321cfa36ec90d0db91fee48586dc88c322ac230405b8ff6016a3fcc7f900b51fce3f9805a8fe31fc402d526187ae1c643d5818305764982447c88f112e250c3eb48d78be60f640c283a10e7a1eac1d186db0e6a1b543eb893b125a235c2ce439f8f5e0e7a1d3c7af074d0e863d783a0874b1ebc1d247c18f521f023ebc7ab0fad16663d685988b3b1eb42ce45958f5a16522cbc7ad0b2d166e3d6859a8cf3199c33c467b8cce19ea33ec6670cf94f663838526a6f3012c9bc523589a248d29ebc70511fd4e76382939c85eb1ec417a52c78f6a4b1a9eac2bd06114c0e3d89302a68b18449a252f18f664bc2958c04b25614c160259304a5af1ed496b410b8f6a042a959c7b725654a9e15392a6a5530aac9544287809a0a1a144c04d05110a2e026828a851f01341474431809e10c23efc7b30fbd48a63d99228851b013414642678076099a2d8c7b50b6116be3da85ae8b6b1ed42da45ad8f6a16b22d9c7b50b65489e3da92268f8f1ec43e340b9806e02e205ac0370169100e33784028d4f19b435341478096051a0a4c04b02910536025814c8297012c0a540d58092035205bc037016d02ee01b80ba828b012c0a246898cd61a22346c66b0d191a9633686a48d4719b435146a18cda1a8220cc03d08310eb63db83ac875f1edc1d743b38f6e0eca345c66b0d151a3e335868e8f931ec43e447c58f621f123e1c7b10f854ed63d493b4a6471ed499146878e021a1a9c3c707270d4cbe3da932ea5df01349775233877606149419232910f1b8444353d38b0219929e8c5810f494f3e07593cd886e286a9e5c0d501224f2604986f0a78f168c0ce53c5886219bc2008754a7873b2c7e581ab20694f0637482cd05961d5427dc4f909f600b29dfc6e9277d203e0ae8035101d4efe373809925b14ef638a8694a7771d0c3ce53b98092013418353998cda0a149cc53b58f5a1eac6b053358eea19b435b9334a767013c2ab53ad8e2e1d943eb4d778cce19a46bb525b8eca1d9c6a052258c06496a8bcd22522f219d490d53ab8eea15e43d053a7a28a19d48855373804a11bc9b953a589de14622c4c5890cc9162e79c9025036e44fa2c4c5890b154e160d181b71dd54e0e0b581690f4148d623184bea05313c43aa49cf939e009c086828906e93cfe79f81bb037e3b1279fd033036e3d3a1c6c7770d8e0e343cf4e419df23fe40e2913e939f012c0268374937f3e147ae81ab1d5526e6857905b03d63e424dbc0190036066a49bd02921d606ac79f48ff89a21c8a442c5850f39149e26e872280bb00ec01c805d076e11e61c9834a80bb0bd4036806b00ba019c03484790e461c7c35b92350d524a1c9c39383007a1a1c1c98e3526b60c6c3a387530f42149c72086fd00ce01ac034806d25124a1c3d4875b11fe0ae44db888525960e7c1d2895507b2) (q (ReplayFast.packedGroup 6 0x15643c18b9484a710e489c84432276546c21f9137088644ec2b4913f091e094c03e807f29ee3be2129c253101610fc89b84392272110c89d8569227e141c25791410a1601547098e150182030c0ea81f32152043495881450eaa0d9c88882f92235094e2239143087e44dc21c913907f610cc221913b0ad244fc24784190d064424339803d009e142c02c88171086094c34e86b5222201ec12380f504b23be416a911a84a715a489f843f226e10cc21c913907f6110c89d848f0a263fe42239143083219fc283803d009e015c7098e15269612a42a986f10eaa043c129802d0116025477c90a901fe06ac08d4569887244e4027843f226e110c89d84472286142c02a84b11f1a15a423a849109a63be4992807f05560abc888910922360be416a95032a1202a22b4c443227610e489c843f226e10cc2b484b11f1a4d2c2a9854b0a3e12a41fd84af2282188c2db803d009e111c8a1856100aa384c70a84190cfe145c3aa86f1020a094c016807d012a42a42c881f30bee0304406c80d11c915a62db8443227610e489c84af0ac2197c2b4484b81524d7c4254569887244e42239143088644ec21f9137095e4504311804f0a1615a4a82c829264915a6221913b087244e42588f8d085e111c8a1869d222210fc89b83fb0866134c88d830b08320be43598c630ad231da285c50b02d20fca285c4332a0a44f421f9137087244e41fd84432276111c8a195130a165464247913f20a612bc258842f22823e34110862303f2148c5e2450baa0a44f4221913b087244e421f9137086612c47c684af22824d2c28f850b00de018403a83f302d24aac8298ff92a02145a285d505227a10fc89b843922720fec22391430866142ca8c84ef2695142ea82913d087e44dc2859505227a10fc89b84432276123ca869053087244e47fc80fd2a0e546e2588f8caa1b1d143a99505227a10fc89b843922720fec221913b088e450c02a843302d205942a5811126961a74258836d1f1a05340ea950d2a331ac420c55179c821244a8ac0890169544ea82913d0886136489d5511812a066aa87c05700b2096c08f8847908e206aa86c4750922123c77c8e412a1701fc06080a72a134d7c40442e18e1a1bc41708688aa0f3fe402b805508ea124477c8e4100fe046ca5b80a6aa0b05dc1f9550380fe030aa80c05700aa07e448e8823101a030403e807f1df202d42498499227610f489b54ff8f360fcaa7ec435227210f4257913a90530ac41f941878206061c0988821105153ee3a8874306e153e604594f781ea02d2932c46d0c2616d209fc4fb29ca155409f9264a9eb0ab413354f38eee0db25a5c5bf0b862d2aa78c1df02a653ac081880b104204c2992c03d2649003e990805b104622a4099800f083d31862f28c60a3d747cc8f58633225d53be97e85189a9317a42f78d48a9db037406d911ca9d7020c06054e981d2037c7c454e7904204baa72c4fb0ab1538e3a394e18ea61562a6fc11700594d2e224934aa9bb091c12b4aa59a7e2a9469854db8d521e92a6cc41b0a65494e3db832724a5535e16083b0a9ab028c0e954d38eee248aa68c2c725b5533e07980baa99b059c0a554cb85061a9aa64c11b298f205440f54c58112066aa61c08f0335530607680baa97f0f84a5ec7190fad52ee0f58f8ca9731d1c3ed54b790022062a5ac45f090d52ce46a882a86eb0a141ba54b1821a051a4e7c9cf0512008c0cd54a5870a5292a57c3270ea952b63bf842f0d4152ae2ad857b048952a636d83a6a94f0e0ca52c31f0689528e1c19472a91f1ddca4754a187060fbaa4fc7110f8940a61e290290f8952763be87daa9370f243e2549987aa0aec49c549787164eaaa4ac31f070a0d0aa49c2bd05d9524615e86f0a91f0e2c3d0548d86424f04959548b8fd21f02a44c3a90ea9518e18e83d128c5521e97a86f0a90b21a443e8380a9070ef40c19446917b21b445e54818afa51b2a3fc6d70b2951f63548906a8f709bc1ac5479810e00b2a3bc71528ba24f436854758ee6519aa39c3c107dd51c61e0946f87260fbaa36c77528cd51ae277855aa8d31bec3e052c18df64b02a33c3930f4151960b28144a8c7237c973933d128224e436a86d0a5bb09943444927924e4b7448354618efe1a8aa2fc76d04de241c439c87306b15176334876d26d1516e19083aea7e71d8c09684ed0aca4fcc4865459859a0ec29f9d3f30a5d515e1639418a66f0ae41dd9336a8ab075c0ed9086a8a70ddc9d554518fea202aa27c31d265951361c983ec9217242c297544b8dde0bb298fc12d0ede4c7aa24c31d0741511e94183a0a88b0ef486a544382d6052aa20c0f3094150fe154828ca87b01c403a8244a0531b94814543b84de4632a1cc575286f13bc28b5375a6ea0c62a1ac42d005950ce0be83a0a8630c841a2542f82ce0512a16c2650e1a1a3aa15c2b9074550a61908754a84f0b04a0c542585960b3497e5423811602caa10c25f05d1507e2e08598a8231dcca08541d905e073aa0dc42f097550661e092b2a82f1acc3875227a44e1b8c96254158ef21f7a97bd2f70a5d504e2dc817f27bd504635986a0a81f4b9c2cb540d88ce1c2c20b90f90c9e1272a05c4f10a2950262e984f121f21c3c20b845b0b1a05c428d490b918a242aa03c4ef0a29031e16480c7061150161558286a80709441435401876e) (ReplayFast.packedGroup 6 0x2b62c687730ea902ae88d8253227a02b489c8435226e14340569139086e44ec0558ef9086a44dc24880f5049a384c70a825909561c6c378808b016e0b8c1f84259a27e09640569139086e44ec0558ef9086a44dc24880f5049a094c89e850b086614447fc82e1083219cc3419109095213d499282ab2222091ca8744f5a282012c024905304423e3429581f9133112a67fc913f2a2e06bc85442e1815a44e421a9137086e44ec0558ef9092203d401280b484b302b489c8437227602ac77c8435226e03d4126850b04b2012ca824259a28202b489c8437227602ac77c8435226e124407a824d006e094c89e850b0866144428185751ff2157c3c1877f0c4e096420c86c300f64a2402482e084b302b489c8437227602ac77c8435226e124407a824d0a16007c01283fd264a02dc12c82af05a2211c8844365a67622aa170d11120a645047c6830b04420be40fc8b9a815b094c89e82e1227610f489b850307f6013c0558ef9049a00dc28584331c2638541b2857526961a643aa83f305624a641918325005a12a405684db8cfe1062254c037290e022c016436584a644f40558ef9049a142c21983650a7653fc2c6436584a644f4170913b087a44dc286913f0a223fe40558ef9049a00dc2858433228218941f982b10f364a642c680ed0a864b1c7c6822120a60d940fc8bcd246a17045dd42e181563be4126850b006e03d42b4425981ea384c70a94f9016a02ec378808905ce42a40d69128849b10cc7098e15228644542228441227644dc07a849107f6106425482e10175030e40b880a8157096405591090076142c219824d004e006c07d80c3055e01ec26d8f8d01e244ec21e91370d0652dc168826689b7006c219803b0a160abc03d80fb0052026c129913d017a03e426d9139086a44dc28686832a0e106226dc4f51ff2094c89e84331c26385426d854106ca06ac35a411382261d5226dc02908621a6419287548187093407d8021004e00a412c8ff90156442404d8253227a015c02a84331c2638548a19115088a110489d91370a1a390408d8813100e12c47c6807f2a0e212c20c82d105ae12bc25486852252030c06091410de20bcc0f982cf075642a2126c2590156442404d8253227a09348a19115088a110489d91370a1a140c72084db054e546c8889143088244dc88a82591ff2142c02b805500fe0d9417c934b0d46030c3c0880b0292205c82987ff81fa046a26dd1152286110489b83fb088a44ec0278ff90076094c89e850b0866384c70a807b01e23e3426984190d0a0d949a584db09521bc42c6824b0ee600b43aa86a3018e0c7c143436584a644f402b851f0a76150c8a0905301fa07e408d94c7123909360559109055e09647fc809b04a644f4285805700aa01642198e131c2a0d9489c8437086a44ec89b850d0a061a0c72087ff0eaa093413382d1023e206443583188fff1e5c364877f0b1a13842748419003e4c921b2c0ab22120abc01d8253227a142c219929906ca1e5c34c86c90e02149a1b2c0ab221209641b2913701564424157850b007653dc94c4365809e0abc7fc803b0136094c89e805700aa384c70a850d0a061a0c1fd8e410eaa047c126881904ce00b440082d100fa029212cc0ab221200ec129913d0a1610cc2889137088210d421e9143227244ec157804f18fd02ae129913d00aa0b540558ff9105244dc21a843d227244ec12c850f227e1204054807f2a3509661b282d511ca02ac7fc82590556444412387ff10862422414c0ab1ff2094c288913c84b300e4129913d0a164a6489c84350a2244da055c09b04a644f408c80ab1c820964286913684b310d421e913922760964a8d456990524a6212cc8e506ca02ac04d81191c820964888824705aa0be4948890884b3094c89e850b08660134155807b002e407c21a843d29fa44e489d91410d3a10c428f85430962414ca808f8c81570d9447282d50a16211c12c80ab227210d489b9325009601248298f8d01fa01fc425425980ae0154005800d0ad102ae47283650a16013c16a8847264a44dc02b80ab1032047a055c05500b2200442280ab080e0962423c05700b20aac8888247023e211c12b436585aa026c129913d00ae015402c843322864454220913707f614442868ff91c820d943ff80a50156002400584750236106440c8673108a09621b2c09b04a644f422091370a1a14447208ff900ae0d92a86c71b0d1d4a4602a805925212396472913729ef10f426e913a91cb0b54472800900fe3e34078913b296f026c129913d00ae0154288850d1ff2390489f811b08fe206440080aa91cb0b5404d8253227a015c02a85110a1a3fe472080a50ffe0d9640b811e86c30d941b087549097026c129913d00ae0154288850d1ff239042b4c0a5296e046a129c05700aa01642198447088610e421f9143227644e489b83fb04a6414c2b480f101ea3e3477c911b00fe212c20c86730d0612bc884914105aa148c0fc80c1101620844218131001a0962425c4432276134c2b446b58eaa044c854456984a6414c21f9137087244e402784432276111c8a185610a1610cc99282ab055e0ac488891092246446c12383550ad211d42488ef905aa546c02a805905f201fc42582708ad30aac88890530562448c1aa911b07f6106435a84af09624d2c8a08f8d04420c2c27781f905f2)))) (q (q (ReplayFast.packedGroup 6 0x572e21b84c6ab6f084cadb43fd87fa1062ae4c7750ee610c2ae3c2b10d91571614e803302be03a4998484582b22112045c08b011a1bc2adbc53f2b6d23462b988d10701570e3418418ab830bf405f55bf83d653aaadec20b115156ee3838722ab73176c3e355b782d652c2adac0ed016556ce01b80f300f50f3621a83f9083e102444c88a286d70f341b555b18c2616b225ac4b50de156be10994b0ab5b03fc08d55ab85aa02a2747c2971d1d56a63268244ab4f05ac29f8146ab4b1fe4440837aab4715240888146ab4304349bc559f853a0d4c1bd425b8526091c12d559d89de15e428c4005914a4c84002841eaa8b039caa2559b8e0a1292accc083017d247e48f8eaf034e3aea57bcb0315ee0f5c5795597811e4b62a78c0db29e15546ac09550ab2b1ba417654fb80960134a7d55938e9e101428c559182a203f40974e8f86a20dea6fbcdf71d0e10f4747558f801a095aac6c0ed010e0352ac5c03b006e0bbaac4c6e90ea20bb4aa98344ab0f4c843c9887f0701561604080a4ab07124c05a557f806a00cc7144df7888a110473f4dc99b9206e40d38dc29b9337240d18df69b3355fc6cc81b71b9155fe0dc957eab03006402f80b4aaff06f46c45563889a558aabece17034637f2abdc6590f8555e60e69577905e2232489c131122615b2abac807017d1ff63fe822eaae719ac3368b670d562d92ab8c0210169164e02282f90b2555be0a981309bc7011c0218de2aadb1d0c3a7855b095e1562ab5c0cb097d55a636d859aaacf178cab2c4ed0b2d558e336866f0a7610c2ab0c2f90629557e2288418aaa700e4aa9489f8e861d441b7440b80b6227c205555d892214526e6d55d1b4a06dc6e6555d837606fc6c455458fea5512aadc17700f60ab4175555981a24b62945c74308b24a2a0c6c191031a4b62aabc0492aab013c2615553820e554604492d8aa9f237c99e83a0aa9b17bc2f28cd0999f333c2f48cdaa637113c98d47f78fee15b2aa5c7f911024a8aaa4c6e50611551e0b5854302914c6e155931a9137226c467455388da12fa2a5c54b0aa61d52aa2c83d0469550e154828aa2fb0bf48be5541864e1e041b7553f865a0b2c1d654058d4e50143504f319e6245b416a91aca88303dca20553d8e0a139407984a2a7ff03bc9ff522d80960124111492b832624ac916552988ce17442d8522d832648b41da492b8ea624aa916c6ef05960b34916495189da16722c4c5890fba2cb4a948b232a022544a968b2a92a316242c0895112a654ee26c95398cc6090412195370d8a1c92a9bd27d00f61b1c3d255358dc61c8aa99c4670b5954c63bf9090aa5b1f8459449cf8af251b22c4c9cf165a162458f95290bfe2c8aa95c66d0efe1c9aa93c5190932145a393c4ef0ea916263938af30b12187459645898b12549a9fcc77706dd16263938af30bc217f459093132a022caca4383b72582162458e52c1a77a16fc9604589aa022cac4a889530e0a13842ec87e127f22ca40398079047e1622a93d52916451c9e4a889532a4e54045958727139e2cb43f0871516522c9c35b952a8e4f1c9ca93947789b21c924e7c6052a4d1c9ea93950116561c9c59487e10c0a2cb2393c6a92a5a2c8427695272a022cac3d481d50bc2521c35b86bf0d8e1c9c5938b250c0a2cb44e78b190da251dc49f831b11ea19e41e082552a5f0e4c1a149cf8eee24644e7828905964b6aa96c5fb2a4d54ae39284e90c9e139c93e87a48e4f540459586f30dea1bec5928b1d0d7e138439355279646549c59695298fc64b545955527964640a459592870fce2ca2a92c167028d548e21794ad2a36157c35393790556009c1435521825a4172a8fc1690295547645d8928925716d4239892aaa3710bc3bf85548f4f1fd43d354af8eee52baa8cc193075d1f262ea87c8aa2f101433b54af8f6e52ba9fcc7b912a2254c3f087e316522c8c2ec84e10b021994120824327f2384c3d2551384ca0f1c1a145f98bf2042aa87c46d0975541e18f878306dd52de358871ca7f718149a6423d847a4feaa43d487164652dc592875b2a0b2caca80c5db29ff0f243e354fd88aa1062a5bd4b716561c24a4392c3164553de38086bf0d120cfc3d254b7a90e2c8c3ab8b2929231604a46c6bf2521521ea438b2b0eb62c949f08b2d0eae2ca43b883930d7e1e7aa43d3e1165a526c3848b250eb24a1c5945403863e1d529f0c7e316561c0c3f1949b16554c9e1248286a5bb133c993524b87be492a963c74706851c36132870d05d14a461c987a4a51313bc2c651398eee0e1495751158e1a4b72848c7b72919407e483826f120621dc1ae46bd8d7a500c3534e138d8e017403d4c7f81ee196c12249098f2e1d52472c1491157044408787549153021c07680b3016a0354436c46309e92146013802301de082c0b380d504fe0512253c0fd0239127e25386e3093d212e08d837b1102206a139c69104e6108c4548850908f1c6c378484581fe068c08d48298f36116c36488010d1d136e22a870509b520063cd86b58e021b22342c6550e4519fe023804321210c563fc886d0629189603a858c8ad301bc2c6450b825e0034138450388ce4f8227ac713292112a60ba858c891b1b8c37782e886e70e3c1f5436b8e221f22170c48d092a1bc212cc29d0066010c0aa932084a70dcc3a3836a849b057407e85250265) (ReplayFast.packedGroup 6 0xaec1d2554b8542552ab7fc2bd2d090cae194832aacdf0af4b3748c7abfe1c8a085c60f021521de43b88c6adfb00ec01c8348aceb0594b3a56fb8efe5012b7cc0d306155bde2fa8d26adeb0af43839682ade709bc34b46a38f021a8ab78c2a7051102a603f80d901515bbe30887de8c1b1834978567b89a259eab76c70509a25a8ab75cfb92112077c89f56e989a25b9e23184a0a99303f40a894c8ad7358f4b5c56e583863b6ab71c03d00761a3ab70c0ef25915b7e27087050ba25b7623384a2a7831e0c9e056db809e13ec2a58116adb3205c45c56d781463ce2b6ac6e70ea95b4e2239618a5c70c8c97156d1830a05f45b14899913222dab67c1ab1dfd200e4408802ad9b10fcb0c56cb8ee61a82353c04d009e1a9a427c271109e208ab64c6fb08be1212b63c24905111ff604080e1034a1ff2385c70b24ad5326a64812ead8b445467756ad8cd25ab2ab8c06f2ae15b0e23685fb0b615b06236930aad7f032407c56bd8df219dab5dc4f70ea90cae195802cad73044c0d056b78bfa54a4b329270ad6b2224b59c59b0dae4da2b58c18317a55abe15e9682ad5b1dac9b4485f85fe217c34a56ab8f5e236446f9369267a1b641d344cf88c6133ab54c03b006e0bc2b53c17d030a2d82b52c02500520662b51c46309454a76382929c85b7028c37f82daad43403486281ab1e295a7e89090a303de4132b4ecf9120b607e48a944cf899e12fab4dc7df0e8a16d2b4ccbe7175609bc5cf5697a02243240d58f1aad2b434489381a51e455a4e22f859aaa135424a815691811602d2b47d0cd035e4052b46c6b30ee61a8a96fc02525bd390602d88bf098d162e2c58e41037606fc75e568ba02e43440d58f22ad1303d4b11568782d6051ab42c28506090dd63c08374ad070bb4aeb93d4ad03012c024822087531d4c1d485b2acff09fc185567da6761a5ab3dc4630e0a48d4ada84a28dbb117c36e88f3267a236c9405679811202e2a10c2bf284159de06584c0aceb04140a35673863a0614276927b289159c630092f0acdf1c1c38f82e90d5259b612a966b8dea1d6c33c566988ce16c2971c753064a4b8c2da566788e600b2b32c4fd08e216b2b31c5fb097d21ce13788732cc31aac483565f857a597638386f0a21f1c1c236910eacb7008c013819aa7df117c2df93eeac5f1eac38c82bb07ae23cc44588db074e1cf42cd536d89ce4db2468c16311a1384e3628e12815b19b4056413f8c3204fa9a3c669268d001621c8004913710fc44d55898dbe5622425c15b109509ce21d82728d7b1d1c35e53c18f6e4f029efc5c727bd4f1602793c4915b117c456525583d64952acfc1532b3d55362fa962e999f5534667524b8bea492a414c2b11051407e3b6901ea81b1764a0654838b86520a9f9c5e727e54fb62f993ecaca70c74b29411f82b6047a567c04b159d59660ad95ac892b124c24a565781be53aaad5c0e32b5559563359402ac3f0824ad454dd85265372aa8c0372aa1542e06c950a98ff05b463f480188b6200211ec60704792d2e2dd8b4aa8c717cca314a8381d62a0a2b5c16b0ad5003e157800eab9f05d4ae7446988d2587aa77c12129dd570e22a95c2abfb0aacafe55b188da56c2acac6df2b2952de38094b6a9971e04a65550381b2540aa76c0df29d953a607594e8a7d31d949f4492d8eca24b248ec1511239246e3b2891a8fb31dec3ec49198eee246247cc7af11f155d606e83172aea219258dc589163556d604395b4a64f0a9c99342f58dc20bd2953c03b254d594e15c83d3073d58ee192963aaca3060c2cc564f857a0c12933d2670fad544e18f83832a25593635f8dd6ac971e04353456f8832009405b456b8a8a052202bc56b00ae15baaffc0f50175543622c950d2b8d003e22a95fe800b011c292800f000a000c4118132ac9301e403b8287004e0522b23d25704cd4f2616493c8ac8b1c84b21c6e3097d590607a84932a2958fe3ba855eac7b025c04a86f0abab03d4aea563b864600b2b1cc02b04cd2b3e0b38acea5f30c741ae92f9073d226e44d8408a8531edca1456378e8a1e8292ad5bf02064952b1ac807103a0304004812e8ad301cc2b45633857a552417656218eee5882b17d62f249558c619083c1249d58be41b89430da112563da849501124cbc045562d8d6e1e92b0ed61d093958ae1dd8b3eac530c9cb10562787064abab12c0f32c470224059562187160dbab0fc0af05860262b0ec7130166127ab0dc5b3041216b23ffc1510ffd586699088cf0ae1585e3808688ac2b579c09756138ca20fd2089c1150225490e3859242ac230b8405a560f806a10f499047fd8ffa029ab06c44d00f5582e07795ccac130834122558381ea560ab03c4d10831581622d9602a9df008400d8013004e53ba452c823114a107a92ad255025d580e0ba95b2ac030c941a255ff8d061b2244dc89b0ad957f634e828aabf70fe420f55f9889e10c2afbc0f3016957d607980b2abe70c24af8c6ef098557be5ee8bdb0fc22f62af6c2b100f557ae27885b2abd30554152812f06fe579e4408824abcb1b8c26154b1840a52c2af1c07f01b20302af0c6bf2bbf1c0438f55dd9156051aaedc2151151576623d8408abaf021c07680b4abab124405a55d3855e4a62ae8c4f10b5d26ce4d989af00f5573e22b865b0b195736009801b00f50046008801900f5)) (q (ReplayFast.packedGroup 6 0x1f4426c95bb267a250c44488711116216447a87af1a1e1bfc051923d04aa4e5c39286e30e021aa46aa86670eb219dc23b85e10c0e17fc3eb8719061911de37f84bf2b6a3cc423b8f2a81971d8c1e9835d11c649d43f087d109b2223497380cb03065d949888d070aea55162ff865c81970c743b1835d11c649d43f087d109b22224473888b267623d43d78d0f0dfe4e5c39287010d523554333875926d219dc27584050a2a15842ba879501960ddcb0947d187a65124b53818326262f4223bc7d108ee23ca61ec7070f152ace22f8c210b3215d42ff85f30cc608fc5c8478b8f160bc2471c35d26051fbe15e82e88f170ba4a7c95ba86bb1f941ae46cb81a64f52357c5f51a590d761e483b70fc230f41e38c3316d6594c44692e706ba353cbb28379a7ae34521aec3c90fc230f41db83c71866594c99e8943111a20bc444887111164cec42c88f505722dac5598aaf07a61d8c18e834d0b1e13c423683790a3e492430592452e5216dc2e98d150fde48f405186ff053607440e7815901ce1b2c0ea97211ada1c54b96924127d60c5c0f186af10d20d6c1ae88430f16096c20386768d97039c11a8839107e238c43585f7297a0c5a1bcc3c90fc230f41db83c71866594c99e8943111a20d44448871111623d45b58ab3155e0f4c3b18787063a34dcaa285e10c261f5c5ed86cb0e321c540be812d249608a41138d6d06b64ba41bc878b0f1e4f5c6b38d150cee1fbc20393eaaa8b11b42788c332ca62234417888b10b222c415c8b6b0a0616b42da8d150b6e05ecb3c87ef247a028c37f81cf03a20a6c08c95450a32101424484c50e4a1c8c25d84db085a4d2aaa2cd3715662abc1a6954517b656842fa812d1db155160ac822503aa55142198d778b1a0e441f94c3d8fc20f2493a975909b249d43f083c9076e0f4c3b183c71aee30ac58a81832622308427785750bfe546c3318c3d047e1c549f68b90a6234cf44a1888d25ce13b42f787d70da616726bbd33d1286222443884d924ea1f841e483b707a61d8c15c8d770bc217fc30387d70e320c34988971596b22c0427696a72e294c461e983c90fc249d426c888910e20ae46bb85e10bfe181c99e89430ec61f5c38c830d0da6223441a92e72622060cbaa85990b6e1992186c31d1a5a2f4463796a7025a4cb4391820304d21b941865755873606743f083c907a608941f4975503065d86871879121995d566968bd12b8b5a9c9255311a67a250c3b183d31aee17843eb86d30c0e17fc15c888d25ce136493a87e107920edc2b085832b8a060c2cc93110b8213b49eb8d06ab8b0d340a5933d12861d8c1e987d70e2a1b2c1cd819d111a20d444488c310e2222c47a87e1063a34b46ac8bd125d25a9c09687251aaa492c1ad853120861aa43ac95c50cf135de44692e709b249d43f083c9076e1d8c3c38d7716c25d5427785752a36198c5bb823f0e2a4fb45805755a4ea2d84baa8b590b6e176427685ef275a2d3a6bbc88d25ce222c99d84d924ea0edcbb684ef0aea546c32e85b70bb24e5c39286e30e021aa425d8d770836246c6ac97611a395db6446882f25ce222c99d84d924ea0edc1e997550b6e1764bb18d0f0146032c3318225047e073cb538bd0819749d4696839b069a160c2bf80cb033a052c5e896a70bea04b482457638306067cbb18d068197136454c8a9b272e1c9437186a9097612fc20d80cb123601ec35d8d58aeab136432e86610b0615fc11f8243272e1c9437186e50e0212ec25f931b060a5d52bacc3b72ca60f1cbac8b14aed7028c79b87911e3d5da627797678aea546abb2c5c103065d8e22f97610e72166abb0c18305721ebc22f86ff0dba1f442cc56938b825a4abafc70325894936045924cad67060cb59575d885e157abadc7030e3d5d661e994492ca6060c6155757847e1982baac0d5004a004435d8430aea713642fd8660aea356ec38f86bb26d91fbe15c87ef2e655d3e371871ea83b507444647ef8fde0b6a214c77f08521552ba6c707272d5d2e380939686cb19a41b289068d431ae43bf84290d415d263768308ae8f05940a4572383062f32b5ac31d0f5a0614b5596b52e455a6e308846d2d355d16383871eae875cfc1cf574187764cdcb9fd3330f815cf655c87e11569530e10a94c2ae770e441c7807b09ca1c8ab9cc42b08055cde0b98244ae6b012c0248218ae670ee4b29573184de22244388358ae5f009c0cc55f38c32034caf940c980e203249fa547f89ee182cb909244846724bc494936911aa51fa118c23100a208ca98ac4d126295476a8e8906ae4b5c9467555f3885e57ca175d5d705d55cb63b1826f120e1e3c1ac572b91f24d8c483572982f605f496b8bdaa8f70c2c15593f4a5d31c04974448d9ada32dc1f6848d06ee51ec63c448dacbe0af4246928d06095c9e15e870cae4b1f846765723aad20e9ab90c77f085e546cad0855eae3f0aac146571d8db61b5c93d8938ae37187491c56ab87a20c740c296aaae331be43fd5717ac7a0682b8ac3d90be64fb43699310abef0224afb571382fa4944abb81d0ae23184cb3d570fac7a0662b86c0d326161bbc184570ba54e094a186c0bd06195c2618f838306d9599e38382ea84ff09fc1b6432b8ea60cac23885b4accb5994b3385acae0f1c1c17657058bde2f12b81c77d0782589ca0c92ff245204341099510ae03) (q (ReplayFast.packedGroup 6 0x80a9f9c5f127794f9e14184bf0976033ca1a53e3877a2df2933c46d0b6933ee1c183f299f3593c38382790e3e1c8c22c86c899ef0e0c4314cef8bde499c4884ce787be324266ec5810f41334e32686590cae54e2664c85905b9323e04793e6947712ec51cc44d0861105651c8ce7082a28ea605c46d0c2216b25d8c08f03312d063ba87a2882b1054baf8cdc9567101428a4415991e33ec5598cc908be28e467385b9082a2ec42f387e319f249749818b4118160edc0bf941329661662647d28719ee2acc6648a3927ba339c20a8bb119a64fcca4e8c8e956728e467393cb147733e43f187e72d8a33ea51ccb411472540467c8415176228ec67d87e119ee1604a4083930f4a334c35f8cef0eb61bd4bbc817f0b864f8a51dc6052a7528e6a9d950119f228e451d83b7077e302c383853d156557b622c95ecaa7754ec91c8cfaaa77540467c8a3914761f8467b85812a754b162e088aca58711b4a544415a58a339c20a977725854b1620a97772eea4b1466e5775aeee1054bbd9774915b1bfc05188acaef716dc3e157778e061052bbad77519ee1f94b8d8cfaaeeb1054bba93cb19915dd6bba97772bc233babbbd77719a6178c27684150dee22b45a080a324ba302abbac4c50e45105667c841519ce5dd467c841519ce1f9cb62d28719ed4e3e278938e882b105499c8cfa826f04dc1c4836e882b105466496c50fc233dc11f84e127a5105620a9779a4ea337220ac41519de1d6cbbb8cd30bde4b041db9312ad8b1054677875b2eee334c2e785d919ba33242f792c10fc20edc67b823f28dd1056bbb8cd30ce610542db85cf0bb233746648b410bde117c37d93bd0fc2236c67b88b10d0e1afc20296c5090e028c6054415947228ec3f08cf7047e160434386bf0cca10543d284e924f95ddebbc97772a02339abbcccf90fb233ec3f097790eea33dabbcd77719ce33e43ec8cfb0c0628e451d87e119ee08fc2be879d0f42198c363839926d95ddebbb96e319f15dde3f187d919f55dd63f18cfaaee70b14b31577189b2198abb7c17500f6113422b84c0aedb109426049258aea13bc49248dd89de2372bb4c023004e0682285c821109a142abb2c07f017d5d8e0a581450eea22aaa5ac45f0dfe028c242843d29695d7619783b4aeb33bd40e28ff4aeab118cba0c4d109395cc6281866b0cf214d487c5273817259e416683b2a4af028c38086b124ae1a24202825524e55ca627895b0a96b1704a5a42eb857a0bac183572788be23cab31c7b525c14a763da929ca8131364b3146798cf25022b90c5ff2ed15c561e39726add31c14b7456c18c265b02b71c70329355abe94c807b00921302387c6b10e1d584eb0992389e7f3cfc8a99001038a3c02b41c31d2e62492a966c2bb259a492a559c3f50e460e3c559567d87a22e82b09c7db0e3e1c8c3bc84b328f5575630a9238ab8b56d49a596e88db3236446f9369267a1b641d255a189a212eaabbc6fd2e8150b620d967c8e131c24b71470d878e50b4132870d05e20b0caea95baaa374ccc478468b8d621a2a9efc17d286655dc9ef54a981a6130aa19c31d07a250caa31c7ed060150361c792aaa71b0f44b5a524b863a4e32795c2bb073d35563bf975c982b0fec20c4801a47e4b94400491389e24992471c15712252006a54859c8fa3101433e4679a81a140a246c7af0e320aec479447788ee07240e08ef888ef44fc0de8f3886bb13643038660861b114c28d419f89b2198c1fa93970e4a1b8ca0d82b11001032e9eb87e511c61f840658b6b061a353c0c1835d07a6067cb99848d1865067e3f288e30fc2032c5b5830d1a9e34540c1835d07a61d8c18e888d26224b9c69b819f18660ee4bb2430da7ae1ed43f288e30fc2032c5b58ab10f965cf41ae83d3063a0c34b998c330e0e1e2c9ec95bb0e3e135c157807b08ee2f6c0be83a7056a0e4409192e10ea20d12246c707063a0e9c47c82b52d0631e2186c7e511c61f840658d1509e21ed41ae83d30ec60c741a6888b1112223447a8871105e20d418687070f161c7c12a86a90cf2359c33592e9091911de11c839107e90c3668a8b6b07a630cc1dc80a3061a2f6c0be8bdb077211b41e9831d069a11dc92087151ada51fc69b87d1249511de18e85e10b5a16dc0e7822503c611da186cb6b1a2a30cc05192652cf23ca20cfcd150e0e1e2cb578255111221c4445933b11ea0d3463c93272e5a35b4a3092e90d5219e46b340cba7ae1f8447180cb24ea2d841ae83d3063a1364add8b1505720c3449c819e861b1f8447180cb24ea2d845a7845f06ba1d8c60a888d106a4b9c26c8b6107a64c445ac85ff26260c3458085b70be6166260ad6a7033d19e63ac86f70cf1032e06588e30fc20d741dc927509b256ec6aa93171829355626c95bb1856060c22f85c126262e442f994630b312ace1c8936c8fa304b4112847786b60ddc1f740cb91c61f841ae8763019649d45b084d92b762c5415c84770c0e17fcb8a447796c20e6c989819d16025a9c2f990da861b198432e8225047e15d458095c516b1067e9898b0081974f5c1ae87e111c649d43e8888d25ce0f4c26c95bb019630ac60a81830b82067c55940cb8ec60f4c1ae88e324ea1f843e884d9111a4b9c06585b7061a5d94bb184ef0aea17fca8d86631a3a08fc38a93ed177d0c3615c876307a60d7447192750fc2) (ReplayFast.packedGroup 6 0x4e4a814c19519d20f64bce8d729ae31db4b41472d8e5a35c41e4872d2f41399e23780cf09851cb67338c310e5a0654674949d196a0c748148b692906178491c5029a0521cb6bd38d73032a33a417592e7260a1cb422f97aa8e5b1bf41dd82b90b361664396873d0faa5d0a366c7390e561cc439d86cc9ccf0f1c3dc858f032a33a45b483bd0306170c9eb8d130bbe117c37d924d1cce35cc2e8962f18ed49362df845f05d64b9c0ca8ce92e362f640c293f30b3234d42f092f089130aecbaf448389121b3c24145d1ae8a1c1c3918459098a0af45b485d105d2026c07a82af26a649346a685c305d622cc9eb96c91a254d4e336866b0d9149363da924ca5af17d49248d34955b065467483bb0dfa0ae455692d70f8205ec9a94aad8c1e13dc2db85ad08ce50ec5b449018776594a175c901155a3594175971518610bae1758d4d2dc635c40ca8ce916d250061dd86fd0572223449985c303061f049a9c72f07494a76b718d70955b0bac6a68933032a33a49eb8d13155a30c4b718d7107761bdc3ad85bf0f812ab69eb8d130dee0bac6a68901126623dc92e8d712cde1d6c2df94009557199c3d782b92e310bae0ca8ce905d630c415c888d126611b49eb8d130dfe2aac38087031aca35c43ad83bb0f8216dc2788c0b0b6656c46b9817b29962f62555d3d71a260bac6188aad15561c8c38f852709ae4d4c03d86c30d764a729a9c6ff032a33a415c888d12665b8c1c88d7107760fcc11c8bd916d25e242e5872f0f814a7648088f705d64f5c689871f0e46135c94e82c9058a1aa461886ff126606546748aad1556359436480752dc64bf46b883bb0eb61f04b5e85b7080a49242c68514a53b2ab455596630ce219b433587512b8e1b242eb82ab060e0d1c090955885d7240438382bd2e8a56ec22c966327ae19b433586c9055e0aac1754901920222340ca8ce918ee4d4c65a831d079e5e8c6188707253a35cc38f86a9120e4cfc6b5529d832a33a463b9353196a0f3c44688f902f6250438c87690fae4a746a692451a6a17d44898bd8a53b06546749353196a223494e88f8a6a72504446819519d252746b9871907ae56846a6967b260a4d4ab3dc31b0e6a1f5c2f785f3070634d44318bd8ab430654674949d1ae60f5c38c82bb1282223449987af2a6230c4bd1872f0e761cd4b7187d71ae2178437e83bb121e1fec3e0817b08ba16dc2d85531870650d2a51c0f704894dfe2789266a60b0654674929d83062da217fc3cf249609bc9bf82fea0530654bcf8ce8832b06543e4c3c128b51ca6993828705520d0a2ebc2af04cd0cb6090811685970cb416583b487573c7c0d29122832f0c9c1c183c1068506560ca8225294640a20cac1970e5235341d581950bad065ea1387291a9a175c0cb8193287a40a4a9f83270f6e0e0cb9882670685175e1e0942718621ca46a68b691a26028cb3c90292f364c0479486e5077e1f246b8419796d25e6ca138c312a621ca46a68b692f36509c618930522520efc2eb8d70832b2aac5568195032e4b6494e55319a2659e40518ef8a05340a4ad083c12a7e40a465a8b692f36509c6188aad1a2659e405194572a6231dc6b5828f2cf55b5e1e08f28ab434c145568aab0e5235340ca81972a7e00b4233860b08565682982c7291a9a2aac5568195032e4b641d5929ca05332d48148d730e5235340c98bd92f3634d498285f5025a422c2d1979b21122da4a138c312dae41ec3e383bf1ae15b5e3948d4d16d22aac5568195032e4b641e283ab1ae24a74a1dc5cb1a2540a63948d4d16d22aac5568195032e4b640c98bd92f36509c618860d1a6a527465a9305025a40a43ee8d710b460efc844907b0b960eac94e8d12a0c30b5483047298e5235cc2c783c1205235c4a138c3116d20efcbcd8aad155654fc190970328ae506465a8c77284a4a546b5828f287559ee1378f0e8e534b543948b690bc2163ca138d710b865ec4b3d8b692f36509c6188d132cf25b5abd8d3d70bbd1ca65b4817b0e524b546b84729af36509c61886fd077e170c39989290f821cb4394859728ae4b9c63b894129791cce46a92310b32165c36987330fad5e6ea2b8c772f362f64bd88cb507ba35cc30e87dcaf630f04bd7c38307d95e6ea2b8c7707c20f6cbcd8d72af5b13b49b457aba7ae344abd4c08900595e9e2e18b68af4b0aec1de92f8ad771ed4b5d57a385720e7c1db83bb2f434c0c6b8527baa921c7c18586a904d20a1434a8d6a8e7f0c743d4873f24f64cf46b9839f2f3f48e4bce861d17b15e761e8979ba93a32d2bccc03b00720d1aa98c3212dfa54c267bc31f19ed5e5e23195a0af2b0ef4bc9c5c92e855e4639e8596af1f24c447a966a8b3b13b40c2859caf1b05f42e593daaf0f0ef43e0549387762c5a349c7170d251746383949289c717442339787094a138cb11578b84960b3abc4c17d07495e1e23385d109395e163549314af0708442615781845202840e7577f8bd2335abbecce12ef3032c6575751885612eaa04c46d28115aa638396a92ea15dde1dc8c00aeeb2ed4a2b8b9eaebf0f541d156c58bc21b42a9dcc4d07a6315aa8cc23f06b948ee15b923aa9970f641d1541b9aaa10bca0d94cb02824bd2a59c5c3077a4a12a1ac3c707d949ee3d5831d24f64b2aa09c3c12a314e4e9c996ef1a99242e3d7831d025a1dbc4854203825a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba4a0c4c3fae220c743368671113e0bcc1478c3f1a3e0edc795888b2676241c72c8d831ab638e272cc6df2935356e336866b1af25e043a187a105760c74373874f0eb61bd4ba185b71ab616b499795b71bba0d5472c4d5baf021d0c3368cdd1ab5347ebc083ec987f5e041f6866d113e5f1c17997bf0cd609bc6bc875905760c7436f83b71e564cf449a83c7187e1be4a4d8d8316f22f64bca85cb1ade4c6468f57c78cda19c444f82f3051e38e2be2c3cf2f8710541378c5aaf835e7458b57bf9b02330c1378c86af7b190c7405781af025c0abddc66d0ce2550abdcc66d0cde182c21857b78a4a586256eca2715ba09bc50257b58316063c96c57b38dbe4e5abd5c6e906095e061c982b12f015e9ebce8c45162e5e961de8c10af3b5e7468083bf168d5e761dd83b916fd227eb81979d113d5e06b069738913f5e04b8186df0f861d0c3a8889f0e465e94b06948f27061a141f9836d01ee5994b3757a5ae061d0c3a882ab06d95e8e00880b2a7374e6c6e1c1b7034a370abd0c2b12c195e7e6ce847f1cfd5e06bc097032f3b0ac436f838b2c1a1c8a4edd38713b55e6e1558288a7374e6c6e2578f80e601c49a9578187e653eea7d87430ea20dbc1b681670cd61b7c33687230e3e116407b82ab1c261b22bafce452ebe389aaaec74f0dbe231c249955caebf0b546cb4e25853a0a847125517aa2e146ab9cc6df0e455cc63a187a0ae330f1c1fa57158cda19bc2a18430ae231aa4b81c6df0e3d5996b328244adff041404392d8adab1dac34a4d5b9ade16ec6ad56c9842e569ab41c0cf097d59ee1e38266956716dc559566f85564bba6abc5e31aad5996374889f04160c22b31d5272bad38ae71586751d05565e0869596acab03bc184564b885e592ab17cae715de1f9c55b560d88b24d4aae9c5d32646119c382849d094a1394b11521daba61914321921caba7453431f9148ab631b9438f5091adfa4242ad0c6030aad346622b8d18a217442c88f82d51dfd55664c283bf15dd54ce11d96beaa271b14363807aa99706740cc84f100465992a54c049009e1572a3fc12d20d9519627b9532a89f11b42615329809e01242319328a8771de4353542b8dc612ac38e530ba616096ca54541f8c0a48e2a0ec6b72d9548ee37e923aa82700ecae9537785520a1a988c32128254b5e99382f0a53b012c027855ea4f7241c20a52578b46187a88ac0b501761c1c045502988fe542a6b9c10528c935ae027960c9acb118c2079738973b35941ef83dd1739359662683e1175135361dc80a3283a33e2101c31d040534d615093769a27179c9414cf9877250aa674c1692b5d32d61e094a725fe4c04083951098ef117ca0f42ff8e2e0bfa618c76726212f6637e83bf0f812da61e8944e900307647dd473fa99a0fca397c7e303291cb62f784ed262220041d3893b0d9b1b543eb42eb9e6e18b479d42b5879e321a0cac1952539096e2258430832b1cb46a6825b2baa2da40ca8ce9077a0bac4598d73056a31dc15d83d70e7e30c45ec86cd0e5e1d6c1cf8d6511161c049eb88591a26028c91e82550d1e1c8c20284c509052f6639f825b16d21cb46a685b70b965c4468946cd8e7e30c437e8d73056a31dc38c819519d20f5c15d8b69077a1cb46a686cd0f824f6c4829743125205ec22e873524621f5c2f0878b89e216d239fc19519d22da41de870727ae344c38f86fb0b961aa438683c71aca1e2c3ad82552f1e1f0215ac25b056a1cfc38092e90e3e034ca3d473f856a32d46b9825b1aca1cfc3658c308e7f1d6c37a86670ed2065467483d3063a096c5b483bd0e5a353415c97430e7e16dc27595b0856b0ad442ac781050a5c2215ac25b1ad60ad442a8aad81a6552242ac71f0e46116436495c7055649b412985d184160fca15ac72d1a9a11b46b987010e46131433587650e2a096c5b4819519d20ef43968d4d0f6a0bac459965f0de230c415a85d124f623ec91f87e910aa2ab433c8d130146172c91e848304aa101434745d181a6096e3968d4d0f6a096c61885d1196a2f6463b87070e465bfc9ea8cf9095a302e335965e97b306546748bd916d205f41de8489267a24d4bd585d1196a096c6188b69032a33a41de86fb0b961f043ad95131ac9174612d8c31032a33a45b48bd902fa0ef4a19888b267a4cec49a85d118ee302c2db8d351a261bec3e0875b1aca445435489070d6235aa69acbd9032a33a45b4817d0ba231dc605872d0ba63532421c7430fb5174612d8c31078e174212dcbd9205206546748b6902fa0ef417588b3105e0ae437e890f11164cf442c933b126a50ec6b98d3527ae344c2e5923d05b65e043e0825505361d6c18b8d6510d21c0492b8689108635ac354825b125934d6a1d8d73032a33a45b48bd902fa40a4487933d12861c6496b8cb528fe34d4a41c7670bea1f5aa3fc19519d22da40be9029121e4cf449a872d1a9a13c437e878328fe16dc924547f96d2065467483bd0e5a35343da87c10eb659546b252d7a87635cc38c819519d22da45ec817d2052243c99e8943077a1cb46a682eb105e0d343b486d125ae17d42db85d31a6a344ca3f80a31ad6073c13781e32f4950ee3968d4d27e7184491c5393825a4be2982c7b52daa16d2605c19519d21cb46a688f9267a250c96b8c0b1ae54b5e3968d4d0e324b5c368524d8eca1f5a605cc0b0e8a) (ReplayFast.packedGroup 6 0x596408d8dfd000e0034acb87f3006e21046ce82d504ad08b60618e7f049a00c40618e7f023e01dc72e815b045a4c8240dd5d71b3908b60228e3d000e01dc72e81190ea219b41a3884b069a4a3208fc433088610dc7198e808187030c6fe80ff00ee39740ad811b1036220408c8751068e5374336884b069a4a3471e8e8f1cd5030e03b81190ea20d1c08f8e17045a367444f80771cba056c3a1875112f236ec433820506de39ac6ea80c290cf25e46dd80770ea204641a2811f1c2e397437393711bc2399c43394c8a6e303dc0b3810d048a54941e0865926e206724bcc0770ea204641a2803b023e385c72e815b009212cc04782072b2e4b647428de101f638e408d8813103a219c099489f81c63922116c1190e9e25e208fc11f01ce392208fc0771cba056c08f822d113e39aaa6ec2a11c9125e6b20851a90cf19ac3368671069a4a3471e83551bc204340a280752cf5047e03b8e5d1076205408f45d18cd619c41e385d680ef01dc9af97391c9255ec70b94f501ce219ca6e86df2e060ac4b0684590ba20e643e283c50f860044ae681a10b46395a44fc1e903ca3a142598dba8ba31ba433682b12c1a11642e8838b24fa227c9dc897912ae38f4137895290cf03d40788d9d1b76219c03f80a4aaf75374b9c8e2d81ee1d0c73595472e6e082471655478e86194c71654f5a9ba5ce40db81bb1b3a590474154dd80ee4d7c6fe94dd1b3a06ac72480e310ce5612a6ecdfd01fe01dc40a94dd1c2e55f40ac811a9c6f011471b97bb1c79537672494dd29ea03fc03b8815035a046aa6ec1732e7203d401b8077108205740a88e811bc2115c9528acf1c7a0ab471483e91cca0b4ca6e54fb835e07146fe95151b3953d61f48e6490cf19ac33882d105aa53d4714481f8c9a395a03bc1190e9e1ba440f88672f760aa41b1834d25de3784735959100ee0c240fd81e103da3a1470b8dfd01de587c28d549385621e6cb064e6783ee39aa433c8671cd538feae38e8690cf38f471f8e3d10ce392414a8e671cfe4fc607583169ccf38f4724829510ce1d0c3ed82b50faa3a142598dbb01ba0c5a72bce851cd61d0c7134e3f85ee3922126c0eb1c9101de0a880fd0266147c3a187510e9219b403b8177278a3a041268e7c9c73147c336866f0a4614ac7408a391cf938de02280431c7a0d8c6f040c39b76075442697650186046a719d7151cf938be1a88e6a9c47143cbde484d8dd20c246dd8e6b1baa01fc06c81d51c46202c426800d0cda19c41478e3d1c5e378407e83571b9609c414b82931cba0cfc7144e2f81f6026c0258e2f1bfa4efc07f80391b9538be7358743042638b67428e278fbe1f5415a4dd58cda19c417982fd1ba9388e3368671017e57041798dd5851e38f26d8c0db01ce36d256ec6df15ba59bc38f4add95ba1b7c38f8723187f0aacb064add8e861ba43a886df113e1e7c3918e6306de0c241f9938301e253ecabd9664913f0e2cbdd45d18cd619b40368c3f0d910e7e6ec81051b8d0ad6338866b0dbe0ad41cf83c70bae1c7a1cfd6b10cda19c444f828f0dd20e7ca0c949315ba0d441a98dd5009617449f88e368ba338bca49839f2f020f3c1ed82fb176e17446d84add8dbe1c7c336889f2d6219c414797811c661ba41cf941929265f1415a8e590cd6175c1e38e391cad0ad6336889f2d6219c41479781056a38cc56e87512f320d1c1cf949306ae376c08292d900fa0d0c37494192f860f441e397c517f25c0c3548e2305263914baf95752b6a36da15ac89f2f020e7ca498751068e1ba4a0c866d0ce25ac4147979906a60d446ea804b1ae604140b2814925b24eac15a87911c7e551c29f8e66856b0ad467f4e239c4e38b41a88e631c45524ebc086df07e6524c39197810e861e840ba879f113e289451380f72a25524e44f978129260fb2b58c89f0dd21b7c1828e630e3d0e7e1cf96b12e220f241cf96b1113e1d0cbc0879f144e1b7c48a85271c255c463a197810f3e1e8444f8a270dbe1f141fa81752da31b7c39180f71c255ac6bc087510dbe5ac438f87232c1a5ade1578342ad63227c1cf949399861b7c1e48cc50fce4e5c65c532f810655d26eec0390ce219bc047810700590e7e1cf889f2e22377273dd6d12d622c0a6eec6e91cf5356e0c285e70b76511a61fc6df00b90e7e6ad83c7187e524c644866b19021bd43ad8d5b076e2fe41cf8c7b165a17241e08c5b0fa30c74271c2b92e850e7e61f8b2d073e30fc5fc9493191219ac64086f50eb6280c5028d5b076e5e0444f86e70ea219c41e0834718b60c7415c97430b6e170c2e58c7118be5adc9b88d73174231a40968ddc873f30fc5fc9493191219ac64086f50eb6356c1db86df04aa0f0462d8b2d063a0ae4ba1839f2f2a16dc2e185cb111631ec6388c5f11ea4cbc3e884e2ab13544cb8154938792356a73dce7b060a398e336867105560a2a6adce63187e5e043a883431ab64fc636f958929264fc41de83b90f8a31129f8d3f117f20efcb718c88a7e31d4436f93f118221f14bce54938ea2524c5a393f11659524eac494930dbe1f145bf5589913e19b4bc0875106864a341a297990dd21b7c338866f24ba0bb4ac483b31c720c1c0438121005938e66448c5b077a2cb26adc89f0cda4a343748049060e281261fcd5b187e19b4338889f05e60a3cbe18e38af7f554c02f96229ab7)) (q (ReplayFast.packedGroup 6 0xe43a187e1032a1e743d0816f2a2525e60038dcb014a3a0c72c850f0bbe1d0c37386df02da51043ed8979056a2a1c6a787e1032a384c3ce49799d02001c6e580390e861f6c31f82b51cfe1f8c3f28a9b1aba137ca9b45f79d02001c6e5925d0bee36740b6800d0e861ba43a8961f048a58246fe820f036239ac1da8dbb1cca0fa43ed8e49061239743d0836f056a0bec3c8953a913f124caff4867800e388c6e545f78bba533a052c0a50bee2a1c5ae85b7001a001c6e586e70e9e1ba436f8d4f0b9614546858171093a129407a95531bfa06a470b8245041e39ac72483091b760bec63545f78b6e1b9c36f80a50bee026c252884b109b2d842e28b489097171c2e48d0e8bef001c6e585b70e9e029428a8171001a1b9c37486df1b3a17dc2e385c91536343caa9849d1bfa03d40d48e17048a083c7358e49061236ec17d8c6e8bef367400685b70e9e029428a80071b9605c437386e90dbe2d842e28b49093a03d431e8e17048a083c7358dbb1c920c2417d8b2085df1b7c3e140a58dbe5dea006c6e70e9e3a140068e830b5a02946fe859105de36740d9862716b90bbe742800d1d0602946fe85910dce1d3c2d680071b9600e43a186df0ce219bc1778049010e56d4aeb802d24ba12740828de11c7217dc406c4b10abd17de6938b530b9234b2177c0a51bfa00340038dcb0e861b9c3a78dbb097e130c07a844b04b6147c2fb8de105de1564a788171048a385a2fbc74f2e2a1452177c223014b1b9c0038dcb103e02946ce95552aa502960038dcb103e0294117c6e7097d02960038dcb05de115c373800d103e36ec06c807f1d063a1426197151bc207e4060880b100e21f441c822f1c2e38b472e80a51cd605547478e3c845f18a40df8153045d0bbe00680758e9e1452006c0071b96143c0068e850c5a3a02006ce85001a046c7408819000e372c01c87430e9e1d44177858f260a59046ce881f1b762034031807100ea063412285f6903f01246ee48198a3e148412d8e7c901b02f474280071b9600e437384c30896096cab68acf0bef385c0f395e3101a17da177d6e302361d3c3a18e85001a0bbc2aa84b10feb48d42ef43e78f1a3a1a177ce810b6e001c6e5874304b639f42908b5507ce34dc2ef84930fea306c177833f1cba1e443d0819485df19ac69886f50eb619b469986e90dbe0bbc1db87c1126223d433b86a90d564eec0ca47f58cd634c437a875b0cda34cc0038dcb0e860efc5ec8e65126223d433b86a90d56065419e87a287cf2d5492e85dd2bfe047c6ce425b8cda19bc12d411f9836028c681411b800e143c6e5400d801a39fc74280071b9618ac126400d800e372c373800d1c2e05b408d81d5048a03bc25f411b800e372c0068e171cfe1d0c3a7811f1bfa041c2878e810886046c1f38de10ab2238c5388bc501fe3774b13884d1b390f9e0038dcb00721b9c0259597097d047e0038dcb1cfe3a1401c817b0a1e3a041f3811f1192201c40e88191bc2012c08287f525b2021c03e8dbb01be030240cc1031c7204c23fac16d0072012c08293bf04161fce077824487cf001c6e586e90dbe055c0b18de11cba0cfc19e8e291cca0f9c6ce82ef03620b6458743e7800e372c082803900964b643738087097d00360038dcb001a095e0b0824c801b3a1473f800d1bfa077407480071b9608d441e88cd023e09362878e80823f39fc74280071b96110c2b68e39023604146f0411b9d0a001c6e580390dce147c71c8de1009659d4b4192d8801b03a40038dcb0cd6143c7408161088601dc11a883d10fa23340068e5d1c6e0cfc714957f0fea15cc2b68293053e1e1c2908e3d1d0e4c6c73e4077800e372c01c81e303ce37846dd804b2b2d00360b094dd06f60e041a687931d0e398c7178e3c800f001c03b83f2800f047c08d8d9d01e6003400386e70dbe39ac40f95471d061274a7d411f8236367407981190e9e047c122822d82ea146208fce6b1c9201dc72e815b0e861d440ea811f069a0db41b792a3014a082c43c8dfd1b76201c06e82fb2b31047e08d8d9d006e01dc08c874f0dd21d4433686710cde047c02680a5051e0c24043820b29bd047e0ea8e4900ee3974735815b02321d4471e97ab05ee0d447478c4910f20d141e48891189e1f8c1f3411b80ee003400381ab1bfa06dc70b811b014a38f40e28e83038639947248e5d0e861ba43a88e6b060a0db417b835118921f6c15a87d50fc63a146278209078a4f1a052c7430dd21d443368671014a50f4103820506120dbc14740a58dd219b4338828b25de5954052411b801a001c0e28e83036e030e70b86df0cb21c8a052c7430ea259940b3836e801b01dca6e8e5c800f030c73f80771cba056c0038de101fa046c12680fd008639fc03b8e5d02b600c4336866f1026206440e9321086637dc21b8e7d0862147c099834d06aa398c71e4007818639fc03b8e5d02b600c4025811f045a206412680071b7601043f98841014a38a4b2c811b1bfa03ec006825701fe367416a8e4881ff19c433780372f5102960618e7f049a00c408f80771cba056c0038dbb00821fcc9af822d1032012c33586df0ce219bc01d811b01f6002407f802d1bfa02246ce80a505a2175c3904007845a206402580771cba056c0038e290076565cad68dfc800f08b440c8e49018639fc126811f009601dc72e815b0062) (q (ReplayFast.packedGroup 6 0x385c0a987c5049a3674bcf87fc849b062436f80570dce1274aeb4237846e015c36f86e70312127402480071b9637746fe8e830366206a11bc0571d0601240038dcb1bba37f42c886df0dce062424e874f0b66575cbcf8b48814f062473f8049000e372c6ee8dfd00ee015c741800d0c4200e408292d900fa021c6ce979f036603940538805117e572c73e844d2e29062603b800d0e86193c0c441878fc22f3a061c839046101de03a8057801a030c00680071b96143c74080570886136473f4057800e372c11b8dfd0a1e3a0440f8dbb030e003431080571cfe192cb208e851b3a01dc40c95e3101623342b64057800e372c11b8dfd0a1e061c26280071b96207c6dd80db1d02089400686df0cc6015c6f087c5049a17dc38e424d800e372c40f8dbb04ae2324126881d000604c212bce81001a18842b6424d808219b433888c9119e201c40e9321026a04c4148834d00120a2c05f826b1c79015e0038dcb103e36ec020800d0c4219b4338804b02ca56bcaa9851f0a9e367402b8e7d005e23243fb88a1100e108ca81829105e609b41448e3c846f061c0068621000e372c72b864b0c9239fc740844301d208dc1268e5d1c6e05bc19f8e292afe095c6f08105067a15b4732851f034e05243d383630525095e11b800d0c4215cc2b6878d0bee3a1a126ce811cfe110c00686210f2215ca11bc00d0c42001c6e58039119a20f411b81a5046a36743e281d91bc236ec02596fe83133a143ef82b50faa39aa02bc00d0c4219ac33680570ada1e1c3c8878d086638fc72e4187800e095c6e5411b81a20c22052c04928f1003600680a50c26001c6e5811b1c2e05b400680a50dce091498480f701de5ee425e411b801a029430580071b96061c6f0811b031204140b2948f0291061e08d8e8102c2003405288b50b4637f4126858f0f8a182c5e297b91cfa14945aa81870c8201f40408e7f2b0636725e2c18925161f1408d8e81001a02941268e7f0c82184c57e411b823622d674188b51c2e18f445a8e17000e372c052874f0dce16cc40f8dbb020e093400680390ce219bc4b7927115fa077c6f095a70a2922d60038dcb014a1d3c37385b3103e0034b0d85152ac631fc25e424d814a001c6e586e70e9e093445a8e830b6629c470b816d01ee586c1224a71800e372c0e081bf1cca36741e397be916b06240038dcb0a1e219e3a19466849b029400680071b96093470b816d10ce03cc309824490cf003405288670b4637f40038dcb049a385c0c48d9d0362399428783e92e61219e0038dcb014a0034373874f0b66145440f95630979093605280071b961b9c3a786df049a3a0c2d9849d037e041c3ced5511b390936052800d000e372c2d18dfd034e39941268189000e372c3a185611a6d17de336866f0a3e1494afc8e7c8313219c70b81890bee06521f3c2fb2ae90626052800d000e372c36f81890c1e22d4740807507ce1e4472e833f0f3a1c721f3c0071b9602940c4800d0c1e22d474083e70f2239721f3c0071b9602940c4800d0c1e22d4740866d067e54341f348b580721b9c3a781710b1a0194287818d0b65062645a8e7d031200342599738916b029400686df2f72113c225871c8313219c70b8dbb01b6210c15a80a50b1e00340038dcb0dce1d3c20d860b097a59d46f081df02a606246fe92570a2a209e0b8880988ae16320c4c103010656fc92a88090196209c0c44867814a003430980071b9605b433586df0cda0914984943d01ee1b2439047c5800e372c0eb81df1bfa207c6dd45f78c7a219c7414293852638f2052c8430bee0ad43e28a711d06029445a88fe814b29c474187c50bee029445ac66b0ce249742eb879d8f0e001c6e5866d0a1e3a043c88e5d2a1a5ce2052ca711d06001c6e5850f0bbe3a042688e7f0c7e001c6e58a711d06143c74085df09a239fc22186e70dbe128423a87c50bee1e1c052866b0cda2f1472e95c700ca113caa98dfd030605fc3ce8dbb01be595c45a84ca8f3b001c6e595530072021c3ce810525b12f160038dcb14e23a0c2878e810f2217da538c7c50bee1e1c15a80a5001a1d0c373874f0ea21b7c2db8bc50b7a170c1778b4b0a2a12745388c3f2926378471e836d1cba0d5465b4bc58b6e1b7c3e188ff8fca1f845b547c58bee0294335866d1d0e1f1474188ff178a55cc2dd8b710d562dda5e2c66b0cda16f42e18d6d0d56359a5a5cb4b1baa2f1247fc2ef0f8b001c6e5850f1d0e17dc3c68e808bef349c2fb88ff0bbe001c6e5850f1d0200343e281950c7e190c73f8e172ada05b407b96088f8b001c6e586df0f8a0cf49d548ff8dbe23fa2fbcd27001a187c9eb80071b961d0c36f85df0f8a143c74085f71bee003437486430c7e385c73f820f041a12bc73583091c9236ec6f08e7d05f6149458f45f79d021b7c3e28e230c8618fc70b8e7f01ee17da711c0071b961d0c6fbc1951a6f0cf43d04d27814a1b7c74187c31a6e2d2c6938dd58b7a170468a4d378dce1b7cba04d2796d616e431d8b4f09a239fa5e2cb4b16d616e45a74a71800e372c08295b70a1e569c6fe8e83041a06a470b4979820a5b223cece7d0ac21d0c3a786e90ea237842ad8525076a3342052c0071b960294741850f1d0225e470b86431cb2353c4bc8e17000e372c0528e830a1e3a042ef847510860ad43f0879d244a139473f479d950e) (ReplayFast.packedGroup 6 0xdc278851b130a091411588390b464f0c09688b4937b0b5c8ae4839913600f401c959d150226bc55b801300d2051c41c88b5ac4e289244dd28711361f6c0348039007a01b445a49578baa146a471cffd1dfa06ac856489b807200f43ed92390e8a226c3248518916b1d143bd858d0a31229637d93ee914700e401e9799113b1d4c28d489b807200f4427c7450a35210e85494bb20a520e62f595209033553c2cb48059ffe5b3c85747ffa74e4552388cebb1fee06947f1467f89da0f443b187af0eae5ad43df96728ce31bd437e89c689c71bf4271455faa921c8a213c783063e5aea204c57527490f3618f83832f310f2e1e582bd0e22562a1cfc04d00920c2a144c2890e0a0a2433f8701073e109c84a804520da10241448701254e41941e68ed908fa26f416a9072884f0114836840905121c049539065079a3b6433f844b0e363054839909f211e0b5433a89c888131c1c14443cd80823dccaeb870505110e7e84782e988923052144c04520da19fc0208f7305121a749ab42898cfe011483682e91bd601047b98de9096a093c258828905561c821b2c079084e0a22174c0411ee60114836867f1bd637a418184b484b74f54143422d8a0a1d52052cb7b0143032c59b40558fc62d12029c76d06c9014600384050e9e0294b9c80510cb20ba2028c22d2e720294050805100aa014c06b800704b656d4aff962308ea19c40ba82450446558c1cf855f07f2573c20487870799157e052867102ea035c2af82448ce30284b9c825b2ab9157e3a1874f0c32157a1e6c89d11020e0472280dd1b6d0e7e72580dd1b79096e1e383ed045b5ce405280a101ae1d3c116925d04b6590432c84932e6e49942ef425b845a096c05242e98cb6145212dc007080a1d3c37486df07d20ba419f851a845b5ce405080d7000e10143a780b32bfe0064249851b0a2a115ca0640df81be001a07fc0072c82037e2028804814b03fc06f80a1045a001c202874f2c820294083851a814b03fc052422d814203fc11680a5814a36bc06e8e0a845b1d3c3a8832c81bf386c0758e0a814b00dc338866f0149028606f80e3073e0284116956d04b6392c6ec80e31c9e149400383f901b236d407f8e0b01ae206c40f816d1be2091408188388143037c07280a101c63932050c00701be038c06c8db50962392c1fc8dd900aa12cc72a852b083e0f3445184810142205472887ff0a1e371a1cfc0df01c603fc1cf88190cb6382a40cc0e501fe1d0c70d86511d1a1f7c15a87d51cdd0e7e06f822d01c603fc7058007080a1d3c32c8514845b037c07180e51c9901d6003840500e9037e07f8d91045a367c1cf88431b42037c40c8d869087196c4214819845a367c1cf88190c420154336866f109e11342ba8430909f001c2028da91b161d3c6d1884f1b1a207c28c484f8a46040c0f788e2903303fc6c88007080a1d3cab1864d0a290e7e1168d9f01fe36441cf88192ac6083c6c380df1b42210eab6825a903336a43a18e271b351d260b68244873f08b46cf839f1b52206412d8748903308b46cf839f1b52558cab687498972368406f8d86873f08b46cf80ff1b22035c3a1874f0bc20e7c0618558873f1d0c3a887490cda4c249e2422d9b1620646c480fd045a14ac00383f9073e07ec6cd483983aa0e7a40dd593000d08b640c800707f2362c07f8d9100a236a440d8d87041e20e46d0822d1086188432686511b4a368c23d88458a4a226a116c007080a1d3c116484381fe364406b8244907336a440d84b31b0d20666c580ff1b22206429585251b52368c32888390a3e03fc6c880d70dce1d3c40f820f107616cc421861e907705b4ad44819903220e66c3881b81ba365240cc00707f2362c40f8d8d02060e7c40f8d8d03da366a1cfc05100aa0e7a402c74f0a3518063b4831d0e590e7e45281308463213c09740ff81ce03a46d886011c9a021c07f95831ca103fe07386011b62012440280e91c9a03fc1cf8037010e4b6407d84b304623952402c1bb0352371caa98df0873f078c2598e54846318a41188839103a55bc28f852b04b6392a07fc049006e021c96c839f1bb203fc2598df11caa068c0ee8805108a205441d8230900b12cc31a8e548ffb10ec99047c588721fda138c00b04e11e9e40395028f3b0ac4992464b8a4a15b2300c0e701c236522fbc10311c5164615892aa893b18fc0ca4423841659d2149c97d0196255a006c07f2ae9001e003800d2e7109b632d80c284d7180430d824484af0eec3e0424d82ce52c207fc04b021a03fa11bcdc51c3a07146c8418981ee030e0ba8244814f1b9c25e407781e60912006c66b0cde1144b0340078dce003403b80a70312001c11b8e16800f062403b800d000e1b9c053857500af096c2614007818637f402b8e8314e2029c6dd81891d0a079c0038dcb020e1b9c36f8e7f093a40a43ce4189800e372c0618dfd020e029c6dd807700ae3a0c00686e70dbe194432795b71c2e12746f08a7103be55440c440c3814e36ec03b80571d060034310824d0ca2193c70b8e7f035207640619656849b015c0538dbb1d0600343108e85049a385c0d480db03e653ac061c8070185093637380a700ee003411bc65b097d06266ce80a71b7601dc02b8e83001a193cbcf950a814f01dc02b8e83001a18840038dcb009237746fe8189014e378411b8e850ca2)))) (q (q (ReplayFast.packedGroup 6 0x172c4aa403980d601a41bb80150466004c01c8ae713f24cfc1e78d7115a500e62db80390b6e00544ab801313b612144f385bf13d100e6035876312ae019c3ad86670f5200e401e924b0f562222035c06906ee0f3400a80670fa2255c1198013149227845038a3d0ec61f9c5179339267e264c20a83db10e501a61e6801512ae019c3ad86f50fa208cc009803900760d2c1db8069149227845038a3d11461f04498933b2cc24cfc20a4069807600e41a583c7076e255c033875b0dea1a2c03497990e8e004c119806b0fb6280a035c3cd2f321d1c3ed93b680d3228cba140158466004c00a92871405017648393632495005601d803907260d2c1db8e350ea60c6c00a82bb26b6255c033875b0dea4a1c9db89172e8500560358013002a4d6c143895700ce1d6c37a87d1046600e401d8a4913c2281c3b883930f3e0d2c4ac86a9076e4e8c02e84150e0a241c51588fb0b96522a033c7d1007600f403388391469019e01b803b0d0e257c4ab803b007a19c434789c7079a0eec50c924b063a0f3c4458889267621c4033805d1585019e1e68a19046601ac034806700da4a5cb96933f157919c63388701138d19c64ab83bb0ce2221c1e6895f0576255c3808ac314321c143ab87e7063a0f3c52d9743154612142df8a8a910f08cc44387011599257e009803b007a20e44f948a38b6e228a338c957007600f4379868f0ce1255e3e896e3002627fc52083cd1442257c925888b267608cc5778957158e258c3bc877115ae59845704963adc608cc3ed8aee92bf5b8c520803700760edc17889d50772260202ed6e300b923ce37784a0915b3e9c17c91868ff713b42cd47aba6ce146a36ec1b703463b7a17fc2bb05fd1a2e00982bb057226d22eec7ad0db908ceb7182330bba1f4452045ddadc608cc3458ab1007a00e42ee959d14fa17a43b3805d0e0e275400989ff0e320f5c3eb893b247e0f344af8a208d175b8c1198ab714fa1d9c11996e30d16004c4ff87190f5622b45338957158e1bdc4b3896313aa0adc479893f0ff64b9c93a8a9909da17bc2ca94bf0b6e54644d5496788be49d454c4963adc61c1c02e93970bb9257eb998980916b13642fd950e8d17199c3348ac70d162b5a456d6e30e0a017454f85dc846722d44ab87e10f7208cc2ee8ac30e122adc242875b12f629dc5a48a928467255c3f186fb0f721f2c034806700d601b49ad805d0e0e26bc4e188ad146e1f441c9875b145e228c2db8232929f1d6c5a448b58f721f843f188b500ba38d41c987050e8e337452a48b594c22a7c4e4468b8e021a2a3e8c03900760f0492c468b807600f43454709806e00ec4e88687878e0bc223cc3930f3d08ce1e983bb0fa1004e693803d14da004c3e582330e124e1c23c89c30f721f8c37e83bf115a1a1c02e8aa30e0a1d6c52a85cb0f8224a4937890128ae28ba23cca6d08f222d4384823314da349c00988ad1562017471a945707261c143a38a4111461e7c53383b927be177c38d8c14916b4e1c536847913a91c264d78a6c87971d6c960423394da00f401c8233116a25b2119c03d14da00e4ace896300261f8c2f48981279608cc384930307962f144af8967078a253c4bb890d08be256438a92e7155522b651087e3142511e601c803b08f11c265368c3f04664f2c384803d00725674034806700d601b453a8a5b151a2a8c54084ed0b721c0c4b98723098a22b2693d35b14d931fe2c0948e987f176c9cf4a8194da00f43438a80982b5b044d54bc58d6e5d6a540d387138d29b65368a81178a004ca2b8a4101960f345104bc595021f840094485807200f4278848495b713c42e785b294db54045364a8194da54045408a6d00262b849c3895713a225ec5e28adb14ed2f16561875b169249d45494b498bde4b024bdc3bf12f52b6e5368ab7807200f42044a8194da2a0454f8a60950329b45408a9f8bb24e72540c0130fc254045334a71885e1b22536c0132dc617724e4d3cb0bbb17743f087e5156117760ca87e315c1005e0348039007a01b44e440139136004c00b8a6d0bba276c2ec962e93b701a401c803d00da147428d939d251117760348039007a01b4a8085dd13931474944851a802f226c00b96e315dd005e44d8957159a005c54f85bf13b61be40098ae70eb2515c52483bb04ae0ae449488d524de4a044c24957807600f441cc7010d1d005e44d823315de13c401c803d002e12162e7851a846713c401c803d12ad005e44d8ab700261f9c5734013913600e400b803d2b3a004c11984f10a3616dc2ea85d315de261453686fb13b61a1c0519559159a1d6c3e08931125222c4937846d2d82184c48984c5261605ec0c984852732292436d88f1144908ce9ad889b153e289441c8a6d113600ec9218acd007a00e4ace8a810ede26bc55b85e309da1eb49e58aef0b761d6c37a89851c6a515c18d8a4904665e1a41cc03d007226bc23a803b1072146c2ef8479879211e24d7c03d007222d2009c03d0072004c45acd2910731d4c71a4013802601a401e80392b3a051c44d89af15020ad400a801700d601b441c87410e8e1d14ae487730eee14644848adb051628940968ab7135e01a40338985048a08ac82f904b0d22415241cc03d0072567444d88b50c3e2adc4d7806900ce2614122822b107122d644d8ab7002601a401e80392b3a051c4d78a8100ce) (ReplayFast.packedGroup 6 0x1b3c2ca467b83a6191424145fd806600d437a867c89ab1dc43d04089811206620e5c02f00663c2478585251d99067e0e58581033d08f62fa812d25ee19ea0cfd501047a072c0cf948d158908f60e5819f047a4feca488aca847b072c457819f29221c5401a8007047a31fc50b858124ea1354544893f12764cec972923f07265204a3387a514e61d0435493bd120e29644f8886d28ae27144808a3289ab1b444d184d9047e2aa2243c23f257d08f62c085e1129249d454485ef0be629cc4d1823f047a198c26a88732755072e0cf974b1581067e0cf81cb0dee540456f8ac311ee22cc24392751521072e0cf88af039631fc37b8ac311ee22cc24385fd24ea283a2fec8af27f617f233dc5f50da117f637b8ac311ee22cc243858124ea2a7438a85fd0b9625922fec6f7158623dc4598487128e225449788ef24621d6c017803509061f0426283b7262628dcb62899a890f00bc01a845f0b7e121a0e5d50103961d943b58aed2ce229ea0e5c6f72a0200cc01a8c7f143e0e4ca40858127f61e9453d8aed0d521c5433d88ef246222ec48389fd03961f5c2f79275152d067ea808975033e4f5c53241cb87a6515c51f419f833e17642c081cb09c219941218241265228d20e5c581082614543a29466833f067c37a8ac311de22ec45789e50b02523c50489070726536a0cfc6f51586225449788f7105e23bc91888af005e00c49439319128a29ac3b28715139a293c0cf83b713ea16dc52587d70bfa265436883d9141228a4a6892bf02f608940e5895c8bfb17f450e4a4ba50e29ac4a285e114be265450ec23f275e197c33083971439067e4e68a4f250e29ac38a89450dea2b0c47792312626265452e85f514be292c53b819e94bf17d49248a4a939b4a1c53587150dea2b0c4779231139a0edc9438a6b262626542f98a5d8da228241c583ec939b1bd45618895125e27d42e1895c92eb4c6452f48af915e5b8c56a48af805e00d44ba93d714ba1bec4e68a8f0b7e117c24388af116222544988ac30f822af455d8757154e1c0456886bf26b1273693a8aa712ea4f5c52e86fb157a24c442c802f006600d42e288b1090e1b6c16e89cd09061314add4abda7ae29742e2897513ea1f9c55d95e115a125d655e8974958700cc01a867d8eb619f255ec3bf077a2734a138414956f07b40aa835313d2579c9514ab1820e08540cc4aab9696212c6a74aa382ae05747eb40138026562254fc0131a312a6600997b4952b004ca894a93802635aa546c01329952a2e009941a9503004c9f34a7d80265dba53bc01319a529d600996ae9257004c4954a6d80265cea533c01324e10cae009832a94c3004c9e04a5b80265b6a52ac01325c52926009936c9483004c5674a3d802658ea51bc0132a7128d60099536831b004c0c64a2f8026556a515c013284904fe009813e944b004ca7244fb802613ea510c013277d2876009929e9433004c97a446580261192509c01325f9284600992a4941b004c94c402d802600b203dc01300f5282e3db87b50339281e38c89da94071d1c3d049ff85ae0b4c74f480390060e024fcd53b07ba0f5c64849f58eb64d924f9c28d287e0aac3d249ed830a0f649f687bf13b527a60aa812e84070f4410149e7830652ca0cfc5ff033d1c260ba870893c30c8484849df8f5248ea396c7670e59276e3b38cee84af1bf412b484b8b7a212a4eac1672c1127462f8931e93931704a5a49c7879e35c2237c4352bf5019e23780669387184c96149b58efa589a27cc4f91ac926be06c976492b313bc4ac428980860a224d5c20727fd264e3d79672931f5274b09498b87725c4a4c2c77f2a4526061dc93de800b055c0024273853209ca4bdc3bd286512260be848892ef0c7c116497383b23dc24b6c4ef0af2145a4b3c6e30979258e39186e52771257e0f281f720ad256e14a956085270a4c4ad4959809e012c2bc87750ab5255e372830489ef013c02584f72c7d255631e863b2295245e94686b72e8a578495344b7896e1bc2451c53f2885226e0b495a306c205140a5855111551eae18f87aa910f1aec38f4873802649f23e8c0132bd91eae3c187268e134c242c64017802e2dec6ae85c11a41005e00b85cb0b7e2d7a347ca9512fa170c571468b82b60dea344c02f01b21fc2343c0890b46066a338c4ef0eea38c2294d5e70269121617d82f923310f367d18f9905ee3ee2119c2331aea171c5bf42338b8a172c5b640998eea4fda036c5290d2d01ae06e80e31d5101a65ee8ba707a62eba033c2c901a2026201ec2c7060900ee38086bf0d1100e6009804b13e900de9038f3908fa47e200bcb4d0b86343200ac70509be1ae438e401384661f441e680131136292418e8a2480270f344ab80670eb61bd433387a90466004c0358017002a28944ef82bb006e1f04ba1892f07aa263caea87db0fb228443ae97ad141900de11983cd002a00e45124015802e01ac1e6895700ce1d6c37a82330026005450193b705765d0c1de8984802b005400b806b12ae019c3ad86f5002600dc1dd82b92aee5d0c3f383cf13da4ce44c54037802e01ac4ab80670eb61bd40098037007600e43e0892924de492c34389b480730edca5c96fc802b005c03583cd002a255c033875b0dea004c4fc8a1d05760f3cba183bb0e11005e4ab87bf0b6e005400b85b7079a255c01c939d1416)) (q (ReplayFast.packedGroup 6 0x43ec0e28fec93b306ac0d9903293a7171c0be822b1a99273623184bc9397012c0268252938b48b4111821d01de01ea4e0c04d055601ea4dec22b02fa55e4bc449bb8bde306a4d1c9a32dee2f324d1c5f32e09267e798899f05a60b6478e499f937a3c324cdc6450c86487a4b5c3dd163501a603483d912d526565b18b3d07a62cc24bfc67506e523763ba88dc92eb2e14602817f161117761dc85dc92d725ac65c497192e217b42f585e71a5d25c64b88bd30bc62f2a4b8c5e90bca2f0a4b5c3d119d90f165f983dd17f50ebe1d783c492cb00d4019802f1e0d25764ae8ced19720f3c63d495d92ba314c1ee8c8c92bb0f5c1e98c489293249464a83e11745251e62d8b9707be311a4a2c3d32cf924961eb83cf07aa2eb21acc76906b1164e03f8592921b450c33a913691ef465c321911080230044ae681a08d9b47ec90a867522ed177615c86ff0bb90f1660183cf17f10ebe1eb83d317e10dce36694ff078a30241d78c3b121a2e341ec83730d9b0ebc61d88f70d9a30e43f18924921b1b3447b89cb1219249663f8c2e921b375c95f8901847208ec54a48f7875e30ec61b8901075e30ec61b87e52a0230ba1e2c6cd075e30ec4e588f7186e0f1461c87e3185e0e2c46083f2878b23dc61b86cd07160f141f648f7875e30ec47b87e5185d24063f08c3891ef23dc9878c3891ef0ebc3f08c3a8bab4e2c9538db288e311c4239802c87430c8c1334373874230bc1d78c3b0baa2c441b98c2687430ebc61d85cf0bb62c4461383a118711c0e301865e8d9b0ebc61d8bff0d9a30dc06587e10fca302461c930f185d1b365ff83af18761b3461c87e30e0630ba460c2430482230454a865b0e491c0e3818c0913961604a3888c18486090451a8a9509ce1c9245dc4e909ce21cc1f9470397fe1b3461c8b11075e30ec1d09275184d1b3638187c326060f146048b112a0230bc36685d5184d1b361d78c3b07a60dce2f28372875f4f7460e9239075e184461343afa4720ebc3028c2e875f52745ff9239250e30dc2b2861d171a274446092e5121a4f5c60943a1874217842f985e50bde2e346178c1d075e24945ff43af819630dc11f857d2ee10e8e15d83d707450e861de85c303064a0c1d088d707a62e345ff87e30fc230bc2438c3687434a0c1d0944707464b9c39e956886e7060c9e58c1308be17042cc92e704021b3461783b72b710cbe1b9826683170cbc0c583ae91671c5cb794697a5f214ac34b48af855e0ac41a3489589ba0334442c9670e45215e3f38d2290a71f9c6a2430d861a145a41bc5790aea06521b2c16710a20d9403d47cd8116584239ac02f01c64c82325c1570872192a36ac5bd2ca11ace2f985968a170f044f04231863e0d0a005c2950a16202c05f8009001608c22cac20d2ce914b61eb94bc87eb117c2e0859484031f8c10042858ee61acc3cf420190a6215c10083f5050a179436a941d08361adc98a888518ba1d9c27685b9121a484446c84af1186481c31f852c8dab1adca0e871f0e4a12c4aa4428587ea0a1442b85e512821eb4641945708290fd610088570bca25043d687190fae1d743b48767115e32fca4b925a850b080442b85e512821eb414283f50e321f5c3b48767197e4cd465343f5906e08043b986b710ae25042f283f50fae1da439a43f5840220dc9d182690d6e1dcc142885710ea1f341fa8c4f063a0d641bb879e87eb1f3410093a304f61b54142891700761adca0e885710a6179498a872505d20fd465d8c9d095e16e48bc43f5a83a1adc392844b274609a43b986a710ea223418e835925960ddc1db962d07ea05d407b807a906f0a1442b85e512821eb44468cbf0ed21f5c36a83a716ed1cd63b38894850b08049d0820110ae17944a087ad07164f5c1f68d1d076e16e43668b768403215c2f289410fca1f8c14282010f5a35fc4468734840317944a087ad0fca215c3f18d7f050a350c44687690fae1b543698719190a4f5caf98d2117d616e45bd83a702fe08ac67e8599058e237c184883704010a162f289410f5a1f9442b87e31afe214c44686210b1e1f2c28f87670fae1b5438c8c8527ae34842dc828519822dec1d38cfd25a6187c90843a7863a060c1d34285850a48ac18584b92421215e38188530f851b360c183a1928222341d0873d0d99214eb7188568e6b33046a184ef0b1e214c33d87190c321f5c5f58735293232d467e48af8d6e225604c879f0716329a442d33518cd216e3b986a70ee61adc39288850f3e137443948578c42163cbd848539a8632149838cc08f5b1c5492646cd90320e8c39a86cc8def0a9cb6346cf89ba55aa351c08b016d09f613e86bb0d4519eea56964b05560a0c21787810d4e2a2c2aa8d55028205ac50c8a9f098517f611d823900f5120e3d6972688071044090802c85bb284c201419f833e0f049eb83c9076e00bc0198031078e120c5298a651376257451486fd05720b7442d882f03a6074411581830fc6265452795d514d5120e0178033006a00c42418aaf12fe28fc4e982b90dfe0b7442d882f116619ea241c02f006600c437d86cf090628b44b582b905ba214c42d88d524de20bc94081d1150a05ec0be84f124ca267a241c6fb005e00cc3f1848305ba0ae49438a46890700bc01a803110ae216c44a882f116617f4241864529aa57844b846cf93821f8c94389d88cfb) (q (ReplayFast.packedGroup 6 0x38a40d28ebe9b17362c7fd4ac7958e5a7a71fca3d069138f60e38e2f035e429a71cc71305c61bc236ec6dd2141209e4138511093d24864908805035206fc7574bff81ce2ffa60ec1c5038e3b8a234c1ab035e06b479743a1874211a451e4ac3958630726dacdb520863dfc0fb90e09b6b38e46da8f6c9c7307c40f590848b732a1c53485b915352a1e52b8ab50b7e2a1a71bd49d28852ee65dc85cb177217045e84dbd9b8e36f48984e35804a28e2711ce231dde06fc87e4e23834a06a47a8484d955621326f0c06500c21632519c6150bbd26e63a38116923f02d4173808a850b0a149464805923e20124b9cde1146625cc4dc4db583da3ed21e6cdb5079a388c8db4e33a05a3d140d590f09c6343ec0eb909a9c5f06ec0e081a91fc538b682d81f71f21389e89d905703da42aa6fbc1551bed23ce37288f29bab0c849394dc79b8e375479781a521b137760da81c91db5371e0d381c11b8d2ee65df85c31771292e9468a4b068d35c66b88e27037e06ec75b4dc39b8638b47f746dd9bba1b740d28eb69c5b06dc7774e29834606dc7734d879b0e3d6a713cf1b036e404255dc3a106890b762328abb05b92b36a9f818b15990e861d0834a909b2d2c4268b5c9c470bf48c04e1b8b46177a555c84b1556172c2e18d0a9c2f06b48574e0b947a0d126fec1052e8d37de1aa800a980b010c6024df186460d1a6f4c047008641526f0ca33208d34763a98346958f34740f181d72195247e4908feb034a3b0a388c91f0e222b1cb728fda9bbb1b747ef4dd99dc206dc7f0462580f218926e1c1a3034a3b1a6c4d39b1b22370c6c481a31b1937560df81a91dc5372e19b822c9b8f06f47754dbd9dfe06c48574dbb9dae06dc7eb4db79df607148a44db5890a0f32053d563014d36c675f81bf205935c688f8d711fe536be1a992ba9b53057c95b4979ab6e25e45104da3803206626d0d61d01693676371944a9b371ecc089963d2e2e18540cc4d95a0063c0c0d590b29b1706ac77d4d87836e06ec7544d71838a3bca6b5c6670cd235e244bd0e1241207cc7da42dd85ba00b2237c89708dd34a6128828e86bf0d7c52540e981d234a26b3c1e103be3ed2602c04718093596150829b200934de69b81db03ae41ba69bd0c503c240e240ec291051a2072074c0e701d134a607480eb01c63bea019c031006600bc7594d27a23644840fd904c889b11349e64675a11a427433a9062958b0d4c1ab918890872b144214c3b83da429a4afcf6d12be4212235c4c108d610c2561c0e71875210e4218ac31eea07dc81a4c1d983a30ea68ed03903ba41ca68cc1d703c2078c8734d0d85360a848824c1d81d63072205c0330cea110420547a78f4e1a22486c90d221133be0208f7099a713b49c64cbf997e43140fb9038997f07c40f5906e9977201caf14ca386621d524cdc6351335111e1528446992341140f090e2958b2b0c56281e503c23d7a641c94518a131ae130838f069503a663580e101d23c5a635cef301ca447206dc0db1f1203647794c47988e3e3a12ec25d068d311e4af913a987f0124076807a987753b4a748fa081b7038406d8ea293271dbc4c94c3988b6163261bc7650fad30be06680f897e705645f94c27a90a0c4a60ec0dd1f1d3056027844900f5304e525928d0691302684e81e1242530160208f6a97ff03740718e9c8803100428d4bf382ba054482c4bf182a605847ea47fd808e1ff2223c4472b0d2f1617b82fb1ea92ade0818ab697871c14baa4b8daa921c7a5a4c35319612cf62f485e316c52cc6226854302d61632588c0fd2bd12bbe17d932e95cf0e3c1f64ae1876e0fb256fc6e10e452b5e3d987b50c3d2b5677e81b121592b4e19c875495a321048d1829b22c9210614e82a122b5207640e884105460a548c54841903a45ec14c91a6903b0a5c15282a1230902960528b44825f0a741a9959f10f221ec40e88412b1e04ba567d5e706f52b36a2c802c94c30c9c530423d8ece08f248fc711037a247a565c77f0ab52b1e0d681b11d611c469c88710958b40fc85481df1ef92b0e56181f103b607b47b04ac3908607640eb8f6880170be40054ac1a0763f3c0d58ed0957b17945a94abb881e00b2557c12d20d12aa63f38b7c954f2cdc3f18b38953f0f4459c4a9d953a0f541e88b18953b2bcc1e78af4952f1dbc27685bf27192a463368781280518060c28600951f05cc07b87d0951713b42f8859695130f841ec8b1a950b13bc2bb851894f7012454f45f7888617da53bc7530a2929ce1fc95d894d7008409e80d48d071a0cb1c95c28003010cb1a80c100021fc2532d6750f5635ca52fc54f0431297645595248e5b060c3964a598ece17d49204a538b460862527cfe5215206dc77243c5a27e40940d190e4875f0ebc1e24a4b84a20a2a523c3cf167128fe5fe812d183528d6659812d1a6128ce09289b903ae077c7c14a2d9cf62eda4ddc7cb143a26ec6124a2996aa17bc5ae4a1f98c617bc6354a1d943a17942f48c18943b30b42f18c22942f58dc28c47658ed21d943b38ca2941f034c10c4a09a1ba438423e8ee4878b0f1460849fd99b2178c67149f1835606947fc4179847205e22b9c4430ae52796943861e93c3268c57e9723175d268e4d18b3f02fe336a4d1c17d030a2d724b8c97113462f7469c85f11aa127664ec8f4f1d8a06bc77649d993b2) (ReplayFast.packedGroup 6 0x7a481f47998f321d52859c63f0c5a452a855c1ef03ea414a850d0a103b6075c84250a1a1c20784821509f83b6075c84549e986a627a2648d45519212f365ed85c31799425616097069d633eec84581df22810ff61fe8eb09ea73d4c0ca4a1f943e31ea848c44f09812fd627683f4940f2ff45038bf4a0af415c847d08f077e0ef4603508f98660ee46754a0787ba281a716cf091c5a5baa835cc7b20c31f8463c4fa19f4235d27a9cf531dde3e842e18cdb019632aa82fcef70366429a12fc38304be08c282ec3832e1608c264cccc71a2e032c64c505796d658ac587406980d233b45d783df191941563b08d38a09b08cc68b504b8eee58a2001c15720950006b1a80010fe2202c00194e6a05b03d481695fea097058c827502da8460b82815d0b103da4172814c7e30fca350a667cccf13f9404617494b7269540160b08153212d400e26b8ec69ff71d1428a4eb185d2130a24ac495016511c609084709a430f7c1ec8b2e8c47188c7fd4af5953a2c6c69083e107ba2bd2690cb3907b62c0a641c4f10a2d304607a95148c532e4c60183d11821188e314862f0c4644fa314d20b0c5244f257bd09b06ae467a4a3cc83128d111e0b1844695132a2457b4c81a8ce1d1c92743898dfa3ac21c3c389070e01ea63ecccd1a42032c64e40a1968a02845bd4c558dca0c1a625cc81189631540658c7c9f233e445f54721a9fa557c3905001a3c206fc8944ffba282483431c92109fcf0b548834fd59fce48727d1cfa31fa93fde3f0819489cb13947f9c4df00f53f567ea862d0c6a45327f7c2bf00593f9e31d863d0c6e451a7efc1072e1d3e8e3138fa29fb71ed49864689900e1a227ead2230c86454a7d1c6370c7a453a7d0cd510b862db27cccccf19d93bbe7778cea84e70be41394f91976a032c5d54a998dd21d4454c83b49e0f16f42e48f069f1f32249b08d009f13439c81381ab1e753dfe38f852713813deeada80b92bfe023425f40f989ca03e27bbce051c3e06946d3425d864609727b6c5df0a1a5ba26ddcdbb20b502be05782dc9b0f361c7c84f6b9e22402c0db91129ecb409487281ab1e713d866b48ce5019632ca050c0a116fd3d6eb9287e11ddf3bbc6ba4f559a2e028c61a4ec59d8a400478081ab21613d4e5b68b3301962cfa74fc6351d3d3d467a88e6b9cd60bdc17d8ea09cd739ac7524f51978a06ac7a3cf4705ee0bec7bb4f479efa0be485f4bc5978a402417c8f569e8b321c38b8d809d8b3d147f681a51d893d160db81a31dd93d0e47f8b6c9e833d043f387e516fd3d065bd87e316f93cc60f881f7208d3c5e21d8441242d3c36a3d871e9e1740ec7bd81df21493c2678481e103be3ee2784d08903ca3dc2783cd5d2efa358213ac30b050209d49fa4f0388b6115c3924e8b800e110421a8e8a9df71aeca564eef819632da773c38707e53b8e1a385d10f3d3b6e1ec92329d9b1f8c4d9448b89161c8a763c4dd00f53afe36786e30a4d279e22f89e6801b0bec00649ef879a27ba75bc4e31d625d0a759c7e312dd3ac637a83729d5f008cb9744f78c1e13da754c3d517b93a7e31891489ab70f546ad4e85ad3a3a1484d81df1f8d3a760f98f8c928b25141ee89469d1f438479a81ab204132fe65f8e9e88e7032c624432b88e60caa70ad5b52c46088a635ce9d1c4237bc0fa8e14972f3a3c4c2c98516da17cc5ae49858bce17b45b1467b8cf62612558d43f172d18061e98600928b0f3c4a2419f8f0e067a4aac08f15611a2602086888d170a7434544a78c4e2552117c151094d029e053822e97e318142674a5b878e31aa03bc16d00ed05660ac8bf08d070abc341495b804e296a022c04512b529b63828a6c9d47422487281ef24213a7e7cf8f6503da3de274ece9d03ba07a46fd4e9d9cf2076c7034e8f95f62c0c2f28afc9d1b41847694e8787c20f644a34e8583c6079c7b84e819d0206726d2c1a9034a369271cd4af2ec5022e0458e389d071b8437584a496132c4c58480cb160d0d3e81590ef03563d0a189d6bf13820c12062c0dd018a0d3c1894e818f6e522273fcecb038a3f2a73ece9d038a3d4a737c35306a241aa735c2f91e1d38e671c80b29ccf118cb0e4e65863e375c4e094f29cbb1d343a88dca9c7b094c4e08dd69c5f187c6abc46d2bd526ee4dd8a1d1869120624092211e9e11f490d4d0d9a1a440c14e911693f327e46ab8cff079e330a6abc9f9190d35261c18dfc954b2a946a48d571ad12af668b8d0b0bde340a240c4811e8211ec7a3448188fe120490c4a2994522db459e8b5a945328a459e8abc9c2f397470b8e2f1ffe069c7f54e2f9c5e06d47ed4e179cba38f40dc8e169cbb39747fb8e2f2039397671e9131034643626fcd26328460ed26dbcdb7034e07047024db79cd206a46fc4b97a64e0a3c1918342935f2e5c4a28b9488e311c4af54921ab3226bc7734805900a24846db8edb038a3f6a6dbc1b3035e3ac26d8cdb11b6e3fea6d8cdb1036e06ec7a24e5780624ea272ac3bd07722e42727cf5b1d5206ac7c14c1d835e3072726d26328460ec2718ce4d1c6207740f190469c9b42bc82d81ef22a5392e76d8ecb03de3c02724c17d02fe3382714d2291bf9368e08394c4951b368c5464caf8f16177a05bd4c1255a02da5ffc5cb0b8232ba06dcbff01b537666ec81a503463ae26c5cd8b1fce38a48554d8b9b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b944839785157904dea478c8d28ea1054b9485b7291a0e4c67287a513ea1aa4a8e401591de065400a81371aea3bbc42a8d6d0cd21c54a988c33027a353c2ee8378827b2ad43098e12826f23bc00a81950fc204dc55688ef032a1f846bb80150eae04dc65c831d1a721ebc9748f610cce1bd409e8d511f4213b447e413d91de065400a87e1157213c44e141378d9634e200ac8ef032a35dc04080151aea3bbc63c819f070654c409e92b5026d04f661986130a063decbb58d14826f49846a7401591de06546bb87e10eae2ae469c8c7b026e257465c831d24961fec4458889267a4cec43889352e5a35bc00a904d28d2345a00ac0152646140c536820907e504de47781950fc231ec69c9531186a04dc6b786690e2e04f46a88c270bba178468b8705246a5714bcb413d91de06543f08c7b026e35bc38b86692a6230d437e8383063e1d5c6bb8081027a35a43808679209a095c482893308ba20bc4e2413d89e21c5c3558ab311f61a5434982690836244c23686132f06094a09bd531186a0c7c69c8ab913e209f43c0915d1aa2589cb84813709da04f41418c27280217849738a192d261b3c5408ff31a2d1fee3d7915d1aa23e84b8084ed111222349b492e70dae1fea477c08111de287c0409475291e2ab250fd4751ada31e4a478cb7138e492c1bb888b0f4a4ceca3e48ef81021b16a479475291a0e4ca3396370f4a1d7435486c512ba400c37a8ab311f624ec4778d6f18f6241c65c48ef98c623bc63a87ad143e17bc4838caa98eb31d46a585ef0a5923be7de88ee98c7328463189071a6523be47789291fe9400e6398cb300ba358a7fac6f50eb627d433b85b7080a502a036c71704de222c44492f9267601b4b564aad81a62ab47864fbda4de244c0bd83a328923122362d4750d8938f61db8dd987263764a3749c5856a1ed487c89130de241347aa817b03220744bc58119068d1b2e55c86cb1c251b161c987a507e61b14363947b0472082c10782071389299e34d8754938719b455697731386184c2168a669c27034cb86926d24d6400a6ecc9010f4927c63da84f115211b2e2f086130d9627c2559c75b11da1fa433b8ab30f81299e53392668d133764344419f8fc2067a6bbc75f20a927c66138c34810327c40408cdb9e0635da65dc5871821309e6ba8d511f4213b46a88ced22ba503ca004c11a7b21c1c4568e132e892fd66e48e0e96230f1ca374abd99a2331c5fa8cda954b0a846134a4fa09a3d54b3c8f2e93e302049c449bb876e0fc2456d3292b011e9e52789f11df2068c75e418d8e9e1d0c0c646899fea3bd40d590a48b271dcc14544078ee61e7a040c1750102573c61c872487fb140ca8a80b5011a1e2a1c6c753216506363a8818d260902061c98080816f01043d3408181020f041f6408182ea45ec07b95cf08ae02dc1268e3d040e5b8c040934d03aa134460895e107fa0e344ae85930bbe21348e48fb921123ce490891b723f20554af18abd154a0a8420386888b271e1c0ea846d2e52130c287804f15262a54148879f0ee65724015828f1376164c8378f15201a46bc8dd95e302a2110434445938b262c4478f91cd115a01fc84845939da6164c8344b1182aa37dc1c08f0f197621e24ddcf971eae3da47de8fa706aa2c421c6cb8d13825be205bd17b2b9e0bd422b96e301024d3407b8175245a01ec54a8013071a56c48aa879f2e9e16d43b984d10bbe2134b2e871f016e2ab44ae92111e7228a455e80a3137537de06e8df6a0270bec17e91829e3b432c78e81ab202545ee040817504761c9461c845b0d8e29d28bcc7470f3d45563a2879e93df435480d81ab1e51067e1eb8c78818350ac25e408187da0824107820d02ea07548aa95cf01ee115cb719179250e45ec30991810102453c3cf84d1109a27bc54a4081895e115c71e96e30e8e1dcc3cb84d1103a301442695b1033e0ed44ae8f39242643948db90891f72472490080e308760204060815528a146068aa95cf095646043cf84d12b0224028c0c7410e8640b4171965ca2f74554ae784ab22f61404b71820924ca3db28bdc0f702ea560c24994f9003202ec17a80132cb945e607b820f061627045c6515d9aa2060c676491fa2ba247c05d515d8936022a8adc5052a6a16ca200ca39269610027a8cf512d414556107823b214e05d4a9a8725097a1b1c506514fa7fa27043cf514ba8460c228a4c7970e49451e3da86e308ce5a42853cf030951427e85381ef20a140ae815909f2281450e85590a903f640d21f7d37707dd44de0ac8bf31ff942ce51583b495a7565456982f0a1430ab4129508787f6570a713d0a11c4d3cc67988fb9211207ac8724f319e623e0c0f68f7099233244856913d03da41627b7d1431ede421c0f58fb69edf07b40f88f6e9337266c8a34f73a26e44840f68f729337266c85951479336453c31891468d871b0c62287e718851b0e3f287e318811b0636186c100f5450e7c090e303ee411289bc1f1224144c604181f107cd4246151957488d711ac848964488d712fcb2286b708d540ae84f902aa2433eec87381eb21153a8e87d909b03da3a8a88ed20d213207b487b511789a2577caaf51138eee500a888c455138144260ab815d02c63f3a882d1e105ae3ce24a4c3db1291440e0ab815d1fa1200688181db1001440e87381e51f09427e84f8d192092) (ReplayFast.packedGroup 6 0xa6c8b14f5983d63a9275dc3e7226201fc7744eada1c63cdc0d590229d4f3e0475381ab1eb112763c8849c983b307475d81b31fc5349638296dc98fb31f4692445588aa14720ddc1bb1d59359668682a11aca0a6c0d190b49f972fac3f18bec9f2b0a8414d915e8d331a6425e4089820e022260dcf9517652b5660d8ad5037a069c7744fbd8f1e433c7a681a522a1391e72385de94e303dc392953501de01c4039861f0a4e12f43808a709e33403c86381ab1e313e860ce819513c21e447ce90f497072e145c98b8301962e3a7cecf9d1dd206fc8564f9d835206cc77e4d4f9e62353a7ccc71309a65a8c28996e69f2b060c5e74f6b81e65cda779d3d7299d35de6bb91e09c8f5ba428996ec979b2f342de85c917a138ee7238db91cb638ec6fb8dde8ce3170c86c403991ba0264338844f00712ad67818ef30aad29d655a8a749ec712c42ab4f61ab62599a7a9cc8520d606527a1cf2f12b9002e6dd800b06ae3daa07cc0f90022137c98b4f2f93f21f943f38f8e9e5b3c9486981ab20313c1e80a8f1f0356433277bc78d18c52bbe8e490d123462bbc7d44ef5a03643540d791e091c711445424417882e14620dbc1b711c5370e2ba86629b2b370c6ca4ef3809e08ec11c8a0d0bfa112c3924ee78aea5dc250ac04b1cde28545114ee1998a330c3f38cb89d8345d48db82d51e713ae65558d4f9a9e31e2443c887050d3ad637287229c7b590c3914c89ae7a0652642cc891c7a3212644c7e50fce322204ece99013a0b541f38f629d333a648988ec89d2f3cdc8da82d522e538f63f18c869bbb3f4c0d19040910f221c1474dd9834a3d2228ac55b05d21452205c69d2f350a7e14f840a9b8f13bc28d4dbd958a39bc83b4d77a38e46ac7d78f2f001b0a840064d75837e06ec74b4d699e2a06fc88d47ffa2161ffc1b9425b8552096a1c3cc89070e31623e6c0f50f9932ae65590d09aa33c1c7a94d4f9eca5a5c72782a122620f9c03f8eea9a97471c86881b11e4534e69ea914a9a673f3c80383572029267e8fb916d23ca267c4bf4ab585ee2ad268bd18d23520be47d64ab385360a8414a91568c8347ac5598640937318cc31588e282b305644dc4d0b8dce451a0b0c1611fe12b369168acd076210acaf84a258aae013c5124a6d9e5e29b486c4caba08e3e0c8648df7218131e6b458c79036606bc75c4c799dc207147f04aa3a36e3ee48e490891bee4662005ca31154636ec6c3800b1ed52fce6de8dc71bba417a2a0d0a9035e3fe2000c041000114de2a0853693732fcc89b81571f9513ee3c996d2836f06dc76081a51fd106de0db81a31dd105860b08eb5034a3f720b0c1b703463b7209fc4fb027e26e4016400382c2000a60dd12f1836435a63ad0e103623cd22b8c443098e4d3c2b84c6385465b4a613d12921aa068c80d4c25aa860c2a60dc1a51e592af677b8fe722312ad617d8f94940f3ebc50390808fef110c3fb4571888615c2559c62f0c5644b2022c0dd00892a068f98525210529d68be8f9c94db06ac80e4a4f835640ba31ec6370c7a3bf40e28ffc946340bc8a681b71e9119068f78641226528ae1e782bb063a5e5250fc3b90572028c37f925e90a740a44298d46818b0be406247a38ac21e8a395c72b18591486290852b20fd064e67181931961281e8d58df7231d27162e485bd1ac1270e4e189c5037e06a476f49c5a192069478d49c3a146447c0d98ef292575a5449581bf03523b82495c92b214924be4979017224e06dc791492faeb206ec0df8eb8925706cc77a490587224c9239bd5b5246a3dea395c0a31a21177633487170905128e27087050945014e15b873700a5165e22f85dd07721cac2cb48fda3c23ca4479c1b321a923be18f83468ff74d747c7473b8e8a1462398cd5d2ef2358236cc0150d9f08fc365c4d90c0e1b16331857f0b061c9475f8a7505624eba355c4d90c0e08fc331857f0b061c9475f8ee714e91a4e15c951a86eb1d7c3b38cd484fb48ac13e83748b371f8466f45978e721cc439d81370b35100e3f08d2a870f313c0658c8486f31f8460642ed870e0fca141d1e923ce148c83e4193a49631c20c7c92911aa24bc3d484ed0b865aca00ad71b00290206a0c8a2b28510056b71801501023d0c0ca818b87825132040c015167e062c82b8b6b01023d0c3628194831700545b5808112de2db41e38dd91fed033e50183b4802b005496a80150f9200540c58d39031e064c9888fa102f635442768c351aea0f04067944d0b2e0654973875712662f620c9d4270029063e00a92d5031635d40c78c35077e005498885df0782293c3e4418f802a1c1c16092630786064c176418b802a4b5400a87c9002a509c0c583c128ae51340ca87e120c24f5c1e0953f28ae05ec040884d0bbe59e40c7828306f232da0c7d41907822b9c0c78383032e529c4e58267080628ac28a4679867a0fca141cc33184a170c14143798e320f7479c811f1e72276c0518d0a850730945038c1a83174c4400a40cf8bc248d4067932909a20f04a9f94272566062cada802d081e23ca13ec12529b1064eafb83f0827b064c916892a826f1ebc36c4015adc6020400a908f026e0ef455a8e3d032a54c47774137ae4a28c471e8194802b020400a972519d60654a3a948f155a33b4a3a84150e2a523c6468cd10ece314c4ae81371f321f5c49f893b2676)) (q (ReplayFast.packedGroup 6 0xc5600483e907920f1c0ea821927ae533c75c4219a14e320a10ac0f900124c24a1e861f08da38bc2cf8215066e05b441d87552946149c39286990d69085600483c907d203e471785b707820f1c1db821506361d1c18f833514ba4f5c38494cf1d4e361c10c83150c7e30142578db4862b44240198d87197e086442986c30376158c0968ac11d1a0a844a48e99013e4faa10cc1951eb65c940348c351dde1e2427142158c3e167c384943d068e4c8c28c86830e4a1c7c88b87012c71068ea5b86b481f30f040048209033a1c249e381a328165a9408b80f8834708240ce85a90e124f1c28b40f98346027203fd4c7045d002e7c88bee801319e41e483c70012002c03f87b30c2a186c7e785df017657fc07c407f80fe002410a821909360f1c44f8722843300241e395b500160f242ef80bb0172183c037802104320fcc1c18148842b00241e3807f113e3ef207ccfdd002901fe1e3807f0012002c07c87052b6a3e7410c83f32e6a05a41c784e50e45084e18892b881f356d4b3c80b9011a0f041e495eb15560f1418483f307063d0a005c00b0f660f1c0048fcf00160f1c00480bb00e201ccaff933f0d69027656b8f0a80170f1c00483c107920fcc005809d0932574cbd8409dab6a4f1c2ef87b511363e82005d3d72cf2361cada80b92bfe0234af5861f155612f42a78972801301fc1e4809d0012002c30a85df0f66067a005c009013a01fc1e083c907e60e3c1c8838300161e9c7a18309042e283a005c5a31c36085407c4009813a01fc40282150426002430a861b07822014bb48009136a162c0ea83c9267e0fcc1c7839101f2550c6b880db19b62aac00540098b160f041e4800907060c247a1400983aa00244974161863e094cb1387812d8e0d1a04ec3c102c24f1c1e4809d0f660c5204ec3c102c24f1c03f83c9078e122c99f949d07e60cec44d809d096e1c1430885de813b1b743d38309108650fc04e448b878205849e383c9062b1e9c6c383f307060b1603481bb07be0f44410419f8e0a122c37841618b1620141e0819d141601fc1e483c707e60cec44d838302c212cc6d8861100d21914361863b221505866b88805033a162cb5285e1061228c40f2819f05f64f747e98b9b19b60c5408bc7010e0a136caaf872481931d1c18f88e480ff1bb403f83c7205a3ad203fc67900fe05841e083c9078e0b14b9a80c90c2a177c26983f281930f1c1e483c102c201fc16286dd2e6a032430785df022e134e1c7839109ca3ad208bccf70f4e5cd41e083c90d12045c191832509a60b2451e82dd081e14ec9d244d38f4e0b3c626809114bd045e34484ef0dda0d1c2a38727049631342a882c9022d03261e383c90782058403f82c50f4e5cd4376801507e60e3c198839107063ad4ad884e51e5e1f442ef84b30192167c533830a858b1bb437285a31c3658f410a96b92ed20b3c18583f307220e0caa1869f139a13342698a1083773b843f187e5198101fe0b0807f07820f1c0dd8679100906ee30a86ed0dca58f410a82131b365da44da8779059e30941f9407f8cf201fa089cd69236d01fe0b081d5100a08541098a310b160f2437286ed100a58f41e08d7105f60024497838f070656c47a982c506164fd4026869b02265ae401684fd19450026518858b1ae20bec03f82a100120f9a0b0c3c70dda1b947e5867902c1068e37686e51fbd05861e083c7079206ec7f993c70dba1e9c37686e5293a3ad41f9833b113612cc4c78843110e02767c5816103460a541ab809d1701221e372824f110d3fce402861103393e864218d869ecf057c7b341bb878206ec9e383c91f413fc643f886b062d3e8637686e51b0e1c8c1f9889b0966210a0cfcd871ea6067c1ea83e11043340429ac7e719fd06ee37683c1079206ec402833d066e299449588210c3e3f8429a8fa09fd314a49514fa19b0e3e8490e84b312e5208637795ea83771bb437283c1079258f40cc810d020e3fa203fcd710542162c06d81e514620c5c1f3886900fe20844f48ecb037636ea7f4ceb5096607946c34fe79426145a527cf49149e43d27e9cfd303393f8e21e95a49fc31eac6a84fdd8ad23f5208bc11705b93f4e3da92a09f9f1c147e5d02d0e4539763a38e5c9f7b1c8cadd87052cf13e769eb96789f172ea45d387e717553e1e75a83b29ecf05540b190589e174b8430f47639e161d8c3b48bec9e172ea43af8bac9bd31f8c5d543ab87564332626cc4d2df60a3c0b04c4d85ee0d446268c510fc2313a6eec047008637746f44e0f9d6a0ed26e6cf0b1b9a3e2c0f5904e9b9b07640eb8f669b331e447de46998e361a622d5cd991b22383c0e18dc4812f025c2d5819a846f373411b4f81a6a61c7a754c3cd1ea530ee61d85c70b922efa73ecfbf05f646f26c3d5ef1f961f943f38bee9aeb4cfc30b8463097a1f6c9a5873a98772eec2e58bda83cb28c42c581e503ee39fc7164a319b0e35d473e41db9462076c61d9050978b060c5d941a39e8e2f1417b82fb03463e1a0edc1e103b640f2518d12920f6075c86a463d85f63d4a0cfcf53032a5c940cf8ea8862b036c0198d710c7a28c46c3864300820bec8868fff2216451414d815d087e0c52783d4a32a6937667ce90f51bb2453235ac7250d6a1c8a756cf071d593c667d6907b03d64352783cf07093a3a3a753cf191ede3a9c7568ebb0542) (q (ReplayFast.packedGroup 6 0x1f044fa87571af516662cc891108be341a34fc5cf0d210d961b288428d374bb436c46978bc205fc545859908be17fc6844691a9de0f042a787c88cdf05fc516466d800e0ccc3cc466b9846305c9de8c2c8b8b188436c45b98b562d6c2f88b628b5717cc2fa8b5287eb2f4c1fa8bc089fb17cc35744e3990e0f5467f44db8f963a1a269d09f03ba078c81e426ba05609ac8a18d19207d132e3af876716ad031e05c80c7017512de5d983d3175112960f49142892724945d1448b8916124c0fa81e903fa3dd2249c48b100242c40f88f928917122c2498e9d2151124e0ee81e71ef9122e4009140886b498c6ea432b865616d2210ca9f168d0e861ec8b4486cb052cab8814c807300e49d542ef87361fea060c0c109810b1648a914e856b05ec7b94153869a2512035c15300d50a6646088ba80a303bc02842938d7a5b2a058c0b11f3109ae0ee90aa84bf07544a441e18c4e3a7a097c3c704bd037e1e19094814f0e841a240758ede1a5a035c1e1025d01460268364807f1d9c4f6401387a2264a003c007014e004c16280612f6601d43a787431bc24a7402f804b00d61b9c3748751018609ac177961b0412589c15a83b51aa20a4a003c0a700260b14bd9807501be378428f84b7009e3a2c0258051009a00fc0038035080a19ac3368de51c863a2474a829907f21a4455f84211c56228419f87f102aa397a162d7032f6601d4035848b058a029c00384050dce1d3c06182ef2c362f0c42642c5ae06029cbd9807500d605d400987430ea219ac336848b08b630e406195c713820bbc54c87db10c65eac05380131e8639d2140c43d13ee05c623d84ca80eb01d4053ce59014e004c0b887430fb6151a0c6c97d0fce25ba0b8ce592e0605c403584350502029c2458749031a391a0b8d70300265ce4162960d055e05c221ad73901ea10d2245c0132f1d10d614080a709260ff42ef42819a3e0a0403580a7002605b436f84d30e46528c1e3820f113e13f2140c0a7103601ac00987430e9e5ce414090a680d7004c03541718ea20d1a053c0132e7219640354057950e16e49c085c514a1004e43381710026196c02b4013802601240538866862b0eec27140578026015c3a1896f2dc61f6c18a8982802710d400983ec886b05c4b9c80f7086a115c439443582e205ccb9c80f70fa24eea18ac7e30569004e18a973902e205d407b8012862b1d0c3d083e902e108de5008ad905fe288a0b8c3f310ce1e6cb8140ff842e35ca02bd44d10ce015c0ba869f000e10143a186e70e9e1b7c2bc80ff02e25ce422b80f729465b8c1f48e650fb600543cf8e630a1e586c252884b2da2397c50a8e7482e3136c02b40ff80ae219c0ba874301e60fa43cf845b078e1b1cbd14057a8de219c07f97390dce15e428781710916207c18a823700ad0c5607f886702e20cf418a866d0cde15e451c8de300a2001c287869b086a0d043c385ab1a1a2b4471281bf1b2d1a6e70c8d9f037e3a222d5c007006a1fe444083811c8a5d7c9bd417181fe219c0b8850f0dbe1f0c9eb8c11118d03feb9c88210b5603fc34d482181be2084b9c866d0cde219c2bc8a3908ae1d0c37387510986012407888731dc52086b7188211b12219c34f85a31ed920864339739113e497465d47899a7a1fec9b7469f8b02219a34dcbf51b9237b40d68dc48917122c6c88e1d036637b234cc6210c061b6231dc0f5092644522e8cdb71c3e37bc0da8e108b3f3c0c2c64551a55e08c412987812de1153e0ce95112565151e64485470fce1f8c575454795e21f94571453b87720efc5da4527870608c224ac07b0d420a2a07cc3f10013002433680f9092a08340b39309287a072a24ac0f900121d0c37487510dbe134c1da852701e60fa495784db00ee075410787db07920f1ca678add0e46125444f8d511cbe32ac6f28e75156e3942293c0090dbe03e426984db02da1c7c39184b72946083c27ec1211441136e3a886df07d20d1c2e8871e89a71b7c1049309287a3e0211bc04b046e01d40828978896f019403193528917369470181bf1b190c5618a8e0d02aa374a18ac15302be376a162d7392f425c0a07cc00900d71b7c38f83f32f421c8a004c00900d60fa43a587410dc21c8c07c828181ee275430c84af295503e63d987b10f6e1d04370872301ee2754b13871f08b21bb456b801503aa083c11c8f7f06123cbc71d406b80120f1c1f4806b058a03e410780ef261250f44ea80c30e9212cc14092f30d690a0639283150e46292c34e82810e022b2c1338d1c862b4c9c6f8828681f301ac9ee80f8858b1e0ca018549255d03e6035861900d600241f483c107920f1c30593d7033a3f84bd88a71299e27543a48d4e80d70024035933f01f2083c984943d09661ad207cc06b0c3a03e210ad5491e1903e6004806b267e0f24984943d01f205b40e5d4a30d6903e638486110fb61d1428b85190bbe123c6ba406b80120fa41e083c9078e03e4035820f0c3e1c24717859f041e03bc2598749287a4c24ada86b51522361c1628eac80d703e400483e907920f1c10a8315068201ac30997b080d7005410681d5214e184c9eb94cf15562b4442986c315de3b04245863f0ace15942b1838110f221fc403806b039612bc73e89211f7d072e60281cb264101ae035809f1e35122e7e18ebb237d0c5607c8215062a0f24bd886130429) (ReplayFast.packedGroup 6 0x3d0c62c8615267e177c360d43f079909f60d881c921c643d45198f4282b3056413e461b8bbe2aac6bb444d85f60a84aba43af8d9205d4a67944d0412516c106820f0d320754b71823b1072113422d86c11872270482e861b0c1e0c2c2ef8aab1a960f345518a07070e0efc1d74839871e3c0c2fe444da89a1a6422686190c49113634c86c90bfa115ca268175089a083c0604763877a0ee44eb46c98d3219c6a3780f88cdf181cbab46498306061457945d9877a060c338458385863fba1e5c5db0aea063a197ce7b168e19bc67143079d6a0c1a176c6490bb5063e2ed8655031e2394280857f0e4a5d2c9cb86e105da01c454886c8831f176c324818f0fba173c32a88e50b06143c28087c92cb60f0492c86970f0a52dcb54832e831f173c2ed86550c9223942db85d90a1a0f2cadd923910722fb45d68b0317962edc5e98b830ec61d5c18e818f04ad20e60ce944304d50f2e0ce944304d60fc41f983b7067620e43f08bcf079617bc5e34905920a2cb45238b46920b0fbc59783d7163112964a3892504be2eda135d02b094a09aa472c5810bb50dc637b837091bf1f8463848bb9ae6547c1a248b18e021b0438e48ab94325d4401644b7896e0f646738bb2915356ec35ec6bd095a4f52452cdfd0689176e2ed81408a4305fc5e2428385061484540489f857233220c3c18717a500e604c93ab056200e244dc185250921b60bf8183176918ee87b879121a5001e003863a8f9b001c3e6419f800e067a04ec0070139219e00396e08193001c0644537800e14da431c007123d211e00389768103001c0404799800e1e6241dc00722252086003902c903f001c7ed481b800e500a400c0072e1d1fee0038dca8117001c04547f1800e3a023e1c0072bb91eae00396908ecf001c4724755800e2992351c0070d451d46003889a8e9f001c3d54361800e0d82116c0070459109e00384268e87001c88a4727800e534a37fc0072d751bc600397628dd3001c4ad46dd800e58f2363c00710d91af6003965e8d67001c887469f800e4f2234bc00728511a2600395da8d07001cade44b5800e12d22a5c0070a95198e00387268b57001c455459b800e22a227ac00709e9165e00388468a0f001c48444fd800e494a170c00705c1132e00392c88893001c4914109800e042221ac0070de105e6003875482d3001c27787b7275623740b48e38827304e4091839102f110463f08bb2881b1f845de43f5871e0e44524414189b200a62ec802882031f845af40e996061f8457f40a582822892019c17f0d6500a634f859b01d200cc08080290cc6173c2db85e107ea132c34b8b4f16c22d640528b4509da4eb497389410a5a2cac08b840d08223ad439283f32d0a571a1fac69716fd0fbe1e9896a806700cc3e440e981d20402019c0330cc50d962dc85ab160500a63318605005106deaeb8364805300a433141a38306165a0acc3bd077e3032014d5bb006600a4080815901d21a642f086210b9e144c0db80b9017600940398071034610620dbc7111b1606dc1db84430d120fbc5e08bef17a62fb43ab866f11490fbe7c887e1177a12dc35e415980660404289843481d3144c37440338b461a64080974b089100a633185ff02020fbc0ea93c70a261ba431083f52b76144c0ea84fd1b1606dc22186890a0e0bcc08b8c2f0e4a404436e80e900521a0c0a6803302b237749f58291120a3592344c1b707060c7c1a386890d06366446882a51b29141e0ea84db0f4d0fd62db85cf03aa56ec1fa8411022d13f6aeb88c72022259a224d2df29fa1c921f7c5ff07dd10d61e084350e210fbe2e781010a0e144c36383ee822f045c39143ef8f920754b2d92df07de112421894b705d10fbe0ea8007078232d4a2b942924b20fbc3c295c30d49033e16380ce86eb13f41ba46e987261e94a33839319021d1c1e386e78d060d1a36fc3c128611b1e1e08c808d7b1bec5e789e717651abe7d38f9706aa3da2080c1010d3f18143314599877e1662080c5cf0202198a2d5c5ab15f217bc57d46918fc22d32080c10127121a7c5bf869119f6029234fc5b702024e2434886978c0e1a5a34dceb52d091a5e2f095bb0d2e1f845af8aff16863b6c589469796062df45a88b63168e2c5c0c2875707762292348c6070d210406310869b0202166e2ff86628b330ef45c2437987b20f8462b43759a8e17c46b041d1979217bc5e84101ab76173c9c485b70d3e5d2c33185e10c420fd41bc810119f63e42080d3b503a226ec080427d99fa0ee462041d19a1e35746708d2d1856028c3af873113164904928831f02321c6438a88890a3231bc6ac88c309d609f2080c17f0b32236c46c88df116220c499e88d719fa335c6668cf3181e0dd427680a31392199c3ac9369258a073c0e88229044e040408e96d909910de62f083790b36061c3f083cb97be2ef41e58bc686f30efc1de83788cd70c7c1b8459b8bc219ac34b817d0b351a5e2f0866b0fc230a46a98cdf13ea0f649998cf88cd705fc94188d70fc2332c66a83cb19e10fd61fa8d7d1b0a2fbc6a38d61188a340433387590772004c67d8cc487eb178435e86af126224a4499885911aa49bc417866b0d2e0fd45e984ed17951a5e35e869719c634443958e7b05724cdc0e883a5247a32c408c831b04aa0e0c1a346af93ea1abc1b986ff1a351af61df97a48d5f)))) (q (q (ReplayFast.packedGroup 6 0x1ac6027804d0d621a9244dca0115b209bc511466b8b7e226a1c2c04d00960e14335418d831a5b8c4c146078706272a0c6c18d130e181c759486f8aea21ba303c04f009215740c689871d66181c4b480492811181e0c689871316006c00c80490096163c99489610b7e1f8c4b786070c9a25340cd8f309317262c4a6860712de06343f18986931706344c38eb303aa01244be9409136d25f6024804b10850636943941f031924763b688b28d4f2f8c5ef87e117c119ee3a9874b0a4e0e0c3fd8346855752b422d92f305561dfc35384ef1aaa05ac03d891d098259dc066867a923b13bc6aa816b295a1dfc353845b25e60aac76342bf8e260afc21a42c38586160c0848e0a9217178c48e4819a696123c9f247bd830a13b418e83d112161ef440c42ed8c9a0bb24bcc1f503de41ea4afcc471ace257a4bbc0ef09ba01c403986b5085e22124b9ccdf1abe2f3c9208c2889b7136c252496b81de1d2228ac4ef0a29256e866907503d63e9a4a9d08303ae44ca4a3cf47197d242648485452885068e2e081a2924724845ee8afd12464a1c0049238924724845ee8afd03974a1c3ed83ed247203e43bc838f07224c240e549219242248c497c3932869248e490925d124524863e589211b0e24bc96a8bae928b0f04190952e9243256c57e8b8b12425b8c4978baf12a624c442c83c106420e4ca2b8343173609549eb82b7247a2eea497cb8b0f962bf41dc96e3125e25144a38bd512a624a49379733174e0bd4a4b861f107713c441d495397b62bf44fa93d71875251e4a285e1125e2bf45c583b905720e6c3e5803b128e09545d380692ca6222c99e8859128648f43d68bbb282e2f5a4a2c92f17165b8c5ed8afd077225145d39653267a24d44a989f512b757845ea49539876140c5e64945925e1ddc4a38945129352546d9946705ea1fea4a3d64d125d251649792a7271524beb7189238f96361a36bc6d712a124861df96e317b5247e00a8afc821b0434a1747f98886058c3fc47f1ac6e1fc22fbc5230c5617da294c52906f51b6e22c89c0854b0a943fe43ff804a0ffc6d046d5820e081c047927503351b4e5848b168d4715ac29c81788adf1a8c380856e874f10f4539420187a61da410092e70daa1b6c369888f074d24760c185bd2ac92446121824100f5217e26c954490931db442f402980521992138ce7b19c502fe403884904e202fa487d6cb2519217e38b826f10bd242e3b78cd2921316ac9bc48fd8fce314a465d3830f8501fe03f891c918b2b6c004878a90ef1d5c2e58bd890eb29843d1486f80964eca3f8c5a30fe21dc43ba861e8f470f04980476b87b62aba39cc7d90029098e131803a8e631ed445444f789ee2682324c7af2599121e32484872a02341a243c4871a12507c32444878c9229343f084871a091b261de9283057250041d292e72f21192668196e31a0e1924b718d071a061f9c9438d04829b053408788ba8c931f8c684461d8012015a30dc7750cc517661ea83e1168d1626524872280a709bc029453185761dac137939289d71aa4ba244d5a67e2dd21bec293165a0df49f08b2285275274b8d93dd06fa2c8c1498b292dc61f9c5954293963e2c645798b1b153a0a4c593866909aa13b459087712ddd1356096876f06fa2c8c2f58b1b063a1ebca4388cb121621bc2b084d48527521c58d8b1915e62c7c1be8b230bd6162414993a289ab0d6c1bb84d485271dc4096876f063a1ebc1348b6910de21d446588c509d64a541288293050e102c20d82a90f4614c22c4cb19025a1dbc1be8b230bd62c6c3338739164a5044b46841b04d214cc43b8b6886fb0df493a8b20890f230414c88e527a50df61be85890c3652745968a890c365274596837d0bb22c7c58d86492a0a254c618890f160a0e0c24397188c37176458f837d15e62c6ca82948716322a5c98c8b1c8bb31764b388b2c8bb35414a40952c890f2304a96437d86fa4ce4596437daa0a54b4243860712a608fc58d8b1901962ca4472927684b70554b0a837c80af1b2413e96f50e0e5134106820f0d320754b71823b2842154430e80570c26177c5558e6904b61d0c30d40578d92083413e96f50e0e50842a896e300ae5134104945b0d3217642db8d510c1e11c410c45d98d92083413e96f50e0e50842a885d92dc60ef4177944d04121a6430985df0e62060c87245d98d925b8ca26820928b61a642ec8ceb107333f43f28d008d83177c1e645d98d92083413e96f50e0e50842a896e3289a0824a2d86990bb235442e486158c1e00522ecc6c9041a09f4b7a870728421544a26820f0d32184c2ec4551870615422ecd6e30bbe096c1f643af8fca316a12dc70728425b8cb7a825b1d51015e364944d0412516c10786992dc6015a13ec6990d9209f4b71944d0412516c107805780ae18542a34057809a0c2c02b85df079a27ac4f185d9140109f636494cf041e082434c83ed04fa184cb7185df155623f48d590d91f5e29b4898833f053645aa13ec6c907da0ebca26820928b65b8c107827d2a921c7c547855e84fb0e0c0ac869920ae533c1078209107207241c181590d32415c3f287e704fa1594360979d0d851b0630a87d9267e177c3608c6690731a64107820910723b7c7728e9b1dd23d0c17d85650fce1f646334839836a083c10487e710723cdc3c6863f1e7a2a3c63a4839873a) (ReplayFast.packedGroup 6 0x13bc9d5866d12d9004600882c285db00441764029802200a22fec0111221176e00888748a17004428543cb80220f2a2c1c0110b0516f600888aa8b23004445843f580220fd22c4c01111c9157600885888a8f00442ed418f8022063a0a0c01102810cae008832a89ef00445474471802211c224ac011092913960088fe6827f004409f4465802217f2040c011010110660088e12871b00441c640af802202ba1cfc01109c9029e00880a6870b004471f42dd80220b7214cc01105310c3e00888c085df004448042db80221e7211bc0112c05068600887d0831b00442c840c180222a5205ac01114f902ce0088a5480f700445244065802228f2031c0112b650186008960480bf004451b4053802228ba027c01126490136008846480970044509404980224aaa016c0110059007e008807a803b004443940039ece000c892401b83061b2200cd0491f0a07dc8904011816a01342c0804f016a012400880190c9a157200cc01f016a013431094810db2523c00e801900360124025819b1e6202d431080b3009a520436c806100be018c03280531365007e02693d7003e0194060401d816a01349eb801d031a007c03285b70b96170c52885810183320c1c2940a809b030411b82ef016a0044187864d0ca201340d0801d009e012c1f087e114f20b6c90592010a4a422216dc01d009a02d402f8011031a0184187864d0ca61f843dc806300ca172c34782db14c50bbe026839f05de0072187d4a901690bbe3f089fa809b02d402780490aba02cc008839f140a02d402680490c9a0f3405a80110ca6193402f818d00c202cc00e806300ca172c2e18a6f15420b6e69295bb2f45068605a804f009215742ff80b48183030405ac0b3003a1ee42a3806100be004412280b512b21b6205ac06100be0044122801b003202d416d83c1245a0bbc0d042db803a02cc3dc944d0a8d09f61168344816b01840c6805f0022091400e85c9016a184c00e87b92652177a05ac39f016600740268049079a4df2008c2db031a006400d827d016a066c02f806100c6019400883c10ce25a0216dc27d016a006400d819b0183188418740b585b602d42db9269031a007416d80b50b9617242338a5724f20302177c04f0092513a05ac2db05de21bc1778621083202d400e86d912d20b6c93c445d8fc600ca177c419016a00743f082ef032a13dc019441985b6117413e42db8092502416d40c1831a00742e580c101690e16a7b841885b700740c682db0b92172c9948a5685b709f42d180b50092012c16d86151c5a248216dc2ef016b09f4059801d031a018402f801b0032018c03282db1572172499480b514de0e140cc89b7136608ac2de85a31dfe1acc05189dc8b7b02cc16d8ab9031a0184031805f00ca0e144d9827d136e00742e4845d8092012c74285a72aad0e16b408613031a02cc9948a6f0032017c05a801d05b62ae42e4827d0f720184026804b00c6019400885df2d02509c07c89dd070a028c5138f391dae0d5c78842dba652188416d830f8d3221bc36c42db816601240c6827d136e0184031805f00ca26cc00e8a6f0b96012c2e78e2c84fb02cc030805f0092012c03180652e6a09f442189b284fb0124025827d2e6a0b6c421805281831f845314053803a1ea402780491322248c3f089a9283a4f5ca4089a7132e266438a86fb09b222d4a4884bd2b7603044b1899d134a11744c486a9131a13b43ad805285df1f8c00e42db803a5cd4059806100be0124025806300ca210c766427d831a0124025827d04360e1434c80f884fb25f495f823781660074030805f00c601944b489b281674a1ca0f9239031a018402f80f92e360912019c0151245007611b92d5046e007445680de803b012411b92d114020134025827d003a50eca4e87db1136288c3bd8a7f00661dac4d640338fba06343e48609041203e200ec9d7031a017c00c80b3009208dc9688a01009e00740258af10e3200cc3e49311078205ec54d855114460f7416d889b2df629fc36c85bd13b50b6e0c6804d1e1e028c4b740338c0e2bc4024823725a228044d683e104fa2b8c3af871913ae0634027804d003a018c51182db0d4a1ac4b7d94050d522b241338a7f0e8e1d640969483127e24f449d88f510e2239c97296bd080a0f041a1854706ee0d6c3ca873d0ac23fec2db85cf00662a6a16dc9ad13ae063402f80190166018402680490096226c16d427d93ae063402f80190166012411b92d100c2013c026804b283a246444d827d135a0b6e9948a6901463a8476781eb03be07e476e8ef11e2626dc2fd824484fb013c02487c907265064a3982092be108de0c6804f073e09f43c396e3283a252c5228a0115b20aec16d89d70ec60e149438a2311364dac177823715e25ccc4a692f906220c3c445815507024cec43f88b30ffa24b216dc92f04fb0e7c0c6801b00325b8c5228a0104fa06644d6817d009a0124025894684fb5b8c13e89d7073e007402583c70aa22584b8d8af084fb5b8c00d801905b609f40d095d515e2181c4b0427dadc60b6c0c682d12e6a48b411f8009265209f216dc39f1402063400c8a4507720aec00d8199135a05f4244888b10b20b6c4b7d32914d10b6e0c6805f00320b44059804d0092028c16d8e9b05f23b724b4c7e1135125865118a4501962b8a4a6ca45138e2b621c2c7770709)) (q (ReplayFast.packedGroup 6 0x65c01c848b10860f140dc80a70296309c0db808b80de118c24d808a832f35cc03b8842808b248c01c835b0012065ca2d814d008a05f46688c8d025a41ec0d881ad034e3b4c7e8807720a5011601c835b0012248c13290d5008a166c77281bd038642a44b58fe4808b00e41ad8009032e05340ca892310861c247b780451ed61e444ad404580720d6c0048197029a40fc49188430e123dbc0ab8f7d21aa3b9401781c303923f9479881230a26528c86290dd1b6a0b5c21e8045147e42fcb1992d686b706544918039068a0d6c1cc848b287a4c240b38a4100c6225c7c496a107fa3f947728031038643541f490cd0f220a840ad934321c62cc486f43fd83e63d5c0d58ea484cb1edc3da82648733248c1a2803907321e9ca1e930902ce582ca1743998b3603b41fe87b713c237ea1adc26b063603bcb9b80c32ec207bc73c859b1f1107be0f78fd11bbe06ac2cd8ed2868b35cc135874901de0c6e8908293852607cc0f78f6885273df40fc903e832f065401c80092dc6065c07c8d7327ba516c777892300721d24077823d1e31065e01c800928b65b8c27780a701f203bcb9b89d501860d14b3185190e8e0c944f7855b20ae0fec2c19706819f4f7401c80cf0012516ca538068819f4f7449180a70af2033c0348359058e0ed43a9835b0eea12e42ad40cf87160fcc05393dd01de5cdc4ea80c30636248c03480cf06b1029e4918039014e065c07c96e3108614fc2a4896d2a4e0a4a0dcc6c9034e06e47f241978072029c388800927ba248c3d388430a7e065c1ad92bf00d10d6e3db82c7076a1d4450141978072002449193dd032e18541acc35907be0f6c63d435998920f8465c4197807200249ee949700d1029e0cb80a707d24eaa1a5c2a10e690c6e50193f8814f065ca1e80a68527182c2ef40a7ab3a15e4277877507265294927834b1682029c1929087285e51aa0cbd43d27ba00e40ca80092dc61f24a538069032e1d1c3bf834518263dac1858f511ea5065e3e493dd294e01a42778923032e1bfc0bc8265934637ea0cbd3dd0f92529c777806900720c94a17819713de08f61de9724832f13bc984943d1ed608dc1a5952706b651aca67826505d1029e28c8417081e029a01fc7750a1500e601f803906f900fe0cb8b3f007e2db43d996e305264a1c9ee88a920ae004a01cc03916ce00fc99f8b6c8073065c59f803f16da527459980392dc608f49ee8b54847b0c741e8812d0a62407c2759056832f00fc5b6949d166600e40ea87db0e8e1de43bd8b6716aa04b41e0945711762ac497d837c82d3515c1e085db032e529c37b8670807f00e43e5803e8073248c01c8619123d00e648f8169032a248c75f803882d348e45b687e1052500feb718b6d11fe06540ea8169007e2cfc5aa83d9032a1dd417a949709de20dc9d5809928ea0e643548b670de24d1a01fcb6d0bea05a459f803f16660c74300835916ba0df442d83d905262d9c39887ad161e24ec91f9336807f2db41498169167e0bd49d08b670e2a00fc41d8b5c82d32db43b081d5047a17842fa816916a908f630a8b330ed2075417a878728ae0df438c86d7297e0d6449f893d0e7a0c6c99d88c30c3611245aa877307260f04096823d0a662d9c55888bb20ce10e49f488d086b30f7c3b486d7297e24f4438932d06b2514c5aa47618c2a07545cb8b3305ea0e4c4a2963128ae4eac993875506fa2d5430f947f0daf09a413793a316cd1af630581688cfb1dcc35b879e815354240544607847e151a1adc51d0a3213c42ef4293adc62daa09bc5450eee2022009c609293a0d6c38382930ec21d5c3f3891f16660c741e880130e1a2d9437a93450b6e5d0c4c782bb06f9004e18e8b5d134617c42768013026e1b5a149c60906b64cfc0ca86070526527459a831d16ea19f45af95d50e6203a41be8a9d0a6119f63d485e309da16eca2e87c111b219f2303c75b0e1a2dba149d49d166a56ec3d9892924de492c35e829286b7527430387610eae1f9c48f8b33161e0f4499b812d2aee0c7444485b710e2230c1ad879113a24d145ae46079626065415c860727e62d7a303d49d166a178c27685bb25265c6c30346098c121e745aa879516ad1826304928716b51e76304941f16b51826b718b590fc22d5c3f1860916a900a62c080288f2b1f9cb718b588ed719642a34763857a599a2cec5f10b3915f62ff9766899f1784267454182fe31da183c0c109ba033444a92a9060d0ebe2a0857d075e314a3acc7592dc631623acc54111fa15f62a096e318b21f84a0f8c5a8a83315c9438c5b0a82314cb7187e318b115062a086210db2315c3ac85890a8215f43814759847e150662b85412dc631642c0868fa9020c3c14c868e8a83315cb718c59250e316c3f18c5285c728c40fe8f3e85c30b8c17043c5878a4cac2a046c9a15206b47fc46b38bfe1552358c2a721411a963c1881a8d1f063c332467187065c2412987832ce919b62c4835c8c9b3ad427b95b08bb70f042ed8383294e59d4aa0442f8efa5c2213dc6bb04f65182155c42f0555185e37280f109950a96152887e8c2b412c3bb87b7257e059c30a823b291e15e43e1461592320e2c3bb82c481d35b8c5808607160603a43f1892285870b0c04c40e98f7203a4304c30f0b02136401440e981d2181e91c86170c22181449196e316021f9c4f28afe8587) (q (ReplayFast.packedGroup 6 0x44c2cd84772dad044e78481c107823eb2054c107011206640478ea4812f00e44918a0b0116041c76986890d0e022478481c1078241ea045c08b012e078c0f38ed30b363da204bceb10b363cea045d14120a63be40fc859b1f19020603e8d73008a041c3c38a0b124600e404080430116025c28780a9228202ac89e81f902ae148c7c6856d011e233c0cd81990b4a044c39a8d2682270a440899123067a0ccc19f879902f254fc2c9910082270a8469340a9805e08a411381bd03c6478c758920d067a472c08980a9054246e2089c4430872482425892028153010c1fe9348812f022c0228d7300fa02044918039012e06fc0f19210812f011401c807d01520cf40458d730102010c01787871416248c8a080ab2246047c0aa8417227a148cb0c80e31a4d022e0228d7300fa0204021802f020e1e1c50589230072025c04580a9067a044c055912302aa047c89e8127082e4d52093c0d901ca3e34259913a823f141428885791cba141c1a0890d0d1a28d2089c0a9013600bc0838229044e06fc71684b32986255490385a90752044c2888507068247e401b8c09053e45d2089c33d2392482c221920b044e08a43c393550542044a054c09b08ee4002045c1070b46153c287833d0fe1020601c9053037a06fc83d9089067a143c3f88039037a41ec49181072116079c7b4808f033606649a688dd0786140c08f85f51ea901f66b98787124601dc3a4839301ae03dc0778081005e01f446e934d0116422c2a98970811702a40aa81270542022c90481f91f69049e7cf81f9237102a68e581f91f4d022e021838110fe2204b0787f9011614448fd81f91f65022e7db81f9241902067698f151e3e3cd4021815505420e0443f88832c1e234c79985730a223cda03ec0451ae601f43b887750c3e168c2f0874901de03dc03b822502f6248c01c808120de42147b481ff211220cc0e4847f247e41ec1e3834107823a346038bfd249602a2040c0451ae601f43ba87710c3e168c3b987470e9203dc1c989230072065c040808b024e04a46504081810246dc8d081c9053a46a41a0915881030204150829522c24a348c34197a40e46cc0e4808123be0d048b8408b808600bc0228d7300fa1dc43ba861f0b461d2406b9309124600e404591b7039211fc8d48e41078210dcb5295c92361022e02187750e8e0e4c040808b239245840e483412389022e01783930f0e0e0443f88812c1e1fe404580a786820fb2045d16f0a2245ca040c25505aa0d0c1e38a3e80fb1d2407b83932dc601dc0838787141602040ce93c7033211242d4807d066e0ce456990571e52477c83d91a91f2a47148f0916902aa11fc40195aa808b248c01c8265008a1e1c0cb808b034e40fc02180a7068a01dc3a48ee501ae03dc07790c5005e36d40ed8f6f02ae110c0db851f2c320a841c990cc836f248c13280450116029c01c8197034e0d140ed874901de03dc6da8f6f088640fc0ab8f7d00ee3b9401790c501ae010c3c389e5036e437c0f78773253642fc7a38295016d07be3c3844906720e4c85b90cd053a4d520edc74901de01dc772850f1e62072486a85791c5e1dc43fd41b7886e3b94017804302ae192c29288c92c32318c2b888a1053643a423a8a09083e42dc1fb95c2814f069c0458045036e03cc49182650b360c6c05389e5261250f411b8f6b1a1658dc2d9886307d906de0cb81a7207e3f940a880310086022c022878700723b940e190d507d2433486282a101c606dc07780c321c61e940dc90df03b642fc1aa92bb088612c487041dba7564aa20dcc1510062010c0ed41b7832e3b9404580391fca070c86a90c501c60fa486682a1034e40fc0a88031008601143c389230636029c0db81b902ea3dbc3d292a921be076e21c97b6837300e40cb81a7207e022c7f28ee5038643541f490cd036e248c18d80a7218a0a840a88031261250f402294a31d1e4d0c86f92a9080e15320dbc30b1ea242fc1aa8c48834f0114045892304ca0d6a045c197008a248c1328039034e1d543d383c50372166c613848b014e06dc045814a834f00e449190a9044e08a43c3826504d6210c81f859b1dca1e9c01781bd037e4354872833d0756076c0d384b30a1e389c2218c9083b70a8469b41a780864aec09696190a1e32420cbc9230072065c0f787a71ae6069c0ed840f09360cf4891449b924607bc01c81970f4e35cc2078ef9036644fc022878720a6055477c802f00721e9c2878c91082e126c071911a893702ac0219354882f0a8488d440f83ae069476941a78362069c77c41ef832e0114491826503de0d6e0b386f083df1e1c491803906b603bc3a482452e6e030c0f7814f1f1212cc74783990086103c75e8f1f1e6e00c42218f15054203ac1fe8e56881f010c01781ab01ca408c80a8443201a4e1415083fd825a58621cccfd103563b4a1adc92300720d6c01781b3036206ac7988f1907d2256c65f80e305420ff47b48fd100821d2428780f71ede36d40b1839887fb248c1f4895b197e0a8402181eb02aa3d5c3a4850f01ee3dbc6da83998886286a1adcf591da5065e491803902fa09942cd819706b650f498480f300c6059c18d80a70732393478c8cd1191a06b40968fd087330d6c0798045124609942cd943d2612018c0b3831b032e029c4f28d0b1ed608dcb1b88630b650d6e49182650b36) (ReplayFast.packedGroup 6 0x3f8a0d3d04703aa04d20d2ceeb21a20fa41c9833f2192436417887c705ae1b0c82b413582aa04d4412888125464322035c291071e43440aa83530a51019e11f80058066014403581a52182432407787491c0a1d5482390e50f920d5c17b80050ce2507c03384db1729001601990c900a201ac0d290c121ca38143aa904706ae0a5477580e301de1d2406a89570e46196c258800521e90696077816d0e9238143aa90471dd600bc86480e3034a069c87a819b0e49069e0178e050eaa411c077816d0e92432407181a521e2188402181570886069c4e09111089e43ac877847d07f221120d3d0f1219243f41518a1a834b188402186530cb61b6c87d90f521fa055c2918ef680d700cc0288bf3067a43441a090b9215e38143aa90471dd6432416a806b21c9001600290ee832f194432d8a3a82bb02a411683691bf904c68cc8dbd21120d548e440338066014473b8f39034a44fc04b9089020606c48f08341067a472409887c902ba0f1c7608975030605f45c4413180a239dc04b908902aa07541079211034e04c48ba829d1e7246dc7608196834f147c29586d9240218c42589206832f038c9b98824826712b4a9a411f82660cba019c051006603f633c8bf2806703f410795d101fa083c105811f0faa1f2411f805101de00cc316819707d20e3c0248f031e9206c48f84197847e05b40cb8f231cc241dc6a591a306820cdc1e3916505aa474c28881a7239e4764346897e8067075401987d922b9069e282845b0a0e066c2c68ac5036d065e11f816d03aa04341f68341066e0f1c420814f1bce41c483180e305aa065c0b190970a0a14440d3845b0a0e066c2c68dbd036f094c3ec8c02834f1a3433a8372832f07540a781971cde4dd41c087910f1e425c84e819b88b627020cbd37506f5053e081835302aa2b3c4f4411f9e9e426c0d891f507d2470c55b91d681fb0144077874901fa1f240ae814f032e0cbc08f831f2c4204cc0f690771dae0fa40d89080832f03bca0f8748829f05743e480ef0e92053ca0f832e82bb03bcb618748829f1f541bb811f063e4fe409981ed02fe05f47518cdf0ca21e4484b413398361f8409994ff10d904cea7f8bd0823f044c08f830f096d049e4368bd0823f1e1c3f095011f21044e0bf817d07be322a07ec0ef00a21d2421187551ae617e4b388c7f0aea1f246d383831d220cbc0d88e610f221f543e787d31cd214841e3897280a320140778051023e0fa4b4b8c791eca2adc07e820b02ce0914093834d06a20514a6681130042043c2fc967101aa0c0c2ff83b513b21f541974127900a0144077811f2d2e0fa463c8f65156e03f41058167048a0a840938a4f0f22058c1bf887910fe22444538a831c66194c4ec96c3283e1f5473d81298faa07d41f24127900a0144077811f2d2e0fa463c8f65156e03f41058167048a196c32889d92d861f540fa941f065e2eb41938e0e823f29b423481b11d85044e78881ab201503f67eb81ab1dad0366032834680a303f47f58eeb038629b406c880501de0fa4b4b8c791eca047c02890fd08b61152028c80501de3bac7f580d901fa070c536969707d231e47b2811f086601e4089904702b6038c017878f1a6a4e1417982f7008e4304028834e823f056c15080e3003e047c85c868b05aa4dd208fc2a7055e430487e82f70f1e34d2089cfeb100a3bac0e18a6d07d231e40ad9697054203641bd887b102a08ba07ecfeb1dd60364402814f02ce05cc8238c79008603f408981331046047c1a59696823f20140ba8a4f088610e487884b1069d044e4028175149e059c82385230a4a43ec25c834e81b3046404d81c314da20140d58f6501b2411c1a983e918f1036608c809b0356070c53680cf01b2044c5278f65100a03bc1a6820b02ce0914a66851f2ce25a5c2ff80e313b2047c3ea89b0822720141a68e050226411c105890882273d94089835318f1044e1f4880481b3026c08c8e4f0232026c0e18a6d019e026c40283e92d2e31e40068f64819f026c08c81131c9e0364067411383aa046404d81c314da20140d580ef07d2044c63c8f65048a0d4c0b390468227046404d834d100a049c52781ab022607540e18a6d07d25a5c63c8f6501c60d443c8835307be047c8609047008e2144a66834f2ce257f43d28ae8824f18840ea81190136070c5368805035600c432d86511c6627641f480e52d2e31e47b2815b054207ec82394cd0a864cc487740cf869a06ac08c809b100a393c0678127149e19444ec81fd1ec9049e08c809b03560d340678e4f00822014089811f82ba188408c809b038629b440281ab00620fa412182412d2e31e47b282a10f2213ec1a896cd21fa43048888936819f393c0ea8805287a4c247b28f3103fa533452090fb019e14fc719863f149d044e28f834d03aa04b4a669046821b3b5c78d8eeb1e722adc79140f58d02175a055c24b05be175a054c5450cc5025e10587548117124422880f50add020632b80c280fb0814086403fa04e3fb40f68fd880071e1c0228a0b124600e40838d7300fa0204045803f20a602ac77c86890d0e02246d1913f0b1e16a404b94272cf25a2451f84751586257c26388b9116e233447085cd077e44a419e811f000615cc89e40978eea1a5a01fc0451ae601f40408923012e077c054803f1246025c0ef80a90072282c04589e50b46))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc99d822d252108de94382f303aa08c40fc80df2dc63c0c2bc944304ca1c641308ceb1926335c11585ed025a5534845905302f650f411b8e2f0a1e0e62130d6e3250e037c11882f303f20754781857904ca510c13e85cb0b92098213ec1d50fc632340228cd10bea04b484493c7211509960ea944319da32546808cd9045617242f5812d2112422c82993c70a1e50f411b8399207d08c606f92872dc61ddcb26838b046233b467a8d010dea1d6c2e4827d0f8224c4132879e84fb0e2c3bb82f5076e0c7c13e946684cb1aa494396e31a02593467a88f52cd6095412cc777129108c61c5964d01be5b8c1f0871904b233ac6728dd70d52525c66894830462172c130d3d7198d08c649f893b11ea1fa4b3589f504aa0edc11842598fc64f5c1c580df2dc6333412c867d08290966b7185ed07c21eb449d92e50a82338418f872681bf4a1c12c803901be5b8c9eb8b510fc62d3a12cc0df061e4f5ca388b3a81bf4a1cb7180df0c2a2d1c5a287e318fe00e206fc0df0e4a0a6406f872503aa135c26e801d0f4a030c1f940dfa50e11d417a96e30d521adc130826500722a9c12c82850e2e241c967893d05362c5c06f93d90e850a6e2f686d0850b2de43f18b7684cb0754132830f2dc62d141f9879b0d1d0996187947084c31aa417981d5250e2bd415b8261061e5204132829b050a51c4597429b8d6e51c420a42858e320754137890712064b3c3f6893d06021b4405e940906c909969439471168d098635b86bf0d520bcc0ea928715ea5b8c01c8aa704b209844c285eb0bda1af45ad4261adc609641308b7f124e2dda130c2610fc62de2130c717120e23ec96788ed127a1b445b9966d1289096602a8b4684972cdc5bb81eb863a0aec38b826f120e5cac80f890303d6518a10bccb31a6231cc10b8d62845b1aa435b927a84531bec22f866a844f248c1ac8002827f1e247c74137826e04fa10bc3db0a6105c621e81708423282c40041b78f9606da100c0051c9d07e60ea84da8037170c00d41ef8bca080209cc57b0271079e376861683bf084464741db8ea60caa064c74d0191076632a876a83830bc44cf41bd8efa4aba0ddc619159906de3f28f5a834f008437441a58b0a161c00f416596722ccc3f18b3682bf3d0401c415d90721f8c29a4153837632dc7fb8cb8829f32541dc8c02827f2cbc59b83bb160d04de09b83bd2eed04de5fd83bf192504d69d58dfc82630a14953412f81421f8c554412186fa0fbc0904127869a054c2524121879e2d1a08fcd33023e40241aa8fd0823f0d4c1a88fcc821336f409840ff87c20f6c66140ed86f2138a072cc1d14d903866b99601285d02be4fc84a509b61f847c84097983614840be8cde80d714ec5c8406780ce420c86d81ed23c5019e4bc90d503f640f2026d3dd0295004600287b70f661ed47028dc10022387c0ec82f5023d00463d887b70f6a01443d9832f1b820044026935080231edc3da87b300220cba026c7b10f6e1ed402887b30ca239dc0f8868f023d00ce45e93f080231f8c4f04005800a56d41e380052b6a575c389808701da019c04b81d501c2013407f821d006643948f09089242206b4812806b08ca0e3c1309421246e4b1c057801109620392035c4cd1cce481c22985f7241500ce00295b500ce025c070804d01fe5c6c10e8239047e04240ea94d70066411c87d80d3010e03b4aeb895d00d630fc2668e6721e2114c31590f480d70e3c03590d10bc617a45a44033812e001403380e1009a03fc10e810903aa021c07695d7006642048fa812108ca0a441c7814f238d04862668e6723da114c2fb91f08213575cb3480ff841e0fc2019c00500ce025c070804d2b6a0daca6b803307e208fc06987cb0f121f8c4ae404dab6a575c38980870d06385c6fe810509f25084016403387e20e740d680e1012e019c00295b529ae575c389820f00661b6407f9421009a12c4954871c809b56d4a6b820f006603fcaeb804d015e40cc3ef89fc815f0424057404d8e8e1d1439484f5065a013207fd71b192a27f457b4033841e00ccbcb95d68067083c258808701da039403285372b6a575c23182bf006604fa072c3fb07fd038604b80052b6a535c3a0874b0f661ed47028e770ba239a41ce820f041608fc74980e122ba2b7c40689fc81c31f54749409780ce0014ada95d70e26166cac68e051cee39a43f781ad1ca6373c6b9833f1bce2adc7304067800a56d40338097025e034c2a840978b361d04b134067800a56d4aeb871301da019c2cd958d0dda17443f78167060a0a9c1228c3f08264b72033c20b2941014672481268067021c09085bc800b00cc03390af00a200145f9833d21a2057c1a090b9053a0cdc77580e103aa381404b837b10fe21f441e82350c42039487d82170012411c09a82590ac643d428285110a0e43ac22090fc81cb18848578e050bc218bc319821d21ea43c408281650ff604dc2b5409780ce2fcc01990af00a20cf4868834121720a7419b8eeb01c200bc872834d02be38141a98351208e430407f8dfd0a96057487d851f21de43d4023862f0f89019e00280331c0a014404b820f21ca411c03387c901ca0d4c0d240e5800a01440b680ef00ce1f24107803321f6381404b80e5034b48e40d240e5a08e010c775802f02aa069c295852321de43d42588a930a2243c414890eb01ca) (ReplayFast.packedGroup 6 0x217c9cb88b505b6255c1af83ad0c120e0c690899516fa35ac5a3867f16710b6e0748af506fa4c042ec4171806e0bb41968173047e0a8c32882ed01d2090c1f4864d0e4a0b6c7fd8a770fb60eb41d08b7e806f0bb41968173047e0a8c328824302e200dc1958725240a39c415882db141a47f428e8ffb0eaa51ac842852516b10cb61f487c686571c9415882db141a4c5c5a7847f08f63ccc736859b110905c60b8803785da46dc0b9823f0546090c1f4864d0e4a0ac416d85fd262e1ae41959105006e5c1c585432ba62e46dc73b859b01760c247dc9531156212141be417187d20bb40b9823f05460cac12186210f7e4a3c075872505620b6c50691db23ba0e9c44c81708657477c3df920686530304392431b89de50dc27e8d728623007466e42df85be1e443c68f2685bf3c843c78f4c857f0b2434f830884ff0ca413f4293852607ec0fe81f51ebd0abe3c194e106dd0a8e32994a2853f3d1c862429d8c7e011214dc2b128ed0a66ba284f72b7504560ce808f248e04540cc4297a4ea0672030c2af00c109f61508297230509b607b826c84e31c1425042638f6610d212dc2ed01f107461ba81d117dd0966375807b0975092e63885e318d10036872800d1f05065e28e824b032e030c12c825b04c6187c4b6897684c713c428d425b909e227422487b304b214741258197109e227433189e50e11096628e81750496065ca5180c301de38f20cbc51d02ea092c32885750cb615fc39295351d6a090c00f819b0d760c1425f80d5004a065a125cdc70b8a147444e884f1b8e05d411d859f08f222bc0d2401d861e08b427484e7003908c60218cee80530a642db94ff005108b62a38664814b008401387830149064e0a1950682d325c426c822d06ea0d941188193077e085c2fa89710bc2084c112824104864c6418787252a6a12ec688872b1abe28342e588770d7624ccafc882f09e605a413881ce846325c498c897104620764add4231845a0dd41b282170bea34442e5942704e206740028f8303fa4392116d50112e1085e4b882172a0234b210bcd2f12e2178426c8213061e100a109c18f0cc1064e0c982130be617d460c4213985a17c4611419397262e242f78b8683031f9c9438b1282d31a5c0b487848257186c19b896c81bf515c042c00306f900a6187802880eb0c3c2c4406d8fca00e2034d48100bb1f8c01c405b8482090c2c8404580d20112023c05505ea59343bb8047291e211c2ea4055871619f418f82590dee4ec2023c2f51151000e1c983ed0726000c9e8839307e60bcc1c983c100061c946eb87a500ba273c00a81d50f3e1dcc40e875d1e061584262915522f25d3c1e383b7250e5b8c3c3822508ca098c023805505660d1c14785110a1e008cb0d95f52b3621343f1813f1d8245d48fc897f2425015638c82f3103a1c9426283b704aa4c9c1a0805b07ba015403682bb2496222c99e87e310b2250c61b85e918424f5c91e848680db0f7420a826f233a45fc8c390090fc600c40ad8cf31486303c1c086ad042501561ee87190c1217a43eb893b247e492c02a405b80da016c0b2406d8fc6324a02dc05b0fc6329a02dc3d70e3217a43eb893d12762504461923f0fd60e8c795864702f6060439e968f04b614ba023c225002a0bcc0238b39192a33146018ca9045a1724494893311aa49bc3f5882f1216191c0c985e10b6a140c0bd922f193d011e1798047024218245a38b7f16e62de43d782bb24960c743ad806c808f35ac112801503aa0bcc14e885d11d223ec06f871704de247448380470876085c5768c451a0235f46a3813f05721be417f92f90c9201d420e8301062204ac323808500b64f5c5a585c708c1085e1378717044a0e242e48647042e0aec18e83cf00ea5e543ad8d3e842f178448e841b13fa16d410384c281bf35e420a8d830dea1d6c515405d87e60a640c44003939e0f041db8393250e5b8c17986a90d7e1adc16f82a307e60c3c02e8003094a037c10b827d267a24d411681eb1af2360c14d8d6e845b331465c829b1979085e35b829f1759037e9438231176d000e1e082df139e0e4c1f9830f2dc6000c118845d1769000e38c83b707820f1c35486bf0d6e0b7c17989cf05460e4c1f9830f00ba5b8c1eb800301be08b415f8ca714b2300206fc3d7124232dc0f58d6c80070f5c02e82f307121f8c4908217008a000c13e817d0eb6067444593db11ea13c42db951680bb4a1cb7180e901be176402e80390fc6092a16fc39305de0fca02ecb47167201745bc422d8d6e1d9438c86a905be241c1168d41249617a444742df8e3223ec967923f127a492cbbf8c36857f273cb7182f31bd20a8e1c982f50eee0c7c12c88cb06e10a7e35f86a9053a23ec483822d17d235e46c182bb079e0c7436c86f50eb65e4a14ed23f0fd2492c5db8d0119ea1b6414dc5c913e909f6244823084cb466c8dc82f91f75098611b92090c5a481211bc63f0c624832118c23704c2037c9438ced045608c464a82f303f209944e79287192a33b417981d503f23364096827d050b1adca0e84af0e4909f6179841513e609bc47b94cd20d10996132928719da075490691410c7e50f4984920928da29044758cd884cb4a1c67685eb28da3362130c237250e0bcc11881f90e3209943f18c8d04c2520ca368cd084cb1c6411b82312dc633ac649829b04c3)) (q (ReplayFast.packedGroup 6 0x8e411d80a70392257405fc23d0615029e0ca8eef0b6e35442e594651931014e0ca8eef0eae054cb9281b7248a30d48ae8d510d262f62025c23f139e0024003822307920fa40c9924506b65ec40024007847e0814105800700960c2c0298143014e1f643e483c9139e3d0a053c3ed040a1f2402981430416012c1858007047e0e4c3ec8071adc63d0a029c23900e2032408e82390416012c185820d000e014c17b80c900e208fc9d8842f017e149a029c0a7025e014a053c07104720324053811d9bfa03161a483e9068d029e11f8205014e082c02580710a4e0f241ab40a7809608e43a587452e121d9a038c23f002a082c025830b000e08141068071014e03141be80fb025e28a408e813d03b61d14304836d0bd20fa45a3839d14e904be1069228823b499451440c5814e01c411f80150416012c1858007040a1f24217970927161d140629265199e03ec1ce8a7506820f1c1a740fb9e8e42f417e8f78818b499412540a780e20e0c05380710096082c185820d000e0bdc9c5842f047e529c05fc3c91ea501c6105804b0616001c102820d047208ec0ea8dfd0292008402982f706fa1f243ac8071017e3c7486582e5073a46b205fc37d029203ec0108dfd01ba03141f482e51e5a09f489890c31fda0d440ad811d017e204a062c37d0292043c0138dfd018a493c1c7814f025e06c20a7d19121b60a5489840719f0a26fc1ce82e51f61014e1028239029204440878dfd047e082c0258007041a014c92792390f920054185890524ca0c2c1258ccf14ea0f3c1eb8f43293e053a029c2050f9208e40a48111047e082c0258007041a0f24029934d06ad014e91c830b1e85012e11c805307d2012c1e382471bfa05240648027068e0a9c038928c848f014c1e482050f9208e4106804b2472001c105823f0476273c11ecf4304ea125413d8214846f1b6c2af404b847208ec02586e115be1b6c38f404b809608ec11f805307d2050c16283c7079208143e48015041a001c105823706d2206c91483670c4e1f543168f4110a606ec2f183470cf614249eb873709e21cac7a4423786d2206c914836702ba32147a083d703760d1c33d850909e208dc4e282fb238508de7e286371f8d06ee12482a70dee01c697482668097014c1f483690416552413f974910360afc025405380a60d8c1f6405380a6082c1068239047601c4b8f869d0db61302038c053041a08e411d81bb00e228420ddc0c5295a2ac2029c2390476014c50883ec80a7014c1f640c581922292029c20b00a5001e06283830416083411d832d000e01c4029c38f00a64fd2038d43f2c9215dc277842880a7193435083092c91001e105830b000e03141c98383040a1f24038820d047e08e411d81d503761ce40ca8053046e345c123823d1ddd091e9e7949f299d08de3ac847318f506ee196839307061f2415487d90aee147c185823703760cfc13081a108a2112c346824704ca1b3462542478c5a45cc8ff920f232e46d47db824704e506ee47181bb23bd0aa61c783930706352406481490692009c0108111061a04bc15491e313de18c4ac191de85530c2c0d882651ea218c4ac181bba1c206b481041b18eb20ef491c8386825f49fca4f8266818b01c41f640538616014c0dd8295025e0ebc06290d5265e3eb2062c295077203147be81b11d4906ee8d490c503623c52097c0531e8e0be473581b11f59014e85f918d03623c3a003c20d247208341058071025e0df411d8239040a08fc154826507da001c029838b2dc6273c0a484ff06ad014e01c92271e81001e038812f06fa082c11d8239041a081411f80390552099431383cd0c6218b41f681d514522cf40dd814306be0d646dc8fad1f6e3ed42a180b508ae57c4af28397055a001c02989ff0da50d7e1f691b5071e02d21accf4705f203748cb94eb0a1a150c405919308de4652154c3ed055228441b1828d0d425922097c3ed047e00e4105820d24725524a4d83931e8101c6038846d041a08143c58071841a48e411f812f002a0f241f4820b040a08340ea807114523eec87391b92396020c1508f41000655d2162c777058a4e2a038c3c70792082c106823f246a1cdc42685df00e104be1e383c9040a1f241f4823f02861f649d5812f007235440e4c1951dde1d5c0a997250fc20c7418a8c34825f0fa49d587d902860f2410287c9025e0f1c105820d0476072491a80ba839308fc3ec814307920fa49d582050f923544105820d0fea01c61e383c9040a083411f8f65242201c4ae88341002a38a47608a1c80f307248728f3903624782038c20506b21f240388079065a042c0a1835b21ca3ce47b28e77036247841e3834102561f6476086c318663fdc8ae435b8f921f649d58d508393072479481b51dc907260e488f286b30d64520845108ae501a1acc20b041a5db4232434f86160024b7183570e6e0d3a1abc30b002a49949eb824b109a1b021a7c9bf1f1218f478e434bae1623ba1a2c07900e222bc00f818d2d6d0d0e1f683f106731934959432d87220e3c00f432b81ee1d2217bd0131f360bdc7d242db859a00b2125c24b0bd2318214dc2b12d6d05cebb8899b002905c69eb8b5080f734842104037806e090c0b9829b00f61c94a9a8a0d097500de0b8803702e608fc151865105da03a412183e90d1e1934392805b056228342fe86b90c0a) (q (ReplayFast.packedGroup 6 0xd7eb718c4e86b75b8c5da4359adc62f9a1abd6e31afd0d56b718cc086a35b8c6c2434fadc634521a4d6e31b050d0eb718d6086735b8c62e430dadc62efa180d6e319390bfeb718bf685fb5b8c5c842f9adc630ca17bd6e3181d0776b718b7083af5b8c2ef40999c96075c0ee809883af3b640eb8eec8287294c11040a7adc6050c0534141adc605042ef42e5a4ea16e216dc10707822a3216cc1750335025e5c787e11725002eb71800a80a35b8c19780510fc2025a0a0d6e30aea0502169d6e32d310b161628def0366364a162c1a905890b2e81a81b31d950b160df8d8e8023282c00842ad87820d0a155c8df18d90aa62068bc0854b0a843fb429fadc6128c00b427f84fe0a7c78a82d31e090a7e16c82d722b109fe8b491a905aa3ca213ec5ab2d0d09ee87b903103563d2a13ac3950b0e048c11b87a50dce285a139d3d7161509be2f585e71a5502ae0558346846f0cc4501416b82d608da132cc91108618fc2598e26849753e43e641eb9fe20e0207dc2cb05b60ed202ac0232e360152067c0fb053d01560f5824b004601543f382650b92033c5d4848902fa4fcc6898cac819f09942e481eb04961f9c925888b267a4cec49a89f5019e2f7c38092e90e3e51f45f240cf83d609942e4924b111a20bc18e80230c420aec1cd87b9045605f44de81cf27e60674bd880ce84cb07ac125802300aa1f9c310839b166a004c074831d0c1a356c5af41eb8496008c02a87e7077a0eec59a8181079e5d14354826501d207ac5ba826f0ef25bbc5af426f83924f7430442658fce092c01183bd07760604ba286a900aa2cd40ea826509a9092e943802280930cb41f64023804601543f387e30c420bcc1cd87b90006054c5728f43049636047a28b7d0eda09bc0ea87e705760ef492589c705fe4be444582a102aa0994430933b0091092e3dc862100aa000c0a9831d05e60e6c7a187e70fc60aec139870f1af61bd4125427380061f9c3f18d2304e64ba46bd427380061f9c3dc862100aa054c37d831d05e60e6c7a187e30576092e3ad824a80930c0448e838101ba0a92011c02300aa1f9c3f186210f7209ca011c27506ee01543f387e30c421ee40018153004636049f189c68047008c31087b90006361c02a8153124a1f9c3f192f310a6053409693e320f5008e3dc862100aa000c0a98275071e249417982bb04d2221ca1f9327050e00ac0118251070a09ec3bf86a1009236fc39186e10cc509ee31087b91b0e1f9c3f18853025a07243b792f91abe0eec40f8c4284eb01543f387e30f720fb431082738006054c6c383c70d863d044c0827284cb0f3c18e87e705761c5c80f945f2e562124137890702aa0a841c0890310f21fb4403830101ba53aa02ad49d04ea09943f387e305e61ee402a8d5f1e8209ec67b85e310a509ee00d953118850996a4e87e70fc6188417987b900aa09946918f4107060fb4004850284cb09ec1798055293a09943f387e316fa01543f387e30f720ef41c1953107e61b0c11280070146589c129875d0f0209a40dd8d811e8a23bc08c81d3105a20c499d89350d2a27d435496171af509eea4e82758fce1f8c31082f30f7201546c383d504ea4f5c6918f4113a65e34621875b0e1a35ea13ac6f50dfa35ec3868c4284e74f5c69142658fc61f9c2e48047293a2df2125d79516f9092633487150905091e3c18662847b1c8c342876a846f510c3bb87c2842f07542fa85f3042d017e2c0805e840b5b8c5bf41ef91f24d044a841e38c063b9a0e4c5f10ede1ea43de87bb0391076e22c80f7003d072618e83d109da5c742ce84ed2d5506c6083834683270bdc1324019856a00620a6d675294e05320a4c1770f3630e208ec5390d490416082811c827b040c4f4411d8d4637f204cc1e31d9101fe02586d880a711b42cb404b8096014c307813c80a7014c177809880a7014c0258239047633dc08e8ab1025e0fb4107807e823b1a8477d801e80a7012c08e8cf700a60a641f6411d86720fb2029c7d9009608fc029811d0fca1f8c9818f4102a605740f78d5c823b065498181b680a7012c0298209027901fe1c7807e80a708fc02587d9023a5b8cbd3805302920c140a7c64d07d90526b7187d9009608fc6428f430292345c10791e28293012c2f0813d95ce01fa08ec03926063d0205fc2ef0f49012e1e4804a80ff001c55a846480970fa49d5823f009600e43ec8f4080971f641f483b7047e064c1e083c9078e273c025811d00a5012e02583c70476001c11f89cf001238541e483e903261f6411c80bf20f2422c76c90730d86054c16a835120ca01fc83640bf809608fc4e7800907920fa40c987d9017e46e48d2835302a502fe02583c70476001c11f89cf001238541e483c107d2064c3ec823903aa04f48e58f250d8602fc16a820722ce0d04796413d8a3e04f479d86c302a60b541aa9177233601fe12482a70929012e11f89cf00120f241e083e903261f64025811d00fe050e2db8d510b8e1724a328c7c827b0d4c0aa8fe880ff012c08e820702f60f1c11d8007047e273c0048e1507920f041f481930fb20edc28f8239044a0754316815d0d86054c15c88f1111a20bc0e68119017e04bc642813d0d5e01fc83782f920d104f699383471d2e0aac694412f861608dc5c640bf817e3d0a08ec207047e273c00483c707920f041f481930fb2) (ReplayFast.packedGroup 6 0xc741e8805506fa0aec9f9837f074217c40f789390406117c0bf80bd06de2fc401c4055a93a0ddc07487b3115248e499f83790bc2085415c80bd040605ecb4d83a0802701541be851f283e00e494387b3037a004c45483bb0301015602a941f0071015602a81bc80e7072c0de81d5010a07fc9438205008e0ddc1e980390bd2519c23c81f70d521adc1bc83710f5a24fc49d933b247e246cb29841b076e01cc44a80c328dd07560ea81ff939e18220eac1cb007206f402a837d0726075423c41f7962256ec177826c83ab147c0238915060d072e2c08310837b06f401c81cb0b0206f401c81cb03aa0c3c11641d5837a136401c41cb968606f401c83730fc2507c5a341bd83962d0c0de9287168d072e3f38372837b1f8c1b9418f961a0de42df827282ff223441a92e71112230c4e895670c7205fa0c1c3fd0b6105fe09685eb03fd03fe0ea8b9d01fe321a09eccf70db104a65ab81290db25c6c1e7412983060654a0f8129030606545e3813d1a8904a60c18195070a04a41df974d183d04a60c18195070a04a4112818f02fe5d4c695417f978e0ab466a817d070a170c94188d7037a3512094c12902fe2f1c0de8d4518ca0f840c1819526325d342438c1f1ef64baa0bfcbc7037a351463283e1030606541c282ed09b217ec69585c302fe1ccc4158929039e07344fa809b023234ec02d858a837b060ca0f819483070e1431087e31a8a05a691c81558012072a094d457178e33540c18155025235143d9819502d2307c15e86c7090e06f4a4e8ca4837b0e141de83d10452207c6954169825235141c2801b1a56184491481691949060e5e38cd5025235143d98385077a17849148ca512f64cf449a8155032a172413789f508da34ec6058c1f02d32604281848682ab2f1c66a8129283e3512094c3850f961f8c0ca8129027b49d410b4129870a1f8c0ca83d9077a4f5c243822924ea34aa086c325064601941fd82dc8127170c64b40878e0e0af4add87cd0ec501ce0698aad0d6e2e32030c061012612ea030c0d5060a1bbc25d4001800201cc0b6806104861632030c08705ea01843fd879b07d9021e23c8061800203dc8a44001810e160404386570a22196c030849f000208fc28286512a6a16b4086836509022d44348836e821b021c328923880c3021c32d8725262e0184a6782351879021e043816d289a573c02c40878e92141472e816d010e016400395cf08ae588417a80ad1559021e000816d06fa016400195ce80b30ca42cf40358afe0cb2000c00107da3c0c1964001800208fc28780010782001c0b680350682397419e850500b2082404393f90b0a069417a8507021a5d3c934410daed2141c05682b3171a0a3a043c16d0b3d01660008007006a088c0049287067a00040038035044600241e083c7002a05b402c808727ae001ca67810d01d6000c0978759073a0ce450f82fe81d71f8c17780032b620c2462f80a317f1021e11185050b6612aca9a40599aae4f5c1d4403580023974282820f0416081c2e2850f0a22005400285af078e0e9c70a88271d06141c98a4001867a14140b680c304da59d404086210ca20b6c2d7800100b21f24288857f0b02021c00f83ad052248e4028808321a643cc865904921da0a240aa80eb006a0a02041c1d10b8605a202cd6750002030c328850501020b6c2d780590526133c1d6405980020204061865105b609b472e833d00b2434c87990cb20923e1407590e702aa0d4c17d81f71bee34d4861878f05b243fa02cc5050b5e0ad41d685110b02127c6fc923900a1000604080c30ca20b6c19e80051e6200048eb8fc7238643ec02c921080030204061865105b60014798826d067a000455182d90e49000604080c30ca20b6c0028f31067a00047b8904720ee41c402cc0830899000604080c30ca20b6c0028f310a0a16bc310826d067a01647c190d1195643c486480dd06a6055416c82a10002111487e4059825247447d491a301d6595c041881107ce22fc02c84c882531f541a9813d104a224c0948e7b030606f45d2408788c6127c043961c846b0f1ca67406b8b3201aa0bbcbad07161f845d440e788b605dc00f408b8116001c1f983f109de0cf428b408b8116012c82d408b882a379c84b851f03aa089480286430e0606543c8907701ce08d441e883f119a21ac2b68059088610fc849908d20e20c64168808b1dae0b5c16a90810676418a073c0e720e110566f382c28827362c4dc8ec4881f134c4a990da881b5b8cbd841d1adc607420afd6e302bd101eb718f4088075b8cbe043ffadc65e9a09bd6e3026d0576b71815c82cb5b8c0b240afadc602ba035d6e300d50ff6b718cae87f35b8c35340a1adc602821fbd6e31ca90566b71815886eb5b8c1ba43efadc631f21f2d6e31ea50f76b718d8682a75b8c0a943dbadc635421c3d6e3070d0f3eb718852879b5b8c361413fadc604fa1e4d6e31ddd0f0eb719724836f5b8c0db43afadc62ffa1d6d6e317710eaeb71884c87535b8c5554017adc6005a119d6e304650e9eb71884a87475b8cbba43a1adc65a9a1ced6e318dd0e6eb718bc8872b5b8c5cf438badc62eaa1c4d6e316f50e16b718d4287035b8c5f5437fadc62d821bcd6e316290ddeb718b3686e75b8c5a24371adc62dda1b7d6e3169d0daeb718bd086d35b8c6964367adc635b21b1d6e317dd)))) (q (q (ReplayFast.packedGroup 6 0x1964077808121ee43cc86580fb21a5047e81b8ec905aa40e208ad41f061e0142084c00b12d5032e87090c521c603ec86640b180d61d540588067001502c603587550b3625ac28780b1081e2b54491864101e212b428983fd07d605bc0d0870b067e0704317912b220e44d455e897e8163166c6ce83fd09ea1c4c05884ca80d726ec1db896b0daa166c1f683b7067e0e4c1c1945b05e204dca0f815900d60ffc1ef80cb04fe1f8417b40fb888625ac31082a10f222342019c2a101de03541798033150503d693a896a8137049c249809a81d703bc535952481cf03bc10580d5004a008407d8327285d03661f98a032756016206bd139139e05aca4740c58012057a061c7e10e5d02d69ee80ad855a004a043c1e1010d025e02c804b016605d42bc89770489016601a8097002500d69eb8035000202b411d8007016600540ba971b016a44e406b96f900b20304001974f22aa586c1d38109018501660568001047602d4003913901ae5be401a86df0166005428081d7034a49943da846d04ba296c0bd820703220b3c2db80010476001c89c80d72df25c6c01a86df016605d411283ed076e01642cb80c50e3e000c12a86f30eb203643ac8339027e353417f40d9844a03ac3f181cf17f2227c41640b5815a08ec00080b30952189422981970a02075c9328613040e02d206bc03502ea066c062890f054e2a4a062d179068d02b606281750166091407780ad0616045427880e70c22025c3848ad702d603cc06b94a3000200d41f6867d110a1c942008507066a168c001804501365a84559831710d2219440b88070186047c357822f2a060e6476440c381ea3142056c0b3022a13c4073846d0e122b5c0ba824501de50f498494a3000200d40618287051a094405640c38186552425e8131057e4a6c21680d8822b02cc38489e501cd03d63f1835e81cf02cc3848175048a528c077846a818b02cc02387088167194432d95350aea1c942bf85fd0d7603d204bc0010dbe00d604b82430069025e0ba809701ee115c00f83970166025c22b804b095102ce0c48096815f0d5c1a487e506cd025e04b8724813707e44d740978562039c3cd8977029100760bf8362801b0b54552400ba8ee507c00e800b2e960fe2005c00b003a136467d80ae80171364074822500161d6c156801d03a25d3404b83bb0dfa1aa4a9a800d0b6e0bb43e08931126623d4417966b0cee0954202809b023204540e7817b00a202cc062411581464c5c154409ba9aa074c154809b04e10036121824100161d6c33982ad003a5d340bb8383001a067475781150bae23bc33889f1025e5e6a006c38301d2025caf5822503a20eec0c380512802170c864882f21a2001400681ce82ef03a40e8809705720eec37e8177031657ac0c380510b865cfc478418b81d208940e8809705720eec0bd819d2c4a23c4b6f888d055220bc2e5922e803b0c3c1f9879b003902be057822c80175d340ea839526320c3417e817f06c60604a2b83a3001621541c180e903160d641f98eb50e2a090412181cb060a068c0e4911106d60bb4a0541d585fa05fc1b1818107021d7c38c82ad06b603a41fb81d524c20dac26c85fb039107562f084d9039354d498c830d03464e3c1b540af855a072400580af07e20fcc1e583c7067a03a41e2858b263259e20e8c411176d07262c081cb0e4a1c8c38081c9019a315498d889483971c94391824305b2255a0e4c22d1e060cb41f9418b830205fc26c83dc8303062c1c9835b02fe0d8c023838b07a607241f683b70af20e6c0c083950396248c2f480c305fa594c99e89430f5a19f41ac40c387e6030c95e93d4839716040e44181873605fc1b1876924964cf44a181810a5907261c983ed039205fc1b1948f07820e2c1e9835a83930724a47838a839305fc1b1947506b21c541a683930f4a1aa49d5839b03921eb449f893b267648fcb6a890705a60e8c18e80e90e5a5ccc1b5873105f907261cd817f06c606062f481d124ea248a0bfd287283e055691c815501d103d632b8001032e4d2c25d4087894e454c3229220810b1c9407a87228027004c304405587be0ffa009c0552e9a05fc02a80130072101c17a8085010e245cb27417f80aa004c0238171880e5d3401c416587da00dc1f84055802601540b28039008e101a0b2c0550d56147c00980e905ca0594102805518fe2df43ab840326322d44960817e82434c645a840558026059410281bd16720154203803902420604074412180260594102805516fa1d5c2038039037a2ce458b8171047e004c0909319275e031c1c783f5045a1c94a9980e682e308fc18e8205062a16dc1ae4055837a05940098b3902e201541028181839205fe93a8b6282e306f40b2801316720c7458b82b90806081401c802300e60df43b995e116e61d6c0b8817f1d6d05c6119817082ff0f4410a80d301d1059600981bd02fe00e43f185e9080e0de403980470ee605941b883d30f5a24ec91f839315c2594a0bfc013037a06041bc82b924ea0dfc26c817f0142136427685ef0e464c64379870106de077422f86670396236c9d6859d0b6e19bc07441cb88be092424683710d360df20bfc17f0e49060693a87e1037a4f5c26c87230e4a1c040bf8b1316be2d345b783bb129d05fe039830f0f2e08b202ac30f0cda03a2009d71b01d206f4009949d06ee) (q (ReplayFast.packedGroup 6 0x13401680b310be04c2048c0e729a20b1c03e4085805a0764026801f010a02443a7942e812300b404283c7009a0fa400f8755021e069c0488346810b0f1c02683e9003e1d540168241019254941a380270109026693a802c8123090c02d92a700c1007e04887b70f6a1ecc3a086e1009a00b4005801f1cf2381c0f6832f02fa37ac1f0811302ce1d64b8482790ab9007e04887b70f6a1ecc016800b003e0cbc0b5948100a1007e3db87b30e9a1d2c3a086ed009a00b40058dfb03f607f46e88dad02ce02cc6f98e01014a37d404c82a102c602b41a6836d06f6214443c8891003e31fc07586b301da102c3c98e08803f0d343da874b05e60f8c00f816a815b002ca668d7303f20d1c182857d25190296370838f0ab90266026800b1bf607ec6e881fd1b5a03bc0b3874d0e821b840168df50132108ca9294cd029a0d1c0138a6b06da09e412c83c728263054b2340999bf6002c1e8804d03fa36b46f982a1005a02cc700816306f6220c469874b0e82188428f8555096237fc221856c81231ecc3a587b7009a00b40058013037a00dc059801d012202646fd807b07aa007c1be40998f6e06f43da800b03ea06147398e5b0f222d7a048c7b7037a1ed43d9800b1cf2381c031c3d9065d01360058c6b0016122c026875503050136031804d005a076498e4063809a370c016404d805a013432f804d0b362014009832100c6242413e94d10f0210040cb83b480c701342cd880500c6004c931800b1c62063c04c8ac705ae0f042074063805a16c42568660809b166c01685cf030600b40ec82130a8e002c71b83751d8a02b2016c04d00160514245937f014a075c084811d00c6013405e802d0eaa166c762897109de4e943318555092e043404884b4828b04743ef40a5821200b405e804d0eaa002c052880482130ab401680bd00c601343aa937f00723e8c009803903ae13bc084411d80c60ab4026802d26fe002c245859b023a051401c801327ba01ec2068622828b00b4026800b0916166c08e87450e8e018c15680bd0eaa4dfc402873b03ae123c209804527ba4a5440c411d855a013405e802d0eaa4dfc3c1877d002625c47624063855a013405e802d0eaa4dfc005811d002638dc4b8806282131464247899a80c70294762404d817a50f498481671482013403192ff028a043c7c34063809a02f4016937f012e0fa4020838d261250f45208755063614640eb84970e45013605e8167005a01343a284ef0f85013605e802d009a0d843a78040809b4dfc05e802d02ce0424a1e93091482051c02680630eaa002c0a58145004e043ca95828b0616064c1be81f91f11051e026875512e2047435284c1286e14640a2854b03ae0084086404da93a0132016d37f0e962b7c0a3800b0f661edc9bf815b1c42381c4f0822b0059056e56f87b326fe002c4c284d10023075c1d58010817b4dfc0c180bd0e962b7c0a3d4a304da048c28c8517091e075a05ec183055a4dfc0058097003202f44b5859b028e056c391870503ae0eac100415b80261034a1b41478016060c00c859b12d6025c156937f247212c42ab801312e210344ec40dd8f6e002c96d94d10dca060c4338018808f09341f683c72bea011c009834713b207640424047849a0ed437280b3047a145a020c3f302ce5334a92824d00b20d3408880dd028e011c020414787e604260b387f281bb499c0844041849a059cb3a800b0336051c0d0815b0062068c02081f12372483406e82a10f224aec0ca85630251068e7e2849d29463f020a3c147049a432c86982a12cea3fb40ad8f85008200c406e94cd069a059c02c90f7294643cc221863b2575051e1268e0702ce051c0888361299906868138fed03e23d720cdcfab239607c486941978dde079c25d401985260062037c00b01de01bc0a580f71b6a01647b782ad053901f603e975d285d06460058dcd0b3624aa0c5d53515b5047608e890883130f1c98495bb01ee012209fc13f079a030c17c41879e96190c780418384d608740054181886627020bfd671282a10c20aac58b1e7e05540fd81e903be39fc6dd415585c6162a093c00b024e210a09dc8430015049e3a883f282371e5c3fd40e989b21972066c0431b5d02962cd848a80e749d4009860d007200b6203801d80261dd4039401b9c2e201417082e70495002e005801b005a011c1ee401b824e00b41ee839300062e84a2b8bb7014a0fb40938bd3003a0f1c4e780e9172625c400d40a5803a049c01683dd00062e84af08be30eb62eb4a2b8bb7063a0e4c491944d076e0f1c0748b930b922f6415c892924de0fcc1d280970cfa05ec3d28215014a4c8c38d92bd04ea0ca2052c0e90e46029410a8309272a1bbc46240a5896612b49eb8182805b4a1c0aa401f814a1e0c3598559084a10ac09d801f005a0b2408d401facfe09dc066801e803b0074005812682ef05dc2f985ef173105de5d085f118d105d6155839c81d7082c075409b83f2026a0b7c6990c3905ae3e5821682c316ec2e1803882b308fc0f1801282930d140ed402387ca008c0ae413f879a30d2098d51f0e7d049e3e5892307ba1f8c0c0411582c21ac4477410992e252740a540fb9dea40940d690e4816302c43aa833d12d603d43e48109022a25ac32c80ef0102049c09881fb208640ec82280fb207104c64b5865901de0204065412792d6) (ReplayFast.packedGroup 6 0x1d74168803d047638540128cf7079e025c0ae83b9069a0f9408a802303760464057802f07ae0d442b2803f008218ec8e091d5156e4262020c5e312260d0a01fc3510aca1c5c112817b040e00fc31385e3039a0d0c416942d289d00fe7e282fb238100be74b82eb0c5a158c2b28567005e027c14491b9270a472a007c03d070600340ce83f3001a109c1c18097261250f412692af0e8a1e0435a832b11de00fc380871f001e146201ec383007900961c18025007b03141f64025827a0654006819d0a0654c409f802501463d54061834e804b003418f8a0b048e54c40ce85032cf227c4b52838307e6025c0208253261250f416f84310d6a1c6c01280530b4e010c261403987de030c42b4031a632050200ec19f03ad004e1568031016a00740098073033a00342ff815e806302d40188039003a004c67b80a080731b3c018803901be0e2201cc031016a01b4102403180be0174018801307820592018c05f00620074061803100c2163c026403180c2017c031800b0be61f8c01c94810aea5d2c26c85ff1c7a08b43929535006212ec4d5931b0079018e031804b00be078c061406380d2017a030c05f00c200e493a9481020101863f1805f816a01840af82ad00be2de4b90801280bf017c5b1806302c216fc090406380c2057c0318b1700ce2dcc03086fd0cd22df43ab805f16c601ac1be8717056e136498c8eb516a2117c2ee89df126223ec12b9661037a1e8c59c406b80be515c026801280cf1c049cb806102bd018e030817080bf017c030c0df0039017e93a815e809b05642ff8032808f002c33c81e519d20fca021c303049e5e6a01fd4a707060f1c1a54037833a0132019c19d001900b61d780930601009636e801300160844757810709ca08642b480f90f56055200fc2a103d500662c882e8801b002c0198019009a00b40998243048202cc26c800d0cba1c9425d8753141a1424457400d809a00b40998033061e090c12080b3001a002c00f974b263213649cb865d0e4a12ec98d8a0d089e0ba435d85190162255c06a802502fe10c4a71829b078200fa019c02d009a00c4006801f00161d54a0f87c9006604cc04c832f02d613bc352942f014a043c0d381d9097500ce3e4802d283e007c3aa804d061e090c006800b006207d40f98f57007e01440d581ad2a523a947d683c7017500c6026803102ce007c3aa800d005a507c01b80330086166c07789d903b20ca493a8050808700cc01b802d283e01340188167003e1d54006800b034206bc02181f11f12484407981d901320ca40284043806e0034005801f00621d540d081af006600b4a0f8fc703b2026402f8050806700dc00f80310eaa0034026800b012200cc0d082cd058206acafa8eab03e23cea01bc02d283e00c4006804d001600fc0488036807f06f40c2927506fe2d8c3f0830f16bd00de018804d02ce00cc163837d03263ad4ad880f70db500ce96d807c8063002c01980310ac200b4a0f8043009a00dc0238019007e1b7a023c013055e01ea01fc02d283e0034026800b01ea1f2403181bc8067010c005800d003e00642cd8033005a00c40268621211646e408180e3006e472c1508791008e00fc07a87c9037a00740c28b5e808f203c0dc91fb24060fec25881168087002c006801f0032166c019804d036606ac75180b1007d00ce76c81ed1e7500c6026802d001602cc88e801f0eaa00c4016804d0166003400f800b04f6166c7e281f1241900c6016804d01660034005941f241a07c47e28091037a004c03d842707b239ea006c01f009a00b400580b30482090ca0f8099008e00642cd800d069a03741c182af04a6004c018953101060014ba580b1069500c6865904921ee0a2477690d302ae00bc07184472a96060487f400d803e002c02380190b3600b4a0f804d016600c43e4803321ce432c82490f71dda01ec12f815701c601ac86d83e90682434c31d800d217500ce018800b008e006404c802d283e0134059801f006602c432e80051ec6020a019c7c9283e02cc005803700f613640654031808e0264016941f009a02cc056803106ca155c98c974b05d21022018c0ad003e002c02380190b36013401680b30c42018401990e3207e3f9477291030086148c01881c301c6071486a800507d2076486682a51d1d00ce005804d008e007c00c859b015a0184042802d283e02cc0fd90451d923f240e281c3000a019c0ec83e9208640ec019879101a203fa056c04d2196007c00580470032166c77680e3005e00fc8248151005a02cc87b90e7015a27640e181d921b643cc1f4844321a618ec15080cc815b0134865801f0016011c00c859b1dda038c82490e7005a507c059803715ea434c31d82f306a634d2042c04d061e00b2030d6a103f640e2023c061003e1d5404c802d283e01341218241010a0e0ca53831f11de0f1c06b812f03760db4067874525621e0c0ba8027004205dc0234085809a007c3aa87c900c200b4a0f82410166002ca66942f0de2008408785ab034e1dfc04283e9078e0d1cafa928d0616033c0fc90e3218a42fc86690df1efa3b940b18295087202da042d42f004e507c00580e1006e550c18580cf03f20e1ca22875880c3007c3aa802d009a090c0598085029a529c070942f065a009c0878111034e029421481d92a860182042c04d005a02cc04280e8814b))) (q (ReplayFast.packedGroup 6 0xfa404b80be80070024002800307d2025ca0c8011000e0004007823f0482002c00682a30bfe0bb4a9a94cd18f2128c0138adb053e00fc3c8803a80233bcc004c00f002256d400d8009045a00743308699114604ea00ec00904b61b2c0064009802256d4004800480370044ada80052bfe1384004c009043e0032008c005000220141e0801103b2001a008c0050782001c000880504b61b1400640058036001400880030762000402580351902001a00dc01100060ec4a3780068023001400092750b8a012c0188e16800b0014a0f801e800b0014006800300420bb400d870100221bac2d0801c8043001400580030762000400780e5007a015409b401b800200143888003076250f400a8aba8023000c00d9397002210d200dc00d00360bb4251401b801a000c1d8802301390016006800b00060ec4000800f000a533c07995f50e0a0234131801b026e0ffc1ef803d05da126404093a50139006e0018005299e1c14afa808d04c6003c010942f01e656d41d8800b001e3c6469c809a800b00340008e1728de096a001c0052712000a002c0030002053c1c995b12bc203640554003800a000c372853d0051000e37686e50002001411e801b1d690006001800105da0034303850f000500a611f800c8003000c000800d0052003c6b9802b0a1e0994005402b8006000400685090052096c015800f055a0112015c2f50ee2143c3d0833302f100a6007800100061d2401492870a1e51b40374029855a001a000c001072600163e4800680031f24001850f000a00a400087c90006143c0918007139e05cc3d280f1018100a6000821e8047273c0034001800600049c4825a802b0e4c0034005817e001a001c0050006005403b8019809600d400c4015800a000c98c80f32e9a02ea002c00f002a35cc0058003000a5d34ada8842802b001434c9771000a18842ba86d8800b4f5c01480230056003c6fe802d0436000c002801500ae0f1c14288c72bfe02e44b38e351fa900b60118029006500ae00195b50046003c0148dfd1622001607c800d0436575cb348004805300a401587b7000d00ae015802901f2000c011810b000a086c092800f005a022c0828321000d00b6085800f0f920f6a002c00f000a56d4a1383da8057003407c802985ea0b0a011c7b300464bc416180f880474fccb8d800d13ca03e200fd28700450006025800100331f2400bc007072602fa001d6ed0006003400b801100320ea49f98e2f003e2fcc09580f8803f005c00c83a92bd6000c0b68f068033000c0078d730031005e00780031ae6005c0148018802f003c0018d73001a006400b86e10a7a00e200cc0270015005e001800d0bfe507c0078d730016006432986512a6a2b6c01f802d002e5d3401d800f1ae6007c3c8802a80773b540d99044805740ec0d98ed0803f3ad40078d7300160cf419f8333076601e402883df023e18a200cc003001a17fc0078d7300162fcc020803f003e08b46ec84e709d200640c8818d2e9e231200cc5ff007e003c00c812d0f22326c2e58354803f193c8ad40198bfe04a43c88dd90c9e062a001c04917e60d0401c800300865744af5816f0dc600ec015811b0e3d000e00c804901b6270c5f9833d12560d04007804d0782001c00181351bb2087c118804e8007058c00387910006007a027c03b0f0e270c150803917e6144408d89650e4a3d8425787ff1c463c5c6d4404d80922fcc19b80390032003c34c85c504360494082808a8093012c0248019001e37f4111404982de083402b8341007601243ba85790a29012619e8001017d00ae23895eb281600ac37187208033001407e816d01de082c10795d1075617142ba94072b42136400c40438d960eaa020c2cb035206fc764403f801e00b409684870b82172c1b4403d9dea03ec0da81c71fc9006e402801b104100e61628f76806738bc006402f801e00541134027800a3cc2012c2970019003ebd78cfb001e0f040129275047e00ca012c3c1012e523c003400f99f6025c007948f0011003e34c8cfb012e17fc32982ed048609041f483c70e4a016c00785952a4a23bc01385d6801f094c95791111ff5001e007802302a6001c005802f032a0f241e18045036e0ef44bd8757033a4cf449a80251932119c28185d3018a03e41f6953d2e6d00be9eb802302ba001c005800f02a600e44c0813f078e06241f840118f6a0042012c23328d1001e9eb80250046001c007816f005e025c130970d00e100be56f872507e6266c04383f107223c0c286858d06760cc4a958828804b008c00387251d6a003c0a9819507920f0c03f801502721d5c18e80f907e60fc4053838f078e0cf409f831512ba4c5c06396bf0626013c5424007800e0fcc1f8833d004a005447184dd06590096011800707e60e441c7839f07e20f1caff813f06620cec07c800f0072171c0518025030e36ac781858d015229ec1104025873e18d4316910b1b263bf40eb8f030b1a02a453d8142800f4f5c0128009004608ec00383c71c2a04fc0258059047201fc007803901460bac03880d3025d0096011804b00b201fc1e7815d0476001c01283ed065a112c14183b9053204fa012c23b02de137c0244023a47203e4004816902de1f6c11c8705262a1d1c0a48722801f52740079531027d003e01e800f0832003c1c18cfb000e094c13496270f02) (q (ReplayFast.packedGroup 3 0x4004819d000a001e93a8006800b4f5c1e3809707d20004004819d27e65a94757800f28da08dc3d2830f0d7e175ca7e8005068e0254047832b0612502c04d802f278e0982004c23f009600d400b400580023abcb52943d0332019413381b08007000c00a83f28007000c17692750d960ab401b40038d9600040018107055a02245d880250bfe011c1f84003855a000ca1c85c480070a5c000c0032e9a0002001c001000600640c440038002498c5888006800300240058003000200141878075100900169eb8003250e00140078393139e0fcc03782750489002e00182f50012003477995b5024d002600180052712) (ReplayFast.packedGroup 0 0x13055a000c002944d00020024003819c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36124 : (runProg 6 (evenMask 217) (s36124,get4 s36124 0) p36124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h64 h78 h88 h90 h95 h96 h103 h106 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36124 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7079,(R u1 Z4 1)⟩,⟨Z729,Z4248,(R Z7778 u95 95),Z729⟩,⟨(R u65 Z1700 65),Z5100,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,Z6276,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z180 1),Z3586,Z7253,(R u1 Z180 1)⟩,⟨Z956,Z4618,Z956,Z956⟩,⟨Z1942,Z5302,Z1942,Z1942⟩,⟨Z2599,Z6610,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z395 1),Z3791,Z7398,(R u1 Z395 1)⟩,⟨Z1155,(R Z4749 u78 78),Z1155,Z1155⟩,⟨(R u106 Z2163 106),Z5586,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6790,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z605,(R Z4042 u78 78),(R Z7574 u88 88),Z605⟩,⟨(R (R Z1420 u26 26) u32 32),Z4904,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u106 Z2280 106),Z5867,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3040 121),Z6927,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,(R Z7139 u95 95),(R u65 Z28 65)⟩,⟨(R Z756 u95 95),Z4362,Z7837,(R Z756 u95 95)⟩,⟨Z1789,Z5163,Z1789,Z1789⟩,⟨Z2454,Z6340,Z2454,Z2454⟩⟩,⟨⟨Z243,Z3642,Z7294,Z243⟩,⟨(R u4 Z987 4),Z4648,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,Z5474,Z1973,Z1973⟩,⟨(R Z2660 u119 119),Z6718,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z3860,(R Z7431 u88 88),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4776 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,Z5705,Z2194,Z2194⟩,⟨(R u120 (R (R Z2908 u88 88) u119 119) 120),Z6834,(R u120 (R (R Z2908 u88 88) u119 119) 120),(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩⟩,⟨⟨(R Z650 u78 78),Z4096,(R (R Z7634 u88 88) u95 95),(R Z650 u78 78)⟩,⟨Z1470,Z4936,Z1470,Z1470⟩,⟨Z2323,Z6006,Z2323,Z2323⟩,⟨(R (R Z3101 u122 122) u128 128),(R Z6976 u88 88),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z7181,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z803 96),Z4414,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1834 4),Z5190,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2472,Z6432,Z2472,Z2472⟩⟩,⟨⟨(R Z303 u39 39),Z3718,Z7328,(R Z303 u39 39)⟩,⟨(R u117 Z1058 117),Z4681,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u103 Z2028 103) u119 119),Z5506,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u120 Z2704 120),Z6743,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z535,Z3885,(R Z7458 u95 95),Z535⟩,⟨(R u90 Z1331 90),(R Z4821 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u121 Z2935 121),Z6860,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,Z4161,(R Z7679 u88 88),Z668⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5001,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2357,Z6088,Z2357,Z2357⟩,⟨Z3183,Z7024,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,(R Z7206 u95 95),(R u68 Z161 68)⟩,⟨(R u90 Z901 90),Z4502,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1893 u39 39),Z5277,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2504 u128 128),Z6520,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3743,(R Z7364 u95 95),(R u4 Z345 4)⟩,⟨Z1108,Z4722,Z1108,Z1108⟩,⟨(R u120 Z2070 120),Z5564,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2739 117),Z6768,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4004 u78 78),(R Z7513 u95 95),(R u4 Z564 4)⟩,⟨Z1370,(R Z4881 u78 78),Z1370,Z1370⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z6902,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z711,Z4198,(R Z7737 u95 95),Z711⟩,⟨Z1573,Z5045,Z1573,Z1573⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z7057,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z7098 u95 95),(R u1 Z12 1)⟩,⟨Z735,Z4321,(R Z7784 u95 95),Z735⟩,⟨(R Z1734 u42 42),Z5109,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2437,Z6288,Z2437,Z2437⟩⟩,⟨⟨(R u65 Z206 65),Z3593,(R Z7261 u95 95),(R u65 Z206 65)⟩,⟨Z966,Z4625,Z966,Z966⟩,⟨Z1950,Z5312,Z1950,Z1950⟩,⟨(R Z2608 u122 122),Z6638,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R Z7402 u95 95),(R u65 Z421 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z4754 u78 78),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u106 Z2169 106),Z5679,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u117 Z2784 117),Z6799,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z625,Z4052,Z7584,Z625⟩,⟨(R u96 Z1426 96),Z4913,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨(R u64 Z3064 64),(R Z6934 u88 88),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,Z7148,(R u65 Z32 65)⟩,⟨Z760,Z4373,Z760,Z760⟩,⟨Z1799,Z5169,Z1799,Z1799⟩,⟨Z2458,Z6370,Z2458,Z2458⟩⟩,⟨⟨Z251,Z3651,(R Z7298 u95 95),Z251⟩,⟨(R u68 Z1004 68),Z4656,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2004 103),Z5480,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2666,Z6727,Z2666,Z2666⟩⟩,⟨⟨Z500,Z3873,(R Z7444 u95 95),Z500⟩,⟨(R u121 Z1276 121),(R Z4781 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z5790,Z2204,Z2204⟩,⟨(R u57 Z2914 57),(R Z6839 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z656,Z4112,(R (R Z7643 u88 88) u95 95),Z656⟩,⟨Z1479,Z4963,Z1479,Z1479⟩,⟨Z2334,Z6018,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6988,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,Z7185,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z840 65),Z4418,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5215,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2481,(R Z6462 u88 88),Z2481,Z2481⟩⟩,⟨⟨Z315,Z3725,(R Z7339 u88 88),Z315⟩,⟨(R u117 Z1065 117),Z4688,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5527,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2716,Z6748,Z2716,Z2716⟩⟩,⟨⟨Z543,Z3950,Z7475,Z543⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z4841 u78 78),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2228,Z5817,Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z6874,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z672,Z4167,(R Z7701 u95 95),Z672⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5027,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2364,Z6130,Z2364,Z2364⟩,⟨(R Z3208 u128 128),Z7037,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,(R Z7218 u95 95),(R u68 Z165 68)⟩,⟨Z917,Z4508,Z917,Z917⟩,⟨(R u117 Z1907 117),Z5284,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6556,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3759,(R Z7368 u95 95),(R u4 Z352 4)⟩,⟨(R Z1124 u88 88),Z4727,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u120 Z2076 120),Z5569,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2748 117),Z6774,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4020 u78 78),(R Z7522 u95 95),(R u68 Z580 68)⟩,⟨Z1387,(R Z4886 u78 78),Z1387,Z1387⟩,⟨Z2250,Z5842,Z2250,Z2250⟩,⟨(R u57 Z3012 57),(R Z6908 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z715,Z4222,Z7751,Z715⟩,⟨(R u96 Z1644 96),Z5050,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2407,Z6222,Z2407,Z2407⟩,⟨Z3331,Z7063,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R Z7114 u88 88),(R u65 Z20 65)⟩,⟨Z742,Z4338,(R Z7791 u95 95),Z742⟩,⟨(R u106 Z1746 106),Z5114,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u103 Z2441 103),Z6312,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3606,Z7275,(R u65 Z213 65)⟩,⟨Z970,Z4637,Z970,Z970⟩,⟨Z1963,Z5428,Z1963,Z1963⟩,⟨Z2623,Z6676,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R Z7414 u95 95),(R u65 Z428 65)⟩,⟨Z1185,(R Z4762 u78 78),Z1185,Z1185⟩,⟨(R u106 Z2177 106),Z5686,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2788 117),Z6814,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z640,Z4064,Z7594,Z640⟩,⟨(R u96 (R u90 Z1432 90) 96),Z4919,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2299,Z5970,Z2299,Z2299⟩,⟨(R u64 Z3071 64),Z6942,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3458,Z7164,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z781 u32 32),Z4396,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1815,Z5175,Z1815,Z1815⟩,⟨(R u64 Z2462 64),(R Z6404 u88 88),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z270,Z3675,Z7304,Z270⟩,⟨(R u68 Z1016 68),Z4666,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2010 103),Z5487,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2693 120),Z6733,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z515,Z3877,Z7449,Z515⟩,⟨(R u90 Z1315 90),(R Z4805 u78 78),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2214,Z5796,Z2214,Z2214⟩,⟨(R u57 Z2920 57),Z6845,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z660,Z4119,(R (R Z7653 u88 88) u95 95),Z660⟩,⟨(R Z1497 u95 95),Z4974,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2345,Z6050,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6998,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3506,Z7192,(R u4 Z152 4)⟩,⟨(R u65 Z851 65),Z4484,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z5221,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2487,(R Z6478 u88 88),Z2487,Z2487⟩⟩,⟨⟨(R u103 Z323 103),Z3730,Z7349,(R u103 Z323 103)⟩,⟨Z1076,Z4697,Z1076,Z1076⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5552,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u53 Z2725 53),Z6753,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3982 u78 78),Z7481,(R u4 Z548 4)⟩,⟨Z1346,(R Z4848 u78 78),Z1346,Z1346⟩,⟨Z2234,Z5822,Z2234,Z2234⟩,⟨(R u121 Z2943 121),Z6879,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z677,Z4178,Z7719,Z677⟩,⟨Z1565,Z5034,Z1565,Z1565⟩,⟨Z2376,Z6172,Z2376,Z2376⟩,⟨(R u64 Z3219 64),(R Z7044 u95 95),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3575,(R Z7234 u88 88),(R u68 Z169 68)⟩,⟨Z938,Z4596,Z938,Z938⟩,⟨(R u117 Z1914 117),Z5291,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6580 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3776,Z7384,(R u68 Z367 68)⟩,⟨(R Z1128 u88 88),Z4732,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5574,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6780,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4025 u78 78),(R Z7533 u95 95),(R u68 Z587 68)⟩,⟨Z1391,(R Z4892 u78 78),Z1391,Z1391⟩,⟨Z2267,Z5850,Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z6913,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z719,Z4229,Z7759,Z719⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z5058,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2414,(R Z6246 u88 88),Z2414,Z2414⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7125,(R u65 Z24 65)⟩,⟨(R Z752 u95 95),Z4346,Z7805,(R Z752 u95 95)⟩,⟨Z1761,Z5157,Z1761,Z1761⟩,⟨(R u103 Z2445 103),Z6322,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨Z225,Z3633,Z7284,Z225⟩,⟨(R u4 Z980 4),Z4642,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z5447,Z1968,Z1968⟩,⟨Z2647,Z6714,Z2647,Z2647⟩⟩,⟨⟨Z440,Z3839,(R Z7424 u88 88),Z440⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4769 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5696,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u53 Z2821 53),(R Z6824 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z646 u78 78),Z4088,(R Z7601 u95 95),(R Z646 u78 78)⟩,⟨(R u96 Z1439 96),Z4928,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2319,Z5990,Z2319,Z2319⟩,⟨Z3087,Z6967,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3469,(R Z7176 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z790 96),Z4402,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1827 4),Z5181,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2467,(R Z6414 u95 95),Z2467,Z2467⟩⟩,⟨⟨(R Z279 u78 78),Z3691,Z7316,(R Z279 u78 78)⟩,⟨(R u53 Z1032 53),Z4672,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2021 103),Z5493,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2698 120),Z6737,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z526,Z3881,(R Z7454 u95 95),Z526⟩,⟨(R u90 Z1322 90),(R Z4812 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2219,Z5801,Z2219,Z2219⟩,⟨(R u57 Z2926 57),(R Z6852 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z664,Z4134,(R (R Z7657 u88 88) u95 95),Z664⟩,⟨Z1508,Z4994,Z1508,Z1508⟩,⟨Z2350,(R Z6068 u95 95),Z2350,Z2350⟩,⟨Z3158,(R Z7005 u95 95),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,Z7197,(R u4 Z157 4)⟩,⟨Z887,Z4489,Z887,Z887⟩,⟨(R u68 Z1863 68),Z5233,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2495,(R Z6498 u95 95),Z2495,Z2495⟩⟩,⟨⟨(R u4 Z335 4),Z3737,Z7358,(R u4 Z335 4)⟩,⟨Z1093,Z4704,Z1093,Z1093⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5558,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u53 Z2732 53),Z6761,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3994 u78 78),(R (R Z7503 u88 88) u95 95),(R u4 Z557 4)⟩,⟨Z1363,(R Z4874 u78 78),Z1363,Z1363⟩,⟨Z2238,Z5830,Z2238,Z2238⟩,⟨(R u57 Z2948 57),Z6896,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z707,Z4185,Z7728,Z707⟩,⟨Z1569,Z5039,Z1569,Z1569⟩,⟨(R u106 Z2385 106),(R Z6186 u88 88),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7050,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3581,Z7245,(R u68 Z173 68)⟩,⟨Z948,Z4612,Z948,Z948⟩,⟨Z1929,Z5296,Z1929,Z1929⟩,⟨Z2582,(R Z6592 u95 95),Z2582,Z2582⟩⟩,⟨⟨(R Z384 u88 88),Z3784,Z7390,(R Z384 u88 88)⟩,⟨Z1135,(R Z4742 u78 78),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z5579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2760 53),(R Z6784 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,(R Z4032 u78 78),Z7561,Z595⟩,⟨Z1403,(R Z4897 u78 78),Z1403,Z1403⟩,⟨(R u106 Z2271 106),Z5856,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),(R Z6920 u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z723,Z4242,(R Z7772 u95 95),Z723⟩,⟨(R u1 Z1663 1),Z5072,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z6256,Z2428,Z2428⟩,⟨Z3357,(R Z7073 u95 95),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7080,(R u1 Z5 1)⟩,⟨Z731,Z4250,(R Z7779 u95 95),Z731⟩,⟨Z1706,Z5101,Z1706,Z1706⟩,⟨Z2434,Z6278,Z2434,Z2434⟩⟩,⟨⟨(R u1 Z186 1),Z3587,Z7254,(R u1 Z186 1)⟩,⟨Z958,Z4620,Z958,Z958⟩,⟨Z1946,Z5305,Z1946,Z1946⟩,⟨Z2602,Z6614,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),Z3792,(R Z7399 u88 88),(R u1 Z398 1)⟩,⟨Z1167,(R Z4750 u78 78),Z1167,Z1167⟩,⟨(R u106 Z2164 106),Z5673,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6791,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z609,(R Z4044 u78 78),(R Z7575 u88 88),Z609⟩,⟨(R u96 (R u90 Z1421 90) 96),Z4906,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u106 Z2281 106),Z5868,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3041 121),Z6928,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R Z7140 u95 95),(R u65 Z29 65)⟩,⟨(R Z757 u95 95),Z4364,Z7843,(R Z757 u95 95)⟩,⟨(R Z1790 u39 39),Z5164,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2455,Z6350,Z2455,Z2455⟩⟩,⟨⟨Z248,Z3644,(R Z7295 u88 88),Z248⟩,⟨(R u4 Z989 4),Z4650,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,Z5476,Z1974,Z1974⟩,⟨(R Z2661 u119 119),(R Z6719 u88 88),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z3861,(R Z7435 u95 95),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4777 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z5706,Z2196,Z2196⟩,⟨(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z6835,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨Z653,Z4097,(R Z7639 u88 88),Z653⟩,⟨Z1471,Z4952,Z1471,Z1471⟩,⟨Z2325,Z6010,Z2325,Z2325⟩,⟨(R Z3102 u122 122),(R Z6978 u88 88),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,Z7182,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z804 96),Z4415,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1836 4),Z5191,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2473 64),Z6434,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z304 u39 39),Z3719,Z7329,(R Z304 u39 39)⟩,⟨(R u117 Z1059 117),Z4682,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u103 Z2029 103) u119 119),Z5507,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u120 Z2705 120),Z6744,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z538,Z3886,(R Z7459 u95 95),Z538⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z4823 u78 78),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2224,Z5814,Z2224,Z2224⟩,⟨(R u121 Z2936 121),Z6865,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,Z4162,(R Z7682 u88 88),Z669⟩,⟨(R u96 Z1528 96),Z5021,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2358,Z6106,Z2358,Z2358⟩,⟨(R (R Z3205 u122 122) u128 128),Z7027,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3543,Z7211,(R u68 Z162 68)⟩,⟨(R u90 Z905 90),Z4504,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5278,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2505 u128 128),(R Z6534 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3750,(R Z7365 u95 95),(R u4 Z346 4)⟩,⟨Z1110,Z4724,Z1110,Z1110⟩,⟨Z2071,Z5565,Z2071,Z2071⟩,⟨(R u117 Z2740 117),Z6769,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4014 u78 78),Z7517,(R u4 Z566 4)⟩,⟨Z1375,(R Z4882 u78 78),Z1375,Z1375⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨(R u57 Z3003 57),Z6903,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z712,Z4200,(R Z7738 u95 95),Z712⟩,⟨(R Z1575 u32 32),Z5046,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2402,Z6206,Z2402,Z2402⟩,⟨(R u64 Z3267 64),Z7058,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,Z7103,(R u1 Z13 1)⟩,⟨Z736,Z4322,(R Z7787 u95 95),Z736⟩,⟨(R Z1738 u42 42),Z5110,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u103 Z2438 103),(R Z6302 u88 88),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3594,(R Z7262 u95 95),(R u65 Z207 65)⟩,⟨Z967,Z4626,Z967,Z967⟩,⟨Z1952,Z5423,Z1952,Z1952⟩,⟨Z2609,Z6646,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z422 65),Z3808,Z7407,(R u65 Z422 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z4756 u78 78),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u106 Z2171 106),Z5680,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2785 117),Z6801,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z637,Z4054,Z7586,Z637⟩,⟨(R u96 Z1427 96),Z4914,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2287,Z5962,Z2287,Z2287⟩,⟨(R u64 Z3065 64),Z6935,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3451,Z7154,(R u65 Z33 65)⟩,⟨Z762,Z4374,Z762,Z762⟩,⟨(R u103 Z1802 103),Z5170,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2459,Z6386,Z2459,Z2459⟩⟩,⟨⟨Z254,Z3670,Z7301,Z254⟩,⟨(R u68 Z1006 68),Z4662,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2005 103),Z5481,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2668,Z6728,Z2668,Z2668⟩⟩,⟨⟨Z503,Z3874,Z7445,Z503⟩,⟨(R u121 Z1277 121),(R Z4782 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5793,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z6842,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z657,Z4114,(R Z7648 u88 88),Z657⟩,⟨Z1481,Z4964,Z1481,Z1481⟩,⟨Z2336,Z6020,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6989,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,Z7189,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z843 65),Z4477,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5216,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2482,(R Z6466 u88 88),Z2482,Z2482⟩⟩,⟨⟨(R u103 Z316 103),Z3726,(R Z7340 u88 88),(R u103 Z316 103)⟩,⟨(R u117 Z1067 117),Z4689,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2056 u56 56),Z5529,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2721 53),Z6749,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z544,Z3966,Z7476,Z544⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z4842 u78 78),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2230,Z5818,Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z6875,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z673,Z4168,(R Z7702 u95 95),Z673⟩,⟨(R u96 Z1541 96),Z5028,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2368,Z6138,Z2368,Z2368⟩,⟨Z3211,Z7038,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3548,Z7223,(R u68 Z166 68)⟩,⟨Z922,Z4509,Z922,Z922⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5285,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6570 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3762,Z7373,(R u4 Z353 4)⟩,⟨(R Z1125 u88 88),Z4728,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2083,Z5570,Z2083,Z2083⟩,⟨(R u117 Z2749 117),Z6775,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4021 u78 78),Z7527,(R u68 Z581 68)⟩,⟨(R Z1388 u95 95),(R Z4887 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2263 u42 42),Z5844,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3013 57),Z6910,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,Z4224,Z7754,Z716⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5054,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2408,Z6224,Z2408,Z2408⟩,⟨Z3337,Z7064,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7115 u88 88),(R u65 Z21 65)⟩,⟨Z744,Z4342,(R Z7792 u95 95),Z744⟩,⟨(R u106 Z1749 106),Z5132,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2442 103),(R Z6314 u95 95),(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3611,Z7279,(R u65 Z214 65)⟩,⟨(R u4 Z973 4),Z4638,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,Z5429,Z1965,Z1965⟩,⟨Z2634,Z6692,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z430 65),Z3833,Z7419,(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R Z4765 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2180 106),Z5690,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u117 Z2789 117),Z6815,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z641,Z4066,(R Z7597 u95 95),Z641⟩,⟨(R u96 (R u90 Z1433 90) 96),Z4920,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2306,Z5972,Z2306,Z2306⟩,⟨Z3072,Z6943,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3462,Z7167,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z782 u32 32),Z4397,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1818,Z5176,Z1818,Z1818⟩,⟨Z2463,Z6406,Z2463,Z2463⟩⟩,⟨⟨(R Z275 u78 78),Z3677,Z7305,(R Z275 u78 78)⟩,⟨(R Z1018 u88 88),Z4667,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u103 Z2012 103),Z5488,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2694,Z6734,Z2694,Z2694⟩⟩,⟨⟨Z517,Z3878,Z7450,Z517⟩,⟨(R u90 Z1317 90),(R Z4806 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2215,Z5797,Z2215,Z2215⟩,⟨(R u57 Z2921 57),(R Z6848 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z661,Z4120,(R (R Z7654 u88 88) u95 95),Z661⟩,⟨Z1498,Z4976,Z1498,Z1498⟩,⟨Z2346,Z6052,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7001 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R Z7193 u95 95),(R u4 Z153 4)⟩,⟨(R u65 Z854 65),Z4485,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),Z5228,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2489,(R Z6480 u88 88),Z2489,Z2489⟩⟩,⟨⟨(R u103 Z327 103),Z3732,Z7350,(R u103 Z327 103)⟩,⟨Z1087,Z4698,Z1087,Z1087⟩,⟨(R u103 Z2060 103),Z5554,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2728 53),(R Z6755 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3984 u78 78),Z7483,(R u4 Z551 4)⟩,⟨Z1347,(R Z4868 u78 78),Z1347,Z1347⟩,⟨Z2235,Z5825,Z2235,Z2235⟩,⟨(R u121 Z2944 121),Z6886,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z678,Z4181,Z7723,Z678⟩,⟨Z1566,Z5035,Z1566,Z1566⟩,⟨(R u106 Z2379 106),Z6174,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3220 64),Z7046,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3577,(R Z7235 u88 88),(R u68 Z170 68)⟩,⟨Z940,Z4597,Z940,Z940⟩,⟨(R u117 Z1917 117),Z5292,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2560,(R Z6584 u95 95),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z371 68),Z3778,Z7385,(R u68 Z371 68)⟩,⟨Z1129,(R Z4734 u78 78),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5575,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2753,(R Z6781 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z589 68),(R Z4026 u78 78),(R Z7534 u95 95),(R u68 Z589 68)⟩,⟨(R Z1392 u95 95),(R Z4893 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2268 u42 42),Z5851,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z6914,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z720,Z4230,Z7760,Z720⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5059,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2417,(R Z6248 u88 88),Z2417,Z2417⟩,⟨Z3352,(R Z7070 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7128 u95 95),(R u65 Z25 65)⟩,⟨Z753,Z4352,Z7812,Z753⟩,⟨Z1765,Z5158,Z1765,Z1765⟩,⟨Z2446,Z6326,Z2446,Z2446⟩⟩,⟨⟨Z228,Z3637,Z7287,Z228⟩,⟨(R u4 Z982 4),Z4644,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,Z5451,Z1970,Z1970⟩,⟨Z2648,Z6715,Z2648,Z2648⟩⟩,⟨⟨(R Z462 u42 42),Z3840,(R (R Z7425 u88 88) u95 95),(R Z462 u42 42)⟩,⟨Z1235,(R Z4770 u78 78),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u122 122),Z5697,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u120 Z2897 120),(R Z6825 u88 88),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z647 u78 78),Z4089,(R Z7602 u95 95),(R Z647 u78 78)⟩,⟨Z1447,Z4930,Z1447,Z1447⟩,⟨Z2320,(R Z5994 u95 95),Z2320,Z2320⟩,⟨Z3098,Z6968,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3470,Z7177,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z792 96),Z4404,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1828 4),Z5182,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2468 64),(R Z6416 u95 95),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3692,Z7317,(R Z280 u78 78)⟩,⟨(R u53 Z1038 53),Z4673,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u103 Z2024 103) u119 119),Z5497,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u120 Z2699 120),Z6738,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z529,Z3882,(R Z7455 u95 95),Z529⟩,⟨(R u90 Z1325 90),(R Z4814 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,⟨(R u57 Z2927 57),(R Z6853 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z665,Z4141,(R (R Z7658 u88 88) u95 95),Z665⟩,⟨Z1509,Z4995,Z1509,Z1509⟩,⟨Z2351,Z6070,Z2351,Z2351⟩,⟨(R u64 Z3170 64),(R Z7006 u95 95),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3533,Z7198,(R u4 Z158 4)⟩,⟨(R Z888 u26 26),Z4490,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1864 68),Z5234,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2498,(R Z6500 u95 95),Z2498,Z2498⟩⟩,⟨⟨(R u4 Z339 4),Z3738,Z7359,(R u4 Z339 4)⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨(R u103 Z2065 103),Z5559,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2735 53),Z6764,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3996 u78 78),(R Z7508 u88 88),(R u4 Z560 4)⟩,⟨Z1364,(R Z4875 u78 78),Z1364,Z1364⟩,⟨Z2239,Z5831,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z6897,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,Z4186,(R Z7733 u95 95),Z708⟩,⟨Z1570,Z5040,Z1570,Z1570⟩,⟨(R u106 Z2386 106),Z6190,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R (R Z3259 u95 95) u119 119) u128 128),Z7053,(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R (R Z3259 u95 95) u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3582,(R Z7248 u95 95),(R u68 Z174 68)⟩,⟨Z950,Z4613,Z950,Z950⟩,⟨Z1935,Z5297,Z1935,Z1935⟩,⟨Z2583,(R Z6594 u95 95),Z2583,Z2583⟩⟩,⟨⟨Z387,Z3786,Z7392,Z387⟩,⟨Z1137,(R Z4743 u78 78),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z5580,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2761 53),Z6787,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,(R Z4038 u78 78),(R Z7567 u88 88),Z599⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4901 u78 78),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u106 Z2272 106),Z5861,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),Z6921,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z724,Z4244,(R Z7773 u95 95),Z724⟩,⟨(R u65 Z1689 65),Z5088,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2429 103),(R Z6260 u95 95),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3359,Z7076,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,Z7084,(R u1 Z7 1)⟩,⟨Z732,Z4252,(R Z7782 u95 95),Z732⟩,⟨Z1712,Z5107,Z1712,Z1712⟩,⟨(R u103 Z2435 103),Z6280,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u1 Z188 1),Z3589,(R Z7259 u95 95),(R u1 Z188 1)⟩,⟨Z961,Z4621,Z961,Z961⟩,⟨Z1948,Z5310,Z1948,Z1948⟩,⟨Z2605,Z6618,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z415 65),Z3801,Z7400,(R u65 Z415 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z4751 u78 78),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u106 Z2166 106),Z5677,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6797 u95 95),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z615,(R Z4046 u78 78),(R Z7576 u88 88),Z615⟩,⟨(R u90 Z1424 90),Z4907,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u106 Z2282 106),Z5872,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3050,Z6929,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,(R Z7141 u95 95),(R u65 Z30 65)⟩,⟨Z758,Z4366,Z7849,Z758⟩,⟨(R u103 Z1796 103),Z5165,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2456,(R Z6354 u88 88),Z2456,Z2456⟩⟩,⟨⟨Z249,Z3645,Z7296,Z249⟩,⟨(R u4 Z990 4),Z4652,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z5478,Z1975,Z1975⟩,⟨(R Z2662 u119 119),(R Z6722 u95 95),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z493,Z3866,Z7439,Z493⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4778 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,Z5707,Z2198,Z2198⟩,⟨(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z6836,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨Z654,Z4100,(R Z7640 u88 88),Z654⟩,⟨Z1472,Z4958,Z1472,Z1472⟩,⟨Z2328,Z6014,Z2328,Z2328⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z6979 u88 88),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,Z7183,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z806 u78 78),Z4416,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1837 4),Z5192,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 Z2474 64),(R Z6450 u88 88),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z306 u39 39),Z3722,(R (R Z7334 u88 88) u95 95),(R Z306 u39 39)⟩,⟨(R u117 Z1062 117),Z4685,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z5508,Z2030,Z2030⟩,⟨(R u120 Z2709 120),Z6745,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z540,Z3926,Z7464,Z540⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z4824 u78 78),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2225,Z5815,Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z6870,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4165,(R Z7688 u95 95),Z670⟩,⟨(R u96 Z1530 96),Z5022,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,Z6110,Z2362,Z2362⟩,⟨(R (R Z3206 u122 122) u128 128),Z7028,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3545,Z7212,(R u68 Z163 68)⟩,⟨(R u90 Z908 90),Z4505,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1903 117),Z5282,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2506 u128 128),Z6538,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3754,(R Z7366 u95 95),(R u4 Z347 4)⟩,⟨Z1119,Z4725,Z1119,Z1119⟩,⟨(R u120 Z2072 120),Z5566,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2741 117),(R Z6770 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4017 u78 78),Z7518,(R u68 Z574 68)⟩,⟨Z1377,(R Z4883 u78 78),Z1377,Z1377⟩,⟨Z2248,Z5840,Z2248,Z2248⟩,⟨(R u57 Z3010 57),(R Z6905 u88 88),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z713,Z4205,Z7745,Z713⟩,⟨(R Z1576 u32 32),Z5048,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2404,Z6218,Z2404,Z2404⟩,⟨(R u64 Z3270 64),(R Z7059 u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R (R Z7109 u88 88) u95 95),(R u1 Z15 1)⟩,⟨Z738,Z4334,(R Z7788 u95 95),Z738⟩,⟨(R u106 Z1740 106),Z5112,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2439,Z6306,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z208 65),Z3595,Z7268,(R u65 Z208 65)⟩,⟨Z968,Z4628,Z968,Z968⟩,⟨Z1954,Z5424,Z1954,Z1954⟩,⟨(R Z2610 u122 122),Z6662,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3809,Z7408,(R u65 Z424 65)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z4760 u78 78),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u106 Z2173 106),Z5684,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2786 117),Z6803,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z638,Z4056,(R Z7588 u95 95),Z638⟩,⟨Z1429,Z4915,Z1429,Z1429⟩,⟨Z2293,Z5966,Z2293,Z2293⟩,⟨(R u64 Z3069 64),(R Z6937 u95 95),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z7159,(R u65 Z34 65)⟩,⟨(R Z779 u32 32),Z4393,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u103 Z1803 103),Z5171,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u64 Z2460 64),Z6394,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z258,Z3671,Z7302,Z258⟩,⟨(R u68 Z1010 68),Z4664,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2007 103),Z5485,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2669,Z6731,Z2669,Z2669⟩⟩,⟨⟨Z512,Z3875,Z7447,Z512⟩,⟨(R u121 Z1279 121),(R Z4783 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5794,Z2210,Z2210⟩,⟨(R u57 Z2917 57),Z6843,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z658,Z4116,(R Z7649 u88 88),Z658⟩,⟨(R Z1495 u95 95),Z4965,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6992 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R Z7190 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z845 65),Z4480,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z5219,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2484,(R Z6470 u88 88),Z2484,Z2484⟩⟩,⟨⟨(R u103 Z317 103),Z3727,(R Z7344 u95 95),(R u103 Z317 103)⟩,⟨(R u117 Z1069 117),Z4690,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2057 103),Z5530,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2722 53),Z6750,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z545,(R Z3976 u78 78),Z7479,Z545⟩,⟨Z1341,(R Z4846 u78 78),Z1341,Z1341⟩,⟨Z2232,Z5820,Z2232,Z2232⟩,⟨(R u121 Z2941 121),Z6876,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,Z4169,(R Z7703 u95 95),Z675⟩,⟨(R u90 Z1544 90),Z5029,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2369 u42 42),Z6154,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u64 Z3216 64),Z7040,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3550,Z7224,(R u68 Z167 68)⟩,⟨Z924,Z4510,Z924,Z924⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5289,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6572 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3763,Z7374,(R u68 Z361 68)⟩,⟨(R Z1126 u88 88),Z4729,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u57 Z2095 57),Z5571,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2750 117),Z6776,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4022 u78 78),Z7528,(R u68 Z583 68)⟩,⟨(R Z1389 u95 95),(R Z4888 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2264 u42 42),Z5845,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3014 57),Z6911,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z717,Z4226,Z7755,Z717⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z5055,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2411,Z6234,Z2411,Z2411⟩,⟨Z3339,Z7065,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7119 u95 95),(R u65 Z22 65)⟩,⟨Z746,Z4344,(R Z7794 u95 95),Z746⟩,⟨(R u106 Z1752 106),Z5136,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2443,(R Z6316 u95 95),Z2443,Z2443⟩⟩,⟨⟨(R u65 Z218 65),Z3613,Z7280,(R u65 Z218 65)⟩,⟨(R u4 Z976 4),Z4640,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z5430,Z1966,Z1966⟩,⟨Z2635,Z6694,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z431 65),Z3835,Z7421,(R u65 Z431 65)⟩,⟨(R Z1205 u56 56),(R Z4766 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u106 Z2183 106) u122 122),Z5691,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u53 Z2817 53),(R (R Z6820 u88 88) u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z644,Z4073,(R Z7598 u95 95),Z644⟩,⟨(R u90 Z1436 90),Z4922,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2316,(R Z5982 u88 88),Z2316,Z2316⟩,⟨Z3076,Z6961,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3465,Z7173,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z783 u32 32),Z4398,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1822 4),Z5177,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 Z2464 64),Z6408,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3689,Z7309,(R Z276 u78 78)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨(R u103 Z2016 103),Z5491,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2696,Z6735,Z2696,Z2696⟩⟩,⟨⟨Z518,Z3879,Z7451,Z518⟩,⟨(R u90 Z1319 90),(R Z4810 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2216,Z5799,Z2216,Z2216⟩,⟨(R u57 Z2922 57),(R Z6850 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z662,Z4122,(R (R Z7655 u88 88) u95 95),Z662⟩,⟨(R Z1499 u95 95),Z4977,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2347,(R Z6054 u88 88),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7003 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3528,Z7195,(R u4 Z154 4)⟩,⟨Z864,Z4486,Z864,Z864⟩,⟨(R u68 Z1860 68),Z5229,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2491,(R Z6482 u88 88),Z2491,Z2491⟩⟩,⟨⟨Z328,Z3733,(R Z7353 u95 95),Z328⟩,⟨Z1088,Z4701,Z1088,Z1088⟩,⟨(R u103 Z2061 103),Z5556,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2729 53),Z6759,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3990 u78 78),Z7484,(R u4 Z554 4)⟩,⟨Z1349,(R Z4869 u78 78),Z1349,Z1349⟩,⟨Z2236,Z5826,Z2236,Z2236⟩,⟨(R (R u121 Z2945 121) u122 122),Z6888,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z705,Z4182,Z7724,Z705⟩,⟨Z1567,Z5036,Z1567,Z1567⟩,⟨(R u106 Z2380 106),Z6182,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3221 64),Z7048,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3578,(R Z7239 u95 95),(R u68 Z171 68)⟩,⟨Z944,Z4598,Z944,Z944⟩,⟨Z1924,Z5293,Z1924,Z1924⟩,⟨Z2576,(R Z6586 u95 95),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z373 68),Z3780,Z7388,(R u68 Z373 68)⟩,⟨Z1132,(R Z4736 u78 78),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5576,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2758 53),Z6782,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4029 u78 78),(R Z7535 u95 95),(R u68 Z590 68)⟩,⟨(R Z1393 u95 95),(R Z4895 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2269 106),Z5852,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),Z6917,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z721,Z4232,Z7763,Z721⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5066,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2420,Z6252,Z2420,Z2420⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,Z7133,(R u65 Z26 65)⟩,⟨(R Z754 u95 95),Z4358,Z7833,(R Z754 u95 95)⟩,⟨Z1779,Z5159,Z1779,Z1779⟩,⟨(R u103 Z2447 103),Z6334,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨Z236,Z3639,Z7288,Z236⟩,⟨(R u4 Z984 4),Z4645,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,Z5452,Z1971,Z1971⟩,⟨Z2649,Z6716,Z2649,Z2649⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z3841,(R Z7428 u88 88),(R (R Z464 u26 26) u42 42)⟩,⟨(R u57 Z1248 57),(R Z4772 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5700,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z6826 u88 88),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z648 u78 78),Z4092,(R Z7603 u95 95),(R Z648 u78 78)⟩,⟨Z1450,Z4934,Z1450,Z1450⟩,⟨Z2321,Z5998,Z2321,Z2321⟩,⟨(R (R Z3099 u122 122) u128 128),(R Z6972 u88 88),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3471,Z7178,(R u68 (R u65 Z65 65) 68)⟩,⟨Z793,Z4410,Z793,Z793⟩,⟨(R u4 Z1831 4),Z5185,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2470 64),Z6418,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z281,Z3694,(R Z7320 u88 88),Z281⟩,⟨(R u117 Z1053 117),Z4674,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u103 Z2026 103) u119 119),Z5498,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨Z2701,(R Z6739 u95 95),Z2701,Z2701⟩⟩,⟨⟨Z531,Z3883,(R Z7456 u95 95),Z531⟩,⟨(R u90 Z1326 90),(R Z4818 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨(R u57 Z2928 57),(R Z6854 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z666,Z4143,(R Z7674 u88 88),Z666⟩,⟨Z1510,Z4999,Z1510,Z1510⟩,⟨Z2352,Z6074,Z2352,Z2352⟩,⟨(R u64 Z3171 64),(R Z7007 u95 95),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3538,Z7199,(R u68 Z159 68)⟩,⟨(R u90 Z892 90),Z4493,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1871,Z5256,Z1871,Z1871⟩,⟨(R Z2501 u128 128),Z6502,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R Z7362 u95 95),(R u4 Z340 4)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5561,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u53 Z2736 53),Z6766,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4001 u78 78),(R Z7509 u88 88),(R u4 Z561 4)⟩,⟨Z1367,(R Z4876 u78 78),Z1367,Z1367⟩,⟨Z2240,Z5835,Z2240,Z2240⟩,⟨Z2999,Z6898,Z2999,Z2999⟩⟩,⟨⟨Z709,Z4188,(R Z7734 u95 95),Z709⟩,⟨Z1571,Z5041,Z1571,Z1571⟩,⟨(R u106 Z2391 106),(R Z6198 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R (R Z3261 u95 95) u119 119) u128 128),Z7055,(R (R (R Z3261 u95 95) u119 119) u128 128),(R (R (R Z3261 u95 95) u119 119) u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3583,Z7250,Z175⟩,⟨Z952,Z4614,Z952,Z952⟩,⟨Z1937,Z5300,Z1937,Z1937⟩,⟨Z2585,Z6602,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z389 1),Z3787,Z7393,(R u1 Z389 1)⟩,⟨Z1146,(R Z4744 u78 78),Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z5584,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2762 53),Z6788,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z602,(R Z4040 u78 78),(R Z7568 u88 88),Z602⟩,⟨(R (R Z1417 u26 26) u32 32),(R Z4902 u78 78),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2274,Z5862,Z2274,Z2274⟩,⟨(R u121 Z3038 121),(R Z6923 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z725,Z4245,(R Z7776 u95 95),Z725⟩,⟨(R u65 Z1692 65),Z5095,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,Z6262,Z2431,Z2431⟩,⟨Z3373,Z7077,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3382,Z7096,(R u1 Z9 1)⟩,⟨Z733,Z4314,(R Z7783 u95 95),Z733⟩,⟨Z1724,Z5108,Z1724,Z1724⟩,⟨(R u103 Z2436 103),Z6284,(R u103 Z2436 103),(R u103 Z2436 103)⟩⟩,⟨⟨(R u65 Z202 65),Z3591,(R Z7260 u95 95),(R u65 Z202 65)⟩,⟨Z964,Z4624,Z964,Z964⟩,⟨Z1949,Z5311,Z1949,Z1949⟩,⟨(R Z2607 u122 122),Z6622,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3803,Z7401,(R u65 Z418 65)⟩,⟨(R (R Z1178 u88 88) u119 119),(R Z4753 u78 78),(R (R Z1178 u88 88) u119 119),(R (R Z1178 u88 88) u119 119)⟩,⟨(R u106 Z2167 106),Z5678,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6798,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z621,(R Z4048 u78 78),(R Z7579 u95 95),Z621⟩,⟨(R u96 Z1425 96),Z4912,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2284 106),Z5954,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,Z6933,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,(R Z7142 u95 95),(R u65 Z31 65)⟩,⟨Z759,Z4368,Z759,Z759⟩,⟨(R u103 Z1797 103),Z5166,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u64 Z2457 64),Z6358,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z250,Z3647,Z7297,Z250⟩,⟨(R u68 Z999 68),Z4653,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,Z5479,Z1976,Z1976⟩,⟨(R Z2665 u119 119),Z6726,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z499,Z3868,Z7440,Z499⟩,⟨(R u121 Z1274 121),(R Z4779 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,Z5789,Z2200,Z2200⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6837,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨Z655,Z4104,(R Z7641 u88 88),Z655⟩,⟨Z1473,Z4959,Z1473,Z1473⟩,⟨Z2330,Z6016,Z2330,Z2330⟩,⟨Z3105,(R Z6983 u95 95),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,Z7184,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z814 1),Z4417,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z5208,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2476,(R (R Z6460 u88 88) u95 95),Z2476,Z2476⟩⟩,⟨⟨Z310,Z3724,(R Z7338 u88 88),Z310⟩,⟨(R u117 Z1064 117),Z4686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2052 u39 39),Z5525,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2710 120),Z6746,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z541,Z3942,Z7474,Z541⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4825 u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2226,Z5816,Z2226,Z2226⟩,⟨(R u121 Z2938 121),Z6871,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4166,Z7693,Z671⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5026,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2363,(R Z6122 u88 88),Z2363,Z2363⟩,⟨(R (R Z3207 u122 122) u128 128),Z7031,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3546,Z7216,(R u68 Z164 68)⟩,⟨Z913,Z4506,Z913,Z913⟩,⟨(R u117 Z1905 117),Z5283,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6553,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3756,(R Z7367 u95 95),(R u4 Z351 4)⟩,⟨Z1122,Z4726,Z1122,Z1122⟩,⟨(R u120 Z2073 120),Z5567,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2747 117),Z6773,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4018 u78 78),Z7519,(R u68 Z577 68)⟩,⟨Z1381,(R Z4884 u78 78),Z1381,Z1381⟩,⟨Z2249,Z5841,Z2249,Z2249⟩,⟨(R u57 Z3011 57),Z6906,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z714,Z4206,Z7749,Z714⟩,⟨(R Z1578 u32 32),Z5049,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2405,Z6220,Z2405,Z2405⟩,⟨(R u64 Z3276 64),Z7062,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R Z7113 u88 88),(R u1 Z16 1)⟩,⟨Z740,Z4337,(R Z7789 u95 95),Z740⟩,⟨(R u106 Z1743 106),Z5113,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2440,Z6310,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z212 65),Z3596,Z7269,(R u65 Z212 65)⟩,⟨Z969,Z4629,Z969,Z969⟩,⟨Z1961,Z5426,Z1961,Z1961⟩,⟨(R Z2611 u122 122),Z6666,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3823,Z7409,(R u65 Z427 65)⟩,⟨Z1183,(R Z4761 u78 78),Z1183,Z1183⟩,⟨(R u106 Z2175 106),Z5685,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u117 Z2787 117),(R Z6809 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z639,Z4062,Z7593,Z639⟩,⟨(R u96 (R u90 Z1431 90) 96),Z4918,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨(R u64 Z3070 64),Z6940,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3456,Z7163,(R u4 (R u1 Z36 1) 4)⟩,⟨Z780,Z4394,Z780,Z780⟩,⟨(R u103 Z1808 103),Z5172,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2461,(R Z6402 u88 88),Z2461,Z2461⟩⟩,⟨⟨Z264,Z3674,Z7303,Z264⟩,⟨(R u68 Z1012 68),Z4665,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2008 103),Z5486,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2674,Z6732,Z2674,Z2674⟩⟩,⟨⟨Z514,Z3876,Z7448,Z514⟩,⟨(R u121 Z1280 121),(R Z4799 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5795,Z2212,Z2212⟩,⟨(R u57 Z2918 57),Z6844,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z659,Z4118,(R (R Z7652 u88 88) u95 95),Z659⟩,⟨(R Z1496 u95 95),Z4972,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2344,Z6042,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6997,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,Z7191,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z849 65),Z4481,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5220,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2485,(R Z6474 u88 88),Z2485,Z2485⟩⟩,⟨⟨(R u103 Z322 103),Z3729,Z7348,(R u103 Z322 103)⟩,⟨Z1070,Z4692,Z1070,Z1070⟩,⟨(R u103 Z2058 103),Z5551,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2724 53),Z6751,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z546,(R Z3978 u78 78),Z7480,Z546⟩,⟨Z1344,(R Z4847 u78 78),Z1344,Z1344⟩,⟨Z2233,Z5821,Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z6878,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z676,Z4170,Z7708,Z676⟩,⟨Z1564,Z5033,Z1564,Z1564⟩,⟨(R u106 Z2375 106),Z6156,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u64 Z3218 64),Z7042,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3574,(R (R Z7229 u88 88) u95 95),(R u68 Z168 68)⟩,⟨Z935,Z4512,Z935,Z935⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5290,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6578 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3775,Z7379,(R u68 Z365 68)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5572,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2751 117),Z6777,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4024 u78 78),(R Z7531 u95 95),(R u68 Z586 68)⟩,⟨(R Z1390 u95 95),(R Z4891 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2265 u42 42),Z5846,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3015 57),Z6912,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z718,Z4228,Z7756,Z718⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5056,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2413,Z6236,Z2413,Z2413⟩,⟨Z3341,Z7066,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7124,(R u65 Z23 65)⟩,⟨Z749,Z4345,Z7799,Z749⟩,⟨(R u106 Z1755 106),Z5137,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u103 Z2444 103),Z6318,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u65 Z219 65),Z3620,Z7283,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),Z4641,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1967,Z5446,Z1967,Z1967⟩,⟨Z2639,Z6713,Z2639,Z2639⟩⟩,⟨⟨Z436,Z3837,(R Z7423 u88 88),Z436⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4767 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R u106 Z2185 106) u122 122),Z5692,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u53 Z2819 53),(R Z6823 u88 88),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,Z4076,(R Z7600 u95 95),Z645⟩,⟨(R u96 Z1438 96),Z4923,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2318,Z5986,Z2318,Z2318⟩,⟨Z3086,(R Z6962 u95 95),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,Z7174,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z784 u32 32),Z4400,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1825 4),Z5180,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2466 64),Z6410,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z277,Z3690,(R Z7311 u95 95),Z277⟩,⟨(R u53 Z1027 53),Z4670,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2018 103),Z5492,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u120 Z2697 120),(R Z6736 u88 88),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z525,Z3880,(R Z7453 u95 95),Z525⟩,⟨(R u90 Z1320 90),(R Z4811 u78 78),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2217,Z5800,Z2217,Z2217⟩,⟨(R u57 Z2925 57),(R Z6851 u95 95),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z663,Z4130,(R (R Z7656 u88 88) u95 95),Z663⟩,⟨Z1500,Z4978,Z1500,Z1500⟩,⟨Z2348,Z6058,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7004 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3530,Z7196,(R u4 Z156 4)⟩,⟨(R Z885 u26 26),Z4488,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1862 68),Z5232,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2493,Z6494,Z2493,Z2493⟩⟩,⟨⟨Z334,Z3735,Z7357,Z334⟩,⟨Z1090,Z4702,Z1090,Z1090⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5557,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u53 Z2731 53),Z6760,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3992 u78 78),Z7490,(R u4 Z555 4)⟩,⟨Z1358,(R Z4873 u78 78),Z1358,Z1358⟩,⟨Z2237,Z5827,Z2237,Z2237⟩,⟨(R u57 Z2947 57),(R Z6892 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,Z4184,Z7727,Z706⟩,⟨Z1568,Z5037,Z1568,Z1568⟩,⟨Z2382,Z6184,Z2382,Z2382⟩,⟨Z3237,Z7049,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3579,Z7244,(R u68 Z172 68)⟩,⟨Z945,Z4610,Z945,Z945⟩,⟨Z1925,Z5295,Z1925,Z1925⟩,⟨Z2581,(R Z6588 u95 95),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z378 68),Z3782,Z7389,(R u68 Z378 68)⟩,⟨Z1134,(R Z4737 u78 78),Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z5578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2759 53),Z6783,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4030 u78 78),(R Z7536 u95 95),(R u68 Z592 68)⟩,⟨Z1394,(R Z4896 u78 78),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z5855,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3029 121),Z6919,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z722,Z4236,Z7766,Z722⟩,⟨Z1659,Z5071,Z1659,Z1659⟩,⟨(R Z2423 u39 39),Z6254,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3355,Z7072,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3424,(R Z7137 u95 95),(R u65 Z27 65)⟩,⟨(R Z755 u95 95),Z4361,Z7834,(R Z755 u95 95)⟩,⟨(R Z1787 u39 39),Z5162,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2450,Z6336,Z2450,Z2450⟩⟩,⟨⟨Z242,Z3641,Z7290,Z242⟩,⟨(R u4 Z986 4),Z4646,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,Z5453,Z1972,Z1972⟩,⟨Z2659,Z6717,Z2659,Z2659⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z3854,(R Z7430 u88 88),(R (R Z466 u26 26) u42 42)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4775 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,Z5701,Z2189,Z2189⟩,⟨(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R Z6830 u95 95),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z4093,Z7627,(R Z649 u78 78)⟩,⟨Z1469,Z4935,Z1469,Z1469⟩,⟨Z2322,Z6002,Z2322,Z2322⟩,⟨(R (R Z3100 u122 122) u128 128),(R (R Z6973 u88 88) u95 95),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3472,(R Z7179 u95 95),Z88⟩,⟨(R u96 Z794 96),Z4413,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u4 Z1833 4),Z5186,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2471 64),Z6430,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z302,Z3696,(R Z7323 u95 95),Z302⟩,⟨(R u117 Z1056 117),Z4676,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u103 Z2027 103) u119 119),Z5501,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u120 Z2703 120),Z6742,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z532,Z3884,(R Z7457 u95 95),Z532⟩,⟨(R u90 Z1328 90),(R Z4819 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2222,Z5806,Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6859,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z667,Z4154,(R Z7678 u88 88),Z667⟩,⟨Z1520,Z5000,Z1520,Z1520⟩,⟨Z2356,Z6084,Z2356,Z2356⟩,⟨(R u64 Z3174 64),Z7023,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3539,Z7200,(R u68 Z160 68)⟩,⟨(R u90 Z895 90),Z4501,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1879 53),Z5257,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2503 u128 128),Z6518,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R Z7363 u95 95),(R u4 Z341 4)⟩,⟨Z1107,Z4721,Z1107,Z1107⟩,⟨(R u120 Z2068 120),Z5563,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2738 117),(R Z6767 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4002 u78 78),Z7512,(R u4 Z563 4)⟩,⟨Z1369,(R Z4880 u78 78),Z1369,Z1369⟩,⟨Z2241,Z5836,Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z6901,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z710,Z4194,(R Z7735 u95 95),Z710⟩,⟨Z1572,Z5044,Z1572,Z1572⟩,⟨(R Z2398 u78 78),(R Z6200 u95 95),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3263 u95 95) u119 119),(R Z7056 u88 88),(R (R Z3263 u95 95) u119 119),(R (R Z3263 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3585,Z7252,(R u1 Z176 1)⟩,⟨Z954,Z4616,Z954,Z954⟩,⟨Z1939,Z5301,Z1939,Z1939⟩,⟨Z2598,Z6606,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z392 1),Z3789,Z7395,(R u1 Z392 1)⟩,⟨Z1151,(R Z4748 u78 78),Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z5585,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2763 53),Z6789,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z603,(R Z4041 u78 78),(R (R Z7569 u88 88) u95 95),Z603⟩,⟨(R Z1419 u32 32),(R Z4903 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2279 106),Z5866,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3039 121),Z6926,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z728,Z4246,(R Z7777 u95 95),Z728⟩,⟨(R u65 Z1698 65),Z5096,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u103 Z2432 103),Z6272,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3375,Z7078,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36124 ok36124)
