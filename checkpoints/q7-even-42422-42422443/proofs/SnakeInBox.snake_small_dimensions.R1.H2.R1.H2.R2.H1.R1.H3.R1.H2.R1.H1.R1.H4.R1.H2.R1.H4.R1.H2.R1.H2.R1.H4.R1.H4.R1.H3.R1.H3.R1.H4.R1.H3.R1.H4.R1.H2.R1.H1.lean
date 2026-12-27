import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s38659 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7852466233) (lf 747680005542428694) (lf 90117)) (node (lf 55528357437477) (lf 1026919680013271092) (lf 55528357437477) (lf 55528357437477)) (node (lf 1144019871287689398) (lf 1135023666544410678) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 122610379350227) (lf 124805576097828) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1646761) (lf 3178785) (lf 6789140497428692369440) (lf 1646761)) (node (lf 837764100167843978) (lf 1035953267681312868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12027736542807803314182) (lf 1135024766727143488) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843875) (lf 1044959920871243838) (lf 843875) (lf 843875))) (node (node (lf 10134659219) (lf 3162439) (lf 7969822193439333613606) (lf 10134659219)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 1135032464785047638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 8560226075896518934540) (lf 811083) (lf 811083))) (node (node (lf 14698111123) (lf 3285391) (lf 1044949469739221052) (lf 14698111123)) (node (lf 4362543157) (lf 8486340042399976734772) (lf 4362543157) (lf 4362543157)) (node (lf 119311307530389) (lf 1022401787740766228) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919390896) (lf 6493929535256949604372) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1335431) (lf 139105000063196) (lf 936831191234347030) (lf 1335431)) (node (lf 8412526040113556504708) (lf 864793392096739386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575921) (lf 8043645209526441345082) (lf 4362575921) (lf 4362575921)) (node (lf 1810651) (lf 1022435873809694758) (lf 1810651) (lf 1810651))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 8560081971703559094304) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1144040758250029158) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 7896161338824648720460) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644037) (lf 990910671921840216) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10182981059645083369476) (lf 3391829) (lf 882802288551755824) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 9372026947921477763116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065127054) (lf 9371981942711529554020) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056363) (lf 7969669057857863204878) (lf 2056363) (lf 2056363))) (node (node (lf 14832279693) (lf 3219847) (lf 8191345269503022563398) (lf 14832279693)) (node (lf 1531963) (lf 9371864822732938641460) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1022405086409916438) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 8117306064141126238228) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1613957) (lf 925761) (lf 8560262110191096102934) (lf 1613957)) (node (lf 1035927981061849222) (lf 1144019867529101376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1597507) (lf 9371900854828492554298) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 855785090914435128) (lf 1826911) (lf 1826911))) (node (node (lf 3154255887) (lf 3473717) (lf 8560145022098342395936) (lf 3154255887)) (node (lf 35737416622125) (lf 7527082324569524437036) (lf 35737416622125) (lf 35737416622125)) (node (lf 15638143177) (lf 1135032464113958988) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 7010438364923710062604) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 819738705199775878) (lf 3342681) (lf 999900278654730296) (lf 819738705199775878)) (node (lf 1499191) (lf 138550947823662) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 1022408384273760268) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 7010483402019495477262) (lf 15906676909) (lf 15906676909))) (node (node (lf 6375858209) (lf 819749699241558060) (lf 6375858209) (lf 6375858209)) (node (lf 33539064504365) (lf 1135032462503346228) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441649815) (lf 1022439171270885398) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1044916484390223892) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598041) (lf 3326217) (lf 828746997858500634) (lf 598041)) (node (lf 11879653541) (lf 138552693284948) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115941660810297348) (lf 9372026955618059157562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967087265) (lf 124807857881148) (lf 14967087265) (lf 14967087265))) (node (node (lf 11879456911) (lf 3506491) (lf 7010591500505180471332) (lf 11879456911)) (node (lf 132504104607889) (lf 9371783753541599313964) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535388921925) (lf 9371927890719907987540) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 7674638245168773726220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893333) (lf 3539301) (lf 8117540271112959230008) (lf 10268893333)) (node (lf 105015642841239) (lf 1080983764853276718) (lf 105015642841239) (lf 105015642841239)) (node (lf 8043744303020015894674) (lf 1022405085873045518) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089199) (lf 8191183109130111352846) (lf 2089199) (lf 2089199))) (node (node (lf 12953329809) (lf 105562042269742) (lf 12953329809) (lf 12953329809)) (node (lf 8523358271) (lf 7822284278442500816950) (lf 8523358271) (lf 8523358271)) (node (lf 12691760790363645214744) (lf 1022418281220735008) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800631) (lf 7674539171474529533974) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 548871) (lf 7047159865) (lf 8560036930209727168534) (lf 548871)) (node (lf 88255274378863047984037892) (lf 138550545801268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 8855419040162426601526) (lf 139650796044470) (lf 139650796044470)) (node (lf 9224371956933029675210) (lf 1022431475628900388) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1812045835) (lf 3326241) (lf 7231871362397781671968) (lf 1812045835)) (node (lf 26941055082509) (lf 138553767010404) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430052551) (lf 1135026965750431808) (lf 14430052551) (lf 14430052551)) (node (lf 1892579) (lf 1022438074846249028) (lf 1892579) (lf 1892579))) (node (node (lf 10403111059) (lf 3293511) (lf 1044926379994873894) (lf 10403111059)) (node (lf 12550824099) (lf 9371909854331165917228) (lf 12550824099) (lf 12550824099)) (node (lf 14966988999) (lf 9372026971011221946454) (lf 14966988999) (lf 14966988999)) (node (lf 1958125) (lf 6493920524759159963662) (lf 1958125) (lf 1958125))) (node (node (lf 120409073868947) (lf 3391859) (lf 1044956066809086012) (lf 120409073868947)) (node (lf 101717107974313) (lf 7527136372163099492404) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510599237781) (lf 1022413882368851988) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 8191029990041315360788) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 8523604031) (lf 1044917583901851670) (lf 1597579)) (node (lf 56628540203047) (lf 1144016568994218042) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362543137) (lf 7822338323837052616762) (lf 4362543137) (lf 4362543137)) (node (lf 14832853197) (lf 96763667513392) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887797105876965343236) (lf 3522861) (lf 8117396142730743578656) (lf 9887797105876965343236)) (node (lf 1062946280693907596) (lf 138554572333168) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973352521) (lf 1135023668020805708) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 1022439175968505948) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12147957909) (lf 3539285) (lf 7969930285327948841008) (lf 12147957909)) (node (lf 101716973740181) (lf 138550545121326) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513271052884049936) (lf 1135039062928654438) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7584194661) (lf 5903651735997144842254) (lf 7584194661) (lf 7584194661))) (node (node (lf 120957017735308) (lf 3408255) (lf 8560289163674697580624) (lf 120957017735308)) (node (lf 94905178124558541550600218) (lf 8855392017465150701620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106488855) (lf 828744801452490774) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 7674638249566820237332) (lf 2056419) (lf 2056419)))) (node (node (node (lf 581639) (lf 3227907) (lf 6493974574551758274586) (lf 581639)) (node (lf 3825541159) (lf 138552156397644) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 8486484160886587736122) (lf 14161584323) (lf 14161584323)) (node (lf 8523604055) (lf 1022435875017654328) (lf 8523604055) (lf 8523604055))) (node (node (lf 1140973581) (lf 3424567) (lf 8560181050895361425440) (lf 1140973581)) (node (lf 62126769446957) (lf 8486313016404165951532) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107521091) (lf 1135039061183823948) (lf 6107521091) (lf 6107521091)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963870385950048390) (lf 3473755) (lf 7969849224932702535736) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 981890277923356718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 124803965485068) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 8191075022739054264334) (lf 1957999) (lf 1957999))) (node (node (lf 4228079631) (lf 954857687928700972) (lf 4228079631) (lf 4228079631)) (node (lf 1423172670715281460) (lf 9371981916323250487348) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 122609976533143) (lf 1022413882771505178) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 8191210134026410508308) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1253511) (lf 3260685) (lf 8560117997202043240474) (lf 1253511)) (node (lf 15637815465) (lf 1026938371845161046) (lf 15637815465) (lf 15637815465)) (node (lf 125908377182403) (lf 8855355995265201438784) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832836817) (lf 124809065988156) (lf 14832836817) (lf 14832836817))) (node (node (lf 14026940557) (lf 3277117) (lf 855774093315112996) (lf 14026940557)) (node (lf 1080969475564863632) (lf 8412580083304722071596) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 51132727140365) (lf 9371972926716181774420) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110461640) (lf 7231952416195958210572) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805780629) (lf 3457383) (lf 8560280143281303289912) (lf 10805780629)) (node (lf 135801968320663) (lf 1080990361923141678) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133264076869) (lf 1022418280012775438) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584161841) (lf 999877188910546958) (lf 7584161841) (lf 7584161841))) (node (node (lf 12953329809) (lf 126452897726510) (lf 12953329809) (lf 12953329809)) (node (lf 4228341807) (lf 8855301946572114755638) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 1022424878290599968) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 6493974572352735019030) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 8560081966206000955414) (lf 286739)) (node (lf 125906229436579) (lf 1144013270459334708) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356228145) (lf 1135032462637563958) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956382669815962) (lf 1022413883576811558) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10403029131) (lf 3227941) (lf 8560036935707285307424) (lf 10403029131)) (node (lf 90673421184014633310388236) (lf 1144039658738401380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503777987) (lf 1135032463308652608) (lf 15503777987) (lf 15503777987)) (node (lf 59930430971941) (lf 1022435875957178438) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14161240211) (lf 3457357) (lf 8560289140584953397286) (lf 14161240211)) (node (lf 33538930286643) (lf 9371927868729675431980) (lf 33538930286643) (lf 33538930286643)) (node (lf 14966988943) (lf 9371972930014716657754) (lf 14966988943) (lf 14966988943)) (node (lf 1941675) (lf 8191020979543525720078) (lf 1941675) (lf 1941675))) (node (node (lf 10805797005) (lf 3539315) (lf 8117504245614475083838) (lf 10805797005)) (node (lf 106115288703145) (lf 8412580087702768582708) (lf 106115288703145) (lf 106115288703145)) (node (lf 121510330671253) (lf 1022421578950361108) (lf 121510330671253) (lf 121510330671253)) (node (lf 811059) (lf 6789122476433113088020) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678942) (lf 8191210135125922136086) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 981890280809250880) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 106115691389089) (lf 8486421110491804434490) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810645) (lf 1022431476434206768) (lf 1810645) (lf 1810645))) (node (node (lf 9731940491) (lf 3457327) (lf 972865486348320800) (lf 9731940491)) (node (lf 26941189316623) (lf 139654889193479) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 1135024767532449868) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455))) (node (node (lf 7822230218758660702340) (lf 3473751) (lf 8560262124484747264048) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 1144014369366392878) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712329) (lf 16845135932) (lf 1712329) (lf 1712329)) (node (lf 7315693613) (lf 7010456380421731205134) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214813711) (lf 3539327) (lf 2214813711) (lf 2214813711)) (node (lf 105015911211163) (lf 1135024765921837108) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038389123694614) (lf 1130507970141470742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 7010591491709087449108) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1630343) (lf 3514795) (lf 7674566195271317061658) (lf 1630343)) (node (lf 7046766629) (lf 1144026463994478599) (lf 7046766629) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 8486529196882861523002) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1827031) (lf 1044959920468590648) (lf 1827031) (lf 1827031))) (node (node (lf 2214731789) (lf 3211577) (lf 8191345248612301635616) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 8412535047308448284716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698520779) (lf 8412679184486756958292) (lf 14698520779) (lf 14698520779)) (node (lf 7047274569) (lf 7305631306099873546252) (lf 7047274569) (lf 7047274569))) (node (node (lf 3825410071) (lf 3342685) (lf 7674728341350577111096) (lf 3825410071)) (node (lf 105015777091763) (lf 963882476215304238) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 1022431474018287628) (lf 14698586323) (lf 14698586323)) (node (lf 8523735143) (lf 6789194530728616263694) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375530511) (lf 1080958477495304236) (lf 6375530511) (lf 6375530511)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 8191327264458147414166) (lf 1022424877887946778) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 8191345242015231868948) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1253509) (lf 3227925) (lf 7231979445490303877146) (lf 1253509)) (node (lf 3020251171) (lf 138552827502678) (lf 3020251171) (lf 3020251171)) (node (lf 125908377247941) (lf 8043735284817523802176) (lf 125908377247941) (lf 125908377247941)) (node (lf 122060556402896) (lf 127550328954940) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 7674638256168252850316) (lf 3473729) (lf 8117450188125295378468) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 8043699245025388494892) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 1135039061720694868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110232232) (lf 8560117989505461846028) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14563942553) (lf 3260777) (lf 972881979022753852) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 139654889193518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 1022424877082640398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 8191210130727875624974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87650737709102135901454371) (lf 819754097288069172) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216672815) (lf 7896125297933001785398) (lf 69823216672815) (lf 69823216672815)) (node (lf 977398781112287384) (lf 1022435873407041568) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16577781943) (lf 7674566193072293806102) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 2056379) (lf 8191183113528157863958) (lf 1204357)) (node (lf 125906229502117) (lf 1080963975187660854) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010417) (lf 9371981917422762115126) (lf 35738222010417) (lf 35738222010417)) (node (lf 191321265094732) (lf 1022421580158320678) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 11476787339) (lf 3162407) (lf 7231916398394055458848) (lf 11476787339)) (node (lf 95119232770189) (lf 138553901228134) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 9371981922920320254016) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 1022435876628267088) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 46732801155093) (lf 3244369) (lf 8117396151526836600880) (lf 46732801155093)) (node (lf 33538930286613) (lf 9371972904725949218860) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071978771065159878) (lf 9372026973210245202010) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958059) (lf 6789077437138304417806) (lf 1958059) (lf 1958059))) (node (node (lf 14832328845) (lf 3424633) (lf 8191345265104976052286) (lf 14832328845)) (node (lf 864792845495992472) (lf 7896125296833490157620) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406036) (lf 1022435872601735188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056437) (lf 8117288049742616723476) (lf 2056437) (lf 2056437)))) (node (node (node (lf 565253) (lf 9408965512754617893054) (lf 8191237156723686408214) (lf 565253)) (node (lf 819747502366670982) (lf 1080969472745799744) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115624272032) (lf 8043735281518988918842) (lf 106115624272032) (lf 106115624272032)) (node (lf 139103053717709) (lf 1044959919931719728) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13758505101) (lf 3309873) (lf 7231979448788838760480) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 1080958476085477420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270277) (lf 1135026966555738188) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 7674512144379207122956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84023517546404981246148614) (lf 3211609) (lf 882806686598266936) (lf 84023517546404981246148614)) (node (lf 1098979476296319124) (lf 963872580610506798) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14027432137) (lf 1022399588180606988) (lf 14027432137) (lf 14027432137)) (node (lf 16175177933) (lf 6125039686479826386958) (lf 16175177933) (lf 16175177933))) (node (node (lf 4228128791) (lf 94566925844524) (lf 4228128791) (lf 4228128791)) (node (lf 1126002723126591642) (lf 1135026964945125428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610110881991) (lf 972859989528608790) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 8560117993903508357140) (lf 958565) (lf 958565)))) (node (node (node (lf 204817) (lf 3211529) (lf 6789194537325686030362) (lf 204817)) (node (lf 11342766245) (lf 1026937272333533268) (lf 11342766245) (lf 11342766245)) (node (lf 55531042054213) (lf 8855473085556978401338) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 138001460478012) (lf 17114587355) (lf 17114587355))) (node (node (lf 5436088337) (lf 3359035) (lf 7010555471708161441828) (lf 5436088337)) (node (lf 106114751766673) (lf 8412553061706957799468) (lf 106114751766673) (lf 106114751766673)) (node (lf 1663115) (lf 9371909876321398472788) (lf 1663115) (lf 1663115)) (node (lf 7047258185) (lf 7010501415318493364236) (lf 7047258185) (lf 7047258185))) (node (node (lf 5972893717) (lf 3391845) (lf 7969885253729721565240) (lf 5972893717)) (node (lf 135802505339063) (lf 1080980466318344238) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134467) (lf 1044959917515800588) (lf 14430134467) (lf 14430134467)) (node (lf 17114734831) (lf 8560081961807954444302) (lf 17114734831) (lf 17114734831))) (node (node (lf 1318945) (lf 138550008930348) (lf 1318945) (lf 1318945)) (node (lf 4362592311) (lf 8412553067204515938358) (lf 4362592311) (lf 4362592311)) (node (lf 9076798001593970114710) (lf 1044959918455324698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 6493947550754970746902) (lf 974935) (lf 974935)))) (node (node (node (lf 1384593) (lf 3162391) (lf 8191291202118238208026) (lf 1384593)) (node (lf 12550774955) (lf 138553095938138) (lf 12550774955) (lf 12550774955)) (node (lf 8412670172895966150788) (lf 9371900858127027437632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122060287901856) (lf 1022435875420307518) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 3422724115) (lf 3227973) (lf 8191345250811324891172) (lf 3422724115)) (node (lf 3959840787) (lf 8043735273822407524396) (lf 3959840787) (lf 3959840787)) (node (lf 121509793800333) (lf 8855419057754612645974) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 8191210129628363997196) (lf 909411) (lf 909411))) (node (node (lf 6107127819) (lf 3441003) (lf 1044942872669356092) (lf 6107127819)) (node (lf 35737953558581) (lf 8043600170231632674868) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 1022438071222370318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132506789224625) (lf 8191327224318187470862) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476983971) (lf 918833288956182580) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117051) (lf 1135019268497834038) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608357357961242) (lf 1022408385884373028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974905) (lf 8560009908611962896406) (lf 974905) (lf 974905)))))) (node (node (node (node (node (lf 90119) (lf 860249) (lf 7010510428015306260502) (lf 90119)) (node (lf 55528894308389) (lf 1035926877187244037) (lf 55528894308389) (lf 55528894308389)) (node (lf 1144019871287689398) (lf 8855401025763917086774) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 122610379350171) (lf 1022421580024102948) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 7379454317793767374980) (lf 3211553) (lf 738678303845810208) (lf 7379454317793767374980)) (node (lf 1417261) (lf 1080989263820882020) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 9371909865326282195008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 1022425980218163268) (lf 811075) (lf 811075))) (node (node (lf 10403094675) (lf 3211591) (lf 8191183122324250886182) (lf 10403094675)) (node (lf 12550856883) (lf 8043744281021662281772) (lf 12550856883) (lf 12550856883)) (node (lf 8707854107422429315212) (lf 9371972927815693402198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 8191345237617185357836) (lf 811051) (lf 811051))) (node (node (lf 12550627467) (lf 3408241) (lf 999917870841004092) (lf 12550627467)) (node (lf 3825639465) (lf 8855274923874838855732) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 1022405086275698708) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085498367650955440) (lf 675621311992741908) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597575) (lf 1139548161054703836) (lf 972859988790181910) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1080966174210916410) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362575905) (lf 8855301948771138011194) (lf 4362575905) (lf 4362575905)) (node (lf 121510733455565) (lf 1022438072832983078) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 1155085) (lf 3375405) (lf 828750296393383968) (lf 1155085)) (node (lf 792728653582860428) (lf 138554572144645) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436416069) (lf 8412670172889455689804) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 1022438076188426328) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10182981059645284720644) (lf 3424597) (lf 8191210149419573297200) (lf 10182981059645284720644)) (node (lf 93091568007182266614972436) (lf 1144052855360962604) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1071978770662473870) (lf 1135039062794436708) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1663147) (lf 8117243010447808053262) (lf 1663147) (lf 1663147))) (node (node (lf 87971266199692) (lf 3416479) (lf 8560262142076933308496) (lf 87971266199692)) (node (lf 34638710399003) (lf 8043735278220454035508) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106587159) (lf 1022407285433204758) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023651) (lf 8560036929110215540756) (lf 2023651) (lf 2023651)))) (node (node (node (lf 122887) (lf 211114689167424) (lf 8191345243114743496726) (lf 122887)) (node (lf 1384489) (lf 963882479503720524) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 8486466146488078221370) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 1022421581366280248) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 3154239499) (lf 3522869) (lf 7674728328156437577760) (lf 3154239499)) (node (lf 62125695688749) (lf 7822230229749414133804) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443769540) (lf 9371972922318135263308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394278) (lf 7231799293808627335180) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 963853893275631750) (lf 3359067) (lf 1044936275599523896) (lf 963853893275631750)) (node (lf 31339772698647) (lf 1144016568389681198) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 1022413881831981068) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 7674566188674247294990) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127759) (lf 864785695381127212) (lf 1812127759) (lf 1812127759)) (node (lf 35738221977645) (lf 9371972909123995729972) (lf 35738221977645) (lf 35738221977645)) (node (lf 135804250415255) (lf 1044959918186889238) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 7231979442191768993812) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598057) (lf 3178765) (lf 7010591495007622332442) (lf 598057)) (node (lf 12416524453) (lf 1144030862041055239) (lf 12416524453) (lf 12416524453)) (node (lf 125907571876035) (lf 1144052856300486714) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967054545) (lf 114355853721660) (lf 14967054545) (lf 14967054545))) (node (node (lf 14026940559) (lf 3522875) (lf 7231952429390097743908) (lf 14026940559)) (node (lf 864788446778294416) (lf 7527136367765052981292) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 51132458688581) (lf 8486529211176512684116) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 8117360102938608271372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805780631) (lf 3359079) (lf 8191327247407931654200) (lf 10805780631)) (node (lf 100617327796375) (lf 138553095569454) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1022407284896333838) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 855761998687207438) (lf 1974385) (lf 1974385))) (node (node (lf 1319057) (lf 105562176487470) (lf 1319057) (lf 1319057)) (node (lf 34638576148527) (lf 7896071254737473241142) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564384981) (lf 87967574491168) (lf 14564384981) (lf 14564384981)) (node (lf 7986798679) (lf 8117261029244364079126) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 155659) (lf 13872483031964266987576) (lf 7674638250666331865110) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144013269854748677) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 1135026965079343158) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675162) (lf 1022435873675477028) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 2885787659) (lf 3359011) (lf 7674593220167616217120) (lf 2885787659)) (node (lf 33538393350157) (lf 138553766739975) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503794375) (lf 9371927879724791709760) (lf 15503794375) (lf 15503794375)) (node (lf 1859779) (lf 1022439174357893188) (lf 1859779) (lf 1859779))) (node (node (lf 12013723795) (lf 3342663) (lf 8560226090190170095654) (lf 12013723795)) (node (lf 12550824083) (lf 8412697176895033917484) (lf 12550824083) (lf 12550824083)) (node (lf 16040730823) (lf 1144052858179534934) (lf 16040730823) (lf 16040730823)) (node (lf 1941731) (lf 666610814203101198) (lf 1941731) (lf 1941731))) (node (node (lf 120409073868939) (lf 3424627) (lf 1044957166320730172) (lf 120409073868939)) (node (lf 101717107974297) (lf 7822284277342989189172) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771141) (lf 1022418280415428628) (lf 134704738771141) (lf 134704738771141)) (node (lf 974931) (lf 8559964871516177481748) (lf 974931) (lf 974931)))) (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 7231979443291280621590) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 918839886025949248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362477601) (lf 7896125300132025040954) (lf 4362477601) (lf 4362477601)) (node (lf 16980353243) (lf 124806381404208) (lf 16980353243) (lf 16980353243))) (node (node (lf 81000834017446539126980612) (lf 3359023) (lf 8191183119025716002848) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 1144046255808168048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7047094345) (lf 9371900864724097204300) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 1044959922884509788) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14295441557) (lf 3359063) (lf 8117504237917893689392) (lf 14295441557)) (node (lf 99517816152213) (lf 864791188308672558) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 9372026979807314968678) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194637) (lf 6493947546356924235790) (lf 7584194637) (lf 7584194637))) (node (node (lf 120956615032972) (lf 3441023) (lf 8191345279398627213400) (lf 120956615032972)) (node (lf 94905178115550791936065562) (lf 1135023666410192948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232641372183) (lf 82470016352278) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 7969786154746709934100) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1171591) (lf 3260675) (lf 6789122479731647971354) (lf 1171591)) (node (lf 7046766631) (lf 138552156414028) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 8855419042361449857082) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 990893079735795768) (lf 14967070935) (lf 14967070935))) (node (node (lf 2214731791) (lf 3473719) (lf 8117504229121800667168) (lf 2214731791)) (node (lf 62125695672337) (lf 1135006073687015468) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107521035) (lf 9372026965513663807564) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 8191048000041778364428) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 3490139) (lf 8117423177522647384120) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 138551350525998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151123) (lf 1022421578413490188) (lf 5839151123) (lf 5839151123)) (node (lf 7584211047) (lf 8560009904213916385294) (lf 7584211047) (lf 7584211047))) (node (node (lf 6375563279) (lf 981879285692973100) (lf 6375563279) (lf 6375563279)) (node (lf 1423172670715232300) (lf 1135039059573211188) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 135804653068439) (lf 84669039607834) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547861) (lf 8560181044298291658772) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1384583) (lf 3326221) (lf 855768595756974106) (lf 1384583)) (node (lf 15637881001) (lf 1035945571099918422) (lf 15637881001) (lf 15637881001)) (node (lf 117111747322053) (lf 1135019269168922688) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832836769) (lf 120952923586620) (lf 14832836769) (lf 14832836769))) (node (node (lf 11879587985) (lf 3309885) (lf 882795691481989156) (lf 11879587985)) (node (lf 1080969475564830864) (lf 1135012670756880428) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 51132458639373) (lf 8855473099850629562452) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461608) (lf 7674674273965792755724) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12416393365) (lf 3539303) (lf 8560289150480558047288) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 138553900974126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133264076821) (lf 78071969841166) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 1044913185855340558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1335331) (lf 16912523310) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 1135012671427969078) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 6789122477532624715798) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548899) (lf 2072827) (lf 828744798835245078) (lf 548899)) (node (lf 99517413531813) (lf 1026920779524898870) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356228129) (lf 9371972910223507357750) (lf 35738356228129) (lf 35738356228129)) (node (lf 1810525) (lf 1022418281623388198) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3260709) (lf 6789194540624220913696) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1080990361923141637) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023044291) (lf 9371972915721065496640) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 1022438074980466758) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 828759092486406192) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 8486529189186280128556) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966939847) (lf 8855473103149164445786) (lf 14966939847) (lf 14966939847)) (node (lf 1958115) (lf 5682272792713718054926) (lf 1958115) (lf 1958115))) (node (node (lf 14832378011) (lf 3252619) (lf 8191291221909447508030) (lf 14832378011)) (node (lf 106115288703129) (lf 8855301945472603127860) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704470204565) (lf 1022424877485293588) (lf 134704470204565) (lf 134704470204565)) (node (lf 679987) (lf 720657308266528788) (lf 679987) (lf 679987)))) (node (node (node (lf 106501) (lf 1148555360443678910) (lf 8560145016600784257046) (lf 106501)) (node (lf 88859811120685952352403462) (lf 1026926277083037760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691323553) (lf 8855355991966666555450) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353229) (lf 1022435874480783408) (lf 16980353229) (lf 16980353229))) (node (node (lf 11610988683) (lf 3522863) (lf 990879885126238240) (lf 11610988683)) (node (lf 34637770711055) (lf 139654889267326) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 9371909871923351961676) (lf 14564270279) (lf 14564270279)) (node (lf 65427989127207) (lf 7674485122781442850828) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1237015) (lf 3490135) (lf 8560280138883256778800) (lf 1237015)) (node (lf 134702322458773) (lf 864793387331960878) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948553) (lf 124807724097604) (lf 16174948553) (lf 16174948553)) (node (lf 7315497005) (lf 7674539167076483022862) (lf 7315497005) (lf 7315497005))) (node (node (lf 4228128795) (lf 3277185) (lf 4228128795) (lf 4228128795)) (node (lf 1126004372998078634) (lf 9371909858729212428340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610110882003) (lf 1022424877619511318) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 7231952420594004721684) (lf 1728691) (lf 1728691)))) (node (node (node (lf 204807) (lf 3547567) (lf 8117288053041151606810) (lf 204807)) (node (lf 3825606697) (lf 1144026464598868044) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 8855464078357723643962) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1130531062167699512) (lf 17114587351) (lf 17114587351))) (node (node (lf 3288473613) (lf 3227961) (lf 8560289137286418513952) (lf 3288473613)) (node (lf 91882494649641645356941328) (lf 8855256905078282829868) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13758980235) (lf 8486466160781729382484) (lf 13758980235) (lf 13758980235)) (node (lf 7584161893) (lf 7674566187574735667212) (lf 7584161893) (lf 7584161893))) (node (node (lf 5972893719) (lf 3318163) (lf 7969876246530466807864) (lf 5972893719)) (node (lf 101717107957911) (lf 1080976068271767598) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 1022435872064864268) (lf 14295916739) (lf 14295916739)) (node (lf 7449927727) (lf 7674638246268285353998) (lf 7449927727) (lf 7449927727))) (node (node (lf 6375858199) (lf 138550008184837) (lf 6375858199) (lf 6375858199)) (node (lf 4362592315) (lf 7527109351664846848054) (lf 4362592315) (lf 4362592315)) (node (lf 9076798002144061571222) (lf 1022431474957811738) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8560280123490093989908) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1384581) (lf 3277077) (lf 7674701303260138422298) (lf 1384581)) (node (lf 3959791659) (lf 1144031962157006934) (lf 3959791659) (lf 3959791659)) (node (lf 7822338331541218279556) (lf 8412670166292385923136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 999920078052524192) (lf 127558583386172) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 1204243) (lf 3547567) (lf 8560172045895129923620) (lf 1204243)) (node (lf 3959857203) (lf 8855355984270085161004) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301381) (lf 9372026969911710318676) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992018976014504) (lf 855760899175579660) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14564139161) (lf 3342697) (lf 990896377800671292) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 7527091336166825705524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1022425976594284558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 8117450176030667472910) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11208532131) (lf 864790093427638324) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 8043699250522946633782) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 1022438072430329888) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 7969714098252183502870) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 1139548161054703836) (lf 8560117995003019984918) (lf 1335429)) (node (lf 6641602578041397330052) (lf 138550680002614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 1135039059707428918) (lf 35738222010401) (lf 35738222010401)) (node (lf 14832853205) (lf 1022424878693253158) (lf 14832853205) (lf 14832853205))) (node (node (lf 13624270987) (lf 3211559) (lf 7674638256163890004000) (lf 13624270987)) (node (lf 97318390243469) (lf 138553901244518) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 1135039060378517568) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 1022438075651555408) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10182836929063844724740) (lf 3260753) (lf 8191183127821809025072) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 8855473077860397006892) (lf 31339638464533) (lf 31339638464533)) (node (lf 999913480043151502) (lf 1144052858447970394) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859787) (lf 675618013457858574) (lf 1859787) (lf 1859787))) (node (node (lf 10805747853) (lf 3449251) (lf 8191291225207982391364) (lf 10805747853)) (node (lf 833265998702641304) (lf 8043699249423435006004) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9002984002601856041108) (lf 1022438071625023508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007267) (lf 8191075026037589147668) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1155205) (lf 1040497) (lf 8117504223624242528278) (lf 1155205)) (node (lf 1035920284480454790) (lf 138551351091264) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115624206496) (lf 8486457139288823463994) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832804045) (lf 101161714024504) (lf 14832804045) (lf 14832804045))) (node (node (lf 13758734477) (lf 3375413) (lf 7674701306558673305632) (lf 13758734477)) (node (lf 91277957943850287122137102) (lf 138550008201260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 9371927886321861476428) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 8117234002149041668108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118207768879251) (lf 3227993) (lf 891813885987225656) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 981886979388424238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948557) (lf 1022401787203895308) (lf 16174948557) (lf 16174948557)) (node (lf 16175177901) (lf 6493974567954688507918) (lf 16175177901) (lf 16175177901))) (node (node (lf 6375612439) (lf 94567060062252) (lf 6375612439) (lf 6375612439)) (node (lf 9224227823600260169882) (lf 9371927873127721943092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653084887) (lf 1022435872735952918) (lf 135804653084887) (lf 135804653084887)) (node (lf 958549) (lf 855765297222090772) (lf 958549) (lf 958549)))) (node (node (node (lf 335889) (lf 3227913) (lf 7674638252865355120666) (lf 335889)) (node (lf 11879653543) (lf 1035944469373550597) (lf 11879653543) (lf 11879653543)) (node (lf 55531042086981) (lf 1135033562417643578) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 107758783856700) (lf 17114587351) (lf 17114587351))) (node (node (lf 5436219409) (lf 3391803) (lf 7231916400593078714404) (lf 5436219409)) (node (lf 132504104607917) (lf 8486340038001930223660) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698504387) (lf 8412697198885266473044) (lf 14698504387) (lf 14698504387)) (node (lf 7584161833) (lf 8191093036038052151308) (lf 7584161833) (lf 7584161833))) (node (node (lf 3825475609) (lf 3424613) (lf 8191246182614638837816) (lf 3825475609)) (node (lf 101717107859607) (lf 138552692867118) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 1974511) (lf 828740400788733966) (lf 1974511) (lf 1974511))) (node (node (lf 1297071879269580816) (lf 1144008872278605868) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 69823350956087) (lf 8855274924974350483510) (lf 69823350956087) (lf 69823350956087)) (node (lf 1777753) (lf 1022407286104293408) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 6789095455934860443670) (lf 974903) (lf 974903)))) (node (node (node (lf 1646737) (lf 3211543) (lf 8560226083593100328986) (lf 1646737)) (node (lf 11611234443) (lf 1144034161180262490) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167501956) (lf 8412679173491640680512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 120960776274080) (lf 999903577525436478) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 5570207763) (lf 3260741) (lf 6789194543922755797030) (lf 5570207763)) (node (lf 12282405043) (lf 8412670155297269645356) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1135026967226826838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007727) (lf 8117450174931155845132) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 3457387) (lf 972886377069330492) (lf 6107389979)) (node (lf 3825655861) (lf 8412535051706494795828) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 1022439170734014478) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587536) (lf 8191345238716696985614) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8338730055520019054755) (lf 954862085975212084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200686117047) (lf 9371864823832450269238) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608357357895706) (lf 1022413883442593828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986815065) (lf 6789140491931134230550) (lf 7986815065) (lf 7986815065)))))) (node (node (node (node (node (lf 155655) (lf 860217) (lf 7969741119849947774998) (lf 155655)) (node (lf 55528894341157) (lf 1080962875541815348) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650863194298) (lf 1135024766056054838) (lf 139650863194298) (lf 139650863194298)) (node (lf 122610245066907) (lf 1022424878559035428) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1138699) (lf 3244321) (lf 7231862355198526914592) (lf 1138699)) (node (lf 24741897609229) (lf 1080989262411497479) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504451858438) (lf 8412697187890150195264) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811043) (lf 1022431477776384068) (lf 811043) (lf 811043))) (node (node (lf 12013707411) (lf 3227975) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 12282388643) (lf 8412679162496524402732) (lf 12282388643) (lf 12282388643)) (node (lf 8707854109071898083468) (lf 1135033564296691798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 5534689832924518449166) (lf 614443) (lf 614443))) (node (node (lf 14698111115) (lf 3482023) (lf 1044953867785797692) (lf 14698111115)) (node (lf 94298575369917379513745432) (lf 1135009372758818868) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 117112149942421) (lf 1022407285298987028) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085497268139327664) (lf 7674521155976508391444) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1204363) (lf 2089087) (lf 990874387568099350) (lf 1204363)) (node (lf 1368103) (lf 138550948438074) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 1135012671696404538) (lf 35737953509409) (lf 35737953509409)) (node (lf 139103053766869) (lf 1044959919260631078) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 42334217707533) (lf 3440941) (lf 7010591498306157215776) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 138554572316784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973286981) (lf 8486457149184428113996) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 1022439175700070488) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 3473749) (lf 7674728336952530599984) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 837768490630152238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 8191029986742780477454) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 990879889287708812) (lf 3359103) (lf 8191345275000580702288) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 8412670159695316156468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775721031) (lf 1022408384944848918) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 6789194534027151147028) (lf 2023635) (lf 2023635)))) (node (node (node (lf 188423) (lf 3162371) (lf 8560280124589605617686) (lf 188423)) (node (lf 2751782949) (lf 1035940071326973957) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 8855401027962940342330) (lf 13356277955) (lf 13356277955)) (node (lf 6376087639) (lf 1022424879901212728) (lf 6376087639) (lf 6376087639))) (node (node (lf 79174434898054) (lf 3359031) (lf 8117450185926272122912) (lf 79174434898054)) (node (lf 62126769446959) (lf 8043591158634331406380) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 7674521151578461880332) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7896026202252887867526) (lf 3391835) (lf 7231979461982978293816) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 954868679756480558) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1022418279878557708) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 7969714093854136991758) (lf 16980484269) (lf 16980484269))) (node (node (lf 4228079639) (lf 864785695515344940) (lf 4228079639) (lf 4228079639)) (node (lf 11658630518499585720364) (lf 8855473082258443518004) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 122609976631447) (lf 1022405086678351898) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 7969849205141493235732) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 8117396139432208695322) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1144030862645379156) (lf 15637749925) (lf 15637749925)) (node (lf 117111747289283) (lf 7822338327135587500096) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967054497) (lf 124808529051708) (lf 14967054497) (lf 14967054497))) (node (node (lf 10805715085) (lf 3195197) (lf 8117396144929766834212) (lf 10805715085)) (node (lf 1080969475564863656) (lf 7822284272944942678060) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132727140421) (lf 8855464092651374805076) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 8560081960708442816524) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12416393367) (lf 3408231) (lf 8560262128882793775160) (lf 12416393367)) (node (lf 105015642742935) (lf 138553766740014) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133264076883) (lf 1022408384407977998) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856913489) (lf 936826793187835918) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1581217) (lf 116557292929070) (lf 1581217) (lf 1581217)) (node (lf 4228341815) (lf 8043645207327418089526) (lf 4228341815) (lf 4228341815)) (node (lf 119311441764553) (lf 124805307662368) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986798647) (lf 8191048005539336503318) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 286731) (lf 1040507) (lf 7969786155846221561878) (lf 286731)) (node (lf 99517413499043) (lf 1144013270325116980) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356260913) (lf 9371927874227233570870) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956933029609626) (lf 1022439172210409508) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1812062219) (lf 3178789) (lf 7969741125347505913888) (lf 1812062219)) (node (lf 33538124849165) (lf 138553767026788) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023060679) (lf 8486529200181396406336) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1044959921273897028) (lf 1859747) (lf 1859747))) (node (node (lf 14161207443) (lf 3375437) (lf 8560262118987189125158) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 8855419034664868462636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027382927) (lf 8855464095949909688410) (lf 14027382927) (lf 14027382927)) (node (lf 2056429) (lf 7674512145478718750734) (lf 2056429) (lf 2056429))) (node (node (lf 981886983751221386) (lf 3473779) (lf 7969876249829001691198) (lf 981886983751221386)) (node (lf 106115288719529) (lf 7896071253637961613364) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311307415701) (lf 81370504724500) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 8191048004439824875540) (lf 974899) (lf 974899)))) (node (node (node (lf 1597587) (lf 140204310388927) (lf 7674701301061115166742) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 954868683044978752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 96716463925156082222497824) (lf 8043699252721969889338) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 14832804045) (lf 1022424879364341808) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121270128132100) (lf 3408175) (lf 8560118000500578123808) (lf 9887797121270128132100)) (node (lf 1062946280693858444) (lf 139654889193477) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7047159881) (lf 8486466156383682871372) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 1044959923018727518) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 117110136316053) (lf 3408215) (lf 8191291214212866113584) (lf 117110136316053)) (node (lf 101716973625493) (lf 1080963973643681838) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712333) (lf 1144052859253276774) (lf 1712333) (lf 1712333)) (node (lf 7584194605) (lf 6789095451536813932558) (lf 7584194605) (lf 7584194605))) (node (node (lf 120957017686156) (lf 3473791) (lf 8560280160873489334360) (lf 120957017686156)) (node (lf 94905178124557991190806554) (lf 9371900851529957670964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151174) (lf 124804636573718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 8117360107336654782484) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1237127) (lf 3293443) (lf 720660606801412122) (lf 1237127)) (node (lf 3288670245) (lf 1144026463994478597) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 1135026965347778618) (lf 14161600707) (lf 14161600707)) (node (lf 1827035) (lf 1022438074040942648) (lf 1827035) (lf 1827035))) (node (node (lf 3288473615) (lf 3506487) (lf 8560226086891635212320) (lf 3288473615)) (node (lf 91880723694654925561987088) (lf 9371756731943835041836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1679563) (lf 1144052857508446284) (lf 1679563) (lf 1679563)) (node (lf 7047274597) (lf 6125039685380314759180) (lf 7047274597) (lf 7047274597))) (node (node (lf 1677910037) (lf 3539291) (lf 8191210153817619808312) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 1144019866924613678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107586627) (lf 1022424876948422668) (lf 6107586627) (lf 6107586627)) (node (lf 8523751535) (lf 738668408241160206) (lf 8523751535) (lf 8523751535))) (node (node (lf 6375858203) (lf 1026915281966759980) (lf 6375858203) (lf 6375858203)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 135804116066455) (lf 124804905009178) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 8191291198819703324692) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1646727) (lf 3178773) (lf 990876586591354906) (lf 1646727)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 9371864829330008408128) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832771233) (lf 122052435230780) (lf 14832771233) (lf 14832771233))) (node (node (lf 14027071633) (lf 3326269) (lf 990882084149493796) (lf 14027071633)) (node (lf 8855301943827363070096) (lf 9371810775139363586092) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100344827939109294114947140) (lf 1135033564162474068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 8117396131735627300876) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14563877013) (lf 3178857) (lf 882809985133166652) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 138554572144686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 124804099702798) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 7674701296663068655630) (lf 7583965233) (lf 7583965233))) (node (node (lf 2617548835) (lf 16912539694) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 9371810780636921724982) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 1022431475360464928) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 720658407778156566) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 7010591492808599076886) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1026920779659116598) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592313) (lf 8855473083357955145782) (lf 4362592313) (lf 4362592313)) (node (lf 51133398294605) (lf 91266109374502) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624254603) (lf 3309861) (lf 792721499374354464) (lf 13624254603)) (node (lf 97318390292645) (lf 1080990363466727526) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503909063) (lf 8855473088855513284672) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280644) (lf 1022439174492110918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1220629) (lf 3178833) (lf 7010591507102250238000) (lf 1220629)) (node (lf 29140480991253) (lf 8855464070661142249516) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845511) (lf 1135033564565127258) (lf 16040845511) (lf 16040845511)) (node (lf 2056431) (lf 5903633721598635327502) (lf 2056431) (lf 2056431))) (node (node (lf 10403094669) (lf 3375481) (lf 8117540274411494113342) (lf 10403094669)) (node (lf 7084382990303170461848) (lf 1135012671293751348) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9003002018649834406084) (lf 1022425976996937748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395718072385586) (lf 7231844334202947633172) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 172037) (lf 1148555360443547838) (lf 7674728322658879438870) (lf 172037)) (node (lf 127005875314855) (lf 1026926277217255488) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115288670369) (lf 1135019268766269498) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810637) (lf 990888681689284656) (lf 1810637) (lf 1810637))) (node (node (lf 13758472331) (lf 3211569) (lf 999887084515196960) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 837764092583591980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 8412697194487219961932) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8559928838321111941132) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5838675991) (lf 3539287) (lf 8560289146082511536176) (lf 5838675991)) (node (lf 828761849185206420) (lf 918836583665713198) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1974481) (lf 1022395190134030348) (lf 1974481) (lf 1974481)) (node (lf 16175177957) (lf 8117261024846317568014) (lf 16175177957) (lf 16175177957))) (node (node (lf 6375612443) (lf 3309953) (lf 6375612443) (lf 6375612443)) (node (lf 1126004372998078618) (lf 8412697181293080428596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 119311441748167) (lf 1022425977131155478) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 7969822183543728963604) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 335879) (lf 3383707) (lf 8191075029336124031002) (lf 335879)) (node (lf 7046832169) (lf 963886877550231636) (lf 7046832169) (lf 7046832169)) (node (lf 55531042021443) (lf 1135032462905999418) (lf 55531042021443) (lf 55531042021443)) (node (lf 2089183) (lf 104460248924220) (lf 2089183) (lf 2089183))) (node (node (lf 5435957261) (lf 3277113) (lf 6789194542823244169252) (lf 5435957261)) (node (lf 106114751766697) (lf 1135007173198659628) (lf 106114751766697) (lf 106114751766697)) (node (lf 1663171) (lf 8855401042256591503444) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 8117288045344570212364) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214797333) (lf 3514795) (lf 8117450199120411656248) (lf 2214797333)) (node (lf 105015777091751) (lf 138552155930670) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 1022438071088152588) (lf 14295916691) (lf 14295916691)) (node (lf 8523735087) (lf 7969786151448175050766) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375858191) (lf 138550008913964) (lf 6375858191) (lf 6375858191)) (node (lf 69823350956091) (lf 7822257256844736544822) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076770979996205891734) (lf 1022435873004388378) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040503) (lf 8560289130689348747284) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1646725) (lf 3293461) (lf 8117423161029972967450) (lf 1646725)) (node (lf 3959808043) (lf 1035947767908483077) (lf 3959808043) (lf 3959808043)) (node (lf 8412634141899923931268) (lf 8855392024062220468288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122060556402848) (lf 1022424880303865918) (lf 122060556402848) (lf 122060556402848))) (node (node (lf 1543675923) (lf 3178821) (lf 8191291207615796346916) (lf 1543675923)) (node (lf 3959873587) (lf 1135019267826745388) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323589) (lf 1144052858045317204) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 999876089398919180) (lf 893003) (lf 893003))) (node (node (lf 7969822190145161576596) (lf 3359083) (lf 999903577189630012) (lf 7969822190145161576596)) (node (lf 9076653868811560468630) (lf 7822239241346715402292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 1022431474152505358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 8191237152325639897102) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476967587) (lf 864790088797028359) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 8412634131997808754742) (lf 8523341871) (lf 8523341871)) (node (lf 52233044189211) (lf 1022439171941974048) (lf 52233044189211) (lf 52233044189211)) (node (lf 1144050110474928310) (lf 8117288050842128351254) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1138823) (lf 139105000128748) (lf 855766396733718550) (lf 1138823)) (node (lf 8412490009117514285188) (lf 138550680018998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575929) (lf 9372026953419035902006) (lf 4362575929) (lf 4362575929)) (node (lf 14832853197) (lf 1022425978204897318) (lf 14832853197) (lf 14832853197))) (node (node (lf 11476885643) (lf 3227943) (lf 8117360113933724549152) (lf 11476885643)) (node (lf 130304007577765) (lf 1144040757645852677) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416071) (lf 9372026958916594040896) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 1022439175163199568) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10182981044251920580612) (lf 3342673) (lf 8560118009296671146032) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 9371981911925203976236) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071971074081079438) (lf 8855473108646722584676) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1859755) (lf 7010438366023221690382) (lf 1859755) (lf 1859755))) (node (node (lf 14832378005) (lf 3473785) (lf 8191345268403510935620) (lf 14832378005)) (node (lf 864792845495894168) (lf 8855355988668131672116) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002017000365523092) (lf 1044959918052671508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007251) (lf 8560009907512451268628) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1220741) (lf 1040449) (lf 8560226081394077073430) (lf 1220741)) (node (lf 8486322021408760414342) (lf 138551351107648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194036617376) (lf 8855392020763685584954) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16980353237) (lf 124806918275128) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046280383705464964) (lf 3391797) (lf 8117423164328507850784) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 1144008871808188460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564335817) (lf 8486529206778466173004) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 8191020978444014092300) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 118209782161559) (lf 3277145) (lf 972878680487854136) (lf 118209782161559)) (node (lf 1098977826827436180) (lf 1026922976333217838) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027432081) (lf 1022405085738827788) (lf 14027432081) (lf 14027432081)) (node (lf 16980484325) (lf 6789122473134578204686) (lf 16980484325) (lf 16980484325))) (node (node (lf 4228128783) (lf 810742499852582956) (lf 4228128783) (lf 4228128783)) (node (lf 35738222026805) (lf 8486529193584326639668) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610110881943) (lf 990874388038123542) (lf 122610110881943) (lf 122610110881943)) (node (lf 958517) (lf 882786895388966932) (lf 958517) (lf 958517)))) (node (node (node (lf 598033) (lf 3260681) (lf 8191147086930162090010) (lf 598033)) (node (lf 12416524455) (lf 1035944471588290644) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 9371981919621785370682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967087321) (lf 124807723647036) (lf 14967087321) (lf 14967087321))) (node (node (lf 9731956877) (lf 3440955) (lf 8560081973902582349860) (lf 9731956877)) (node (lf 132503030833297) (lf 8855274919476792344620) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698504331) (lf 8855419056655101018196) (lf 14698504331) (lf 14698504331)) (node (lf 108807456308923179341512744) (lf 7010555458514021908492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972959257) (lf 3457381) (lf 8117504242315940200504) (lf 5972959257)) (node (lf 135802102669479) (lf 1144030862041055278) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 17114718439) (lf 7010591488410552565774) (lf 17114718439) (lf 17114718439))) (node (node (lf 12953329817) (lf 1144008872412823596) (lf 12953329817) (lf 12953329817)) (node (lf 4362592303) (lf 1135009372893036598) (lf 4362592303) (lf 4362592303)) (node (lf 5973401685) (lf 1022408385615937568) (lf 5973401685) (lf 5973401685)) (node (lf 8523800679) (lf 693636810013884438) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384601) (lf 3490079) (lf 8191345245313766752282) (lf 1384601)) (node (lf 12550758563) (lf 1035953265466703877) (lf 12550758563) (lf 12550758563)) (node (lf 1630279) (lf 8486466149786613104704) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1022439173955239998) (lf 1859683) (lf 1859683))) (node (node (lf 1812127763) (lf 3293509) (lf 8560081975002093977638) (lf 1812127763)) (node (lf 12550840499) (lf 8855392013067104190508) (lf 12550840499) (lf 12550840499)) (node (lf 8117504253868195217548) (lf 9371927891819419615318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 8191237151226128269324) (lf 909387) (lf 909387))) (node (node (lf 50031738707987) (lf 3506539) (lf 999907975236206652) (lf 50031738707987)) (node (lf 4362543159) (lf 1135007173735530548) (lf 4362543159) (lf 4362543159)) (node (lf 121510599237843) (lf 1044959917650018318) (lf 121510599237843) (lf 121510599237843)) (node (lf 1085498367919587504) (lf 8560289127390813863950) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1351717) (lf 954862086109429812) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 8412670160794827784246) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584816600607743361050) (lf 1022418281489170468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986815033) (lf 738672806287671318) (lf 7986815033) (lf 7986815033)))))) (node (node (node (node (node (lf 286727) (lf 729145) (lf 8191102048734865047574) (lf 286727)) (node (lf 88253503491431971867082756) (lf 138550545784884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650863194294) (lf 8412697182392592056374) (lf 139650863194294) (lf 139650863194294)) (node (lf 122610245001371) (lf 1022425978070679588) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1006739467) (lf 3277089) (lf 6789149504627947126816) (lf 1006739467)) (node (lf 33538393350181) (lf 1080989263955099748) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027736550504384708614) (lf 8855419045659984740416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876195) (lf 1022435875822960708) (lf 1876195) (lf 1876195))) (node (node (lf 14161191059) (lf 3260743) (lf 855775192826740774) (lf 14161191059)) (node (lf 12282388627) (lf 1135024765384966188) (lf 12282388627) (lf 12282388627)) (node (lf 14966989003) (lf 1135039061854912598) (lf 14966989003) (lf 14966989003)) (node (lf 109412288176133264657432618) (lf 5903624714399380570126) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14698373275) (lf 3359091) (lf 999920069864292412) (lf 14698373275)) (node (lf 106115288719541) (lf 9371783757939645825076) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510599237829) (lf 1022408384810631188) (lf 121510599237829) (lf 121510599237829)) (node (lf 958547) (lf 8117243013746342936596) (lf 958547) (lf 958547)))) (node (node (node (lf 1335435) (lf 8523735103) (lf 999881586957058070) (lf 1335435)) (node (lf 56628003282983) (lf 138550948454458) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362543153) (lf 9371810782835944980538) (lf 4362543153) (lf 4362543153)) (node (lf 14832853205) (lf 1022418282294476848) (lf 14832853205) (lf 14832853205))) (node (node (lf 9887652990688889487364) (lf 3457325) (lf 7969822190140798730272) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 138554572144647) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 8855392030659290234956) (lf 7047028805) (lf 7047028805)) (node (lf 130307497435301) (lf 1044959922616074328) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295408787) (lf 3490133) (lf 8117450194722365145136) (lf 14295408787)) (node (lf 101716973740197) (lf 1080962874132037678) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513254010118275088) (lf 1144052859119059044) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1941613) (lf 8559964868217642598414) (lf 1941613) (lf 1941613))) (node (node (lf 120957017735316) (lf 3383707) (lf 8560280156475442823248) (lf 120957017735316)) (node (lf 94905178124558541550665754) (lf 8486457135990288580660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775720983) (lf 1022413882503069718) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 7305703368091958116372) (lf 2023603) (lf 2023603)))) (node (node (node (lf 319495) (lf 3195139) (lf 8560289131788860375062) (lf 319495)) (node (lf 3288670247) (lf 1035940073541779532) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 1135024766324490298) (lf 13624713411) (lf 13624713411)) (node (lf 8523604059) (lf 1022431476971077688) (lf 8523604059) (lf 8523604059))) (node (node (lf 1187857) (lf 3408183) (lf 8191237162221244547104) (lf 1187857)) (node (lf 62125695672361) (lf 8412526040109193527340) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107537483) (lf 1135033563625603148) (lf 6107537483) (lf 6107537483)) (node (lf 9076843046387410583718) (lf 8117243009348296425484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 963870386017198214) (lf 3440987) (lf 7674701319752812838968) (lf 963870386017198214)) (node (lf 65425170161703) (lf 963875879145439278) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 76972458213388) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 8117288046444081840142) (lf 15906480301) (lf 15906480301))) (node (node (lf 6375563287) (lf 918828890909671468) (lf 6375563287) (lf 6375563287)) (node (lf 11658630518499585720364) (lf 1135033562014990388) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 118211661586583) (lf 1022408385213284378) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 8117423157731438084116) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1187975) (lf 3244301) (lf 8191183115727181119514) (lf 1187975)) (node (lf 12416589993) (lf 981902375571374166) (lf 12416589993) (lf 12416589993)) (node (lf 125907840311491) (lf 7896125303430559924288) (lf 125907840311491) (lf 125907840311491)) (node (lf 14966988961) (lf 118753900298300) (lf 14966988961) (lf 14966988961))) (node (node (lf 11879456909) (lf 3244349) (lf 8560118002699601379364) (lf 11879456909)) (node (lf 1080961228892078224) (lf 8043645201829859950636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 44535388872717) (lf 1135032464650829908) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 828739301277106188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14563877015) (lf 3424615) (lf 8191345261806441168952) (lf 14563877015)) (node (lf 135802505322647) (lf 1144039658134208558) (lf 135802505322647) (lf 135802505322647)) (node (lf 51132995624981) (lf 1022413881966198798) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584161873) (lf 990869989521588238) (lf 7584161873) (lf 7584161873))) (node (node (lf 12953329817) (lf 125353251864622) (lf 12953329817) (lf 12953329817)) (node (lf 69823216705591) (lf 8412580088802280210486) (lf 69823216705591) (lf 69823216705591)) (node (lf 119311441764505) (lf 1022421579755667488) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986667575) (lf 8559982887014198624278) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 8191147084731138834454) (lf 548875)) (node (lf 125905692565667) (lf 1144013269854748679) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356260897) (lf 8855464076158700388406) (lf 35738356260897) (lf 35738356260897)) (node (lf 9224362949183415074970) (lf 1044959919126413348) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 9597722763) (lf 3195173) (lf 8117315077937450762272) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1144039658604183652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036163) (lf 8855464081656258527296) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3440973) (lf 8191345251910836518950) (lf 12013756563)) (node (lf 1482805) (lf 1135026964408254508) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 1135032465053483098) (lf 16040845521) (lf 16040845521)) (node (lf 1941707) (lf 8117234003248553295886) (lf 1941707) (lf 1941707))) (node (node (lf 10805797013) (lf 3506547) (lf 8117450202418946539582) (lf 10805797013)) (node (lf 106115288719513) (lf 8043645206227906461748) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704738771093) (lf 124804502355988) (lf 134704738771093) (lf 134704738771093)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 140204310257855) (lf 8117423158830949711894) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 954868683179196480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 8412634134196832010298) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353237) (lf 1022425978875985968) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797121270329483268) (lf 3440943) (lf 855771894291857440) (lf 9887797121270329483268)) (node (lf 34637904994343) (lf 139654889250942) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512069) (lf 8855401037858544992332) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 5903597691702104670220) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14295670933) (lf 3424599) (lf 8560226095687728234544) (lf 14295670933)) (node (lf 134702591025317) (lf 138550679355438) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 1144052859924365424) (lf 16174948557) (lf 16174948557)) (node (lf 7315693645) (lf 693632411967373326) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214813719) (lf 3506559) (lf 8560289168072744091736) (lf 2214813719)) (node (lf 105015911276699) (lf 8043744285419708792884) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151126) (lf 855766399216762902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 8560081965106489327636) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7010483408616565243930) (lf 1368199)) (node (lf 3825541157) (lf 1144026464464650316) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 9371927876426256826426) (lf 14161633475) (lf 14161633475)) (node (lf 17114587355) (lf 999900278990553144) (lf 17114587355) (lf 17114587355))) (node (node (lf 5435957263) (lf 3522871) (lf 8191327234213792120864) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 7527091331768779194412) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13758980291) (lf 8043744303011894837332) (lf 13758980291) (lf 13758980291)) (node (lf 7584161895) (lf 7231844329804901122060) (lf 7584161895) (lf 7584161895))) (node (node (lf 2214797335) (lf 3293533) (lf 8560145035292481929272) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 954875276826345518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430150867) (lf 1022425976460066828) (lf 14430150867) (lf 14430150867)) (node (lf 7584210991) (lf 6789149494732342476814) (lf 7584210991) (lf 7584210991))) (node (node (lf 4228046863) (lf 1035922479140667397) (lf 4228046863) (lf 4228046863)) (node (lf 35738356244535) (lf 1144052855897833524) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002144061571270) (lf 1022421579353014298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 8560226080294565445652) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1187973) (lf 3195157) (lf 999883785980313626) (lf 1187973)) (node (lf 3154485291) (lf 138552827486294) (lf 3154485291) (lf 3154485291)) (node (lf 125908377215173) (lf 7896161332227578953792) (lf 125908377215173) (lf 125908377215173)) (node (lf 14564335777) (lf 138003608223804) (lf 14564335777) (lf 14564335777))) (node (node (lf 14027202705) (lf 3350935) (lf 8560145024297365651492) (lf 14027202705)) (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 9371981933915436531796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 8191183108030599725068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12416458905) (lf 3211625) (lf 936853181466918972) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 1144046255204073518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 1022421578547707918) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225344864161882050265136) (lf 8117423154432903200782) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2885984291) (lf 139647037456430) (lf 2885984291) (lf 2885984291)) (node (lf 4228309039) (lf 7822338321638029361206) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 972865487086747680) (lf 14564368537) (lf 14564368537)) (node (lf 16577781975) (lf 7010483406417541988374) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 2056411) (lf 8117396137233185439766) (lf 1138821)) (node (lf 125906229469349) (lf 1080963973643681797) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592305) (lf 1135033562149208118) (lf 4362592305) (lf 4362592305)) (node (lf 191321265094740) (lf 124805710315558) (lf 191321265094740) (lf 191321265094740))) (node (node (lf 10403045515) (lf 3326245) (lf 7010555469509138186272) (lf 10403045515)) (node (lf 97318390292621) (lf 138553900974085) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 1135033562820296768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1044959921408114758) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 46732801122323) (lf 3211601) (lf 7231952435987167510576) (lf 46732801122323)) (node (lf 33538930286629) (lf 1135032461966475308) (lf 33538930286629) (lf 33538930286629)) (node (lf 14966907023) (lf 1135039062123348058) (lf 14966907023) (lf 14966907023)) (node (lf 1958091) (lf 6493929531958414721038) (lf 1958091) (lf 1958091))) (node (node (lf 14832328853) (lf 3408249) (lf 8560262132181328658494) (lf 14832328853)) (node (lf 864792845495992488) (lf 9371810779537410097204) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8117540287063797563540) (lf 1022431474555158548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023669) (lf 7674566191972782178324) (lf 2023669) (lf 2023669)))) (node (node (node (lf 303109) (lf 1148555359906676926) (lf 8117450180428713984022) (lf 303109)) (node (lf 127005875298467) (lf 1080969472611582016) (lf 127005875298467) (lf 127005875298467)) (node (lf 869299194036617376) (lf 9371864826031473524794) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2072797) (lf 1022439173015715888) (lf 2072797) (lf 2072797))) (node (node (lf 11611021453) (lf 3260721) (lf 1044923081459990560) (lf 11611021453)) (node (lf 91277957880799342247591950) (lf 1026915279751725100) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399365) (lf 8855419052257054507084) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5838921751) (lf 3178841) (lf 855785088431390776) (lf 5838921751)) (node (lf 1098979476296319140) (lf 954865381221548078) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1712273) (lf 1022398488668962828) (lf 1712273) (lf 1712273)) (node (lf 16980517101) (lf 8191048001141289992206) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214780943) (lf 3342721) (lf 2214780943) (lf 2214780943)) (node (lf 1126004372998013082) (lf 8855419039062914973748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311441748119) (lf 1022431474689376278) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 8117396136133673811988) (lf 2007157) (lf 2007157)))) (node (node (node (lf 204805) (lf 3178761) (lf 8560009910810986151962) (lf 204805)) (node (lf 7046897705) (lf 1026937272199315540) (lf 7046897705) (lf 7046897705)) (node (lf 55530505183301) (lf 9371972912422530613306) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070935) (lf 124807320944700) (lf 14967070935) (lf 14967070935))) (node (node (lf 3288604689) (lf 3309881) (lf 792723698397610020) (lf 3288604689)) (node (lf 132503030833321) (lf 9371765739143089799212) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794251) (lf 1135024768069320788) (lf 1794251) (lf 1794251)) (node (lf 62129454227497) (lf 8560009903114404757516) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3825410069) (lf 3375461) (lf 8191237175415384080440) (lf 3825410069)) (node (lf 105015777091735) (lf 1144026463994478638) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 1022439170599796748) (lf 14698602707) (lf 14698602707)) (node (lf 16175194343) (lf 8191147080333092323342) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613844508694) (lf 138550008184839) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 35738356211759) (lf 8043618185729653817398) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076798002144061472918) (lf 1022438072027676698) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974951) (lf 5903651740395191353366) (lf 974951) (lf 974951)))) (node (node (node (lf 1253521) (lf 3326229) (lf 8191210137324945391642) (lf 1253521)) (node (lf 11611234467) (lf 138553095921754) (lf 11611234467) (lf 11611234467)) (node (lf 8412670170696942895236) (lf 1135023667215499328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122060556337312) (lf 1022431477373730878) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 1812111379) (lf 3195205) (lf 8560226089090658467876) (lf 1812111379)) (node (lf 3959840803) (lf 9371864818334892130348) (lf 3959840803) (lf 3959840803)) (node (lf 114912724033677) (lf 8412697199984778100822) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 8117423153333391573004) (lf 892971) (lf 892971))) (node (node (lf 1269787) (lf 3391851) (lf 999906875724562492) (lf 1269787)) (node (lf 1515577) (lf 7896026217641687826484) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 1022435872199081998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057660081) (lf 8560226076996030562318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013838499) (lf 864790093561856052) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405495) (lf 8855355989767643299894) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608357357961290) (lf 1044959918857977888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974937) (lf 8191075027137100775446) (lf 974937) (lf 974937))))) (node (node (node (node (lf 1204359) (lf 139105000128732) (lf 891795194289553430) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1144014369970962486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 1144052856032051254) (lf 35738221944865) (lf 35738221944865)) (node (lf 16980353243) (lf 1022431475763118118) (lf 16980353243) (lf 16980353243))) (node (node (lf 13624369291) (lf 3309863) (lf 8191147090228696973344) (lf 13624369291)) (node (lf 130304007577741) (lf 1144040758115811430) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286983) (lf 1144052856703139904) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 1044959922079203408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83418980840614172431630340) (lf 3375445) (lf 855780690384879664) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 1135039059036340268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065159822) (lf 1135033565236215908) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056395) (lf 7674521152677973508110) (lf 2056395) (lf 2056395))) (node (node (lf 14832377997) (lf 3187075) (lf 8560289157077627813956) (lf 14832377997)) (node (lf 864792845361676440) (lf 1135019268363616308) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9003002018649834291348) (lf 1022401787874983958) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007219) (lf 7010501419716539875348) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1351813) (lf 8523751489) (lf 8191327228716233981974) (lf 1351813)) (node (lf 1035927981128999046) (lf 1144019867394883648) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115221553312) (lf 1135023666812846138) (lf 106115221553312) (lf 106115221553312)) (node (lf 16980353229) (lf 101163324637240) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3424565) (lf 8191210140623480274976) (lf 1171471)) (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 15638077641) (lf 8855464088253328293964) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 6493929530858903093260) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118209782145171) (lf 3293529) (lf 990893079265771576) (lf 118209782145171)) (node (lf 1098979476296204436) (lf 1080966172666970158) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174948553) (lf 1022407284762116108) (lf 16174948553) (lf 16174948553)) (node (lf 15906676941) (lf 720654009731645454) (lf 15906676941) (lf 15906676941))) (node (node (lf 6375612431) (lf 810742499986800684) (lf 6375612431) (lf 6375612431)) (node (lf 35738222026797) (lf 8855464075059188760628) (lf 35738222026797) (lf 35738222026797)) (node (lf 135804250415303) (lf 1022438071759241238) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 990873288056471572) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 335897) (lf 3293449) (lf 8560081968405024210970) (lf 335897)) (node (lf 15637749927) (lf 138552693268564) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 1135039059975864378) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967087313) (lf 108858295500860) (lf 14967087313) (lf 14967087313))) (node (node (lf 10805715087) (lf 3473723) (lf 828752495416639524) (lf 10805715087)) (node (lf 132504104607913) (lf 1135009372221947948) (lf 132504104607913) (lf 132504104607913)) (node (lf 1679437) (lf 1135026967092609108) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 7231916387398939181068) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5973155865) (lf 3506533) (lf 8191291218610912624696) (lf 5973155865)) (node (lf 135802102669463) (lf 138552827101230) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 1022401787338113038) (lf 14698569875) (lf 14698569875)) (node (lf 1958119) (lf 8117396132835138928654) (lf 1958119) (lf 1958119))) (node (node (lf 1319065) (lf 98964972404782) (lf 1319065) (lf 1319065)) (node (lf 69823350956079) (lf 9371783759039157452854) (lf 69823350956079) (lf 69823350956079)) (node (lf 5973385241) (lf 1022413883174158368) (lf 5973385241) (lf 5973385241)) (node (lf 8523800663) (lf 7010456384819777716246) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646745) (lf 3522847) (lf 8560289133987883630618) (lf 1646745)) (node (lf 12550758539) (lf 1035953267547095140) (lf 12550758539) (lf 12550758539)) (node (lf 12027664485213765386246) (lf 8855401031261475225664) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 827491) (lf 1130525565012131902) (lf 827491) (lf 827491))) (node (node (lf 3422773267) (lf 3342661) (lf 7010591501604692099110) (lf 3422773267)) (node (lf 12148170915) (lf 1135023665873322028) (lf 12148170915) (lf 12148170915)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 8191291194421656813580) (lf 909355) (lf 909355))) (node (node (lf 12550627475) (lf 3539307) (lf 999913472794427452) (lf 12550627475)) (node (lf 35737953542185) (lf 7527109350565335220276) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307530437) (lf 1022399588717477908) (lf 119311307530437) (lf 119311307530437)) (node (lf 8892402629997261095088) (lf 5903633724897170210836) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 29140078370853) (lf 981883683739484212) (lf 29140078370853) (lf 29140078370853)) (node (lf 105565935583414) (lf 8855392018564662329398) (lf 105565935583414) (lf 105565935583414)) (node (lf 104576584825607806998102042) (lf 90166597746724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 958553) (lf 6789149499130388987926) (lf 958553) (lf 958553)))))))
set_option maxRecDepth 524288 in
private def p38659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a435c531985b60ab2464c137133623241a553179182229e4c288a6a62b00ec020853b0a094c4e2158e2aa6231d6c29a8520a1ff08a487f51c784ea471a987c2bf05694afe3ad92bea61b1d5c3be530b8a92190c2fc4603807a00ec00c8017035a068c301818c8b6b16d43da53098a12174a97fc20525fd4c1e179831e861b0c343da5305902209d41f183a4a5f74a6c97d52f1807600fc97853038c621672980c31f12bb25744c288c0a46709cc1df9232a5ff1f0433f8731058209bc1e18697051e4bf64ad899b11494bee178837906914be638c8780a5ef18c42cb51e7a3ce1e52920c6510cf10aee3a987e50452490415d48ab934e22aa97ac2451c494bce29d86350a094b8e03292e3015d4bc613c82aaa5df14bc3bd52ed8eb220ca975c7570d854ba63ad92c6a5cf26144ae4bd187da0fcc5e8485b9326216c03252bb8a524aec03252c180ca4b0410352e582ca020a43cc99f10f14b260b792c89313268c4c48794a3f7035c0ed486f927221964d0886e85a721948fd82d2a5c74b3c42c52e1910a076a96fc4970a454b764cd88c8a5b71f044c5c99b13161e5245ec9a3117924ee4c9893aa5b325a446f52d78fc616b491c86b6a5ab185466652d380a21472968c917259f268443252cd8e3e1c5428f52cb82e24b260758082a58f14d43bd52c581da020a961c0b705514b064478858a57f14d43c0485d80ca217449e52bba576216a95ec93b2577264c48c52b985ba020a448c99311212a3e5478a9101054ade40a881908094ad60718082a56708941b852b18a82020a957c17301054ab617082df01054aae0a8815f0b5d4aa61d492a30bfd167e1ba836d021205940a145978b2e1e742cf52a786160c2492652a5901e0bd40bd91d30bf24a8e47188f312994a8640a87e90eba20ca94ac7e7252948ae409922aa4fb49f4419492f933624ba94fc0ef01054a7647988e2a537232c4b4c98512d148ce40883cf24654a669258724a52f1c6c3d7860ea52b04dc1a7529388ca00c2924c81924914a4639b881ca51f099c1cf528d8a5e1472945c303080d4a2626684faa4a312ec041462389a21544311860ea36b20648da83b9236e0c241859250a3c3206440f88210f3e4782943c85d00c946d640c872304fa09fc8da5285910a234e4c988d2a507099437848d792a6235a940c5490b5d49fe35f86eea4fb1e9c1d9497b92f61c1a93dc759106149e639d84d724c949de30f881f0f3a1822927c8190f660c24185924f0c21498e931892ea4eb1e7c3d98598a4e31d1c938527384f249c605d82a89287269c4a1526f8eaa47aa936c7c70c7a207a935c81923a949a63ac8836a4cf04240a450038aa6155401842e984d20b8a172c2e900f20b922ebc3ef0452400a2e8c5d70f4a1742932c75b0e49498e4cd89aaa4c3136426a8030a4bf1254291851901c6031292ec6890ebe12543f786c8a48f1334923525b8fd620c292cc25f04b21aaa92bc6890d1a08ea4bac1e7071e10e242ac85512ea1c1a4bbc707056a25dc4d188aca373096c171494b929646e48f5485190a2252a92ac0bb0555494e4d18944a4a31374927c4db0061493626984cf0061213e4278944a4971a2c34680309223261448851d58c664752924c6371041491e3a39204a48b151c30a85f6a48702fc28e48b38d0e1d04902485390a622ca920c6b9247f22bc4b3c99b12cd48f613a82b4a47709bc16182b487330e64383523992d2261449852378e321c541fb83b2a44f20ac91382b4a46b1c1c4a4898512f548ce17a83a4a46309d417a83aca45f059c0a0522d8a8a16b2915c62f104522c64c288b0a453203413a83eb057a20ac913c8b1130a26b2912c101026108e60278238a44710441c2485d9302217235ec04f0d7a08ea19fc03f04b207cc10f4335866a1e7c19f5221809e096c11c521f90de2684441521d8aae182a083c107020a1ed290dc2fd076548660a087f30285485e17d836ea42b1e9c3d985ce8b77199c3c045b38b6616ec3da52138eda14a2908c03d02d6020a907c1f3043a086c3e68338a41b07cc10e520b84ca1bba904c25b04b20a92903c513240e125c284844509f5481e25784b109f5481640c82790e49000600780010ada1172901c04f04ba020a900c25308320e128ffc1951f2547f62688724a3f7268445a51f980a212d404150cd8ed21db486651f7831e0cf28fac19b0679223e4d0888ea3e7096402781f3047947c6027825b047d24064cf8900a3df14e404151ed90261cf43e2881ca3d720343f083f3105547a625f8082a3cf262c4cd88dca3cb154430d91cf902e19348e748d9934e2362427c84f135146ce8d98610a3c745b477984e722dd471633f87c10e6247128f0c7110765477e17e833ca3bb250c2a3845b10aa247c2b846a98d0e1aa28edc7f30f6947660fe82bf051d475e09781a6a37f205c8df51d58e8620828e9c17b0759474609b81d68caf205c2ab8657239f135c30451cd902e155c32b84d70c21472e34384710d5d47264d488db9346236a8e3c2f307494716102869aa38709e41db51c182f609d42fc8793075946fe26b85570c2146f638389a90733268c4bb4397873201f41cb51bb901e05ec1d449a5934e2692411c7c7104546e642889aea36f183c3d983b8a36b183c8d9c55d0abe00c28d8c7ed10711bae03b807d05d91ba637480810dd5) (ReplayFast.packedGroup 6 0x1aac8f991352476200c40291010d6a456291dc445092d44d62c385f08c4b306c89887610caa204c6018c15165a1d4c50c8a1710624cfc3cb87a30136206c03c80df0c4a08fc37890d3222246a48b5913502b6089c403923b241d49de3b08830a34f197441846258a8a15243128bfea263306c60a8c03165a1d4c60e880d0c920fd44cc89ad135626a44979253226213869738c150ea61a04393873d0e861d143748c0f17ee2b4c3dc86cd04de1a544bd845b09c613842638bff234e18963128c08a347187c3045165908a212a898cc030c9230543f18a1724be1f1c3e28bff0dd2303c2f885450d9a17748b29131241e468c12992ab2475497e40d92558c6648ac30f8bf717fe30244b8c4c712e149163af925ea47701249a5523180924d1a914c03325c5489e40892a8a447203491351c187d2470204dc04b0135484e00e92dea41f1a0496b520787ca4a922cfd3210b3d46ce40b91b2a3ff00fc90742bb8d020aea8e9c81724ed471e40a927ca36f094c91149b78eaa48a24dac051240d269e2549212934720648db49a19022474a4cfc80d26a1266e34093349333203499649939022471a4c8c73b2631263e13392c8931b203498549878e9e48ea4c2c74724a926061f1923092e3203c9224001894a00024b1c19123fd0ea640883a88d2b19fc34a411b806a046a35bc6810d6d082601b8208841700dc1054207806e081a22fc03908bd117601c845c88c300e423040ab806602aa056c0330159029e01980a6815300cc05440af806602ba09cc0450271047e01a811e845b011c116422f808e08ba115c047045508ce0238232824700d40914231808e08c2090c0350241047601a811c8903012424044838092120a23fc04908fd121e0248486890b012424246b98d021ae2490c9a3124125664d189589117269c44541f1934e07c24aac9a712c524ae4d3892a918b269c46240159302005247dc98111f5224e4c0889290d32604434491b930225c245bc981116d241e4c0891a920b260448348499326212247cc99311f122764c9889c90e3264c43848f393262412467c8f3119d230e47988c2915323cc454487f91e621fa499c9551265249e4aa892692272554489487d92aa21f24bdc98512f5256e4cd8998917f266c45f49239336248a4a8c99b12b523be477895091ff23bc47f497391de25ca4a0c8ef12812476477891c92a723bc4db490b91de242a475c95311d522e64a988b8913f254c44f489592a622524bfc9531369211e4d0884691ef268447b48e593422392422c99f108922664cf88988f2b26443ca497d931e1e524bcc98d0f29222e4c387948e0f25fc383486192fa1c1a42fc9790e0d07c644581f080cb2184032485990be019242bc85900c9212e42b8064802b212c00a484d909a0052424c8490029211e4238014928b116c39787bf09e2028c15581fd0d35238e47188f3136220aa3c6c64707da05ec1d38793101a0ea4382878d0dfe20ac4d489a3128a17fa1d2c81107490eb640883ac874f20441d343ab90220eaa415c80d105517ee40785fa8bff203c2ff45f7901e17da2fcc80f0bf117f640785fc8d2f19fc34b46998cfe1a6234dc67f0d3548be026922ea5db205497652eb8d124baa992c52f26494c7e39c931ea4e71d1c93953158e724c528e1c819238549a640a9268a523204c948527b902a49ea92dc81524b5486602692188d7b096c35e535584b208e291bc303246d208e4098822a4db204c93652598d0e4962912c03d2449499e0269266a3ab204c8ea521d902e487290dc8192435483612c920c8477013c11d423d809e08f2120c04f0481125e0288496906b205441a4833902a20ca41bc815106d20c640a88309073205441c51b1902a46c211fc04f047d087601f821c8c1b205c306460b902e182a1ddc8190775184640b86108c13205c304460f902e183a40fc813103d07ee34681fa88a31a2c22846c98d121b220a1c04d028505160268144829301340a44147809a051a062c04b018902f601d80bc826300f40984141809a0502355c6870d551b1e34486c68d8b1a2436246c38d121b0a360c6890d81086e01f821a844700fc111421f807e087a110c03f044111d6020847488e701042394479808211e223bc04108ed11ee020847a876720641d943b590320ed21dbc819076d0ee640c83b88d5b1a1c35646af8d0e1aba410c81310412076409881c9037204c40d4623902e188a991c03f26454a5e40b9296a4af013c92b53498caa4cfc9a48518a6a7079421f535187ea1924996534f8a9230229a6c8150caa20c499f87a3013521164228014a697036c9a35349818a00a424b5347893a4aea04dc0c50132026c392534580ca046c4328858a2171da488553438ece402a885c76d22154d069a0934316960b0c5755343858a0b2455d534199362db41608b1ea67f148428f844b092d113624b868b089a1ed299ec71d04fe09f43da933b8ab2156c01853398e3a1c6c050924aa12b4ce4851842721294ce6214842b22254cde0d681a7012202f299ac7510d714cce3988205051d4cc6407880d1a354cbe02885d0a65b1d4c3ee882aa6571d543a88b6aa5bf00a426c92dea65309e40c882a8a64f153c2cd53258eb6133428f532380d6008410f5321809a013c1ba5053a0a63fd40e18f46a63f1d6c98ec52f0f014c6e34087530fca)) (q (ReplayFast.packedGroup 6 0x42c1da53bf85ea4a52940c13725014ef65b68c5f19e209d42a39206a7771c8c1544cd58a92151c66a53b9826e1f9c94053b782ce051a9dac8c30f294ece12e823ea7631c2438891c6a5331e5c3cf883303171c641d94189831606241d89298a75f1f3c0978598a6f7178c2a78598a6d71f3c19c536182de0e7281fc2fd06713de681f81b71ef14d3e0b18140a69b08643a086aea643256c46e527d84f20eca8d7c4d10c52183a8adc2fd0f69305613c921a981309f413f900297ff083415244e189c24dac9d38c1d235e30243ce84e126d62ffc9a64c0389a24c825ffc7b70f3a1e5c60d87c70f8a2ffc6078c150bb6177460184950b9d30562a3862f26c13026270936b274e307460a86470c923024601881722b5305660d8c1524fa302260ad33517ee30549a78bfe982b151c4b8894925ce47b440e8c15181e200c9bd53ad8a5a187433b53ab892a14628adc7ef09ae1a242ab849522b6173a9d4c44908e54e9e3f4875d10614e963a380bb0a014e8e3e1898aa4c7498c2d748f391e624629d0d2e70d294e7e23e85aca73b116c39787bf0a8a15c4492891f25ce24ac34a85ad0d9611f4360539b8c6219ea9ccc1f704354e5e0c391b4a72b06bc2d75293825e0bfc949859ca727116c2b884ed122224929c8c93312f94e3e3dc85490bba18ba9c6c4c10d814e2e12f86f2a713078c33d5387825606b29c2c25f04714dee3df937aa37f01fc2ab91bf091217a42e785d12693042490c44e189c2135c9b591d318354b260f2867889c330249b584e10c8a191c60193491839138660484e11806152460d926d17fe1eec96453838c6e19c2270c4e10a624dac03f84890bd244043cb8c1b103a1c243878518a703117447f8064a6ff1cf49bec7c510354dee39387430d2a116c5fb5373813614729b5c641183649b45ff87bb0c9a19446048c030a924b262ee91d523da2fdc3178c0ea4fb18ac40f519f901a0fb4179882b131226a260ad1ed103a303c3a187bf17ee18be22d92c88c4b025c06244e18c4a2cb42708c150c5e300c93e8c150c4a2cb4270919e8c5f467c9a4862ea33f306c9368bff23aa47b45fb8c0f08f61b3422d919ea69704240b28140a68f09ac376530b84f20ee2596c26b0de1267e133839489c319446018655183a2cb460d880d182a19044cf934b09c12b4e318859893330fb4471878c8c4b2b4c4cc8624a4fb19143248c09183a497e26b92770f4a4c2a317d27d18391896569862500fa30543178c030fc61bc48b5916302e217bc5ff85450f76306c9bd8bf7268e49dc60e8751107a2fa49b9882b135a26a4973925324be303c9a8c6cd142f1cbc50b53478f2e1e949b59350a2d7201c401916aa2c74d1c8b1536b8bb605c42f7937b17fe2fdc3dd936b259318549648970a6f714b43198676a6f3086419b462f982a17ac9a48c1d0fae1d4441e8c1b17d2079c33c867526e614b430f862f10562fdc6048bff26ef26a49bad25312e12b4e3208625182a1a043eb86550c9a3074604880d0ea220f460d8be903ce4dcc41589ad1352494c8ea8bf715a62cb29b9c3cd08714dc6316867aa6df18d433d536d805203129b5c45308b6303c39e86a8a4bf1f1439e925ea6d318dc40f53678e1e206a9b2c52d099a14629b1c7c7103d4d868ea8bf6a6bf0bcc1d6535d8d2a4d6e2b89359924e257a92ac73f0f9611c435446258c4a19044ccc999183a46be324864724aa300a4ccc64124ee4d243d28c030c8a4d32312c6250a5a2fdc60a8b2d0ea61a049a591af183a20341fa8999135a26a460d925315a630249abc4d723a52b4e263897117fe48ac393874512f609bc56951af982a2cb4312934b24ee1e9460d91af26a330248d1c4d7234546be60a8b2d0c4a14b45fb934b0ec249dc9a48c031836051c3d18797102a14dc9a78bff0be246bc2ee8615235640fc33681b7219d4d3e317881ea35f300c5ff85f10bba458c7bc8805013646bc39e86e8a69b302426b930aa69714b45fb86550cbe193460e8c0907ea26644d48c1b24a625c440f87c717fd4d263b0925a8c731d0c31c881aa68f20148d7533f8e86208299ac7430c7e206a996c4c70bed4c8630e8608a6331c5c418530b8c421822971c26104454b7e13486eca5af0b6416a8082a59315c4954c923128d456e2ab86110f6a1764087922e8c4b18948ad92a58fd6194c93b515b8c4a30748ad864124fb191c92acc0909ae155c304861f1835440e0848140a20317442e7855b0281286632585570c11285e22d86948c4b189450c8c1b24aa456460a8b2d0ea6285c384870f0e7a440250bc625143249548ac8c15142e1b344028c0f0caa440a50bd2550caa189450c8a1724ab189450c915b983630545968c1d101a0fd44cc84e1935a26a492984e124aa208250ccc03143219043248645183a30243b0933f09ae03849a45103a3e2305493b91030f2e1ad4354923b22b5444613a83ac942f18948ac91f11806051c60a8b2d0ea644448d4916b208e089c4038135235e17c450b920f0a9247946044a179432285c9188761018e4d328acc2690de144c632a92768a371c5c28d46259806306c31286410c8a302430f91e50be219c2312cc1b2262305459687530c4a1c24387873d0dd2440660786cd18061954418916b0a321e94403847d241e468c9a746259836305431286cb0d9a303c3e286a91036) (q (ReplayFast.packedGroup 6 0x50aa9dc495278e54dc2ec86c9245e097c0158238aa7305940a3524f8c2213749275537892a1fbc2e751b58c0a46d2970c85b25c154d63a082a8a84f2064a13549584ee09eca4a51cb8f96472a90ec64b243954ce26b8518aa63540c34b552f84c20b8a601c64b180554b607782e2a60f0e04983552b86060ecaa94c4ed0a4a1deaa93c6df0eae1deaa92c5eb0cf1496e3ac925aaa47200c2b855218ca64e9aa42c655274d4ed6a4282f12769547e9d48473088a173aa8ed2e71291546ea8b84f0aa331a5427695179226257aa8ac64f1061544e1328222aa2312ec23d550f85e2222aa86c8150fda542e17d87b4aa1309cc1d252898a5a4a228e8c3f323a1541e4ac8982aa0b1b4c34a550392b2265aa80c301024a0ce2a7fc2ad0552083413d8030a9fb154431393aea7af1d049eb53ed90324fb2a7dd31b045225ac467834ea9f30acc11554f78636081aa7ac10d02161ed2a79c02729e3037c062450582ce17040a144fd8a0a1c3c27e54ef861209f41dc54ed823653ae1c288d710e908b635a822ca9d3009c0178475017a1f2c10794e78e821aaaa72c0030151538e01980d510951a7634e84f508e95286a508856a9c31c443918500a9bf05bc06f92508003000405454dd8846076aa6dc32d026152f625d87392979536637894d78e6a1bbaa6ac6690f0122e63e686ae8a43045418d856d0b360cec5d2451b8a361482167c85911720b3a5efc3df07a20f5c5ef54b9a9722232a1bc07d286d5336a66811ca9a71e5c3d28598a9a31c2438b8500a99f18ec2cc54cd91fe21daa65c4a110b5532604082eaa98f1fb441a54c58e1e1c8c15243738f92206a1b5c3730f4e0daaa61c26b19a953060ac80f50b5204e2a5fc96912f152f634e8474a9770bfc182839aa9732264116548181ba5202a5bc6a508ed043e08787b4a96b03d408e54b3810a029aa58c1f7043d52be351821ea95b1a9437954ab823652a600580a6a94f0d7c1a987b49123224443380a6a94b50ec08e54a381ee0472a50c8650239527e105949d845e2264446549b912a21d2a4cc34303da08baa4bc7410e4a0a643555495860200c2a49c7b10f460dc2a48c261043d523e930944ea91b1f3c0978339067a522e131821ca90b0bc41bc831ea4a3010492848139032204ca429489972a2bac1e08c24a90b20644099485290f2e141df8acaa90b2064409948387860ef456f5481811e02f2a3fc247045d51f631a93a4a8f715242a28cdea8f3479c4c954778fb61f646025475819a032c84d547381b2033c79d54719d22388435a8ea6a8df15ac08e546d81c24adc04d546b86ae051aa34c35702ca0e72a33c7bb0f7a2eb2a32c7a70f66174aa31c275057148ee257923aa8c3256c4d5545f83da081aa2ec29b0439516e6ce831d1c1d516607082e2831718840c551db90320c0c8ed54578f3e0ee2a2ac5451115514e0b18146a8a31d7c11b86c88317062c31b8d16a89f1d7c392544d87ea512e3aa882aa893070c7a054478f920bf440e94458e220ee29f1c3d927c5510e18183f7076951061fc943ca87f15149ef543d876a0edc3d3871910655036397940ca87721a4439543985e60ef41d3543780ee0baa0c5c63703154f9626384f0a7c704dc3f3943083174f9432a8d2f03160f8442889af16da1d5441587df27c550d606a852b25a202aaa19c109028550c61bc942f85e20d2aa16c7ed07fa20caa15c3ff1065062e31b818aa8531d1440e542786061ed20c5c18b19354fbe3e787b4831718dc0c552238eaa488a9f3c30307ee0eca9e3c75f0fde12543604cd589821bca622c2050f821a5a2d6c2f11315062e2d6818b0c2619449f3854919aa3114316817b278d4f9e30985f90bee05ec26393eea7cb4f949f1c6511a0d062e2f9818b07ee0c0c30986510c6a0ed40bb93c68b5b19542d68851135e194462f8d2f1a0e0fb43ef93e710554dae1c382fb26d516b62f9818b128e24bc4a488b10cbe19843288d2f1a0e15249f187df07ee0c0c2ee85ad08fa48dc1d9843b04da1c8c5b682bf0a3a0fd43aa80bf057150961fb93b1870e10e294cc3f925324ec440e5423879623ac42654218fae262aa0fc7c910395076182823aa8370e1ca0cc2fb27d5505e1f48275134150563f683fb0ec220caa09c17b07555046102831ea81f151c2fc540d88b61a6aa05c2190679502620393caa7db0bf499e921aa7d704bc9b553bd84c20baa903c2f507ca481a0c5cd170316138430986312779062e68b93ed09c2062c69786310c6a33c466493eb12e1501e3b08836a80b08a494a5403a4c21c92a00c8cf0f294ffe2ed85aea6f31f349bc53fd881210e29fdd33d07714fe629684cd27571d7c9d553f78f9a1aa29fac7010bed4fce114900683170fe441a88370f4e062a9f8c08f00614fbe31a8c32a7db138432a86511a2e34bc68393e527d721449f4c9af23d64f9e3aa8b6ca7cb152430985f7098e18d46644b698eaa2da29f1c63119e14f8606c81daa7bf04dc9eec5dd0b5d4f6e2ee8570a7b305840a05207929a214494e89af13421bfc8f5494b82f6481c2fc86ff12954f5e10c86aaa7ab1f844a38851131626bc37c91eaa7a71fbc36153d18fca4f3e114931b25374a6c1a453cd8d021f944c553cb85fa0ed29e4c27f076d4f1e2fd85f9098e152465753c584de21529e1c8e710e2046a9e0c14924ce) (ReplayFast.packedGroup 6 0x36c42556bb897a17c2b46c3bd2d195ae695686f0ac9f12ecb2756b78b0a164c3da56b58b4a5ad4ab4d5690bc15ad62d2847ead67020403d829b28ba5ac601380bca7ef086c9fb821cad5f020403d82e2ad5b07b410456ab8eb60baab54c70f0a3d5a9e133842f286e0e72a37c6a5043d117607b815928dd002601c88f910b6002422e56a581c21892b51c31b02455a8621581daad3f1c2438c82a4ad3b010407484f7010659a60118474a3d303a4b34409f84d247a204ec09f013a1c92b35c7cb2cd55a6e3bc9158ad33409c0df8f1aad2f0bfc0185695899a1402353c0ef05cd13d627a86a708e95a4e07481acad2300bc10e568f8eb6133439c8724ad1b0bccafd959306414b160b192c4ad17128c2b484e52abb557422e515b9032456ab44c63f06e5481698592052d0f060c0bf924aad0b1ce4992968381c2026ab40c2fb066d59fe39b922aacfb1d3c15c51d18f3a206a43fd1d110fe26c48f5567b86060fdc93e56798d161a1c23b56778e7209a43bc925109f559d63ab86c0a1af081486b56738946589e2219626a96b0534a5a567182ca0d5c0a0566f88e658e42238518acdb1d7caa9566b8e6a1aaa668c69319a159a627b80bc821f0444087566789d259960439664a3971cfc8e55665819202a2b31c73f0d55598614c8724acbf12cc041565d90d62474293565b92160192b2cc1090345595e0449636855b009406242a385461c441565655920211fab29c7f10ddd59460b895feac9f1a94377555daaba1782b26c1730735592e24195fd08c1592635f823cac8f19442e95645897611dab21c4b5092d590610d9567043d58fe0b9963d898217c2b1dc5a1028d58e622284af08e558de06a84e7015158d604480a88cb7196c41a5633893a11fab18c26b010558be31385510c1d58b639a877cac5753d40a1562986c20d9c3da56278b5611fab12c10102850d461ac83510f69588e13291f8ac431544305561f84d60e7aa65c0492995587600c801f0105586e00b801d01050cbe19783270f69586624e8526a9574b3ca55561789d602a2b0ac44708e913e627c858708e5584e193821eac2309ac377432982620ca419887b4ac1f1d7c361409582aa528a049c093012a1c92b06c5bd2c01582e01a81db11062214432960990b6001408e56078d4a11d2a5bc4bb296d555e12c9556ac0b01e404080bd005211caa50c0352941580e22186b5090102ae04384e7015555fe39d957eac03059ca1955ff8076039404155fd91ee240aafdc3bd07a2264aafcc44908f14b5696a8d1aabef1cd497455f581ee0c6c08d54ad897652b2af9c6a3067d57c60b385bd028557be017802b08ee01fc09855ed81ee05642b5886f823a21bc2f055eb8b8a04340a155e9821248baaf3c24503da082aaf2c26b04c61aaa8f4c0ef23d1578e3e487c5043d57863a295df8f362072aeec5a91b8525664ac8964a413482411d55db812e492aaecd45b1ce5575638e95d4ab6b013402794929bfb56d46fe8e3d063a362aaebc0cb1ae9575615595bb0551574e3b58decaba3360c0ac8df099c71b3c67155cf89ce573606a80ae991b1b3c6464cc58d121b4c3668cc508b633aa5dec6870d122ef43678bbeab67044c92552f5ab663a342518e9e9bf337e497a8e0eab970c74a2f55c982ba05546cc55c790e60472ae2c0dd2b87023c06255c1807e00ec15555bf81a256f604480a6ab771a1c3469490ab73036c0668d74ab6f0c745d255b5ab6a363c18b8d84ab6b0c6418d8e009bf309441258df8ab6712ac2538e84a58307b496055b181a203646a854ab90ca52aaad7c0e105d556b61968ea4ab57011c0218d64859f1dac16755a9ab4e38e41238e24ab4f09541258e10aaf712ccabd55a58ef24d1aad1cd950b5235faad0c763268d567e03c8077073d56761588d7cab3701fc040839eab3319b440d55979b2215b473a4ca3994a1b346514b9197162e4422d8b88ab2b1a1c344826b0dde01fc1cf4ea58d0e1a34752559391b222eaac8ce471c8a139c6a2558f8d2637a2ac6c173073d334e343868919a61b3466853098f461ebc98485d4ab1715bc5d25589ab12200c4028e48ab1339444038ea6ab0f130437755858e0a17f2ac1c6870d1a099410f535d8e5e116c9ae55819bd215b46f8557f85ba1e02abec6870d16161c23b557b8d121a2c2dc8496859f0ac416752fb8fca0f5c98d822925f555e627984b708e955de16b826b0ef955be01e956eaaeb3a7c3b68e38aae708ec1b84ea584c6087a74ace951bc2109c6ef4e95885210ac7134dc19d2a3a942d48dc0aae3096c11d556f82060244925556d8f36206a1d3c94d253a0e9a0c2c185030200c29ebc7cd27ad49fe25a927e90bb21742f0556b90b2235c8db5569920a24f2ab3c7410d5155960b385c10289558e0b385c12ac312cc2f8527f84be49faaafc44508ed557647d893caab7135c28f45cd8b8e17343da555984ba08f2912c1612449555e0f9821a8c731f1c31c5555861209f41d955538d924e1436055518d5e0994354554f8e7e119c357554d8e8e0aaaa82c7b92a09552e07680ef0875552606f8624a49f1ecc92751b38e4609f413f91b2aa8f15242ff51b187fa46c2a8cc45b2a3155161318222aa8703bc3bd55418b3613e42cc553f8e6e507a9f7c54f27dd1e1610293b48f071e143848782a5df1ce4977553d82c6)))) (q (q (ReplayFast.packedGroup 6 0x5d6094813d02e95e6e2b8892712f95e66b4f877eaf2f47fc19a57958aae1ed29f2c61527c94de63e6934d27ae08648ae93792bca12ec15180b724210c1e18380308d8f1fc436353db8a8a4f6abc9c45b2a095e4622981150af1106620c8425216d3bae77584e51dd15e3e03f807d0de5546e22d951b2a094d663dd845b2a0a4d642bc578d8e52151c3dd84c708b65d0ca82817712be244c49384f10af25e2e051811503555b46b689226af1323742fe97878e02262abc2d777244d5e0e1de96f2af03177468347e38fc6262abbfc2b5247e1ae2aa6c6350176454caa6577d912a2132b83c2ff2e0d1e262a3874f04ea20443959227246a1e243c89776aef717742ba5779820604c2bbbc811128e25344c5929d0e060eb2ba7c741041e0a92913c6152e9d45860bd9226a2a7077c0948f9a9f67454c7d99160aeeb20440bd92358c2a131c91a554d8e8e1c64a68954d2b82084c8f75773a1a63d2c0e88ff8ae0f09dcb8357718e1e1c8c1555723ae460632bb7c03f00760a8abb6c18d020606b2b6ac0b9016a03128ddc54702f6185426396d523755d9e45c97670d555dae2249766a7bb1f649ee5741ad2e5d02bb4c53908ed5d9e25d8472aecb14b4b4a540b805a06328aec7cd28153bb68ae84e71dd947f639c91fcae971854ba545ad8fb616b2bb1c7ef25d55d8603e807705c55d7e07380bca46b48d4ba7575d8bba342abadd09f2092071c7f4575984ce0b8ababc20d05553fce0ca832d05453d167f981d11e895a6679f8fed03a242d2b38c1092ce1454e8b0856b0ade454a868cf471fea07448684f69ad3206ec0db8f68adb35b64bab4fb584260cd27d9cfb30ad23ed2babd0ab1fd6074479e56d9adb240640df8f189f3718d405d81ac9eff412c85581c71fd53c1e7bf8f9b03a23c1abaac07900ee0e72b90c37d2e41493e82c911b0bea44628d9d1b3249e0ee2ba9cd230d9a34a27e2c56f1f895d463d28610ad7f1a043f282292d7d5d2e3df845b2e965d3e2a3974e928b4b9c4888944ae9f131c2fe57438c2a5d0aba6c88b12ad5d2ea8e869aae931c5c27d4447888e11e2ba3c26707395d1625c8476ae871efc39486d30a8e116c26386952a3a17f2ba0c211066d5cfe0d680e7266d42ce7b390b3036e4092b9ec21100615cee2238472ae73101c1da5737983e0f5c5b8573582da04c286bc3c321ad5cce12e823aa71b17c4ab0938cae6348d42fe53738e321c743919372ae5f059c0a14d218d9e34828b0d1611f6e15b48aa572dac721aa425a9550889f113c2b05215a42a48bc2ec572b8de21aaaaa8d5510de21aa2b94c5f102ce05cc1b5571fae3e020425d821b0d555c9e1ec83dd165d5c9627e850100824932b91c0290ac15c861c08b7cae3f1abcaa8821aae3b0b6cb8dc73b0f015c6613a82f52e2f08a4b8ac349056a22c44654bff84ee2ffab89c16502855c46310970e8313135c0c4570fae160614305860d0abe1374018570d846e07eab85c55d09b61822b84c4d101761d1c2815707841a07eab82c68914ba492ab81c2fd261547be29e91eeae031d6c326851eadff1cec13c82a4adfb1cdc97696fb8f2e2072b7cc26b0de54c1e1de82052a12564c98356f78e6e1d1457e56f587860b041379332a85b50b438c83fcade70de41e79136a53708a494d96f18d9a4c6ab77c2792a555bb629684cd28f95bae31093969807155c60156e986060ee2a48c7472a9a524415456e78e9e1d5467956e59042207c38487971065474e30f864f10421c3c8e956e38cde1e0a958c53f25615b863238cdcaa130bcc1e09508ad731f0446f88dd25ce22fc34b8805063d338e3698ce2ac1709a4b5c555d82aa582aa47c689291d4fee40c93fa831320640c454fb894a5572194c16b065153b60ab94eca92f1a1ca4b53df8fce4f7a9eac80d27a94cf640c933c889b014422651c19022470243fc64910fd46d63f294fa8c0318048da543f8fce50fa4a5c6471295266632389988c5f1efc3175163a2d6458a8ffc25923fd5b6e17a96daadbf1cdc41056a382ae5a8ab4ec4b72d394b1602692c4ad030e1cb4055f582ae57d2b01c4a72c0502ae06780aaab970914ae555778e7655daa6fc26b29bd08b6125822ca9ef093ca7b54d9898253620c5c6410315481e3239206a75b19349d651bf8c9a46fa0f8c68503e144d625c9134934f036c4d3537d8e7e4df2b60c1672d81593e132964ea8df0994a37469d897e1a72b4dc4bf2d3513d625b84f4a95f0994a57561384c6584ab12c1612c4952b613294acadbb09acb2656078976581ab24c25f2c9113e625c84f8a8bf0914a2f55058e525412aeac70b2ba9536e0b594daaa4f1cd4a9354518fe25142a2ec26128b951d60679474a8e7036ca39546b82ca51aa8d1c64d2345266e3ee899a930320444c0555f895e557aabec4b92af94d363e6934ca6ab07cc9aa520d807e4832b6dc27307ce0e92b6cc1b703763d821fec3fd2a555a5e1809696adaf4934953817f07715b5647088510bf94c1e3de9306a6fb18fc9be486f82b221baaa7c7cd04322614aa7827b04ee00c4180812506795b4e315937ea38f0fe48e356d1a5460eaab67c84f10555b3617d838726f15b2e3f886c8a55f099c95756c988ea00a405e56c784c2086ab62c4bf0ef25b0e13486f2ad83170c0a256bf9312231c1a4566388e6598c23b56bd8952) (q (ReplayFast.packedGroup 6 0x62ae30e9880b1530b7c16d862127fa629e1cd807102e605ac33d853b2e7d6296c4c81730ce9628e41d8bcab14301e403b839ab13f1f8cc4b88250682158c31081e527fa0e4c3269898b13b1e0cb1f8678b137079421d586b90760f9c17a880d0fb61eec68386490a8a6154496892f30d5626633a96bb0ced625ec4887e2b12b0a5414e8724b12720941a0988cb123188432b5503942e540c4054fb5831e3ed4041588f865a06b2c46c1e5081210ea3f1c7e318996216910843e8fc762143f1587182065cd23f1c7bb177261c467d85450bba20ec68b87e3161e622e16d98578e764afa3f1c37b07ce0bd440687db2a120f04c2b88dd1a1e256c3f185ad0e6a202c68a8e3b1caa1b2c3ab842f0ef961c65dc883b1a2e2d8cc388b0f104a0d040f29889881260aac38c37b07ce0bd43ed950930ae237c46e8d0f12d24b74c28834930e23452c42c83b1a2e621467d81e5311152fe34094bf263562261f382f5104a1f6c1a0813730aa61de9fe893506ee61dac43c969263562160f288250fb60d049fe8393068220949fe837714f229dc1f38b6308121d5421d82bf255a5c6468a848d8dc21fbc3ab848d0d81620e31a98818a7619dabcdc67f08b65e6a9fcc65127f161fe05a84d30a0161ee39f924d30f600c2a9ac2792a6961f60b08144ae831f34a80873f0a0213ec05a84672e8200c2c3dc46709f550be1bd942ea6eb5e243229375125961e613c82e2b0bb1eec33f985cae7b1f34b9e5877919e0d2ac3ac2f507592566b78895926a161ce3ad9684aa371eeca8d5871844a61be3f786df25d55e263ed85dd0c8a4a02ac2c2f5101e05ecbbb97892b095d4632c84d72ea25fd2c36c73b0ef961ae4d5984f131160b63ab982cb0d31914c2257dd8292499cbee5867917e0c7a9cbc62b272d5dee3dd977ab0cb24b49ef586384ce4842c30c07705cd123e2478450b0bf2654405585dae9a5e4ac2dc2632d3e55dac2cc22911ba4b741a4585787ce60e2c2ac649287d614e3cb9290b0a31f6c114931b100a0d2296cc6cf13024b6498d582d8e6a60b2c27c6f910555616ac283acb09b18ac32b53518f764d42c25c7ef092a54dcaf485d8b093191cc22423f84be08fac23c2292f6161161f282f51022151c0bd97770bfe479e382870123ce2682bbbc3e505ea05ecbbb52fda5fa4ccabe5c7f12f9510f615f83770879610e1028c4512ba0c92ac9c2f304e608141d59593064961061f69508a72b19249ca583f8c8e4ddca26583d87ee4782becc72f098e19fc40687bb0eaa09d4bec88551006255c50b583b8e8a2082c1cc7312d7160de4c597a3928e17da954c575255217dab5cc2f30782542410296b8aa37116ca918a16a6b31cac26385472e864d64a8d81772f4560d61d5983391b2255ac18c2fb070e0db2c17c7c9103d5e1e0bd8811282e5ddc46e97870bfd60b636f877cb0570b6c21d58298cae064c8e658278e320aa2354c7350d51266e366899ab04b1cec15453c5898e4f12c11d555047560860c39442aad7094cab557098c525c22a09c8d928255cae0d381ad01220632b8fc21b2e3e5caac0fc79b0d0e483419b52ed8fda0fec976581d8c565b7a183c305060d606e3e49428b0331c8c26d84dd2b8200c2c0bc73710354c66305860d0f4a4c62c0ac34b3027233c49a581185ea50fc2a297c712595cf6bf2973cb01f12dc28c580d8c56207c3ce879f030e18ac1dc980b8e46183ac04c03f007a0cf2b36c4950fde59b2c03c7a710714fee3f793fa92ef1a043a9822912ed22e63a088b8b00b1b7c9e352a387a64a8aa94c72f08b6131c3ac873724f619044b8894925ce244450b86cb2a51600e0bd9074a7eb494c9fa57c79022236cbe358018eaa518abffc7f125d55ff612c823aaff702e4aaf9372aff3213ca075685ad0a4c7abfbc1872795532603d94c8afeb196493b56898e865a22959c13325655f1ebe38988ad2b1ce42979694a17b3dbc81781b721795fce29784cd27495fc617e8279240a261410696d6afdf12dc23d57ed82f6489a8d8c76123612c6e58a86cd16354c1e1e79306afd75dc428143fd84f20ff2a87c7db2a1d5fa617d812907160ce2bf3c4b908f55f6626386150a8e19fc397845b2fb2217a8ddc273077e0f4c8dd57858a8e5e12bf2c041007e1ababb3c6872fc95cf6b9e9766afcb456c17e855927f65d9c0c1821126755f8e06f809aafc3071c1a5462f8a8e18babefc06700615f762af91aeaef71514bbd57db8a8a4f72becc9230ae15f5e0c381a8af231344a3e54218d0250828ecc7350efe476435548b9843222e4bc8915ca67b1fcc99e57d590e22462953d47d254e5f4e203927cafa3059494757cf8a025da6bb48502af9b1c6c3da57cb8ebe1b02be4c5450fc55f1e381879107495f164228862af870bf41dc57c1ab2e39e2bd2c45b2f495efebd18578af7b070c7bd57bb809e014436457b982ee17e2b77d6ef09c15ede1148986af6b489c0da8970af6707cc11d57b18e961b3c3eb86b8af5f18840c3921caf5b03dc08d57ab806a00e42bc57a9923223e422f47e38d021f8abd3c1772873135c326860ca54705ec91392a328710c36016802f06195e962bc93e52f47045405181a2af43204417a92330fce479a3b2c45b0f7e19fc26386150e564b9c488897b142e1d94276579f8e621a52a70c0bb29c249c2bced51727c9) (ReplayFast.packedGroup 6 0x63fc320864f321a63649ee892d13123a849db8dbcaa2b5a242a285a10ac61f6c17a990d2a2a60ac320864f191263641be83cf302b60549ee582b8a7618d4c41867103be60aaa8ad90d2d1215142d083e5026e64743ae87e92a2a647e64488411a2d647631a87bb07420d04c8d884119125f741ff902eb2371f6c17a8811193634a41be8681323350041a5497d92fa642ac8bc53b0cf65d24c6685f092fb18d4b4485450b421eec2b182810fb60bd440883a10682643468d97dd07ca04dc6de902f12fa100c4999893322b19049ef590d8a8a1eec3ed9584b2176434c8492a518061eec14087db32162eeac89c26506696436c869907ad1264440f286350f76158c14087db1a16641cc7f5911850232046858a7114de210468387590a761ce4977878104d21954c87c53b0c6a620c338974925956436952968918061eec14087db1a36642e2a39584b21347545d859078c9e63f2c82c3c11645640e3d2883587fe20d2c80c1e50cea6264c52807100ee05b421f81ad066a0a6c99b58ff83ca19dcc4c98a5310614f403e915305ce10fac7eccfb31f7611432098f98a5a19dac7bc613305e346ac49c1e5312563d61c99560b1e7098421f58f185ea0f940d783acb1df151c2a28cfcb1db63741e098e0afcb1cf4bf258eb91b62602c66c1dd319963a636f86acb1cf192c2ab84d70cae54dc33493aab1ab345cb72937f103e20841e687c90e8a6352922d2450e1e1abac72c7db05ea204468b8d1516c6638e36794beab0b0f94ac2530585ea4c12c70cb211632617457b58dfa6fe0a046888b111572207c3e48bbab1bb62d431b937f179a2f0cc2e91d51741635e64986d31939496e329925ab1ab34345868ab9176d62ce3f798b2b1a3111423a49a191b6494c4d058bd8f96559ac53c871296962363ad851caf8b1cac57a5621a78e33eaa01c75b2805189e3139620a84718c48eb49d393a6508abbec2c3130e59f4bbe829100665f14b32577d806e5df4af3542393ae508ac33c2a50552083401898190122183ac27c5990b3a17b423a584983e651babdfc67f0e5e39fab42d7bf09e1481e26b864d0c2147f638b85029cff20443aa827512f52ae63dc82f506f60814a8483c130ce237243fc5db0ce90a061f3882507420d0441e883b15720a0464d91fd191261240ec84030c8e481c0bd98d518ee18c429a8e7f0ca232042a498bd10fd39fe3ad8e7f1cfa41dc8cc91932d0a06446358ef989d23be2c24c83d05022ae48fe8c891076326c1f387db05ea2044323920702f6635463b86310a6a19ec2f18c810a92613c4d0c5ff0e0a26828fec83b107a2ae41408c9b23fa60a60ef862109ae19343ad85353052146433891e52ac160aeba485f0a3fb20f455c82811076627c64d460389721672140cab910760f9c17a8603050247f468b817b31a2505c5b651fd8c061f8e0f293ac8503180c31a81e515720f9c41287db07420d0429d8739262a19ecc3f974927fa10241bb8173305610ec15f82df05c24ab4b0e839b004227b414087e30eaa5c645308a9b025e1a243ab97bb2e561e848fe57498e7214ec26084b92e924bba301c1e5157220ec3018cc90fc633c48f28d17098e191c903817b0bfe1524683865131751f8e55c87db07421eecc2487e2a6ef4ddc415460383ca20941d083413112180ab5cc61514c1180e0f2882507420d049fe85352d7218c433b8603311a0b7cb9f812f314d5ae6c5698d715720f9cb5c817b31b9536629a8679087e4afc3c1870f29b16276c4e843eb1bb0bd41d6898104e62aeac6dc137160d635ec5688dd25ba079455c83e7104a1f6c17a83a106824ff41bb834b0a6a635c31886770c821944c6c817b253a26c44158755317e2d7ac6cc13719f5635e29a98ad03ca5ae40bd88e110a22ae41f387db317e63546548cd7098e194432386770c2617eac6ac7db0f766122a6cd3ab04d65362c69d4812ebe136428f58bb8c6262eac4fc535313d634641d87db11be2374c5f896925ba341c9fc8d2930a22db2c67c4530b3963361c993fcb197191c90385fab193178cbecc6510ce15ae655c83a10fc6337a55cd8b524da5ae441d86372dbe208455c8ba907825bda55cc63710421d14b6f91d52d7247b441d97d907822c5457998c915722c32c64c81f0f3a468abecc637103e1e74b6f91d523da20ec5ce8bbf23462edcbec8b26b18f18dc41056b9ad7262d63e49368ad7318dcb6d96b9318a49b48ea91ed107620843a296f7161a2c545798ab9afb22ae2b6dc6372dbd5ae6c62926d23aa47b441d83e70fb60bd440896db11ba22fc31b96df1042207c39387b72d72631c5d4837b316a0c7ac63c547131619fc7358615197d5ae668696b9176d63163269356b187192467d58c18c62153c2f193aeb09f4a744d8883d0c86613c41587b90ea2324464b86df2bed62fe94e89b111c221442a48643105662f637e85feb09f4a744d888dd0a92190cc27898ab177178c33a589f8c42627aa5cc1ed2972082ac5bc54f316d62e639b92beb16f178ca9b58b59076081467253a1869208940fd497992f2200c9d058b3892a1762c58c75b25dd62be06d8856b15b18840f28535313f193433b5897ae3a1df437192b0a39b135c29a91cd2d4a5c02c49c621314a4ff2c35c07102525cfa3f1c7e3313e625cc3581e5312562a63aa887eb127624c41283413151))) (q (ReplayFast.packedGroup 6 0x621a55cc2f530b24c12499c173073921fe9e6885e8fc754544a793070a8e18548f68979192621046924565887e0b6c99b44dd85b64afa0c0c87f0aca0794c4f81810aca496c57887e30f761f6c17a881119f663642a284dd100a2d8ca5f88cda90a345243fc7e315e206042b2925b10fe193c1d0926890ff33ec644837d31b213722b2c1810aca193c92f45658fc606049528af119f615143dd948531c913761f285450f761f6c17a8baf06961a044668d15126664549d344d199022104683418195e20a040c08bcf06f61f8c68d86210f761f6c17a83e53122342c09b8baf06961c0c46388db2f4e0eb20c0caf1050221fc693856503ca1f8c68d862109a22acc2b187db05ea0e841a083e50302342cc808545026e1904c3b93de8303188450c921d0e1e137426d81812e7921fe578828110220bd43ed84d1199a1f8c68d86210aca07945cd8bcf06f621fc69783a106820f9455c9889164521fe3dd86d32f2661749738545133a342c405864b10fd2e6e33f856503ca0a0457887e31a3618842688ccd15662abc3dd87db05ea0e841a083e517364ff4c66837707222ebc9588d0b0c9619da5cdc8111a5e61742a298911a1515961408af1193e0e841a0840317660a0457887e31a36327c1a083a10806253c5cd87350c420f3c1be87bb0fb60bd440887cd12fa2c8c91983bf11ba395489b917313162ebcaf285651a160e742f5917097370a045788c9f07420d045cd840317672f3c1cb978297372bc414084d1199a349c22d867f0fc6346c64f8621079e0df45598aaf0f76158c3ed83a10682100c5d78d0b14321c3c2238b9b22da0efc5914baf85ea20442a2813732312e6e3108a19243a155c39184db088e0604c33914522da099c211936121712bc63f18bb309a21f6c17a881123da62d431b983b2db64f748e996e5254a1904c6a83cd15e22e6c5d78b0b19ee0f046d74baf8fb60bd4408985d157215145814b9b976a556c5d74af1996a2bc455c8b9a976747b426882810fb60bd440896db316a18dcc63983b0e1e3a849ab8a190c820f945d9854531da36ba5d9c2811a062c2455c8bb2aab71514c2e4ea187ca637a5e3d6db050262d431b861d26fe60ec5e383e510823a82a8acc8b279f210468c47e38fc64f3c14095150fb6134466687bb0a8e556a4bcc7bb12f15456b6d87e2a79f4f3c2a387bb0fb6496ca8a955b8c2a5612934c34107fe49a2a8ac4d10f761f6cc348cb0a79f1eec3ed8637302e1e5cba0927a92fb4f5c36586df1a5a4f3c5b849798cfe5e6c22d872f12f11f8e2a384d10f761f6c17a83e5308a05ecac286412f0a184c3f193a727ba25f466453ddb18e1c2440f879710611f8e1a083a1050213443ed87bb30d20f9417a817b2f0a4f743f18ccca7bb4c1c9d68c67108232ba983cc6d1082332a4bec4d10f761f6c17a881116aa638c66347e383ca151c26882810fb60bd44088341318e62d431b873d0e8a6374c7087e3079a10e421d8267073601c40b5973e8fc70f042a384d10f760a043ed82f51022542455c88dd1986262c30a8e6a8c3b2f344208b9689a318744be87e309a20dec2b187db05ea496cc1586410c9e475467d98d907ca4c1a30ec61d23aa25f43f184d106f61f6c17a92a50c6a07941f298f90c82193c67d98d9260f1514c0a461d92fa1f8c1d0834123aa1874c8f497d92fa47542f987e30f761f6c31a81e5254a61a4c7e497d8fc60e841a093ad12fa4f74c88497d8fc61eec3ed83a106824cd43cb974110691f8e140897d23aa346c3f1828123aa134418783a106820e5c2019783193d3a861408c9315722bb24bec7bb05021f6c2a391d52b0a184c4be95151a5e07944208c9e899f14ec28084fd29a2133cb2292ee978f0a0464e8d25260e2c824bfc7691c51253e64f88411a5d187630e97a08c331d7caad45f7897217c2268c4d11d4247541408bcf081617dc26f87bb0fb60bd440892a532121514c3486191772253c327897f274e210c5e398e316513a8675084d10bee184c1d083412f4259dc8ea8bb8ae831904c22567786820e8475093ad09a21eec3ed986932113a862688ea09b731ce43bd96770f0136be1f287bb0fb6604249ac1e5322d13462fb8daf0c26158c26892a50caa63fa268cdaf03ca5a2430987bb0ac60a043ed82f510220e841a08aaf15660f94a8a98f709a2300cbee9893320e19042a285dd026e50fc49689351312233c33f8db90696349c33183772e8154563dd87db31f536be30996890f76158c3ed83a1068236bc9d699070a8a1774bd095150eb260ac97786410d9661149ef8c8912560df4c2f5515a7ba5454c32c84119115e86268864f32061822a8ad3dd0a8a1eec64d8d17079e04dc32793a732354f763dd87db30d14eb632987eb106936beb4487bb05020e841a08c9f08060f3c4208d2f0a7625f468d8c032fba5e44c838b230a8a04dc6d797a092fb1ce429d828115661eec2b187db308a1904c1598830ce21334974931f0bd6078cb3b45f792fa642c2a287bb0fb617dc0f291d52b0a4eb45dc45f7a7ba18d44be990b0a8a16843dd85630fb60bd44088341072e5454c1586410c9e619492989890e02392c2fb990d86fa2e3ac32c54530c954564be91d5172a21045e553dd92fa3a861408dbda3aa2f3a4bec97d0c6a5a24c8585dd0a8a16843dd85630fb60bd440883412a2a) (q (ReplayFast.packedGroup 6 0x1e4b22c6ef0f0515e62a3845b0c2a15e2b18c73b2d3e1e02b09c45b2f3a42e246ac89311a95796310955b83ca19da62ec79f0f2e50941c383f72886063c62e54bf8ebe1f343ce87970ca254dc24a85e928a252faaa6c2c32cf9317662e9830a9bf0b9c9a9433381761e743cd87990f2e5c248d79791066612dc197839329bd54ee2a397a4aa2b1244aa954e98c6a19da545ca8b03d218927dac3872c025e5c1b84629928623648e043338c5202ecbc89709096e3ed40d683330252537e96b82a29f6b07740f08fb4a97f1b243609553046a1bcaa06c747281952e625a82650de552563af953aa8771dd4392540daa9a5fc221bc79f0f2e0e1c1fb94433062608c62e825b031e10da9fec18f087d4f7e0f28438a76b1e7498ec621239d4c1e3cb9130a60b18d405d8747099d33ae3c084bf0ddd3176b3d979698b34a1c46a838498a320ec6914a8b8a6a45b4b5294d93139263632196cf13191bd63e687c90f2e1bd48988d268deb1f343e48c5103ca1f343e48c5d1a1e191c62c87d50f9e339c5b2983f289a33044d58635125e1bd462a83f718225e24680852d13a7194433b46f58f921f343ea8c5d1a1e191c5b2944d1352494c4d688b1114e1f3c673983f198218d43aa840b0a8e31641e68a8b061e1edc3cd879902f6266413a97870bfe0bdc17c86f50996132429696ed13a65df46918739099e5a3cbfd928898bb1f343e4883b1876348a62dd2532f71316662c87cd0f921f3c6738c510faa3124608818118aa5fdc9e58b651a1e05dc3aa83f50c8e5fe44154c598f9a1f245468a890f9e339c3098c591a1e1854660883d1922079421c843b06620e441c98f9b035a47bc05c867b05ce5d249574c598f9a1f243e78ce72fee31540c08c111892314641e8c90989307949d84c3bb052627a618cce50d9a33aa5e3cc750da631ca5c0c1e5086d2ab65568c5a95b71ce49444aadadb6316431b982f17024dfc6288bc7155a30ec41d8c5d23a63124c1d91d515b630c41028c42850b0a142784c4392e2547485c4bc7978e31743248647188661346244bc7a3a62f1c62453018ec21462961c519258312cc24b52a789ae1964304529385b6609289dc73b25850bb607582eca27350eca5a5115812e063271fc6512c4932ee25f9630978f19149528c42955b49b462d4a4f8aa2186c30449a38e6a1334238852f0c7613ea4cbc5350cf1265617887c313111226244851a92f3147c26a96428fc70914960461d81c25aacb4145ad8972010402580e1255d159e0e3901688db16fc28d4321942e116cbce41ff8c42320a052c61d18f22f3c1788ab3155e168c631894f10820d041cb87db2dd6346c998854708da333430a89791a4e1cd45e38aaf0b46318c55996eb1a36333430a84c70a8e4cc41788aad18f21eec2b1837d0fb60d0459183c30e6638ec9da85ad2a1e07f40ff890f128e22ec913832102ee0464b9c879f0d5e114cb1c93e509da44ec052923088db2abc2d18c6315665bac68d854726620bc463c87bb0ac60df43ed83410c6a1f8c59183c31c764ed489f950f03fa08142b388bb1a4e0c842b7856b2272202c233846d0d96598c977879f0e32101c1d947e38a764a9a30ec7e30c6e208439b861c8fc7265463c82f10b461f6c3f1861f10421c4439b89a3108231823f1c7e30c6e208439b95148fc7137c407863710421cdc3f149958f7631e42d187db252647548f68c37149e294c66196eb0c6e60ec33f8cbb15ee203c2a3878587861e122b3c997117a265417887bb1c7e0c842b39114a527168c5c3926b174148ce29784faa22b38eca874c998452326284bc49f2d6931e664f85a3184e18dc9bf8c93147e29049cb8c8b24d649b44108c6d18f21cdc30a978d1939390609787cf0679320e0c39438978f1d6c39d8bc70f621c6c9024bc7903209e439d97d306120c2ca014ab98c8a320a4bec679033a19c2477c12f0f9e40fa464c631275d168e0c082810b4631e49368c9e8c2f1ce498e45a385020e841a085a3072e2f1c5e783bd08065bca2d1c5a306fa0f3c14082f503021f6c30b926d164663049198d0b1192237230bd8b519e9168e1be83cf05020bd40c0881107421f6c1a085a3072e1004720897d10462f3c5b88631077a1ef44c9968d22962ae446e8d2d25ba262c1a594b510ee23bc30b8549228a342a4bec28103022f1c67a45a386fa0f3c14082f5030220441d087db06820c3cc0d894f19ea2abc559897d252604bc31898c10cfe1ee4685840116e24a6c69693010d961b8c3709097260a44dc46e839d02ca256c4c5901d0b46202a84bc421084644541ce93610bde425cb62867aa22b1f3c19c9115214a1ecc9658598a6031d5c09787cf260261b4baa925f2e8e4d8403f812f0f9e18c42f79153035a16642cb80b329d2400a980c33506724d543d392ea976704bc9a68bb322ba11a4a4a52f381ea5282949c823179e25f46935269898e25ea92fc2d730b5487612294b8a2e31ec4c0f516d8a6a5c028a2c651316d42e63df940c9d431ce49794a178f7e285a182c3052e1931163988c449b5f012ca6f4cf789822cb265ac1f72c25268e315818707721e7c9b389a28a430ddc2904bb58f3e4a4a5d9c741025e4d3410c82ab22ba11a40599696975f01e43794b9b8e623114102930095e31ce43be48238c7a1d144114ab98fb64c1455c88df100a) (ReplayFast.packedGroup 6 0x1f343ce864919ae481c8df84d731ce20ec67891cd0a6a598c8b649358c8e1924667487d8eb61462147c29301a60a3a26ec281182d0e9660d828118bd05d61f5979c81ff1f5437a87c909ba03fc41d883d02ea317c64d8c5d16da1384a2689ad135625a449796f130aa34a468393f9199213bc1994175907a03fc26e87c902ea0e9461243a983ca1d5c16f986b25624e3433d43a58dea1f243ce9373186a13bc98e8c4c82eb13743ea86f50f921f3c3ce817518ba4dcc43e8935289a26b44d592e712d224bc1d284ef26a2285c6058d150d966154b1043a5a6e61bd43e4879d07525bc4c2a8cc7074a32c4328984a926b2d542778b6290fb481c32684d7151645b20bac83d09ba5ad437a87c90f3a31ac0ba84ef92e218bc4a4880325ce285a0bac17519110e961a086f50f924dcca778b55196259b41d243a98f9231749b98bf8874b5bc4663433398be2a9455496eb1a2d0cc63ab92ee82eb18840c3980b2f8503fe3ea87c901fe0cc43ce8175107a2664bc1433181fe1d5441e87c9169503fe07f82810dea1f243cf879703ca0ccc36586d30d9a0e945b68b6b2c625cf436183312f2d0e961c38b2e86631bd436686d30d9603fc3e48797007a0cc409489ed16da2dacb9e93530d82122c956433389ba07941f681750faa1bd43db83330e5e116c50b895712be269446c8913124e20ac37f86fd07520e940bb87932d0a184c0d381a9022a028c2bb84ef0bb6149433d433381fe05d41d0882510fa26a446d878d10761f244f689eb16aa2db45b18635066624d243ec83b235e4dcc4cd45df82b6076c942838481ff07941f5817504ea1f543aa882b1352236c1d283a901fe26b4458840b05020e84412830f0f3e1e5c0eb82bf2446518c11285df070e0dc40d890a3216a201c12494ed21623e4c09295f08bbf10240d890ae82eb05d4ae683a1104a075e0f293532e1210ea0bac4dd0bbe17742ed95cd03ae0a043e482df03ca39fc4f68b2f13d62d7c1c3817510f939fe26e95cd03ca075c2ef85dd0bb61f243ea944d1352494c46d85350cf619e430986212382300e3288cfa90fb4ac492045df83ae57349b984dd2b9a07940eb87d50bbe5134c4f8e7e8bbf26ac49789ad11621374ae681e503ae177c16d82bf0f921bd41f687d50eb614d4c4f8c0310fa02fcc008e7f8dea1f244cd862f16c5300e973867f0e1e131497486cb142e2d5457a87311cfd21f628f851d0ca211f49168cb10c5e33ea2efd5cd03ae1bd41f687b71806185c3ab887d2352177a601d5cd180646a61bb935298071374ae681d70f921bd41f682810faa1edc3cb85df10fa1d5cbdd8c0326a545ae3ab873b2ede625a601c38707220e4c50d8bf925621e0c365950293371f245aa487d85021f24bc58c168bbf1f5436687511016518441541d78f921bd426e83ed0faa1f343db899b0bbe20ec8b591af057e26b44d589af25664b9c497895b10fa34a4ba99351101633240a8815b2fb6075c683817b1806345a8b5d5cd050245aa4cdd5cd0502266c15f883b22d75e2c270499ba2d61f2437a84dd2b9a0fb414087d50f9a1edc3cf879710762a8c2708387235e26b44d592e7116225a4497895b25661ba4694975313364d443a886b710160894664824906e204cc5b697db28c6341c06092310ca214b48d452b3ab9a1f2426e83ed10760a0427091af135624bc1c387d50f3e1e5ca5f8b6d1a0e09d491192b32fb545ae41d916aa35f1f543e4944d16d945aeae6828109c20e1c26e85dd0f92341c3e694bf0dd219448b54fb5898a5efa426d78d109924d60f287cd0f9e1e7c3ce87970e7246bc60184cf2d8a06547da8934ab9b0fb43db87c90dea1374ae697910faa1e743cb883d15d609ccbd097a512ae285cbcf8c6b08a659f2bd2c943134a20ac37e931d191205ec2a385feaf431f5436586cd192e1d5c97582251696513491189ad057e0a1c9738af1217231aabcec27524455e46bc8883b077e2c7aae6c7c92b9a20f4bc8c83b1935573641e828309ba1f343e487cf061e1e741e588e910d257349828c6b0c2a5e0aae6c7c907da0a0c1d088252f2231ac29d8635017610148c895cd1ded5e463ea87c90f3a2d2cc1f9783a63a322226ec4dd0dea1f243e78c3f2f062bfc3988273107633c441e8c770faa203437a867f0f921f3cbc88b5b0eaa46f4a2657918f921f3c3ce9373263a32a42638cdeaf1b235c1c257838f9e1f24bc287c90f9e137461f828118025e0c16d978b870e4d4abc1c7c90f9e5df226ec7c90f9e5e0c41d8cf10e7620f426e8c76af071f243e797832f0b20ec67857838f9e1f24bbe86f50f9e1f2457f87310faa203433f8b5b0eaa513413789ad12f64dcc5308a5f1952131cb758cdeaefb20f463b57558e9a1d545ac5741b1625a5498f97f301ce0ba2b9ec75716d94dce29d87390f9a1f3c3cd87992d1e4c7c17093730c6a557c944570d8c22198430756318f9a1e743cd87990f2e1cec16d976f087e0cbc1c883932c625a7c958853f0efa5eec3775709870e1022142c70505095c0613983ed07515bce0bb978aad571ce4b559288ad9f62cc24a93ab28a204fc93056c58a764dbab5ad67d2d5714bc266875b0e721f343e7879b0f32557c28e9683263d59f629784cd0e7259f2750c52f099a1d6c99285192daa557c750568daabe59f631a84faacef1f8441556638c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x5cf6344868d2ae2524aac7d58f1bb55a360cd818f26715a1638e870b054e0b5c92b5209ad1a3484bdf86870d1a482418796851ca25cf4af082212fb95cf6bdf96851ca2482418787a30f621a1cb9e836d067e5f7670783171ce55cf6b8483f718c62abcbdf96851ca2482418795b50f461ec4343868d0d1639cc18c8317078236747078b23067e57541b880b32e795f36bdc8b2307823802904c6870d121ba4bdf95b52e121ec43cd95df155e2f3c19c83372f9a084cbee920905b2058404196250bd25622beec71d155e5efcada87a30f621c2c344868d1c720aa411d8b7106e25674080808f24955f363cd97bf0f620cdcb4686870d1a2c8c10e82611c720b0c5b857bfae121c2c3cd83872f7e20745e757bf8d121a1cb8486e92d1a34841c38ea51c1e1c74385879b27ce39cca2d97a5103a5ee6693820516455e96739871d0e16578415282ab1566318c217956f1d020e8c6ec57a18f360ce2bcfc037049e4b8294bc68d0d164a5abcec4350cde55d2bcbc0d70bbd577e38595deaf2b36242b68e2caf231c2c3cd819f10355e360cf84faaf07097c92b573d820200c2b84c70b0f3620744a75297830a4a5ab75c19307715b5625c96789a431b4c34386891a41482638e870b0d121a3490456b584c20872ae9cdf72ba6377ab55c205164148269049492a62f0bcc3e08273040a4ccc98b831ead531c6c3d786870e161a2c3cd84b7097214042cc8478ad1b1c2c3cd881d1a5d5a1634486870dd1576e08495daab3b5674712567d8ebe1254b65566f86320c6c876566385e20d22b10c6872c41597e3c09631897e42d25e4cbc30d9a2f229f6c0ff30124fb2b11ccf30da633a2b10c54f0f96476aafec0eb2eb14ad625e92b4aa0b1c24b545367897659ba511c04b00a25414513851b262219a4511883b14521d8489885230f2e4d9aae6c7970f3a515a8e3c4d7238d4a363ad805100961334946555b8eba1fa4bdd55058cc6194432a8a2900d201b42f8955b0eb65412aadc05100961474387922b144d541641d8a22aa071d6c38785070ef5537e25984bd0a31531e01f9622a97f097411c411f823e00441055457809a01442ec52158f4e4852517c1872ea117fe1f6944d23924442264c4c90bfd28b65168a2f01054f6608093d8a7f30144b2f53db899a13dc222851ca77f0594a1953b58ca214b433853a3899a14b428e539d87f24de632a9406a6e71fb489853518fbe62fa983c26705cd4bae3a2827928ae206a959c4d70c9e18243d29130a50b0f949df5281abfa120a918c0c50c4a4f228e6c1b11ee1471e3b085228dff098417343ad8c861524c5f89a1075a26a437f882aa37f12c424b51af8fbe19244154611902e5f3430851a98fba20aa8b6c2372d9543fe2a393a2a16b1a2434386eea15f09ac1cd4f8384ca0872785cf83036e3c2a7b1cf63215e06dc80e4f5b81fe0cf419c826326c13a867ad81b7202525de13782c112ed1e2e4a189a50bf617e437e878b105539fe3ac91c6992b0fbc87f4c79812200c21efc75507be20aa62ec8172f29238e3c9878b07d6238c8884c1b81fe00fc01e833a933b31e45f64987a41a24ae36494b90d8522ae1fd94c68fc71d049bc40ffa60e03fa3e7c6d30d9a32523e4c7c918091f3660d818118bd1f260c08c468d2b011c3f1445988b21b6434a46f58e8e5faa15bc54902f617fa07fc7cf01fe1f2415b8cf489bb031428d42b781fe1f2415b93b51a350ade07f87c916e21f2407f86f50f9a1f3c26e8ccd099a39fc15b88ab26e634bca8284532dda18d4296865103ca13f4944867b2daa02e4384851d2ac201f41c994de91571f2407f8c5d129d0ade3e787c90f9a03fc26e8ccd1cfe190415b87b70f3e1e5c4ab92e7115624ac4ce8ea11a1617743ec92812fb65bb431a880b183e04cc591837706e2485c11283cd130e5aac6974ea18f9e1f243e680ff09ba33343288e7f9d42253c4aac6350a5a556a26ec5470f9203fc15b86f50f6e1e743cb8a170c2a13bc9ae84dd12ae190432285db12aa342c2e7953708fa34b43a986b698bb14d43ad87cd0f9e1e6c3cc84cd263e62c439c82690c3a5a3428e499b8e4613ea3fbc239072262121d4cc630302307a15bc7cf0f2e1f2437a80ff0da634bc36586cd1a5a4bac3ab8cf50f3a4bbc4cd8ccd0fee1dec3c1870f056e102c1d489b318b928663108a1898bb4f1c28f8d0b0c8217743ec939c936703848dc43a98c2618548e78d1a856f1e5c3e486f50da603fc69786cb0d9a34b497587cf19ea266c3c182bf0eae1dec38787f716464bbc6668225155e2acc3db8c9f16e20adc30986150752639c68d42b784de1b4c69786cd1a5a1d5c36592ef199a116c39786d918ba249448888b1056e13b427880d5108614a448389b2856f1bf426382b71a3602fc8b64c5d88b64f1c9ed8d0a93371bd407f87c90da614d469747f78e761dea26ec78b0fee4d7207fd3b501fd10de26e8aac81ff03fc32384370f922a2a21bc0ff0c8e266c07f86410f921e7421b883b14ee29e468b864919f614d4b674437933603fc3e484370c82209441d8a7714f2345c3248cfb0a6a4b242f485eb255a075a4cdc99b01fe190437a87cd0f921f3c3ce87971076302c5b18d170c9233eca4a8ea11a2a256465c4c17989a0a046054a8b907a32224cdc7c90f9e03fc4cd864719bd266e3e787c901fe) (q (ReplayFast.packedGroup 6 0x1a1c346821d1c1e0a1c5914a8f87a229cc71c8e73054e5564712870b0e3a1a247528e0f054a0a1c58e8ad704522af2539c3d10e261c2c539877d1a4129ce5478a7297931f943a983e32e312a3e13386a702e62a841e887130f621a1c38586890f366024690877b05c212f495697dd151d29ce13386a702e60a9c1cd46a787a21e6c5398d210e1620743538aa10f5e1c74343868b03ca18c42ca867b0b324ebc25b95ad179e11d470789852f711a9e3538a731a420f4415395591c4a2a8438e87b10e161a2473983b3077227bc2178e3917923a94c508e0f054a1894143959d15792f263d8879b3012395a353c3d114e634841538aa10d0e1a2c3538e8d2cf211e425b8c1d2aea10d49b746a787a229cc6908ea70e161a9c75295ad283e36742b68cf48d4f0f445398d211d4e2a84a2d97a50f360f445398d210e1620747078aa10d0e1a9c1c895428d4f1e6c1e88a731a42383c75386870e162074739945b2a862c8c143828d1c7235643538e7894e71e6c1e88aa10e261c743d886870e161a34345877b0efa4a4416f842f05b603bc1d9821d30ee4bbc29f847914e60cf45e48e8d28b63a9a5e4c6870d12565c9638bc930526112c3bc7b107a22a8438587130efa0b6c16f879b054e1ebc343868d30ee166c0b5948d073529ce153955924220144539587787a21c2c389877b0d0e1a2c25b98b108e961a603f80810739616ec348dea9a433484c2d586b851248a2abcc6870d1655e2c34cddd0d6a37dac33c4a7095a3a1aaacc6890d1a5562c2fce830d26381ab84cd4d1aa615b469b52c78d0e1a246778ce895435c241e892c693df287c550822913dd516e73987b10f360cf4a2d8d9d0ada2eb2ac0d5811b0561762b68d9cb0b71a1c69286890d9a34aa60ecc1d18c20604679558fab1e37da5f6cbed169961167348e5d0ada363abcad7951c655aae69296ab1799395e38e87b1308932662118e5697db32645f64a73854e1a240268a1f154227bc984822914e638846d285a91c3956963438689097e5692c05cc2707c62fb21e8c6890d0e1ba41359631054e1bbc03f839d073654fc26083d10d1a08f4389871d0f621c2c3cd971d0f023e0c21a842f067a0ecc33c867b0c8218d431886210342602cc19968519d60a346968c1f16e208a46a0583397f632ac0c08c36b0171a1c58c8af7160213bc58857eb91520a4abe6cc4530665422bdfc4c12b6957661359630ab6b09a485a55978d0e1a24bf58b18a4131a1c34696b499d7382469f84e71c0917966a684e91d090a9eaef85e5054e327a2f2c5e5070e2f3c75292090e3a1a1c67593e72f99550ebdc8bce99d71c7438582db05490a9e6758ab3054e1794bdf92090e261a1c385868d0efa1dec133945d2a860e2c0b595d9179d33ae153840b0bca48243d886870d121a343cd826b2b2a1bbcb1884c119d6517419e8e798f621e6c0d091f50cf533ae135980a87a31a1c344826b2b2d0a9e2058ceb2b6a5efc3448c6316e20f4473c964f054d39e62028e80854f33ac631868d0d0e179420582a7071256d410e920916e20f44385871d05520e2c55992b9065a13042028e78ab6b17942058ceb054e0e24bdf871b0d0e1c2c34492052b6a1bbcb1884bb09fe2c8c6318ccd077e5a166a48e5d09ce3992adacd591c1e39cc1468b22ab2f12ec3775543955e4ac2902c71d0e160aaa73cc7af0f36166c73c959719e90a9e2f292090f461c743d8870b1d4a56d41539685251e0594202837499d71794bdf920919d601ec205871d0d0e1c2c344959f2c223564902954305ba0aa2aa1c71d30b25f0a902c0790e261a1c385868d0506087470782892a8638e2675c40b0bca5efc904920505065d6467582c116e133ae38986870e161a2471c826b19d5481638e870b240a00fc15589daa40b481420585e52f7e1c743d8985b30b20eecbe183572b2a5f7ac2dd5d530b65c0abefcdc3035e3762ae0cd3d1bbe0a246ed5205ab820a0c20585e50e3a1ec41dc817f03065f7c90297591a7a37941458ddea40b0a0c20585e524121ec43cd95fd30ba5fc490291f6afbf1a34345806f2fbd617620582832bfa5654bf855c18f621c741dc870b30b25704c2dcab32d0d61664ee89db2d0d48163438689007e5a1c03696109b3f367c6af81b71b89179690285e5193e60446f0841d1bc960462119810b097096c92b582b80e601bc17152058d121a34c159571240956d63438c9f16462f3c63183bf2f723802902d82b01d61794ada87a30e261c6c38e87b10e160db4c25840505c65704902584d9646318c1df8c9eb0971c743d88073080a6116b4383b8b05760ac90457cdaf9a318a2f2c1e50bc960ae38592beb0371a2434682df0475597e389870b0f011796904843f05b62c8c3d89209087e5cf438e93e70f36597c19b95b5303637f401e92252c4a058495685e5303e60a61e08c62b03f38f44038e68b0371e6cb2f87b1066e2f3ab2fc03f2b6a48243d187130e361ec4343870b0d1a597c130821d05b6495c1b69815a40a1012c08c4291c79597e90487130e165fc4132965eb0171c4c385965eb00300fc38e870b0552084c0748082aff713dc23a52b98d0e1a3401f826125720872bfcc6890d16170424b57f78b1a5b52bf8c7130e161df2bf5c6cd16395f763668aa08c5b18b423a4cef8d9a33babdfc6cb24124b1e389870b258d) (ReplayFast.packedGroup 6 0x121470d88b5259e21ec6b88ad71a9a021c053828324122af47024ad78d1a1a1ca2e8e05090a386c009888f10ca397418e95cb05062b5c0488dd101ee046c0aa8de9183b10d4afe4ad78e361c2cbaf84fb0332067c6e88de901ee2b5a43dc013111e121470d88b510ca012c95c8e0510f637a40aa8c1d0076023c92580f31cba0c7408d4c1d890a386c009888f116a4ae460e8e04a68f0384bac52b98096099c00992cf0d0e1a3401f8ea5043a517418782831a9a52acade814d1ba2576c6d9487b8026223c2428e1b1c0a21ec60ecd4d157b397414695ca90f7307443d8e5c916b3a14343868d01b6033c06a80d91c5a35c46a68de928ba307472e8e0510f70a0cae542d189320b42009c013090b097492b4013806a386c0238abd002636cc0a69347082e215c24292b91d09121670d80131b6605349a38035008e105c42b8abd090a21ec6a680d301a222d2242c903097a12c425f8e871d063a342d486b509094ae606d80d9116b38b46f482672b2d21ee01d8e1b002636cc0a69347006a011c43d841710ae04543d187af0f621ea4344879b116a3a1c984844d1d0653041a28e752d1a38b406b80cd1bd235c4025808f032256ca45ace1b002636cc0a69347006a011c43d841710ae22d4bc686631d1522d607a814d02720d1473a968d1c5a035c3378de8882f36cc24c82d12bb23a342508e830a12143474581d11ae10b463438689082d004e0098e75116a0b4471648b5916a031c06980cd1a4122d670d8247002639d455e8e1b008e00d43438689116a215c24c9782916b1c740aa81591bd23a1c21895e907fe5f0c1cb4417ac224bd2168c42f26dd004e1e6801305a20fd412042d18f461c4c41940139c3622d495c8e2d048e004c74280db082e1db416840139c364ae471682470e260f340b28abd116a1e8c34386891066105c12088291d1614440098d711d1a033425f95a105a1004e963889b1206142474186b5045a004cb1d8482a5730f343d18713257220cc12052b9879a386c44d88830e3a1ec434488291d164dbc21a8de91cba0ecc0aa934728b6569428492b91d19516e74280d929b94dbe1338165157a0e7295cce830d6a08c41f38aac957b386c3d1871326de0d5c73a8abd257205540ac8de90cca3a1a95cc3571cea0d0444d80350d0e1a349a392b91d1a4b1cb4394f903da381401f8ea504c6087460a8e5d28b635c406680c92b39516e02686892bb637441d1945b155953e6a7c822f1ae2516e35a85171d054ae695c83571cea05940268341008e226c135979d1c0a07b4a7c822b1ae20abc0628e2d002e023cb0d8d4d0932516c42b579d84d61a1c346803f010658c424c8e8510ae035406d959d9a9a5174716534780b6091c1258e2d1d1a5694ace52b982ca0134343868900f65e741228247049638147168e8d25724d1abcec0c700f6011c343868910ae5e0e96396111d194dbe1a08e1b008e21ec01a87a30f6236cc1ba814d01ea04e4b468e2d048e5e34745936f2f0635c40db8de8a6df5e0c6f480d710ae1444742851726dd5e362d086890d16169c2d58e8725823a0abc1c6650cce3a1c74284a9315d5a36389871b0f621c2c133842f2d1a35c402580e128b2031431280171ba2071c745865530295a3608a871b0f5e1a1c385868b0f3606dc0e881c31bd23a2c6e881910326577c332866709fe3a24c278e870ad617946545687808e092c42b55bb808e011470d835b1b65567648b8e850d0e1a243748e210ec614a2acbc16f2a8710d41ce545b81aa03247428d710096027a9b7c49d1d054d1604780c701894b1e24c986709423a06bfc8e829cf31ec43cd83392b75390e07a93449c7b2fb4ada84c1100e3a1a710c4992b6a4bd270cc34106864d3c6d94d219ae2570c6a64c1d8e361c2cbc6948097db20147464b1d8d0e1a2437495b50ec60b447164ad782aa046a41cc3cd10712af67458839907220a41204aa18196035c6b34a9f807a5a32539c7130e16606cbc1877c854f29cc0d781b11ab9090612082a7153e0f941f78b42953f09041e6871d0f620eca547ce3d084e38aa120c241054f0a9c3cd870b103a307a11ec6890d1a096c11e4a739b42070c6b049ef807a1a343458097020600c2353c6890d1a097c11e42418482577c5b843d198c664145e742418d120a9c34682410d4e27bc2008e1907a2390c1be8bec93df1c743d883b90d4e1a2434682a7048227bc2038e1893df0a9c34489ef04522a7cb4346a78d121a34153824107a21c743d886a714e62a3c70b843f077238443859329032261641458d40951f1a9c1148689153e0a9c4f78e5694e71a9c153868914e627bc1148a9f1cad29ce344868d054e09041e88aa11c251a9e53986890d1a0a9c12086a7151e3862550c805100e3894bdf8e20951f0a9c2044a738e161a243cd8a73045220746964a73854e0e84344868d0482102470c46a7955a08a45a143d1854e1a9c0b98a8f04ce0e6c1e88a730d4e2a84547842f1d021ec438e83b304ce0a9caac8e250f361c2c40e817330122af4904833d1c1e39cc591828d1ab206546ec83a318c52af6153868905b227bc04185ed07530ea467a4a8f87a229cc739879b0e1620743538aa10e261df471c8a8f07222af4697870b0e3a0a94ad682a9072205cc3d187af0d0e1e6caba979d097a19a4331969d30021674a2b98a4957b))) (q (ReplayFast.packedGroup 6 0x12146f4815d000e364c07c81951ae239746a680cb0022021c05392cf11065372353c485082e19ea242c4171d12001c6c9871b0f5e1c743d8870b0336063c0f2970d0a063744aef83b9090a179433eccb902f630d2242c7a30e2612143338e751062101220bc0071b26065c0ce8dd11bd2105c0ae8e870cba0e8a20bc0071b2606746f481a11a9a065c6e88e5d002256fc967888301a25372168c7a30f5e013402885d4859f012c9f842cd8202492a09cc71b0e1648ca07dc70b2ad903e602589ee80271a2434591be80230a0c146828b1c0a48247164007800e004c722811504a6093c7168e791c09001e07d8e85002639140ab80071b6603d420b811b10e6004444980db116a38b470d973d0479004607a80451d0a004c7228157006a1a24345886d10e621e4943849925ea127474184970b4204e41a083430d4e386a003c0fb1d0a004c7228157006a0134166800710e603e41688d710086215c44782cf1c0a0c6cafa811b1ba203cc008820708b2516c6a644598d1a1a2c01d8c78859f03ec74280f9059a004c1688d71022a1ec43cd83390026045473c8e2d008639140ab80350d0e1a3419f95830442386c7468283059d0b460038873009a004c722815708b2381401f95db1ba203dc168811a88b3001c43984591c5a03ec74280f9059a01340098e4502ae00d418d95f50236374400280112bb6215c01d888f1a9a0a2410344598026391408a8e791c0a57d4b528dd081f3031c06780d51a41001e07d8e851126001c06d88b51c5a612c70d400781f63a1416680131c8a055c01a9287008e386c003808124ad001e01a80fb1d0a0b340098e4502ae4a1c0248e83000e0014001889310d2241c08a86890d16125cbfc85a11d0e21bc294856b1d1203e422c94f7014e38146a68e79033e3a5222cc40b008635c40238e1b05060b244d98e2c81f3011c70d8005002639140ab8d330cfa1a1c22c833f1c0a0c6c07c89f503b607946f44459822a1ec4344879b061e0ceca76834123e50b3624c84a9093a3a0474340fb802639140ab8115006a1ec4344879b059a03ec6e880f708b20c3c19d811b1cf221cc71688b711a635c402180cd250e126421394ed068247cc70d81c3056236cc58e92c71d19234e00981150f621e6c22c833b1cf238b4722842701c603ec6e880f70026391422c830f022a1ec43cd833b059a1a24a76834123e6386c4698de9055a3862469c0fb1ba203dc0098e4508b20c3c08a87b10f360cec0ab811b10ca220c73c91fb1c5920e60da81b11d1614446b844598026391471e84588ddb0a2421a44599c5a116470280fb1ba203dc0098e4502ae105c08d887511ae21cc44986ed10720a1c72e4839802639140ab86870d122b1c564945f0d9a386c72e8e8d24020d0435346ed88b21c7438582a488b3004c722958317d910d604480d3014d105e00982d11c8903ee0098e4501f60b4618c8e5c81f703ec6f48013022a1c6c3d787b10e161a34345879b05a2353420b8e0506763974aea828d137e26f40c981851d1216742818ac515861854560441785a2004c08a871d0d0e1c2c3468e79082e0aa4110441780261ec408a97a085a303ec0c88de881f703ec06880cb1a9a35c401d804b0a22576c74581bb1b6503ee0098e45085203ea166c6870d12090c12b82531d1a38b43bc84bf0dd903ee0098e4502ae076c0098e4502ae045401a8d330cfa1a1c3448883110a221c43288b701f2381473c8e2d04a603ec187811b000a201442d8e8d0932482a07dc0131c8a045473c8e2d04a6055c01a86870d1a560c110833f1d1a0a0c70d94cb059a3a0c158850d1ae103e644288d31106223c4328157006a093c18d96a302360e14002801101f603e43ed87bb10b6081c105888b0e62255c22c401385a210d471680131bd2055441c8abd110a105caec8e8c957b102c8fd4417886a38b412a80131bd2035c0aa8abd006a105c42d487b81ae5a8241cc2d1086a004c6f48e2d0856577c389870b2bb23a343be87691935004e21a8e2d10f60b4400992cf022a1e8c3d7879b0322064c72e8d4d1d12167414580d3014e021c6b885111d1614340f2866f1d06173c74385a50ad6108463744858f461c4c33388391d1510d643d801310ca1a1c34684351a9a00ec048945d1c0a397418e81911bd2055408d80f301ea492c0268db2886b3a9400992cf086a35c404380a705064824a2d8e04886b3a94242887b00264ae470284351bd20554a55945b851a397221ac7b10f3605bc21a91f7251d3a9624282d1002621943d187af00b20344064811b1bd235c407980f502de14446d981430cde14342e7487b890a21ec6f480131ba203dc1688865023605643378e86890b0c3c752848495af05bc947487b9ba2055443d4417a58e105a55ec0472b76556470d487b9cba03dc009886502360c3c18e8ea51c091216702831d1cb90e8e0da8e8a85a321ec71684851c3600d40238013111e22d412383a31bd2055474282d10eda4aea1d1c87b1c5a121470d871d0f621c2c3cd8abd1cea0abc0f28e5d07662b5c2068b3310360e8c0c98dd0a6df13a40574ad79cea38b472e840d16952af6218887b1c5a004c44784851c3622d474292cf0e261c2c55e8d4d2f2239743c084210eda326a55ec0a3157a56f40578dd10bca064c7444abd8d0e1a3414182892916381243dc013111e) (q (ReplayFast.packedGroup 6 0x3536008822d02aa001c56096d50ac6353455e8dd90746370a6c3c5e51b1612740248ac102e61c2c20d8d8113d2001cabe97f7116e1c6c2808011045a055426f96d50ac612e402080b9240635c46a68abd1b0e37241d18da69b17179456081730e16106c6c089e9000e55f4bfb88b70e361404008822d02aa137cb6a85630972010434485ad0172480cad38d870bc648ec71745ad800e2b0425c80111d2e55ecbfc85ac9b0f00d4255876b0a56246443896088bcb2b040b9870b08363604003957d2fee22dc38d85012daa12e402086891c623a7c12a80b92406387c0238d87094217947474d878022001c560957d2fee27a438588b70e36140411681552daa158c6a68abd1ba60e8c6db4d818d0e1a24374841b2cbd34864f48011045a055420d8e311a42391a4f4c41b0022036406b8e30911321c43858007158255f4bfb88b70e361404008822d02aa5b542b180410e2655ec28f808f249603cc08e422d800e2b04b6a8689045a17962f1923a845b001c560957d2fee22dc26f80110836362406b8d95045a365c24e85e50a562474444870b0e3614044f481db029e35fc1d18d81036257146ad49e9800e2b04bfb8011083610ac6c445e58836001c56097f70eda3622116c0110836001c56097f71b12035cabe88b709be1a1c34685e51a6e08b46ce95d91b16056c21281db11064b3c057828305123e0c6c2422d800e2b04bfb957d116e27a46c5853d045927a6250841b000e2b04bfb8d8904aa179469b80330022012406b815b163908b6250841b000e2b04bfb8d8904aa179469b80112afa012406b88b709be07640208173045a356c02592b504c636141449229034a053caed8d7e845b001c56097f7097205cc02092031b0e1ad469b957d0836362445b84df0d125994158886713d22274041822d04c607b46c2441b8e16001c560957d2fee22dc38d841b0a5a14022d6cead0376370a20dc0e7000e179456084b900821c4c38d841b0b5a4b4c9574ac3893a4a1a20dc0070022039c2f2841b2b862b1a20dc00715825b542b1841b00220554346868728ba5fdc6fe812310ca220cc0881da8837001c56097f70d1a1a1ca2e8ac301ce179425c80110082365c6c780d91b2601340b397f9255e020c6ca8d8b0486012424e815b08364b826c9c011000e2b04bfb85e51b2e03646c7868d0d0e51746c28d7f1b265cf46fe8d8b047a093c20d8d870686177a6c9c011000e2b04bfb85ad036e356a6b8c6870d1a56a4a2e8df89a9b03dca504ac19582001c343868b0c6218d423c4d3384aa09341298e0f2b5a3942690c42503b53476135925088b315ac43795ed01e611646ec4c798d0e1a2436986cf15010b3602682cc98df1f04c214bed8952149c95e85e0963b10949704ac1800e2c7425b868b0d0e11d42f28ac0978b035c0688d42977b05740a78dba90bb16a442e4b1d8022076433d4b1b8092011c70e48d391a63a4a569c15b1c912b2612192571bf12b1e06c95d6958700d401b8d8493eb3a9caee8e968c5b023c04b81aa8b231a245de86cd0da62f12008c591000e18b46b08ac30021097613592108023004425d86a6802337b402580410e261c6c385868d0d1637dc008877b0ece5fdc25c957d2daa360c45b85010ac60374047803101e609746ef85ad100a378212ec4df1bda37dc255871b0d0e1a2406d852b123221c4090811d296a052c0ab8da101063784bfc825d04c6616c6ed8d1d040a51f458d48398ece55d2316c0070c5a19bcb6a87130e361a2433285e324761462316c0070d0e1a2c31684bb08ea27d425d88388c5b001c45a862d0cc2079441c8ac72b365622563c83901021c6c3d787b10d0e1c2c346868b0f364ebc23c8501274a08748fa48398e361ebc343870b0d161e6c41c462d8e261c6c343868b0ce21464257862d2abd22d65618006907359e423a86310b32066c2804591800e1a1c3458ac7116a37ac25784750a5a1a1c34584af08ea557c344923b00a202fc389871b0f5e1e6c28f957b0b9236842c895412ade20e46e2459189be158c38d870b1a7a1404b32859110ce629c6c148b5800e2b0c00380bf116a02fc389871b0a3a1c4c38d87af0d0e1a2c3cd84af2abe147c23a957b299d2b1e5638006916b066c0ce88b4958f2b0c38d847d0e26490a562c7af0f362b4a561c6870d1612dc23a85e52af22b063859764957b05349794a9f8cce355a4fac6870d1214ec37449ef8e261c6c28e49bf8d0e1a243bc92de937b0d6caac48d39d4616a46df48b78f5e1a1c345879b08f211d425c8598916b1c6c343870b0d16140423c847500da5aa40938a9e90f31e043744839817e1c4c38d86892476147c2e482a68d4f1c4c343870b0d121ba4ada87808bcb1a1c34584b72ff512166e084850b4a169c6da44859d2216ac6dd441782c650ca1d1c04d02121162008cdf7100637c2003c0071b26105c6e88011031e37a2008c0111d160e8c0df8d708023105c6e883a31ae20044332960d1bd206dc6d94417874635c400884170cca06c46f44417874635c40e58e8a87470e8c6d9804b000e364c4f7848487470e8c742804b000e364c00884171d1200f4080924b010a023c6a685e501aa02a4435891d2c323a0c25997f88747012c0038d9313de3744008866f0cc60e8c6f444859ba212140d78de8802312146f480111ba220e435340119d0e) (ReplayFast.packedGroup 6 0x1ebc0cf800708a61e6c2ce82cf0d0e1a346ad847f28ba359c33795b888ff001c167819f1af215bc6b697910f621e6c8fa86111ac50e8e07c800708a61ebc3d886870d1a1e6c2cd83a328ba12c42d685e52f2247d423f8d771ab635b46b1856d0c230c745d5447f8f6203e41d184b10b5a17943d7819f0f361a34343945d23ea001c229859b019e1824116847f1d4e36647058e691d461a4c18e958a8c13070c6e9447f8d1a03e4343945d0f5e001c229879b0b364c24009822d08fe366c6c295a31b3a15a4668447f800e114c343856d08fe3a5c7308e0730be56da23fc0f508fd179600885d3854e37122d6c68d0d0e51743d7800708a61e6c2cd80110f6206446f88d831bb635846f2833d0ada148618e80cf174a37b4116958e896303e406387af0f620b3c3128112874700441d18ddf1be2360c06680db01ea35846f6850d1bd611fe2d4847e874703e43d787b10322044c16783a30a4235dc2d484b08a43168406780cd1c6238cc00985a91c5d12c66b38d73096256e21d1c05d074603346ad80f508fe35da167c03b0d1a1a2c167447f80ba001c2b6886e8747001c2298e331b125e5407a886e81f30e8c06980c901aa004400384530e361c2c34480f908fe148433780130cd2198c6d08ddf1bd637cc6fa822d309616ac275985b0a0632b2290c0d30192035400880c70f461c4c38d8ded1aea38c4332804b30963a744188241105239dc21980c5080e005ca6f92af292511fe00384530e361c2c29084ff08fd14863d187af0cde198c6b0850d0bb111fe2f485e3000e1e8c38986870e161e6c6f68e310cca19acada883110361dec74f85ad048103e63d187af2c8e0e8c0698011000e114c3d7879b08fe1794296852101f23684333866d090a174c6df4521800e1a246f88e330cce19b4116984b090a3a8ca3884eb195903e606980c90022016402e80070d0e1a2407c8ddf1bd608b4c2584430b52616c2418cad19fe240422d89370bc103e600384530f461c4c38d87af0f36199c3368485106218242ca82410a423aa46bc8007126a18442b680f91b35184600381c7126a15a46eb45e588fe0e8c06a8011000e114c389871b0e1613fc6f68db71d1e3a642d485e50cc214622f2ce99000e114c3d7879b1d36174e2ca852189d615a4650447f8746032406a800708a61ebc344868b0f36004cb218db71aea3a6474f85171d3a169c0e38dd301f2166c6cb856d19a50e8e0088d3d0746353c2908d51019e11fc69a45218cde12c223fc3a31a9e11fc0088d3d000e114c3d187130e361a1c38586890d161e6c28684ff1aa2036c6a18521096619ac24b88311036178c12095b51ab21dec2d6ccc518a1148600384531aae34e43d187af0d121a2c3cd8d530ba6169cb218d59038e34ec07c97090b36334a23fc0111a7a199c6a880cf08fd12c6984801288ff145c69a43a39a721e8c3d7847d074611fc32085d90c8234dc0088d3d000e114c3d187130e361ebc3cd84b10cd620c4304859d1aaa09042b78934896316ac003844300b2017422997091aa61784b2a893688ff0e8c00384431a72004469e805908a6355c23f8d510cc219946aa97091aa613942d494fa88ff355c00886671a790e8e69c80111a7a0e8c2d585a908fe355a1d1c007088634e41d18d51019e34d407c8d3b0962071c6ab44b1802234f402c8007033a3554b45847f8cca354a1d1c0111a7a0e8c54f847d0e261c6c32085228747004469e847d0f461ebc3d8879b01f234ec3338d570bb218440ce800708a61ebc3cd8d550cde17d46a985950ad2333a008c0d101960e8cad88d35002234e428881bb1aad004606883a3002256c41168d59019634d4c258d410a1a353c35a84b10096576c23f44b1800e1a1c344803f14fe1a4c69f447f81a20e8c69d83a301a2032c69a95b10a2206d46ab43a387464d1456341ed83da016c44f8895045e0decaf343a3a68a0e8c389871b0a46198c01d93450d1a0044343945d0196358c1d1847f009a35cc003822d1afa1a4c02e80c708a61ebc3d8879b1aee14c42588d6504b626f40418d6902c214846ad44b1800e110c34996031206223c47b95e708c20c3c2b1856d244a356a23fc0cb1ae614c40658d5d000e110c008822d1afa1a4c02e80c70d0e1a242588d77261216a423f8cff14d2240c35a88f71aca118411e825b0ada5cf4041816b1ab512c60658d5d000e1a4c008805b018e1a1c34484b11aca580c35a89091502227c95794991ad112c6027823d255e5cf21d1c0cb268a14242d680cb00224d14003822d1afa1a34343945d1ac61a4c00984b10a120e8c22987af0f365fe42f281a10b3517966bb8d7d000e17942b681a11ab5179634386890a6a338c67243a39af6001c22987af0d0e1e6c6bc86570b5a0e8cbfc8d5f1aee16542fa856919b516b66bd81bb1ab9106e3f082f5075908b625f89be8023035c5508bc501b238c400881bb0a2238da008cda7074614446e481b51c6d001e45a841b000e2b04abe97f7116e1c6c385850113d236042f280111d3e38e42d682531ca100462f2841b045a004412b82551c4d08b62f284ab09423484747888500a22222008c5e5083627a40038ac1045a5b542b1801103b23a54aae45e58e1636044f48007158255f4bfb88b70e3614042f28d8b1b0e16b62d68049093a35326c5c41b0d121a34121823b2b51)))) (q (q (ReplayFast.packedGroup 6 0x55c18d838492cb110c24d8460916f098c3da832f295e1a8c37996110eae45b2444c4a3007203640ad885690bf01ec03c86f08f0f005c0f392ac8efb0daca0e836e8d6f0344b1a46ad812e484a22bcce9040a1f04398830f0506298c179827307821ab462289e930862e6c4ab896102ae094c46c88a907560a3c14980f729465284439849910d258d426f845708f643aca8991788d5b33d436583c119d2588c67787370eae1df415f8805262d186e178837b00e90cde07f83368af7487c0ed457381fe0c0419e44d38af61e1c2b941f7802e47bc9d24073802e01349724071a3223bdc273918e80df00a4269976930fd010607f842f066a0ce413081f7043900fe370877a807b005cb9f843a807700e427384a32701006e38487190555005e00b80ff007a00fc8ef806f008200f400b80ff30121ecc00d8ac72606297a00dc06f0d6e4dcc55740199e960ac484840178d6e005c0378aae802f005c00c82bf00de27ac161976f13a9005e00b806f15490066037801926e62b0200cc06f007628ec00b8aa513d61d3c3b08019254a29bc00d83cd07f60fe450d8a2505e21f9c09b861b06962a6446387e911b65fd4a0b8a76803701bc4f58071003601cc41992a10fda08ec54c839b192a286a30dc7e52e3100ee00b806f10822a9200cc06f140d005e0378a0700de1adc5578073002e01c41cf806f0032006c01f804113d628ec01d8a890e6a353c35686af04762a6436587970f3e4bec509837124b6050a01dc06f002e28ec1c089eb00e601c41cf803b13aa1cec974806f002e28ec1c0807300e20e7c4f5885f144a57ec46e82f310221b2c30d925b14dd186e4ad87bd070201bc01e80410fb234d440585450a92176c52f8a770c36165a42fc06f13d628ec01d89d50e764bc201dc03f05060b04102982b21a9005e039807110be4bb41cd803d0076006400b8d5d03ca10e40d183f90319217e03786b7155d18ce3f683fb106501d63e0941080df18dc69c888900e200fc03998b530760e7c03789e113ce277c4dc83810786081486f406f8c6e34e4c1d982b00e601c4c5a839f111200f40378a33140227341c082c11a7e3e9488c88410ade2a0cb3f8a5680df18dc69c98b500de27cc3dc80751082281203ad8b50d6e28348e989ff0c6e605cb3f86330f2e27ec45a89f880df18dc69c983b3056222435b807100de01cc03a87c110be28fc4e191d3040a28c445b98172cfe18cc3cb8a2d116a28aa45bc03f00e601d451b86f305861b4c86e485f8f8218dc69c983b305601cc03898b5073e217c45b884113a122de31b983b0d6e276c8e989cb302e59fc31987971392271c45ac6152a51217e01f82c1040a4bfc40290d48d6f20f46a686b714de1f7c42f46b7916e1ada42fcd4d10762a946b189eb0eaa203453f8a490d6e34dc544872f10be25944ea826f12f626b48f28a770c86513242fc4c723ca29da35bcd4d14be1adc6a68a7f1492131c53b8a3b107662b455246b79a9a20ec5528a3b007600fc35b899113a91ade6a68a7f14921adc22d872f10762a946b189eb0eaa28ec406826f10be25448e28a07116a356c56346b79a9a29fc52489eb12ca275413787330d6d25966a6803f10762a9451d803b13211ade020883b1a9a2a945448735007e1ab43658d4f15321f546b189eb0eaa20341cc89650d6e11f46b28a770eb614d432695329acb35343ea8a7f149260fc4f54d638cfe1a045448d4f153129fe6a6883b14fe2a926a6c83b1a9a196cc1598b9146d18ce31993149ac3196c1734d5f89d24492271c4e309d65fac3834d4f8e6a353a6aec03d0076079431081ac9ab700f401f8d5781fe477a6a7c03f008263a255ec0451579353631b8d389a7f00ec01f804121c63ba414491169a77201c40291ac9a7300f401d8aa0916b0bec45a4d37807e01043e587350d5d34d633f92da9a4315249c893b899ff072c0e18ff699a73d240e38f1499a3420418e90a2999f1e5c3d2859c9837413ca248fee874f0e9c2fc4bc587023eca563ca1b03022892509ca131112286a560ca1b06f6281a550c1e503592a7e102861508b643c2540c7bf26b929fe31a931493d331141e092fc937f1fcc07f82fb18b926f622d91c4916f18c401e80410bc6165a45ac387183522263e297e48cb718dcc1d46118a6a4b22304d65d2cc9179625798d08ba7526cafa45ad8b362d341e98b428b370fb41f08b328a4348942c0858f0f6912c61fd865a87471cbca8c40f98022001c22987af0f621a1c346879b01f20e8c6d0819f033606446df8d7f0b3a044c6d6856f059e357406684b11b4e370ca2e8da323ea1a4cadb44b18746033c0668db7045a369a23fc83d17290e8e07c8011018e0e8c0cd847f1bda033cae18d6088ff004407c83a3033611fc0ca8dc5054e1a34343945d000e114c0cd822d2b1e1c2c3cd81a110361a24c25850d30b6347a23fc0f9074600440cd81a11bbe03346b082cf024a11fcad695831bc220146fb447f8e16001c229871d054a4a24a4043a381f2004402c805d000e114c3d7879b074606440cc8d831be6167407a856f023a21b4480847f1bbe033406d8d611bda14342888deb2c4e37d223fc0111bca360c07c800708a61ec4343868d0f3651742588ddb067a14846b043a381f200443d787b102260b3c2e987af0f62044c1d180f908fe033c337860888ff) (q (ReplayFast.packedGroup 6 0x5b7c94c936310421d0c5ae854714022a0c5fd4b5d901e32ac5ae96e72789303639882050f825b7c50f92991a321b4c6228961118660f460682f106f61f6c1918a45022a176c8ea81e51af65a4c33d4a37a8865b7c50f92991b92346427082f10fb639e4407880326c647546798ccb0a8e185451b4e79901e19fc62289571402151c9b18cf29b93510c39882050f8219fc50f92990da631144ab8961118637246068b31101e09bc3a78855098e47545fd4dc985e20dec191811503ca069a50fd2991cf20c3c0c38dc9304218acb69981d25d601b4035806913ba4c8c5488aab143e1bcc1cd82050da60dec8734e81a4b208e273cd299030e3724a238a109cef19346da4e758c62079429a867a9cd30994135833a9cc312942304e5d85e634d2301c6030b312da63a8874d16d1395e3f987f12475392625d844908ed39161338263054538f639b87590ef538de27b84729c671db406d852a8dfb14949c146f98dfa1be4c1b4e2f8c8e17e2716c2fb066d389e01a815501ae212a70ec40b107a253a70dc3eb289538661308336932b26544d44e0b8ea246a26fad3252b8a5a5254ec7370ef52a5e12c97b29527024c05e4235846a1b8cbff4a7d9ae61e0253ad3c72cfa097c11b84950fe21d7cbdd8df50b9e62cc09f81671ada382c2914a5b8c621e949d74219ae0609e417e915d0e8208640ca82aa948b1ee4a98880a9407203c93449cf81765dc49d249298c6a27321cac26307291f162a093888c73192409b92630c711e1e07382e68d330bc49e8463d8e6a194429a92e9257e1b943c395251ae518e632491ea89e313c453a8a970c72474c54e4639952e13c453a862b2dbe20ec54944f1952e13c431c8a5b0c2a4754522463989e2184c9b18a9689e32a5c31e8a4509e218e452d44f19c32280c3e28a7d0f8219fc2788aad05e6203c01b8039006a151cbd58925123e24a4973888b11861a643fe83228f8b2a5c31e937d148918fe01b80390f821a6a278ce19152e13c44118279006600e401a863d148a02ec31f937d1d763becaf794908c7b2a5c278882314b600cc01b8aa523da29f2278ca97006600e44e78e19140618f452d85470f865eac49292e71222471453e87c5266a2914263873309e118f654b8033007218f4915863926fe1c9c5228a7d098e13c4a8b91c49c332a5cb448a45006600dc8f6926d14fa2a9452d4e0fab960c74449887300750b36219952e802f005c1664e0b802e4ad2703c0171cad381600b92969bf3005c9fc4df5802e5b3a6f9c017281937ae00b990e8acb005c2b24bb3802e2eca6f4c0172805376600b987a9ba3005c8d94dc9802e4e5a183c017060d370600b93fa9b7f005c99e4dbb802e5d9a6dac0172e2136ce00b973e9b4f005c8f74da3802e5c3a0c4c0170311365600b97049b27005c9584d8f802e4b126c5c0172dad362600b954e9b0f005cb4b4d85802e4aba6c1c0172c15061600b8184813f005c04f4d81802e53fa604c0171811180600b86009aff005ca474d7d802e4cea5dac017176935ee00b93369af3005c99c4d77802e4b5a6bac0172595263e00b898e9ae7005c9564d6d802e49826b4c0172499359e00b90029acb005c9254d63802e480a6afc01723f100c600b80308107005c041485d82a621724c6c755131935766ae8d5f2256139c8934d5f89d6357a6aecee31dc2139476f4d5b89ce3b1a6a7cc6716a20b045774d4d8eb2101a6a5c7af319e001a69fc0170f5a0c2c1848279280534e633f87c105e2262269bd813069933be00b8e57182a0bf440c80ff025e27cc4778d570b321ed413183591265331600b84bd253d32ee04084f72c0a085423d4bed82a616a45f64c6f85b645aa5cdc65129b122d63df88b493f301244fc4ac7901e43fa561c3ef28092b0617e93ec875b1f7c1d646f78f66485234ac0370d290a1637b8284931b1f7c4c64aaf8e6231ba258c7eb0961166e1fa859a93d309cc4f448398a4a20e2471c75511c515e63df857886431cbc1904aa58e5e584a54cc64527712a2631b93dc940f0f045034a838e5e5d2a53fc0ff23ed00ee0a6803a94ef0bf419b454d81c20312264c54d0991123e2ac848e8cb319648e34a6f81fe5fa2531c0ff207d297e07f915a94af03fcb404a4981fe540251fc0ff2a190cf607f833c867303fc19c47d181fe1f423ccc7990f361e743cb858f065128ee16d96fe946f1efcbcd4a3387d25e1a518c61526b1133e39c84ce945b1f7c9ca4a2b901e48d2512c7e52535286e3f79494942703fc8fa4a0d8f822e6a503c7c12b252816387981894031ef4a874765901e1d924ffccc5000d046e00b84c104d24b2a01dc0f50235000e273800910ce02a4001800f00751afe4fd844d8d7e11324fdc0ff2be527e606c8ac28d6f139c35b49f3802e5c0c07f812f0306477c10690028e0b0dd41b6810d2e251c0e3828703101e151c87f97a293d706c479149e78e121c3c28e49e1837a073c7f849df9daa432c27390c48e7b1cf41b949db9d8613a481a49d5837a06e479249d192e2547450b4139800e114c31a8138939b62c498f82690a5e1ce43ad84cd2d2a13ec0738453000e491c17149cb86c21ed219dc0ff067527262de93b6938f0594af594a70282051c2e594f49387001c6a584e71ced25ee17d897a93731b8c9864435851610d24c8c017197525ee3f993ee870b) (ReplayFast.packedGroup 6 0x49b47d18173025e06b407484bd034e158cc6086631f82253c7c58769081a108421590b6881b04bc0d38fc124da0c3c2b18f9d21a63fe451e8c81010616ac13190c9081a0cf27c5c173097a0c3c20583911f3a020c6fc876921a63fe47dc90c8929f003409781a7035a03a47d184bd02e66304331926d1f161da44a74fc180e60e242bd494f8ec63f042108a3d1076020c4a7826322621e9c19e4f8b82e64dac1c89267010637e43b48fd51f163f2c7dcc5ab14e13e8e09781ad034e02449d785970f66154c25b84f723d2457423a4f9d82aa048c90f91fa883304bc20c81ac9e031ecc9f5457b8212051220cc12f01fe4fac19a81a70f6602449d7859d23d217bc10993d72d39051eb44882326fe5b22006c769001a04bc1878563028e42b47dc914301ae055420f83438af6048a0a3c00d025e0c3c2b18419028e3c040a882531f3a416ca5a834310ca424444191fa9f3b094c7d18f9d06865e5a780c00d284600340978f011f9f18c40d64f01861e003420c8f0102ae158c091886511064fac17d87b303324ebcaf491fb1ff11036028840c9e034fac17d8a49025e3e2cc608148881b04bc0d6840d034d3bde2e48148881b1ecc09780ff033202442ce84451b0d051e09793eb05f6051a1a2c76d1e0108ae09780ff033e180c115400da83200340978146845759449d74147a6aa0cd2006d419028e08ac8828563025e3ee415f9035001a453c0f288ef07fd003600691428457109c0a3822b01ea0afc81a830f29da0d0c88588070cde4432115c427283204bc7d181e5028e0d0c9368bea801b52d44368899068a0abc11581c5001a41a40c88ef10516034c77b4147825e10347c59419028d394e3b68fce881b0794477901b208210347295041884e406e80d88ef2082441472982af07ca2cca0a3c1633182051a5a6cbd11699410680d834120be41cc3b68807207a19bc820507391de058c9d68146a0bf0d0441d899ca0370afc81a88ef061e158c82f8e53084e416a729c0ff1ca2394c8a7901b02c641cc201814702821faca7a507381fe25ec1b38ec8a0bf0afc81a830f0ac60f3482f9105055e41cc2068b2b0fda0bec1b6440d881a450a839c76324da41c641d894ea0bf104482dc15729d6048a826c7ab0f42130425a85ce89ff1c2c38d84fe9397148407f89caa09303fc19587b4a07f0a6cbaf5035a06a40fc12a8247220940fe81a90fb0496447281ac24904ae094c87e500386320c748704fed82b65e7a6dfc3031b7d3f362a286398fbe18e27ddc7ef0ba92c2e1bd8229161527a636997cc887b0bcc1e089e9087a28327d2c4c722c13cfe79f904d03863fb27b9cfdf209e06dc7984f2b9e5607240d981c51e293cae60d81b1035e3c724e5c5b7139533fe6698cff035e06d47924cd39e5633fc6694f2b9e523f5c0e890549df713a42738f729def44e40534eef8cca20c2001c4a30005119623280309dd3039c983461fa346187c8e84ee381fe1a243f8950a883705ec20d4edf82de03b44c842998a9219142fc421b853207d410d411f82ae0c6c08f4edb8d4a5a44b034ed589465ea42934d6983e61af402784bb0d4a4834c4a8d692c293b26a7a953c9d8f0dec2704cff836233fa761c07d30c13af67959049036e3f6275dc13320a606bc0db8f349d73430c2758ed29d4b3d0c84582b121353a5677784e722bd3a3650189ac9d1741c483984e71d913a2607080829d0f3a1c75c80d31f513a1e06a80db1d6d3a1635295129d073a0c7428e8706363f342748fd09d0f459c274915e9d0b43d427490f89d073af4777831b1db539e6266875f0a3938d6027825f010511ee2f2980f08f537263df91dd244d33a61399874998714dc2988082963b1c3c384804b00a2148a58cc7bf0f862f0a4aec7e126ed01d603a895d23892c5e1468693106d2c5603d808105cd2c06580876d0ed241ea580d05b0ece417a22bcbad1602115c6204b0b8fc20d22582d26d194d2bee8f68cc28b0f161cbf34ae99fca06dc79b4ad98e66280a269c45b12be249c2694ad197a60bc45bf4ab78a764dc209cc13930e52686874913706363eea41bc837163220ec58a96db162d22ae17a928502f6268241bc655106e2ba455b88ab15a12ade41b8ae9160a2b640c08afb24da2c5a41bc83715b22adc568818115f621046e44ab78fda49ec58e4837906e46c45684837956e209495288371616474c58b4b1d90822c524d0c9a1118d2c4e1298b1c960b20943a18b16906f2c1458c8ce915f619543f38761290a20dc58983cd07f208a4574813706fa0d3446589692f62372658a967f162d33a658c86550fce1d84a42883716260f341fc822915d204dcbc4837d1a6d30363da859508a6001a5fdc22524b9287e1ec82f1101e152409b8989118e50c23a1d8c7253262d43a1926d175a47545d091ed17861cdc5e68a1f146f05dc31b8a36943f287c94c87432e862eea3a1d1ed0cb61d0a5aec45b26b642e23a1c63725321d0c58c8a3725322d7499f8af696cf203cb984b5d82ee4a64b6f8b21143e2c44ba1936316011d0eb6f8a1f25321d0c6888d25267e330c51b817724da478467483f7244e18545b38c13128e0b0c178837b0fb62b1c72596a71c6928de40f88210f3e51123a1cc0d146e05dc10296df25322d749b1882119e61d0c5418cca96bb60f43698c4512ae203c39882050cfe))) (q (ReplayFast.packedGroup 6 0x51c3378326828f051c0f28326828f051c93683cb0ce1051e193822b01be012c0b881470bda020a0a3c22b00960c9c09781470cca18b40d5875d1b0e0c0417e970b031923ae9a1901084570c9c0f2832704561b6e097866f29a649b4475422b8ec60c9c4a782ed0456024c006812f061e158c0d58eb1275e153c20b834501922af46a5887310d21b6c729912f100644a255ec0c91f563ea47d68f09095213a4b2e96668db73d547a98f591e2e12a436d8abc868b3b9436d83449d6304bc11581ab0ec60c9c4a782ed012600342b198c10cca105c4f186ab10e33a1c438900b03a244b2064c0c901aa3d4a438ce5310ce21c4a5a87672021352ea5a812302b240324a7c32701fe04bc6a5875d0f4e1ecc17e93af0cca49b44a788c89d5f09841338334868b0d1475b4e879ea61d9c7ac4e538ece599c899494f947e20d2355cee50ece3b821a2ceb11dca3b8475f80cf1ca508ae19381e5064e03940978147068a5a247f080bd067a00743d9822a868b051c19380e5012604bc0ef8345275e165c3d986aa868b0c9c0ef80e5012619942f683450f4e0bf417d894e8d570d14237846b2d6252321a2c0832c36008405e92552919051e19380e5012604bc07f808100d61d743d387b3068a4ebc2ce96c9028e085c35587091dde2322193c12f064e06b23d5ce871d5e3aca39ec7ab0e7933de67b8f429d5f03540678eae9d673b4c0648f429d0f034406c80cb1d650c9e193807900d604bc3ae83451af5394e2558abc99ef278485d47ab836e06ec7ab473d9e2e06fc8074327825e0c9c0d643cb8caa2322193c0930e7a0c9c3d5926d0bde0e7417d85ed01fe04bc6a583cb010603a433b88c9285a28fc32785552e551eae04987aa97db012c06e80828f5704bc0d380910f55239ea3a94731ea50c9e049812f034e02443d5840b0e7a003418785630bda17bc47383270796020c06380e701d22ed2473c12f0e7a17bc07f833d0ae6355c3d9859d013a239c33b864f2e55239e39e85ef025e03fc19e87b30b3a02742f693690126102c006830f0ac6239c43a8083018e2ed64f1834321361d9c850434382aa0d0a4f1cfaf0ece3ea2473c12f034e15cc19e87b301fe4da40488db310ea2ed23d5c12f01fe0cd49f587b305fe167410e925508d2394c6bd440d9f5a3ea475b84e908190cee130826706751d760978fcb27d51cf67d1867a813b12dc04e44719e763fa40e8909e881b3eac7d48e871f022fb47d343cb825e0084033948d24aa35ea165c1df03c6020a049c7630126208c20683cb298633dc5d9955b10e9024e4f1847104d61d8c049926d0596103234fc39d26e62322238c4710aaa154c3d987ab0ec6024c4f180ff025e352c206833d298633dc34f82110e7a1d72238c7630126278c13580ff025e352c9d794c302e61cf41ce8a3f1191024e4f1826b01fe04bc6a587630726103426094c319ee1cf423887ab0f66154c2aa833d0d3e08440f281ad0126239c041887590762aca238c40d19ee530c1c9826b025e03fc2ce94ad03ca04bc19e80ff0b3a11c46d9887493c71d8c1e542cb89821d8c2f781e3059623223aec8c90127556c3ae80930061253e41a88c891d744c4464c76320e10f2e09780ff27d60cd43d988ea8593330c00e818c813b03a44a7400d801a0b2413587630796232426094c302e615fc9a689e303c6079404e49e3879623242bf8763001a0b24a61934d0afa05cc26087b304d649b4097833d035a239c04189d9058627b2464c631001a1d8c20643cb801a0b2413588c902de0f2c17d81e50739232600682c904d60afc3b188c9298633dc0b983cb064e18c443ad1cb025e03fc2ce81ad08d221d21e5c6310ec604bc00680ff0796167243ac7a713c6019c43a49e389764944b0d97bb2d3e02f2164cf0113c5027616480828127024c04e81a49e1b3e5c7c281b71e19394e0338d8693c7003409787631ca60cd2164c2c913c60b0c4e24f7788424252729c12f01fe18c4475d4ad0b39239e03d806701625be41088d6690eb02c46c3440d825e4ebc2cb87b3079752b419e434586021ecc05a8bb485971bc4aad8082824313dcb03400d857e04bc2b1840d11ce2c040068769061e0d1472980f7024221cc43484350eda4602006c7691f3a103447382bf16020034097830f0ac6394c07b812110e621d44758fd50eda00d48c0903d084205341e582cb1eed3f563b6830f0ac604bc2068e5311ce0afc58080f7024221d4475918108423f541e54fe1ad12208c9bf80bd004e0872257c051095e020a7bbc04502de0b1c143928721ee126413195ff0096070c7bb4fd5809a10347ce9181001a05bc14390f704c608ac2aa854f0285239e7ce840d025e06443b4830f0ac60d14729876d01a64604210828b0796239c474887110d252a40904f9d881a04bc2b18769219a0c3c7ce8e529e673ccc0db8fe09f97098c19e4f8b809e3e2a057c289015d3f0601280bc9f3b10ac7ce485d808a2172206c63108193ee60df81b7208d3e2e6c3803103e60cf27c4c1bf036e3e224ddc1b7037a40ca27ad7070166359a206c12f0ec600342068f8b035649b4076816f057e079433794fd275e165c3d985530aaa12dc19e826309ea586c0c6932926810b2616482c513753e2e076816f0cde04bc9d785970f66154c25b84f7067a11d413193d7129f586c8f4440d801a) (q (ReplayFast.packedGroup 6 0x1cf67df8fb7062e3e82356c6550d5a1db40b685f1274e1d84a6f84d92d76278c7b680c48d5b195493b87970ec21db4b1293a70ec616342c48fa726c61ab40ca8fb92b8a278c25e852d1ca61d0474386e919dd1ab63b68655024e3e9c2c48f93280e4e9c39e83f903521d8488a818d13c612f4356485f84c6593239ec76d0caa3e9cb12816d274e1d8c4758f770982217c3748f590e7a18949a084709eef19543b692770fda3e9c2c687a30f4e1d84a039625274e1d8c7bb88eb1f4e1db42c486552c4a3e7433b8a4f81c61892475c76d0caa49dc7d3858d0f2e58949d38763149e13043748f590e8223aa527cfa70eda163432a92770fda1e8c3d38761280e58949d38763149e3dde7c282e5317a3eba527cfa70eda1954b128faa91d74d04475476d8caa3e5c3b68a4f0caa4e9c3348fca9eb313048ac476d9f4e1954c7c8a4f0eda039c7d38655274e205493b87610f2e1e8c33b84bd2d36394c14f983b0536026ca738fae9ca7520490980bc8edb3e9c5278e530cd257140cc876c9ca73f042968a4f2b8a1d8c7e0865524ee1d8425e8a4f1f4e3ee49d39213017a3e747ac8e530bde53147bb85229f9757144f14fc18caa19dc7d3c655274e3e9a7bbd23b199e558275ecf771d793ee607486769f5f3a1c7be4fad8c4a06927d5c8eb0ed233ba7d4c6310ced3e9e3b0866f13c6037c062802909b24b0a7cec4710ed23df67be97729f2f4edc3f692769f0b5a94a36944507fd33be6778f84949f3e5c3348a4f03593e5e7ce8655274e3e5c7b68fa39f464db49604fa3a4ee1e8c3b088150a321c3c04d4f9d8caa4e9c4f14f978c62195433b8a4f8cd606ac3378655274e55244f1473d9e560a8c7a582151166293c77243a78a8e0e9a238c73d08e13af675e909491d723acbad4ecf89d213947674f659eca06dc8104f55897214762f296150a393d0e30297229b3f16342fb42a7854e367a79dc74705513cce38491fc9e3f62d4c1d8fc102613c5e12491089d7b108c20e9092946715245194e3198ee31ac30a8c888edb1db47188f171e651db63b68ebc9e2f3aec0d881af0eda3c7a75ecebd1d773aec0d881af1e2d3aee79d81c31fd138c67f88f43038641424f5cf551d7627ac8294839aaea20e43b48e309e8f3fd40e78f469f2715449534f7d9f723df47934f91812202f227dc70b0e3613ea7c7c70b0e36140a580c7b10f5e2c026c3cd8706713e167fc90d3038e415a7c0c10130f93df60dd8f7c9eaf02047ab4f7380da01a42f84f6d80f601dc2f84f5989821bc47abc07d0be13d5675d8fe28af7059c2bd48eb91d606ec0d7905c8e831d04aa84f5384d2051a7a8c297053e1c927a5c70f27753cae38498269e131b4c3678cbc9ddf07d41104ee5ac3a586c0c64ee18f96539a75fcebf18aa2b7c86b8c249da735b428e4ebf877a0f045754eb785425982759d11b20b2072c7a844f589ea3e3c7c883171f253ac618d905a9d131cb4be24e878d9e1b4c68f4bed804e2fb2729c4c1250538e60dc81b71ed932363698c8c892f125c9804e2b9ada14626fdc7630d121ba4ae9400989d600226a5c029281533be67781af036a411a677cfe7037641fa4f1c51b0966278a668d58f2b8220da60dc0070546350c7158e39162e37ea4a7cf4b1ff2073c86040938126253a5f6c02b03192ed62aa85512e55266e388899a9603044c6b2430d8d160c3220cc19508312af60df8f1293c33c7c4f0902c93c71d844b1c51f0a36135424b494f98363cac79481cf1fad106627a841891d73f640da900e91cf06bc0dc81bb20ed21c680c81b51fb5208e0b9961e801f02dc04140098012208c01c885b10ce13acb0b800f2701208e43394e48fef00a424b46db808e48a2355c18300611a7e447820a8c5b013c12d8082881b10347fd831d202513d666883190636420a20cc9631f220c5c7c7440d86320c6c7fe43cb9eba06e478c4345a6aa0d143fb400d8c6200321a2c2ff06790c9e2518460860336743b38d96828f012c74440c9ac3602f2049cf2b1ee606f40dc8f12801b04bc049814727ae032400683cb1541003606481e5001a04bc0a380c905d6024c9eb882301fe06b405d80b70bde330c11587a5226221d2006c0c903ca04bc0a380c905d6102c04993d7001a0c3c2b181ad016e0c042f785ed17da239c5da42eb84260e4419a40c9864e1b6c1938093028e4f5c141800d025e0c3c2b18419275e165c1e587b30aa6153c0d5875d067a4fac20b820d02de078c25784f505d60d1420694e10192352c23a887300da21a4a598d6685d710649d787b30eba0c9c3b181e305d513d6025862d1acd10661938093028e003409785630bda199420c89e309ea0b2c026804b10e21aac0c88b011d0e070c4754419864e078c09787631d5e0baa180c12f01760a6c18043278126051c9eb8823025e06b41e583270bde1064331869f09eb208c09782130eba3abcb4f87a7106223221e5c0b3017604bc9d785970aa615547c5847500da13d2193c12f028e069c0d68327009633bc2f785ed17da084c2b991e522290c9e0a3812f035a02dc05d809327ae00341878563064e0c0414d88e710822ed2193c12f028e208c03582130eba3abc677969f0f4e0beca1588c8860303fc19e83350f6605cc115c59d0c0659a40414147828e0c9c115804b025e0c049d785970f6612dc3ae82ca8603) (ReplayFast.packedGroup 6 0x45226f8d3131bc936866ee82491bc12ef65de8da095a738345698df0a2a3001c25184a51d31453eae495d0a293001c2299580a287099419b4b179bb6379469e8b171bed38360af815d1bc1380e70688291c0536866f881531b41369602380451b49382670f82451c1144e610682951bd144ce14d952e94d7485c716836b0fe25ff235ac6b514d542d6036806b2169028612f8370802f028400b512f8eb24492896d527224944ae7cb988c8b97172c2e28a5ea1772a5c1b547718ee250ea83ec2e10e321c446b9905d0ef612dc3544fcba17630fa78ccd670b31087e79582a31e9622cc10f48f39f9623cc79e81c31fd523ce0d881af1e310dbe83e836e893b127424088f30a5144a685188072285428e402880322793a8675090a29e5f3f740db8f2ea24f200c403914ea24b1e0ca6b87809d23126c2528e90a01b4034666511b8f021e0c3ab86eea1bf094c12690dea2331a2440b84d7289d445e3f983709f7712547dd46f384d61bcc03f839a9c6724747194c198fb6306288ac7d51339443627b9638a2175c845ca837b17d5442641d83a8a1ff1d5415c50958e224be2801c75b2a0a1e0278bc2571e2d3ec65b89095168130663eb8c188efb1fcc3be4be182d642ba5bad0ff16ea2f822dac5bf0b693e7e3b5852a862f400c7cf83171f611c96af08724a20b2d6c597818116811f363e68cf096eb0df45ba50ff87022f823a2d85324f51c9613c87451e563d2c39250fda30616a48134b7786fa2dda87dc2050e620a4a1bcc7e50ea60de287bc83b0e8543d617a8348887b10f4be650f198be2db417985fea0473d4c28f45ab8b4a16ac81150eb907a4f3a5f0cb8b06f62f82873c2e90ef54386b9b8c9e97cb1a043a98a0296f30dec60243d787ae64345bc43d787020dec5f2437984520f5c17883792e2938ae6618e2aa1af20ec66450d5907a325a869cb4b07e22faa868c53b0e721402653c841194d43365f2818118e1432e41e8c7493d327a4369843d879a10f2864c51b096a41a2862c7df0c864dda3e4c7c919ad430e84f8ccc9d0f3a1cba950c196e220ec5b650bd947a328641f8aa888f732840c08bf0888f111c23d448b8dc2122a85dc2811801428641e8b4aa13f20f4635509b90220bcc3e19478a12b0a045975093857e61b24dcc0831ae626e280fd17d22f6169c80f4e1d9c3a232464d508385ea4f42840c9ab13524fd4563507dae660dd283dc6d3188941de3df83a2875b0bcc1d65075900620148a44c0d8f463032245c48b2f953b3e76787809f270fac7c98992a0e709f418481fa8e3f1c5438f85188a471c4c0098522a0e3462c4029140a0d31c3c38b877a9d9b540cc4645039d9a140c85f4fd7a0a2413c0e98fd69e8752fcc424c8d85b661b227fc00708a613fa088c1111e851f3e64687cf191d30363cd87b10f5e303282fc4452c0d40c6196839e9e4b40c47b881c51e490b4e069825305a5417637386e5010541660fa96b4a07b40f479e5057896e4ea2818c1c91ee10b4e14582d308693b362818ecc9ee33dc483b81c32061414e17d83389fef3fdc0d991cc9fef41dc0de8f368a073fdc4738fe503823f7a278c0330a0613c2828c1c7039a3fba820d03f0536009cb63503da09607248524ff7836606bc8184f1b836206bc78d4f119f123c427b7cf71206206dc85f4f479ede3d1c85e4fc5870e489276bcfc523193b4601581309d9b41540e28ff68a073b347688ed688cb1d1c7a592710a0609ec13b8464975f01ec5d75033b1b62b52770cf7b1dc140be07f950a9da31ad47684f9181d23e42810c1b71ebd406e1f683f317b940466768cc72172347a807c779087d0e3e1c7838d0105403661a828117f1402e1f683f516813ff633f881105e65d348e24ae395ca20dc22d8ae29cbb204472e4ffb826235ea1dfcaff077e30fa7fcc81724f13fd60748a929fd33d240e78ff69fcf1cec9324be997d20dec5c94fe18faa488a7bdc3ed1ef53b3e3ab8fe088db11b47674fe19f8259126a8c00709d613946a84fdb8e261c2c353877a9fb305cc9474fd5a0865ef483e4fcb9fb63cb40db904a9edf3f2c0dc81b71edd3f2e81781bd1e45305e60b8d1a9f83130425e87829f7f001c253849b1d2d3ee663185a3183d3ebe3de87bb17553eae63a8c8f08b631a2304c4e70c113e9e02580510a353e862a392a89f3b0b5c16e80829f2f1c3c38b87808fbb1d443ee93769f27472470d4f7b87ea2cfa770cc6107d22dba75ad7df1bed334e8b4815120892f468688ee1208606dc7bd4b4d83963d02574cbd130162d32221c4430936120a55ec41b19a62ba40dd8abc874f05ec1d34d3f929e26ec75a40b58f6234fa001c0d5000501be05a806e8e0b1ecc3824609893a18227b4cf692d31286e53a8a1a9f0b03549b74cff87c22f42057c0d3015d106e0bb8cfe87cf0f9c20d4dc98c2a3722166c0eb05990e1612783849eef0914a4c4edb84ca3b6a71bc4b71c6d3bfe12296ac891f13542474efd8e5e54ea271c73309c5182606a860892ef0f5c4bb4d8b8e46362a775d02f20ea071c8cc4ee1837606fc79145ad8b5a166c1f483dd184d3b3e28d85b50e361c4c28f4e5380a200c46b384450b39277e72991a51e06139c8ce48eb91d6277a75cceeb09d213ac8a84e539ca63bf42728efe9ca713a4275919a91d73b3c75c476d842a3b823a0d6e9080d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c7538d59094a057414589d725c10b4e008870b257e08f633487130f46197c41882410c6e1a2434386e9158a001cbc28e8722b500463d187130d0e1c2c344879b0022469c120823d06025efc3bd82d286031e6c3d18713234e0904343870b0d12535437482d3903a3a1c389870b0ef613fc0038e9f1ab2139c86b423d83420044385879b103a1e8c38991a704821ec4343868d05a65174bdf833d0ef608f46fe98a2847b00443d18713234e1c2c3cd881d05a61a1c346945d0f620cf4bdf877b1c3a102c1208e0101ce001c2298e210cba19ac133842f02e637e458d81990482380c389870b0ef62b2411e8301063a45742c88df685a70044385879b103a1e8c38991a70cba19ac343868929aa1ba441c82a7087610fc31a86310332381c16994810f9a0d5c55e42d39c0e0a9c21f843b0d121a1c37488390e161e6c40e80b316020d5c3e642a78e161e6c40e8e1c847b1c743d883bb1dc2379c8ae8d9080231e8c389870b0c6e188431a8631002219840ce81df03c607944188e07048245ac70e877b04d21c4c3d1883104821ebc6af85cf080a166c49a40118c6218d431b9151000e1a1c34482a70d4e065c169841f002220cc11e8ded1a7a2c5c6e28df709ce48240448f09050650d211ec23d0023102c8a887130d0e1a2437495b50cf21d8cb8e8a73096a482458d801115a638fc34a80f91bb6385a008d5b5096a2c6c34486870e261ba4b8e920914e61d8c2059151085e103c07c8bbd1b5a385c0088dda881f3f149ec40118022001c2298e171c12103c6758883048a4b3c6a08dc70d6e387a20fc2d30d4e065c15386310c6e4544003841f086a2b4c3758283309637343bf8ded1a7a377406a84e70db51dfe15386a7032e0b4c20f8435047b004411e46eb8f62482419b8e7c847b2b4c8a886791c7e5cf46d6823d22c237346d28e16886b56b40b5928f240a04949a38d78883f4544ada8679096a2c6c20f8ad31c7e03e4b9e8dad047a458470b8da11c2e10d434486870dd21d8c34681db0d2a220c7c192cf0506456221acd450492350220fd5b500f656b4902975885a71a9c0cb82a70c6218d431b8687083e102c5c886eb086a34f46f28dc51bf6377c1698de0886b2b4c38e870b055229548a881db11064b3c6a4877f22e240d470b80471a82384421a8dc68eff1c2c389877f0d0e1a249128e871d691bae5c886872b5a306c699870b0e261dfc2058a55087620e4375835727b11bae8a88687177a3ad470b89ff1509107e35382a70c6218d45c8841f2b5a394220fc70b0e261dfc38e82a9000e114c343868918363344739841f15c61f3c1458d588d4f0a9c31886350c6e381c0d1817714d227bc35388330e261c2c3bd86ea9067001c3d187130d0e1c2c217877b106609043d5cc512f0a116c86b46a78816453c8a887a30e261a1c34486e90ec65a94b8e8a730f5656ac9048e090d4e10bc41989c3201609024f7c6370c6a18c41538e07034605dc53489ef0f461c4c385877b226238724f7d5b5096a5a944f7440f83b6103c64c4a699ca21ec438e870b05522e44534833d0e261dfc3d186791072190489882410faa43c47094b918e261a1c385868910f11a9e205914f22a2001c34386890d4e1ba425a876314e62c6c34a8ded1a7a45246ed80028d2b001c22980111c1233ac7f69590877f1a1c3448ce318610a9e31886350c6e06840cc8e070f621a1c34683bf054e517419e8695172237f47094b91a9021e8c389842f106609048058de71b9e06c46b746eb8d0e1a2471246958d0e1a34a2e80e7077e4544389868901665c746b286e915925624c25840b229e1e8c389842f1066090415695ab09864524bc244c3800e00e400892e0854f19e470387130d0e1c2c34487811ca210ec37484c329020a9ca3583570ca61022261c00708a61c7438580b3016e0a94580826300e6130c2e4946a877f453c70391510f621a1c34683bf28ba0cf434a86eb1c1a4a3cc0f46958f621a1c346945d067a001c344828301662c04be88dfd17224584ab88694877f381c00387a30e261a1c38586890f02394437488391f560efc1318a6901662c04a348e64877f0efc6f846eb80fe3f6c375516b800e1c4c343870b0d121e043748839107a3eaa700c6871c023142739c4ff000e114c34386892d0a38047398f09197d458620e84231bc11a566f280110d2939964198e1c9c1339946ed81db110e241c2958e089ccb001c01c806525c224742958dec98631a1c3448c309ca31c4c343870b0d121e04712c6e92b1112162428a429c27001c3438bab173e116c5e0485d8ad221726cccd99000d38060038e010d2639ca6e6cdcd04ae092c7094dcd9ca209247124d49800e39946a486b71b99032607380c8a2bf1dec1724ae3800e1a1c571515d800e00e4008815525c12c6ec258b1a962f48140038687162d034e0088ddf01a634f26ccc5690ade36628add85d1d4d456600395bd2b9e374a534c00708a61c2c346826327ed29560088ded01b6377a521c0070d0e290c52a845b14d13a4674880069d7f065c33d4e7d8e3a1ec41dc92251c1a36b270bc0070072215c97092cf1bda3714b2b8d3c9b5b36b46f24e0da912520ca434ddb9bb609146ee4dad9b9a06bc6d646959c021a5470b4935800e114c73e97c112690efe3d8833d0e3a1a1c38582a52912521c1df8ebf083e) (ReplayFast.packedGroup 6 0x419445cd800217323bfc00129e91c7600094268e37000451f47138002476a04dc0010135041e00081068b6700042d9470b80021ed2382c3910726364a37dc3910726330a37cc27526bd1a661bd86988dd7320463b943f17d51b6e84091ea8d7f1c4438c877a8d6f11a410e459b8b361a3235acd190c8a3422353c001269258aa34ac1bd2029168e5f585a318491a3668586451a351a2e9a4836a8d13449c83a91968d0f428c8949184886f10dc69645cfb08e2dc22ddcf8b2e0d16967888f068b37191cc61452b8a5616467a281bf03763c82295cf79219d148e1be8be889ff0f84869440f8a06103c7eb88e71fbd13ee0e08fd6839313ec0e481cd0382075479441c989f63fdc82a81c91e9113ee27d84ff169a413a27fc1b5037e3cc227dcff7217d130e1c39052890b5d7467a423d894608f222cc38116ed10d62558f9e884f3b3428d441f82ee3c9220cc7c11ff908b6178822c881f06d482840b58e7602d21dfc7a50e090eee3ea8c18852b0a5482c43018f7e3bf2168c6371e3d0b3e3f38d20859303fc6dd42a78fda55ca120c64d059108b61f88b0a83ef1f9c50f411f8df61be207dc4b50d7d03e631a81f68027064420c4011849e047a003c7bf16b9000600082cf000e19943378fa6800f000407c841e80030b3c00887a30e261c2c0f280010cca19bc2c8883101f61dec70e4001800200441808e05059e079400387a90e161e6c6068013045a09042b48d991aa6063c275881b1c0e103a120c301059e00443d187130f36130c1df8d51302e199c7188831107a0902116c6cb0f52004460682cf03be07943d886870d121a34bc8819b090a3664bf8945d14264a3c6fe8ba70d9a2e92009c7a9002230340008007045a3a9c2b480131ab213ac1688301059e079463280110f36605c65340138002001c1168ea70ad212943d48011181a0b3cbc8819b1b3a0b4422c84e50b423a7c0098667086908b63d48011181a00041808e05059e079400386870d121e6c37498171c620a9c11683bb031e381c6548569081f19f46ea43bb80020c040088e05059e07943d48c0d0f361a2434386e9302e38c4153822d1b320b42116c00709d6354411695d91a86109c6a242d1860232a2153c7a9002230340008301059e38143cd86890d0e1ba4c0b81e51c62001c38e87b10e16066c6cc8e0719521394153822d2bb258c4547833904ca0a9470642a7859e06440cd86890d0e1ba40f287130f621c2c346868b22a23a646cb8dd32bda1684b218e8f0b4a3a742dd945d100e284caca8e46800300042c882d0847b139c06a963725a214aa000c01100023aac4018ea28003001c0088ea3094a0b3c34386890dd20a9c3b18e9b047a355427380d50a56246448b88f9259e000211ec6890d0e1ba400380111d46129416781e50e261ec4385868d0d16066c0c88d9b1bae15b407b886f0b42590c74985a51d5216ec11e945d14265652180c2cf0022001c22987a30e261c2c3cd84fb0cde199cacc853b10620eec12042d1859e0044389870b0cde03ec3bd830080030004b1b8d9b0112063c6eb42a78d121a1c29a86e8847b004475188071c9903e685a8051009a004400387a90d0e1e6c1688c0d01f214ec2078a4313ea08f422d9817151908f600f801d0d0e36543668a5881f313fc00890b500a2013c026800708a60a9c11e8f8f1ae231e47df80f9000e00e47538dc310ba3a5a27fc2d1216a0144027804d00221a247558e231d26234c35a441f8022001c22984fb216a01447df804d01f2013c01c87a905a2303452188d3081e35442728d711d323a3c42e8db6881f014402690b50f52004460682d1148627d40278689148e130c2ee9470854f00443d48c0d054d0b3e00880fb0b3613fc20f840f0a6a004400384530e164a2438987a30cc620c4120871b0f5e004400386870d161e6c2e785e3309e435c27586950a46049c16746958d0e1a247438d588b9f001c34387aa8b37107c2c8c6870e161a24bdf92bf0dd113fe20785350601103e27f8591000e1c4c343870b0d121dec20784e51d0e3a7a207c7130e161dec0038453002213ec3d190d7081d13fe27f841e8b23107c00884ff1d561c4c343870b0d121dec74344ff8e261a1c38586892f7e21e2261c6870d12328a25ec4e50a55121634386891d0d10d675687af00223a9c3d48c0d0f46173c74b85a519ad107e008867b0a6a1e8c1dd840fa26209021ddc6890d0e1ba43d48011181a001c18097850ad23a1c75343018d121a1c37480111d0e3aaa169c4051e8d0a9e0268051216a0a9a008c01100a201343d187af0c6a18c416994571ee61212169c6310c6a004485a8051009a01b432e865f1fb60a9e168823d148631e44fa423d85a242d4028804d0d0e1a245368a87152a1b344fa40d3804a5d7a00bc0ef097a3612008c0110cd2034c11680ef047a005c29f98632b11005e153840b00221c2c3cd881d047a034c11686690cda1c6c38e86890d1a06840cb82d315a655c46e683010776004c286801726110eee7488b1b09850c0634386891d0e37da169c16b04ce330a153c01101a608b438987a30cbe20c438592e9054d08f600880d3045a1c2c974823c81a7004438582d3257e1c4c3d1865f10620904334866d000e00e4229871d0d0e1c2c344879b0dd20684069881d05520a9c205843f2b5a306c6688e011a66)) (q (ReplayFast.packedGroup 6 0x1ad2281c147157913ee323864919f1103e3238ab887d7140c27d840e87ab0f541f5474d929a302a375d3d92a720ce2308d7612d6a5d1c19b45f98e6a41743bd429983160a641f8c53514bd0a6631086310c6a18dc99883f11a3633d46668c1f098e17e41d48299133a2484a048b2302ee065c39992271aae251c0fe892f15065e246938d0b14e61fbc696897716e10a662fc83f10c6e18c41d48c1f19ea188468d818b0c262a4c96482990bf7194468545f98c6e0fc43188cf50c42346c2a38c1f0c6a3334998818b179e1f0c178837b014a2dc41f796bf1a5a17ec4a385f88bf70dec3ed82f10a8e4b744978d3506925e24693822530de342a2fcc61112e10fc631b86310bf20fc4bbe45f987e218dc2fc883d17d517e61f8818b0e9a184c31b86350bf6191c309863707e6151c3188635125a50240bb81970bf21e2c6ab894710a2255c0fe892f135e382c84f90d5217220f464898050dd517ee29a86790c8217ec84f87e107b611fa3a6c63707e2188454545fb8a8e31ac5ca8a5912e10fc631086310c6a18dc30983f119be32a460084c70fc2191c4308b5b14da1d54a2689ad135626a496e9253265a17ec2a1878f02ee1d345d597c32e0609b456c8afe8e9b0fcc346822d02663eec67643f18c4218d431b8ac50c2618dc31a862103161d3454a8647125a2a4c96483f10532194465843f187e20a643288b5e87e31f843aa83f0925b151c3f0892d20364ddc4a58751086e13bc29a952718a92a5630986370c6a18840c5874d182e2a4c5b192c90eaa2a544d5892f30aa300a3a6c74d158b302c5fc87d5307e2cba3a6c7e10e9a151c3238ac5173e2d54178908128992b163f08ac5307e2ca2562c9710a8e29623a6c7e119722ee41f9837b05e22d8c3aa8a95135a26ac97392dd0d1a08b41a498d91a2a0894bb186cb0dbe1d3254ac61123d524b64a58c3492430bf4be946118c82184214cd789125a494c49082992ef605dc08a97c32796298c2179094952714fc3828a6326a604a46b94a8f8a6a19449644a878e6a57dc36f92bf0dca360a1e7cb31079e2d0a05ac0b52fa52a168668c2090ff2ccc0c08b2a90031a0443f45d7841a0cda1f5c3eb1691062e0c5880126e618dc3108d17254a619431b8621181618c466f85d7129b060462645d7981663641fc843927824a845b193b30bae3452400c18b26e618c431a86371002332467884e126ea4a946834801a54a184c31b86350c6220044a68637150a21045f54a85a90a21046408b4b192e5e2491c9846929b151c4a68bf919620604bc48645186a24b462d9440929b4e743e4864512e2253494e8947125e252439591052f121d3c3c88bdc900318c431a86370c2620044208c76900332a49528c010fb6335c2a48645026e4cb44a392dd125e2a649ce8c3f05ea0f94ac28801069529cea04879b032e060c6be82111aad062e31b86210316345c41d8d1a8e9b285c68746ab82fe1aaa37dc75f275654dc24a916d0ab635b2346c7db285d062e31886350c6e184c0c586fb21ae1d3441d868c8e9b131c61f8cf102f61d3439586470bf625244a6929d0f222d6a430cc3f180205ecc6546fb8c6e387437d818b0c6e18c431a8d2f19ea3334631817b2fda253494e87bb10c24ec45e782f3282e2dc2430c3cd0f122dc237dc18b0c6218d4c19818b0c6e18c467a8c6302f6307cbf6894d253a26045b8468d96da173e3ea983e89232744693418b8c6e387440c86210c6e4cc431886350b9e4f9cb3d83f7288648dc136871104fa09fc21d843902ee05fc3d5803104ce0b9c07792c9092220ec0c544918c82184c0c58e8919ea503c4288ccd098e2dc44308d2d09223b4a2e7c6310c6a18dc2e790d72f0a191c4b8883b10a24fa427045cf8c6e18d466686310df6519c31b863519ea151c31093310d1a173c270818b179a4b241bd82f116de0fbcb5f853114e634aa2e7ccf52662173c32092c90c82519c67a854716e2307c5e783ef06f60bc429896bf1a5a29ce3f784952a6e59b49e3925d2a3e44043ce80272f1e4d5492245cf92e2251c96e894912d22dc460f8bcf07de173c178837b0fb634b45fd83488d1b1a3453946fb8c6e18d46668a8503161bea542c6370c6233d45438a85151d1bee96482fd0df52a3e4b8894912d20bf407f8b71183e611c6968dc124ba065c1a24a8794e62a1617e864125921bee37d935314c60cdc0948261198529ce4b88947125e342cbc48c1e94b31f0c52c43f187e24dda536cb5b1802335c3f0944d0a9226a4929932c87b71f0c1ed82f10a8e047c9bb4a6983022dca52fc6550cf1296617893d494ab1d54523d44d04de46f2521c7d528992186340875310c11e4613a94170f22280a2d5d01f0b5643f251fc13717d5287e29588072db1172e21783b2800300042e5477180021dc24ffc001227127d600097e28b6b00042da49ef800258a24ebc0012091272e0008f50938f00047fa49c380023fe24dfc0011fcd25ee000902e926b0004b15491980023ada48bc0011395239e0008ec891a700046b448b780022a4a43cc001138d2176000897a90730004c4a4833800222da40ec001294d148600085208f7f00044df47b58002317230ec0010c391ec60008de88f5f000492347ab80025a0a3d4c0012d6d1e8e000968e8f37000452f410f8002043a197c001065d0d4600083508653) (q (ReplayFast.packedGroup 6 0x51341378733135a26a41cc8be50cfe2a6ca938a8c96df0144027806b00da47b437796fb0d912d76035806d2ab61bbc71e4b5180a2012c320851a969357342f84aef949629e44b88a60959303fc1a88e2c8bb311dc5e2455780a201342ab97af0bb2289c0c087f3143929d62f18ac8943706a4c3881ac90e33dfc43881bb035e419a357c7ef0ebe49749e397bb04be13042f586af1986020c988851901c23e5a357ca75278e497412f87ef0ebe5eec8a293650bd63354661851926ce1c3c50d93550f3a1aba53ad3c724ba097c3f7875f2f76514453a855b0bd638aa37dd3c724ba097c564813d19861bea52ec2f5179229749e849c381d202f24c5cc5f17960f0458f445988b22e341bd8aee907f1f0cbe4464f8c9e4c62162c62125660b121dec755235d0b1620282c5172a2f3c5a4883f17950b161628b4d077a0bcc5a586212872195c0bb8c810fbe19242ff42c59c1a2e146318c25144e203432686211b6a00ac13b83e116821d544e191e5239e195c62f8c3f0a86311c16287c30fbe46bc3249123135639eca1b898b02620c4c7e44b4d98c60ef464f4b499c1a270c13b8a091ced2cc64fd870a96574f640d54b1b8a8e131c9c94b178a5615a4585d0c71eea06dc81c4b05831619ca580c0d716252bbe22c8be295a707340e3901c957f41840e3901293c333dc71c89e08eff2104636411f8f86151c3f082f1023d170e3bf85c3276d29ee2db972e94bb1b2c84947018e02551a529c109269d28ce352832b13ae1ea472449e582020514b6089e494630a347074a238952057c42c4a1f865a555a48bd06910f90d861b08916942b05b4b1293d90202489490c85b712f527c62c0870a93cb16dc19449c1897e38d2293c4e90a4e5f5408e4985a94a599a3ccd3d9020258941af83530f3216dc385498184d6357a4b5c53321911ebe810901681f303e43d74967881650da233c46b09f903e613c898508ce083c017927304c202ec3a3871701f218d40ef93872f9d119e05d827908ce5242355c30b02fe4c2a233cd8b116609e44c2927304c202ec07c863503be3ccc0d484670d5518ee3668a8088cb18ec6bb846492a7197414c41e983d2079c04145418a8255fa4a6cd1b193e2f3c67a92a318c512462488cf4924314d4bec434f8fca0d3a466ca5314ca29ec4e88a90915f039c89944338ad617821f8c4c1010609acc89434f8ea608a4bbf42bba54a22bc15d83f105ea10bc1fd8433129a24844a9834f16c633ec4b3898111ba4b7456188cc92cf05dc0d381a927b204bcae288f306f62ee21a7c953129a0fc41a783fb0866195435c8843290a181c5b68d071a5247c49db81370c8a4fca4a9c63112430d3c1fd843312a61954a4289210531254e4a6834f07f60fe421986b910861f324a6c34f07f610cc32a926d290a181c49093dc91db04dc34648af869e10bc1fd83f90866193c8e98607115e23b417082df315625340b686210ac925363278d932bc924b62f785ed1ae523b68f287cc915f10cc1fd834f0c9e181cc4886ac90a71914519477f8efe48ba1f8c85305c210cc92d86550a6a24b41f8485387f613841a7843310874a9432a88ae85770fec1fc84330576210c5ed885317b922be356860690a747b48e9926d23aa2f645eb8bd514622f4a421d6db17b91ae629a86550ced181e14c8674878f5cac30381a685770fe489887e9155a1fac3e98797085e10cc1e682bb05b64a4456f8b41188e09bc1148753026e2b4c45792dd12ce0d3440286b885770fe489887e9155a0fec8f8882f085e10cc41283cd10860aec8f686e9078e1b343678c52878f33bc4a68f7c85770afc5a08c5f078e1b3c05f82ba908744c43f5834f07f610cc9ec9267276e062c0d343c78ea608a4358840b057e27941bd8807100a0aec98d89c112d6214c569826f078e42347ac82db0eea2b7ca0f8abe878f06dc8009005078e3d64476876312a6210a4f2d0871e9e06dc7ff49c1845227021a7c42f07f210cc026804b069e288c50f882f2261270615d9091036e40221a7c42f07f610cc1e6834f143a47b450a89e505b627c4c1c89c093cb019c0358d60869f556c033806b14ba0d3c4f6818115de279252ec06700d62a6c0c08a5d15df1f1c948942905cd0d3e13a82f50fca08a43a98ad3115e22b496e88db069e4444027804b31e2070c79c49fda16e3dac0db902893e354fc39b922b13fa06044f84ae9989a2c3c1e08bb895c70a643394ad981fe36fc9f34ad3887210fc1e6930e9593013499746dba6164a2c8e1411f823e1b6a3a0c83b0e0f5b6c582447b8e820eda1ecc3d9195e0de441d8cb287b35b6c6584379996211ec633937317e20f6432d8aef16a2353c1379485195a2ae41bc8caf2a7e2e62375c8530d021c1a23dccb1253230ac31b926d2dca0fec23d410b8292042c3754ac5ab8a106a53ecd9314f91f761f686470fb92ae611497b1247e5eda2ebc2ff0bad29ae1b582a8879f0e1c53542a995d22f7c1e7400f9f3a1cec13c96ff055209940074a9586a20e5a291c52309c12a4e634883d199529ce1f6983894db05ec9a84a5f83ca387243fc87f16890f3e67f83cf15d129662f485eb1ae525de260906929bd147e3ad851e92433db43348920929b5a9421f494baac2146a496d3a712433e8c4f14861a6aa0cda3c7c7551f991e2e7e0912e8d6b1f7cc1f44fb89f6) (ReplayFast.packedGroup 6 0x6a2189c313158d041e083810f03452aae3238c869553063451e4a9b85f603fcb12893506be0ce2548c389042638b251ec7f312f51d063a0913d085242c23a0c41d0846429a383c37918ca210438343798e8232ac51e92a506f128f63a08cab169e1c1c9bc948526e60f341fc8ca517de30a4367813705ea46d2383c70719511d063a08ca8937300fc3ab89b900f228f201fc7570a7e00fa546ccdf151a5b7c66e8a91151a5b7c66e937f19b61b4c3538c392dca60bcc1d83cd17465f3457c4a8d8c6e337a353ccdf2db61a9c638884119b91a9e66f87432db62a321e7c0ff10324f9ca2183f714b229bc13e86a7079d2a4641d8ce09193232407c4a8d9076337237dc4950ca22a1c37d85d0950f19443574a7d8bb2449253cc7d5289a518440546af892a1aba53ac7190e22038c04d4a7182ce2772535d72f2c02157c9034a6787823e4a532c469006107a60f48ab6803b007458243f1803a0fc2496c01d1259254e00e895294c300745714607803a181a0f4c01d03d103e600e80f888cb00742324843803a210a52cc01d15b117e600e85f894970074543400f803a003a382c01d0e09290600e8a588533007414c418b803a062a51ec01d14f902d600e80b4802f007400b4a39803a41f251ac01d1dbd28c600e8ed293ff00744ff4a27803a3c624dcc01d1371288600e905c943b0074c31438f803a0e3a508c01d1f39282600e9724940b00746c342cb803a0b2a4fbc01d198518f600e863c93e7007473b49ed803a34724f3c01d13e5277600e8cc4938b0074b28411b803a046a4c8c01d1321097600e825c931f007463748c9803a37ca459c01d1bd521d600e8bb2904300746dc47b1803a1ec240fc01d1bb1206e00e8dd0860f007418347e3803a28123c8c01d1b81197e00e8dbe859300741644659803a36d232bc01d1b4d187e00e87e28c0300746d14189803a06222ecc01d1b25155e00e8d8a8a5700746c4450f803a36120c2c01d0309027e00e809e8a0f0074560441b803a36021d8c01d18110e6600e860086e700749284241803a35fa0c6c01d1af9020e00e8d7680db00746ba406b803a263a034c01d1ae5014600e8d6c809f00746b34031803a00c2026c01d0105012e1d887a28047073c7f2401f83763d0200ec06b031a27b43aa805104821f7c00f83f5105626a400e8a2711b626b41cc8535155214b4525872b03ca013c034802300960134036879114f2188432691e517a211cc53085f1162d007692983990a5a01ac52585351552063412087df00a2007c0f2880d003a012c02681ff14f22bbc26385492a8e18c4006817708362824a2181a90a1e141c50e89c3116634e45464241809e29c4035c9f7003d0146027818d0c8201443218b1d318e29c2028c18d0c92190400f81e5009e012c0268a670c422c745e898c70cad013e028804d0ca2174400f818d104a0e64025804f03ca29d433485d914c221d453c8aa90a76292c033c61517a1013e028804d0ca217441cc8a750cd217642ab8a60804306c40d78f26803f09040108399003e19b4295401f8482019c0108069003e19641b98131034e0e641b98b1d031a2094034804f009a01acacc92490f2e1e7c1cf8371080629ac4e2452b8096013455e4241831a0e64333865f0a6a14b485e806700420e64034801f003a62d4c1d813113860692033c3990a6a019c0c68ca1147a019eb3f818d107a20ec51c402180ce206c0108613073201a400f806b0c3e199c29582408c3f0084309881e80cf00843098067103e187a1b9cb1d06e5207e58e88208caf0e64296861314e2292c32b8a752d7229e230fc18d0c3e0e62033c64d00420e643338613031a01a4033806b00da3b94295861f8a6a3282295c06900ce007cc5a983b24d649b47fd402180420e64333802100d2019c00f852b0c3e277440dc18d104a0e6446485351471187e025804d21660634412806900d6108c20e90a913ce62d41cf452b8cbe0e62010c04b009a00845e88197009a012c5e8818d00a2206c2e8852b0c3e19242d2818d0c92008c025804d00da18dc31a863114c211cc2b68b0a903701340258bd10cd20e6230fc04d00962f4431b8a70804306341cc8051009a06440c781930cde174440d80210c8e299c58e861f14e100860278021009a01ac8879043230e3c0c7e88a3121f229c4af1881e903701440268649208646842d491aa8bb349b45108b1d103506362ec8a29031a19665088a3d10822aa20c6c1e500a2007c00e804b009a19549bc865907f206324fbc1e513ed28a631b865527b92886034806d0cc62d222ecc5d913ee28a4508c535073117661cc866f03ca29043368a2114ca01a400f802300d601b455998b526fe2844098839f0bb128a643a8aaa944349b455948cd8e5e2c6a1ccc399119a2884514884110762902514caab107a28e2510ca21073207944fb8aa8944323340f2887513ef01a4033801f0c6e2776c5a91d524da60ec7fd418d831a2af24e2d41f23da27744fb8a350c6e4924c1d8a21307227124eed41f23da20f431b924915222844c1d8a29307227724f3ca3d107a2aca4ecc26f17c9233632a8fa687332d44028804b084e4a34c4686cb09ae0e644ec967f23da2d7446649d987323e9c32a8ab28733012c028988d09ae1314946875b13ce109c5b7880d149629e441e87d5147a5c744f689d90eaa)))) (q (q (ReplayFast.packedGroup 6 0x22e02a8dbd0116045e69780a7a3aa0152045c08b00aa475402a83a10d1e081c58c83d116460bcc26f8273282609cc102872905e6255c45188bb0c7e3114147832515621b5436b81190601022eb768055803a022c62085f304e100760f787c1050a18542a3845b003a0154053952304f2185422d872f098e151c36587c10cfe203c492891f25ce24444a2894321724f94384922703fa028c0bb82a3261653bc17787a70606222c91086c30775029e02a865b18c6022e02a825102fa247c486801d022e1a4c0f782030d2200dc179805505061f0434784c70402151c30a93e50af21bcc2b884ed01aa0c7425681f110ae4b3cade80a701165b420f8c65b1561005600a95c6822f05f402a868f0be6255c12890b9022d05f602a825112861a3c2f997ed022d015600e81ef0f821a3c33f880f00aa115c2a382c714a2293457b8c370e62081417983c104e61b6418a9333051e0a4c12a830105da02a408c8867064a281c44e88c1117605f497388d911161a6ca848455109207c41a382af04610c561e082f3040a151c3e08314860309cc1e082f3040a1cc42a387c110b6219c1808293062b229445f8e5d0ffa0c7a118c6b304610c0605482ed8782022426585fc858f1a3c02a84570a8e00740f784c70e5e116c30a82c7040a26f4621800712be19042ed891309da1bf41e88c6305e6202403a42c79646007436586d316421cdc9744055850a01543a18b23050a01540f2874303de33d415bc2050c2a26f4541895f02ee244c4938300850b007466696db0da6332a02ac5f300aa09c61bc8cf480ab00743478055193e5b6cc6b4055803a07bc02a8b23146e19fc9138a831b92251c4918579062a1fec563405583de08144de8a83154a257c4b081770146249c45485792dea04545b886370355007600e81ef00aa255c6228af704a3196c6664055803a01540f785f304e230dc1288ccc84e32364179941716ad094608f877e8447191415b401d840e18540f787c1098e0e8c29280550ec6151c54085db13a2190400e8321142e255c4a1922712be249c2bc811502ee028c42081e5035618dc64f42078d1e08062f98117822e33d202ac05519ea015434785f3022f0de432d845680ab015466696db199501560f78a1712be249c19086150a8e1f0437989d11502131c1d185250952176c32080d5006601549c18ab1257501560f78a170642255c4a192270c2a151c54084c70f820e8c25480d500aa56f4435891d0a510156407867f0a8e131c22d872f064227440f787c10c2a0e8c50b895712be2a0425489271286489c0448579022e080c121864101aa00cc3478283044614a448a805510aa1d2422383832f6a080202ac2430506088c02a8271108a5ed422084790706080684290e321e607940ef961e83df1a3c5d08a0f14162eb4263845b0c2a2c642a382070c8207bc1908a1715020e8c06a895712be176c25485251286249c91385790de60224bd68873120e21a494380a704860a0c10082230a520a0c1218763058e00740f282ed21ba544486d41ef97421cbc2638bad0c2a116c12884ed121e25442a381ef124a546a128cbad174207bc4a49227124a15e43478b190de65eb4439890710ca116c2a386150ae212b45058a0f04a2215c36b852884a32eb45d0845b0a8e18540f789250e5e03549f2890f12a2546a0f7c6cb175a1cbc30a845b098e4b9c48890b909da4f9412880d50e56022c142889103dd1cae5d6845b0e5e2444263861509da149433f8a030eca1d245e68a9d179d1bce2a3861508b615e40ac8570840f1cbc5d6861508b6131c5058a0f12e227443178c431292251c12884ad1222248c27693e50af203540ac8857111e07bc3b292ba83df07bc14282068bfb151c13982f3140e0eac46f88e125ce21448e2856f0bf91a9ea7782fd2e0618421bcd8b506f2047c35396db219633ca353c379023e196cb6d942d18ea2ea457e8b5905ca0e5c5ba83c30582444a1bcc65b06f2047c8f6884118e50de6546811f316a2104394868f0cfe1d8c4078ae5168a1d3c1378bc706f2255c42a91d50e550de65728c451715047e87b83790cb61d0cc6391d52db647b49b481e5316a18dc38487110f2e1e7c8f093e70faa0f34270811f196e2d845db8d0d161a3b1c17889bd12b2255c68988c5130e4e84379411f8faa20342a3811f197e2e745a98d390c8e26a4a26411f8c2a173c08f8b2686f349b43a186a7318e4754b6d91ed0e221c9cb7b83792dc233949f3867f09c25d545ac91eb04de3a3208fc647023d2b663dd87bd0f722e92379d5531e861b0c37984b52d8610fa38ed3e70fe20ec438e49538cc2254a55ac26b059522d632998b51681194e56c8b330ca6210459f46538ca62cdcb3f8b408ca72b8c5a18ad91666210459f87591682194c59c85dd15de2cec59283810fb2196c8f68637156a2cf4c0b8731040a1e5c52288b50d964bbc59a4aef95c62d0c8e98b4095c72bbc56ccae30caa2b645a14ae39682194c31b865b2db607949368675314a286c7ab8787087d194e5a08ad916861fac32988310e12631a56ccad9168218dc5714aef907a2cca571d6df16812b6641d8b3e958309dcbab4ab78ebe545220dc029004a02cc20d480186aa38b2395c4c70e0d1c0e17887c30a8e131c395880f0d021d2c3f293cd10021e544a38703119e5f849134ab3aeda) (q (ReplayFast.packedGroup 6 0x9241258e3b2c7e39c2042c1bf1cd9015e0ab808506821a1434081511c2a08bc44c889b008e015c6c680350d0658046e580f7108e02246a396011bc6363401a80532e5e00b40d384f91cb619a473180d90946212a0abc3410d0a1a040a88e15045e228448586830b4217042438e5e810b0d04342868102a2385411788a112161a0c04285a10b82397cb198270810b0d04342868102a23854117889b008e015c6c680350d06105c6e580f7108e021404694f11ad5054605480571b1a059c1b481511bc6055c2fb8e5b082e34c40ae879d11cd05766e5866b0cca39ac3058e6d0ade17d4546415782a2378c1b28e5506b638ec1b483630152015c6c683411a621a0c34085a10b6e17043858e5f02ae396c24d8483120623dc02c856f0cd639aa0abc4b902b238a420881571ce2097c350938b0cd6271426797e682b3096c0364157806a059c07d81551212031c46b804d070a09646ff41558b82397c024805301f61284b2d415182ce0d9472a815102a706cca198dca82a316f40a940a980ae36341a08d310d0a1a042b180a91bc605442c5857f103a27bc71d90531caa056c209905b063637fc0ab822f02aa3854c248e7082af226c43280951b9658340a9c1c11cd905460548de30ac6015c6c6816706821a14340867f1cb605440a9835b1c2a055c0af41539cb605640a880a91bc6158c02b8d8d06821a14340867f1c76056c0a987cb02ba38540afc22f1136219447b809512ca372c72f85c12c0105761a08365067e39546ff84131d61054e72d815902b6158c02b83411a621a14340859d02a61a0c33f889b11ee0c9c3348e6282b734c41248257049e38547388dff06c60da45984159821a29ea0abc0530d0619fc1218063048e092c2308e291ce223dc4ee88231106398c20593e082a3158c02b8d8d0682014c34286830d0219fc187905306b63854091886d10e6226447d822f00c61182054c1671a6202a442e8a9a8153158c02b8d8d0682014c69886850cfe0544738811b1c52055c47f80591cb6162c2bf80a9103a27bc6ff90df1c76395418d820b11aa46da0abc1511ce2158c02b8d8d1a6219fc43b889702ae372c20b85b702b2396c2c580a9103a37fc0088e3a82b304242828e5f082e1684341868100b2126c940415182a2158c02b8d8d02aa396c02c88f511fe21dc0ab89011b9603ec20b415780a6528a0aac3411a621a14340858b0afe207471d825702a708bc70a836306d21c2a0a8c56300ae36340298d310cfe226c4508865111e23dc48580591cb6162c2bf881d1c7600446ff80a91ce203ec20b814fa946372a07dc6830d0216842e08e5f0942120a054c4b9023651bc7428265005e07d44e28f3b2c0d017e123824b1c52046c73840598d0619fc193827080af016402b8e3b02ce34c412182530492095c1278e291c2a39c46ff89dd06c60da402f8a330982275c7318e5b009a051c2db80e71ad603ec6a386091cbd016608083411a621a14340867f00b248942b1858d1cb6017c70a822f113623dc4b285051cbd017e1b183690a410166698812f1429015e698879880a734c4342868100be014c6f1815502ba056c0a78d8d1cce38ec6d5805706820d4c1ad835f0a423854a4e820280af014c6f1814f1b5605546c6810102b638ec0ae8e6700c2052c69886830d0219fc7c089e52aca16842b1858d1cbe592c72d405382be014c5298dab029a063c6c6405382be014c71d815702a236349ec8daa80a7372c02c8d8d029a36ac0ac8e6702be34c402980ff0b85014e6e580591b1a05346d581591cce03dc02b805300be1a1434181531a8e0394054896d113221140468d6b03e2080470a40a982be5b74738806100be1a0433f80a882a7057c6e580591b1a056473396dd1ce203dc02b805300c2017c34286830d0219fc044884712de02a636e82072c9901660af805900ae014c3428683033a066c7358d4701124f646d5815301fa399c4228863015213a4138c66f1cc5081e133897e84071a1433f820682bf016402f86850d020d041018e6702b2054c0af8d8d1b5638ec0c7810106a60d6c1af8dcb1c2a08bc44d92cf04e1081e187832d040d09c6698819d033639ac6a380890152585c26f84e91cb6398c3d490570651080e1a0805700a6017c34286830d02080c6d5814d1b1a0a1470a822f1136063c1384285840636ac0a88e3b029a36341aa8e55031e07146e542719b9603f4423808904a3066c6a34231831e372a103c20b1bfd080e1a0805700a6017c34286830d02081c6b5820301e604240808dcb1b1a02340ab88471c76226c1ad822f1c29080e1a0806100be052c69886850d061a04a9e8505243216842db8e5f12f6120c484889f045e080a103c06100be052c69886830d02037c156953d0a0a48642d085b71cbe25ec2418909113e0804101ce1506b60d8c71d852102ae3632100c6850d0208bc1a080c5004a48ba0f8c35b29e652fa0f7cf7102fb05f40e581c71e3905f679881d11fbd046681e81b3037a3cb202ac68f00aa022c39c853b0c6a1334bb292892abe5714c4641178a5e1d6c39c90e7263d029e5a68bce80df01bc559408b814e0464045820700aa045c70e8c6301f205f49f3826d0e222dc4591907b12c222a4102872905860a4405186352ec905f62a3867f101e1b4c60f8a0112ae3114591411981162e1c02a926b179d) (ReplayFast.packedGroup 6 0x1340a380e71ad6351c021803329c6021c0aa884501e6051201bc257000600dc0aa857b1f02372c6c6809d8ba602a2005c0091c76000c0058e670972046c03681591ce23c5c1308e151bfe4edc02bc0370d0219fc07d815503da2422005c0eb02c6002471d800b009a09a4067400b8976033a004c00302ca099c00489ed095e39c472f800b2a86378a008d3d91b19002e73180d90d061a043b3849c801303846b580eb1bc605940018d31037e39b40de8e5510f210bc07f899e8007000c70a800b02ca0d5c72a80091cb60044121824b048e39c4714837301d603840808de2802300446c680350012396c00581650006385402380571cce0d0402986850d061a0411788a1113e242c04e826301c638a40398e630952216406384af0902397a039c4b701de01ca071c00b013a098c1a086850d02000c70a822f113200446c680350012396c1ab8e55008e015c73380532d7a398c25b8d8f00e6378c0718101837a35aa04ec3410d0a1a040018e15045e226c44780091cb6002c0b280571cce19fc6ff8eff0506040425484ad1cc639c404f826b1c5202741448d4682030d04342868100063854117800b0022227c6c680350012396c0b2804700ae399c0298859018e27b44018e708023002472d800b06be0d4c0018e15068234c434286810cfe04043d4922529b60c3c6ff8245293d002600583571caa05940018e1500ae399c1a086850d061a0433f84a5002236340808009048a092c1238dff1ce238a4a6d856308c223f447a889f120208cc1598d6b1ea612d472f84830b42050a008c0571cce129400583571caa000c70a834100a61a14340856d019623f447f889f10ee08bc1198247056638a46b580e10c4a053a005c0031c2a015c73383410d0a1a0471d8249045e226c47b80111b1a002c72d80ad894a032a005ce3b0006385412483410d0a1a04117889b111e00446c680a91bfe414c02b8e67101239c443292cf00a612ec74286a528de0a0c01784772c0e158c26f80bb023a351c00580ac81531a1433f831b0415004602b8e671c760d04342868100063854124822f101239c444c888111364b3c69881610012396c25d8011244a16142c989ef1caa02a46f1818f0336372c6a38033021a09a41328e290dda37fa086c3410d0a1a040018e15049208bc44f804700ae399c0268d8f018e288c73140a980a6104c8fd81db1c52031c048c26906e5004625d8e2d14660994352965280130d04342868100063854117889b11ee226402380571cce014c341867f0072129442584610ad239ac0ce81a11bc603446a3400380ae399c698835b06c60da471d80a9002205844048e71000627ec385854f1269000e02b8e6706b638ec05485630cfe1a0c1b183691a6200443d48e5b094a11844048e7111ee23fc01c816106ca39540298dff049e000c6f18009018e019402481c102a6397c2e48e6c8013097c6af89c11cbe398c02488888007014c0ce819b1cd6351c0048003018e2704731401181520d9472a835b1c760da41b180571cce0d040298d8d20a6004446880911cb62024738825f097661246ff831b070a46dc2098e291bc6058c075804c8123015c054845325ed00466c685631c76399c69886830cfe219444788f7002237fc0f9833f0f961c2c02780911cc2396a048c54f1b1a399c2c18e6b08ba372c20b8091035902a61ad8e3b00ae399c05480cf901239c2065c6830cfe15b423040a986ca39541ad8e3b06d20d8c1a08d310d0a19fc05480cb1c521044067870b12f627ec9128dff1b1a0e1418d869f11a1033e1b483631a621e74067815d019638a4054825f06ca39541ad8e3b00ae399c1a080530092127c0868e6301b6054472d8449296e38b46ff9225006e363418d956a821b015c733849f0092014c25f8d8f1bc6035c0a88e5b2ed61124a5b84df09ee37fcc358d46819f032c71480a904be0d9472a835b1c76015c733834100a61a0c34085a10b8e397c024849f0906242448088d7236e0c3c9128d8d006a389cb5e8de31cc612fc6c740cb819604fc09e809f1cc604342e38e5f02ae033c06a815a821b015c73380cb027a027c73184a90b4202a412f83651caa0d6c71d836906c60d0469886850d061a0433f8a3d0e1648944fd8d8d1bfe0c6c105888d111e24044688483070a397c2098d5f01d6378a065c0a906ca39541ad8e3b06d20d8c1a08d310d0a19fc065870b12f627ec9128dff1b1a0c6c105888f11a210541c240cb86d20d8c698879d021a032c0ab815d9cbe12d422640cb86d234c40658e6301b2239c6f140cb84be12fc6c78de301a2032c0adcd472b8a35aa0abc0571cce127c02480a906b638ec0298d310d0a19fc0a88e5b11a638b46ff9225006e363442b831b0d3d054602b8e67093e012402986830d0219fc01c8065121623fc24185dd08c102a612f835b1c760d8c698805b00c6056c1278253021a37fc71481f311a61af472d815702a247fc10e8161015201ec37282e682af1e7402b8e6700a634c434186810b4217142e6813d1cda397c04f84831cc6240484b968b122a15b473585291b1a06743b1818a82a320e43f1844e81531a0c33f809f009a398c0738d4709ce3b5202bc1670152015c0a88e1506b638ec0ad82570b6e58f4738415180ae02a46988249048a092c0a88e3b1bfe39c43f985b70b820d4c260883282a3))) (q (ReplayFast.packedGroup 6 0x160028e670cfe1a0c00484a508c215a473580ad1b1a000c6d581971b9606740d78de2800b00147318057000a005473140058d0619fc00484a308be139c6a380051b1a0c9c2b78e6b005a067c6f14039837639b2016c6830cfe0024251845f09ce351c0028d8d064e15bc73580031b560664008c1af1b95001600480390d0619fc0088e71094e117c0028de3005a38ec02180031b56011402986810cfe005c714825501ae01944b987690db900b600888051ce1001633f86830012004473884a708be066c6a384eb000900460b68039002200b4731809f1c52011c71d804900af19bc6f14049800636ac02280531601011e0168e630d0619fc004801108be05b44c8866901d239ac2758d46805b19fc3418009002200b422f40439cc600b627384e51a8e0684735401182da1a1433f80630946126c7318e5f013e38a400a8de3002203b444d94c7111e37fc104828904a100560018dab036e06ec6b585111cd900260048de3002a128c24d8e63005a397a01bc1b71ad500b60018dab036e14346b540158012378c47f80390017000c6d5804500a606bc0db81b91b9635ac72a96a51c52035c0328253048e09541268e3b1c2a39c46ff81f306aa4e12004c8f50072002c00a8e670ada00246c6401591fa227c00888f910ce23fc47a8039000636ac02280530d0a1a0c3378e63002a031c07580df01ca01947148d6b1a8e017c129824d0156021c70a8e3b1bfe0a0c4228a1f01ea363200ac66f1cc605c447e889f002223d44808039000636ac00a8e5f2ce61994736401591fe23f40018dab008a014c340867f096637e4121806501b638a4316850f04c2385471d81ed1bfd00460018dab0d02129425184a70936399c7318e711cbe05c407689c1146a531c70a8e3b1eee37fa005c8ff10ee000c6d5800b296a3632005c8f5007200260018dab008a1a14341819b031e351c6e5808901fa2112002c19d1cd5000e0018011000600245298dcb01ee001472d80530d02514c2d0800b1206110c72f85c11cce15b4a6680ac8017000c0048a531b9603dc0028e5b00721a1434188f7015a399c2e080591cbe15bc0248e6b108e02240cf8d468013378c00180091cce57a44e48dcb036a39b2004c00327b236340028e5b00a612942b680cb11ee23fc49c88770bc202542d0805a800b000c9ec80091cc6001471486810cfe00540b19453269e002c48d8893005a39c412a84ab0ed61b72016c025005600b46c68d31008638ec5028253015251bc6ff400b800600549a78025005600b4a2981630016372c9ec8d8d1a6221cc01b8e71008638ec502946f2bea37fa021c55b215e15cc19787ef2c9d00de001801528a64f646c68035000a38a40048e6301b609540aa88031ccd00560028e2900a6378c00a888710f500560048e6300061a0c4828015276e16842e096331cbd00560048e631cce241c00289a71c51002e00193d91b1a00d40028e290012398c06d805314a64d2caf492671bc638ec73385a104a612a4021893f127a22544fc92870152202472f80471bfe39c470a81f32c9100260018d310012399c0058de314a612dc91785c327b200b42c58e3708e613cc0d5400b8012399c0018d3103b257a491785c327b200b42c58e370345002625b80051c52000c029800b1bc6035c004801527b2363402b81651c76094c212805d09ee01cc72f910d0ac600dcaae8dff095a417c738407381ae012424f8b1280bb176c005800327b20a640d6405780064f64026910301d2068a00ac035006636346a3816101d20132004c24300fa01e40058de3096e001471480030d0a1a0c881814127b2372c01280f31b1a002401a8e3b13da358c7388e15095a011c0628e271ad60234422400b896e0014714800300a61a1434181631b1e294c07682431b964d3c9ec802501e6363401a80091c7627b46b18e711c2a12b402380c51ad6033404691648013363401286810cfe20247388265138237fc70a831b243a0ac40628d6a800b002400a8e3b000a378c0b1809f1ce219bc00540058012005471d8003000a3e046c680571cce29c42bd824304c2372c04e8dfe80b7499c6e54057801200544038e3a806f093c054949b2d45001600480151c7612dc01b80051ccd00de077816714e2027c316824304c239c470a80571bfd00561338072800b002425b80151b1a16840ec8003000a010c2568e71013e04ec01b40438bb6014c2198042806f00240018d31093e397c77b84450a1639b434e81bf0f5635aa002c5db001212dc00a85a100a624fc49b893b112a240444288091ce2027c3bc800500ba259c0ed40059b1a076400486830d020014241805b01a2397c0548d47088a04846ff401581de058450e809f009a18b471d8e710486098470a8dff00ae002e4048e668013002471d800b002a00dc2d08de31cc6399c25480d900064f64002ce671bc6000c0298d8d000a010e14c8e6a800b00d42b5843310de24e449e893b000a2194442928702460dfc0ed40378016378c01b8d6b008604240d88dca8087000c0a44037806e351c047854c806f000c7c0800b0292028cb2c40158016378c0048e3b1cc6000c02986850d06059c25c80371ce209a47a983731ad6039c0218d470066021c04281451f0203cc6c680150ac617c2042c5bd010900de0b380d90006014c342868304ae12ac01b8dff04c2) (q (ReplayFast.packedGroup 6 0xee418180f502df05bc1ca40f5a4e602a40f2827904020ee418181f1103253bc18580b30062112c48c8d4d0a1657143cf819f2e06066c72984450542196c9a7881b07420a0c10396412ace19c47ab849301e9081ea5c86bb2e59080e4188e1c8403064405441f183e202a20fac191077107c60c891c282bf2ec43248bce81b35cd42c789f0815309e4c12815f0152297c06c41bd90762f3a06cc279304a03640af80a9087e387206cc279304a3cec0548f2b2a6a0a8c40c8e45196a0ecc1dc9671037a59ec21881f503e21ba406c81830c0e5934106832f13ce06347b686251d0e3df206cc2a32a6a3cac13c8f3b304a057c7228cb507660ee40de967b03ea07c421896710fea03642f285d10b0e06b206cc1bd2cf6057c15195351e563d2c13c8f3b304a391465a83b3077207d40f887f50f4a1e5c21888190d56060c303964d0b6a083406c41f1a6aa10c449587ef03e2181c0b98cd50d8a55843188cce83eb3fcc0b5839a83e352b42f286c4837b09e40af9825015238720afc279304a3cec0548f2b2a6a0a0c1fe81bd07f208043cb87a70f4a1fac3f483b924ce07c40af8e4526c1057eaa483a1030e064c0c7815f0cde278a0afc6e90b3203d607a8e8702be462c7b581d12051057e210841d223903d637487cf1c623f4c6699189208a45a418c80f502bd07c679581bd07fa0fe40f88e451266181a0f8c27904021e9c1dc87eb03e2298c9f58129032e62620f8cf2b037a080475e83fd04f21e9c1dc87eb24ce1fa41fc98251e9654d40f8862503ea01e4017821e84033cac41841f58c4a293c03d849683e31ba43e78f7c83db294c9ec81ac83773c1c7c48f05037616920edcabf228106f6c03927c83674d8c8ea8db302d65de20b2c335067a0bec4994047808e18547e583a882c70b7c0b689dd05c237e403484c1084d05860c5867a82bf4f0c1e2415da1ae3332036cb9d24da1c1c4208b8900da2dfc534883b1742056ec6387090c65056639d82aa82af19fc3408cbc82ab5204b5281a882a75a94a1c4151901a1f844ca91ea829f2844c364149adc638720a2c14509f65b6c67d4145907633f20a0c2fd11de1d7449993610ce504f609e86470c922c0a09ecb110c8a2c22090c79b079e1fd208ed1c92e0104362a488aa82130e7c947826305490406334866d031503ee32a80fa81fb5894a1981a281f703ec330865d0316188431b86350c6219046668d1b19ea327c4b8894712b61eec32884851a1618bc3ec8d272bee1b2c40583770e8103ee07d86210c6e2a2a07dc7d50ca218dc31880fd01f6335cc1f8b5e81f703f407d86130c8215249968851135e0f7c31b90a081fb18dc31a909e81f718dc31a86310ca232046358c770d6a2d2a07bc83b1a1903ce41d8ba915fa33945398c3c81d301ec03c80ed01d6446a071d5112fde1e0a06ec0ff06a2414a06dc75b01350366228803081af157422840d187b2185466b40cf89a642e200ec5630039032e30a88cc815f128c25e40638f96018a005c5bf001502b60178ab681574dcc42140a990321c9204ec72114e9025640782ce811f151c840408d8b6611b2043c4c3068902161b3836080e7349c02a8d1a80db603408f406597ba0fa4597406388de2884354405f87de0f9445a405d8236027c338405b8a9e0efa02cc3171341015e86083e907ea318a029d78519e90126024902720de07148ba404995a641ac0e98fdc808f1d34546404381760a8c4e786f5096e020a01cc0bb08c900de0b68d9e801712cc00592c0805b58949ec8a3d244900560c5867480230e44c798336801309840364005805e1ada001c0371cce00440168d8d000a000c6d58053002a378c333866d1cda39ac0e8856b1ad600242868e5e806f001400a8056805b00140168231000a000c6d581af1bc6071c3338e6c8013127cab480088023001400180111b5500b600a8de28023169c2d48e6d0a12397a005c7ef0be100160168de30016399c0018dab037639b4002865d1cd5001601b8011005a378c0018dab2d4a38a40058e67000a396c0dd8e6d0072351c731805309d2010c6c6858d02065cd443d80ff0016399c0028e5b0b1a05b4731802d1bc603646988883110e4b3c48380af086a37fc738832b0b6658f2021c02d1bc6351c73184e901b2001472d80031b56014c21593e11106221c9678865120e3e14057803b086a0a0c6ff830f1d0a39c201cc011006e025c06e80c4806f00b46f18003006e36aa008c02d1bc6000c0088daa805b002c733802d1b9619940018dab038e39b2016c02d000636ac73681d12a9235aa016c00b0cca399a005c0031b56002c6f1802d01ea03f41188d8c805b398c0058de3005a010c6e580391b1a014c0c88d47008e064c735404781aa12a42b58526808700e46c684a9000636ac0e38e6d0cc257b47354039800a396c0018dab031e372c0e18d6b100e00e2016c00b1bc6398c0018dab005a35ac0e18dcb032639ac029818f1b1a15ac4c281911a8d00b60018dab0b4e00b47364039900638ec6d78e708017398c25480031b56010c6c68039000636ac07a803500a6002c4a081b71ad600b443784330ac639ac0028e5b000636ac48580091cbe18d4b1c40439cc612a40018dab035e06dc6e58d6b032e5a947358e29032a351c01984e91c66002a016c0031b5616a428b8e5e80131a0c34085a90905) (ReplayFast.packedGroup 6 0x2fac5a58645290a19540558c9728a61b3c1149047047e401a0c4d1310f4a1954a038761240e0624959954902025412122c841048908ce9de801a83db07b45954223874a34ba0f9ca532bd2181a0f7c12f25ed03b625f80ed009907ae3f987b483970bd41f2854923ce088c2a49776838f454c3a380bb0cae2b045044023883e07bc0118f368363063c0914119a07a046483181b11eb906d61e581b70d2901de03b9102834b06047969067037e412a0c0c1811e7a06d47b041818362072c855415b85ca0e5c9a08eb2829b071c0e58f2282470bf47ad410bac4a130c0854121ac4a0692046c5b7147901869368060811709cc36982f3078241ec0638aaf12c205dc08a88a90356028c87d4061829a1d8cc5a8a290e8647b40308c570116631462740618242196c5148743316a47b422b806104e663140918d1117860bcc1e0808c8243196c5148743316a47b422b9467029a01845708acd106e048440882f30cfe5e4c4ab93570c962c243ec9454829b62d451480610e8649b4a3396db18c247b45e6865b16420f0413982f319e607c469296ab0c5626f44ab896111b222a446183ab21f65bcc192412380aa116c5dd8c4f05e60f0403a837730720f349ef4121906e015458840dd82060ca2030c74301ba04848ea926d0e0e47b4617818102b60182090d1d515f603763a180dd0242475461b4121b16a4dcc8ea91d3185a4de45bf8bd306f61f6c568880f0f7219fc1e68653144a2ab4a9083d9026e1524a00868c81bb048409196db01b9048e93691d50e0e06040a686372dca048c1fd86d309c105368ea926d0e0e060432d953f2dbe1d14b7e92ed14d2184c32083cd17e62b3c17983c1074d048e8ea926d0e0e060432d96e5305e0f341fd806d2f9a2b3a090d1d3303a037632d91d503ca62d457b8ccb13d22e82063c2f320f609cc1e09834815f4b8caa2843e811b05ecb68408783e6096454b982d0439018660880612db6303a030cc1100c247545fa40619076304c03091d3180e1d0c5ec98b516f649b432d863715122ff441b96e50c82151c13983c1079a3e92030c84117cd00ee32886fb092a2a1cb36851b29e62982002c5350016001484a803b27ce091a01dc535000a0942017c08100f200ec7344005800a04bc017403b809a09748a1400585fa14d400587831cd23f0419c8173009a031c84a921b077259c419e802f0ac654fc3b1830f103200141a0942d27ce03741aa857f0afa19dcc2b875b15b6449489686b12d96087428b81eb007601841d090c3010e0d0c09084e5011a3ef2043c423085642cc272912080c33d947868423068500ee8618061114200ec48e8f991e1a02bc7ca406180c208cca3f8ea5213a139484c4061a11e422c27290888077226c4508865123a048c01d80610a523fc201ac14d0069001629a802f1f520bf419c853500161e0c7348933000a425490d8e7f081600bc2f18fc102e60134063833d03fa0ee4b3883770ac6176c0bb86cb2a7e1d8c18783a10a2a1e0489685170e4e021c1a18f0d1e16023604683c882433e1c0db8f0e811b23a44728907110614a403094dc810f51dc5228c111a4e3404c548b64800b021c29a800b212a39fc01785e305fa1e0c7348fc1067205cc31880050f4a1d6c3649124800b0bf4734833d01fe04842ce89b9131e0014a5e402f80163f0417e8535212a0ee43c18f9701fe206401783392c7e16cc2da887c805f05b40cb85f10b6619da005c24f011a0bf410580ff0492002c0cb8589077261e47b6925b0cbe5ce2005c2fd0492206407f85350cee16cc04682570206093c12f802f001616041cc85608017023412482fd103203fc29a86770b66093c12b825f005e082c12d921b040605b43858265025e002cc46426582da41a4097963c84bf040c02882fd0a6a082c12d921b0406206407f85b3006e05b43b886a904be37e4c46425f84160b747b68611043a1604564425b85fa206407f85b330f204bc7b64257849e0bf410583b930f2039c0d442498492093e0468129049e0234a1282fd066e0b8429a80ff049a0ee4312816304a30a6433d424f85c2023429a82fd143a172c21786bf2796130475f408d85fa03fc19c833d011a172c1c9824d94720a52125c26f069d023617e833d011a22bc0d1408d85fa0cf419c820b0a6a03fc0468c1524365d8417186bf052a01eca9386a5073a2a5c32f82472e520ec4981408d8a6a091c17e824b103203fc29a96a50119092e17e83392d4a0cf4105853501fe206412481730496093433b857d1295093607d88af0359092e1a88932849314d4123c67b01f619e2122ca3f190108c640c8a3d05fa0ee490d880103f6060c0c6422f8022176210fc26b2285082e1338e18808b0e241c5804c806b011401a8e4284132524aa3420794225c6a101d2b728b256bc39d861c83e3346402a8d24839b20ec41e8aaa82fb2a2c68d416f82fa074c0ea81cd1e2503d679a81d11fc50396b3790e5063a44fa068c0d12d3e5bfc10082790772196c3d381e504050346068866f01ea02a407280b309b9034605480e503ca0804b8182790772206c181819b0cb649cc0cf816f061603d437b81df29de02cc018934f24ea19c40f882072216034466f8fb3197612dc16540d19c62493c06884210b55081e69d91670ace41920f8c7b304ca0dcc26a845081eb0794100970304f2))))) (q (q (q (ReplayFast.packedGroup 6 0x324a03ac075318a5b6c87540758cb663148f68237316a18dc0f5811f00c25b6c8ea80af01ee20ec6258bb700ea2c320f5d8b5318a196c8f68c8b190a2b9c5c78001190e1cdc92481eb184108dec62823703ca322c41d8c870e6e49242024237846e079432d98c523da322c61083ed316a2b9c6429839171d08de31b91e0840305b4168405d8cee19c47cb906902e201720fcceb91dda45520d9d82f087606cc9ef408b8002327203ac80d00ea209cc1c40758cfe0bcc1398205087a0f0404590ed196e138c402807483d70f54c1c41458c92191c0a24121a86604820e5c26b126506f663b883d19e900663308018820300043e640c78f86467a055c3ed015305ec1d640578a9218e2010c48f0061006632e818a800302ac063883b00c2000468d81ff107602ac063806100ae0d040008d1b23ca4422000c83b018e018405581bd18c6008400c82191a4e1b4c2f980010b36003408040018032031c41d8061015606f463180212e06015c1a080a9000207ca054c83b018e01840558019037a318c01082191a4e1b4c3b180570682072c15f80a90ca208fa054c21905fa03fc40c85b303ca02a400895c519aa3df20e5d7030682194411f85e90bd6020c05482012b8a11c2080c49111923332010c057018e20ec03080ab0ec606f4631801921820fbc17e80ff06822c8c55c8d2d00421e443288a87092a07cc2e840219076031c03080ab0ec606f4631801905fa430402b8d0b07de2c8c55c8d2d04de0d040f2800d0022014c9ba9789199a24c429688b104a255347b680bf05ce39e4c7a93528033031c41d80610156015c00c83ef16e1006606381e500ae20ec0558061179e0dec17887bd0ec6006401081cb02022dc20e5c5f30b36072c68541018682181c40798bb00a6151cb5f86af1a590086063883b00c202ac0f2805706f60d043b180210c2618d4080863102ba014c38193751a5a00ec685402182ee069c0d493d915890066063883b00c202ac0de8c6303ca015c5e7837b06821d8c4a981eb02ee069c0d494ef21824f64ae28f43012623cc2178be11d761da4010801883d71904063883b00c202ac02b8bcf0bf6072e17887bd101e1f6c09b85490d1a231c9298701131106f6063883b00c2015c1a080ab0742442417a817b0be63ec4a0b92d911ba10dc8a2892f1a16072c54c40578156031c41d8061183e07e469686fb0ec602ac063883b00c207ac60f81f91a5a1fc402b8c6307ee0f3cb3d81e527ce510cc4d871927be25d4bbc8ee9271a062c0d64057907602ac063806100ae346c0bd83a1183e08dc0de41eb801a20ec05580c700c207ac5e78237818e20ec03080ab18c6015c68d81f91a5a307c3b190c10df6342c3ec824883d720ec05580c700c2015c68d9331183e07e46968763079e43040f58d270f961c720f5c74f00c259ec591826f0e5a2f3c1fb87630cfe1b4c622895710aa54ac9ef86313136131c3888ee92eca333202bd1e5107602ac0638061183e07e4696862104ae015c3258a1903d6180439187170fa208dc18286a327a5015e06380570c42079432698a480af015c12bc7b32639015e31080c703ca02ac41d8061183e07e469687f100ae192c50c86010cea1c5c8b682370b820dc202bc0c7107601840558c1f30421d8c860805703f234b412d81e500a61eec3f88d0b0fb2151412b843f04be0dc411b89f284bf18840f29225035a0a5c14f911884af318c13a874f179e0bcc59183d105865f1c4568983247a095c11286cb2c1d096e31081e5102e1fc417d83870f7e5e2c4bd84c3024a082c2ae962502520dc4c4c82370c0a00c40d480b30f0d095e3a7872d058655343b780bf0a4a193430c41f98156031c41d8061183e095c63181f93042346a0fcc0c707ee626c063883b0156097c030874b0d9e1a04358876303f2096c0f283032cf60fdc9f394430c621c4438c827d27be25d40bf93bf2d4a2c541c68ee9165a27dc1b789e1129e34fcbb28a311cae26ec77d815c84b7018468585490be6166c1fb8485241e11f49f394430e3209f49ef897502fe5a94518838d13ed07e606381e5057e20ec03080ab2cf62c8c39683cf179e1d8c12d81f884bf05dca21425b8e5a1d8c2f1962102c2349c292907b2a0e1dba0fcc7f303ca0184b3d8b2300a6430458a8ec304de28ac666825b00f214f40b0825f047607e49f3425f8fe60c0c1fb83750b7a093a12dc30307ee0e3c316836c84af02ac063883b00c2307c12b80c70ec61b3c35884d723ca19340f286212bca286433a860d0a6214dc5358f570c4a1bc47be4257818e20ec03080ab0ec643043eb8d1b02f6095c6858249037b096c0de425d85361e1a12dc2fb018e20ec03083a101561d8c02b90c103ca0034261812900a600443dd878903ae27dc66681612dda2c542f84257818e1d8c328825704b3079400a42578ca220ec05580c700c2346c1d0876300ae43042f180530f761e244aa8ccc849f0794a7441cb826e0f9417a87db1022201c3ff834b0396231cc758b6284931ef41798852847f079430340ab818e079405540c7847e28a4420883b047e031c32d8aec818f092441d8841172e08fc31b937f1926093c645980d184e5e9c063424fa4da0152124d8b5047d091632a83ff280d08fe3b18e1d254a1d8c70e93730ec6387432a940701560ffc0c498650ec63874122884109a2) (q (ReplayFast.packedGroup 6 0x14105805d83c60b8a024d03b1ab640da01bc1e50336063c024803702d2049409795610cd619bc33293010c9e1c8c02e844f2f861c6c0804049806e19bc3328169025e17c4ab084c103b500de0c780370cde19940b4804902f20414098858f0b0217b416582a307ae0a9c0ad80d12616081c07587a71061056e0c7943d0d5a19bc89887a7105a0ee40ad87110236457a0adc18f287a50b440c866f0cca03641dc882d0e2242544fa852302b50f5e40c8397152a0c0c1da42a78cd619bc33284fd08be00f44ef81f9083a103a151c66b0cde13f433283fb1c8a0a8c053814513be117a151c3fb0cd619bc27e86ad040e0acc0fc93730a45081e3ac8206820b589401b802b024e04147ab85f12ac20e7c26083d707f60a8c0ed86ad274e0a9c41a87972c82056422d42a3898200ac01b87190d7e532415196410f2e20c40de43d787721c6439194de809301240c7866b006e19bc27e866502d205e49b9845f0886277a0edc917037905e63138ed10cb10126000818f006e19ac33786651f0201240bc8c832ea2100a0bcc39703b611641eb864522ee41bc77a917f02f208f20e8c0010629007e0e8801e84a30794128446f82da2772236c4c102e60132232c4072435037640b97d701b905f63a987e52e2d00f601e817c88c300f42684223807a088a0adc03d02b5011e01e804682bb00f40ae445f807a430a0afc03d02bd052601e814888bb00f496a4073807a01ca029c03d00a5019601e806488b700f43e640a7807a029a162c03d0589115e01e898a88ab00f4574444d807a2532225c03d2215112601e84fe874b00f41d24447807a5e02221c03d0b35110601e8484886f00f48504435807a4032219c03d1f7110c601e85a2885700f47434425807a1f22210c03d2181107e01e8b78883300f48704417807a427a1d4c03d0751104e01e9032882300f480843fd807a402a1fdc03d1c190fa601e8fae87cb00f471843df807a11fa1e8c03d07a10f5601e867c866700f419943cb807a5c9a1e4c03d28ed0f1601e947a877700f499543b1807a4cc21d6c03d19210eae01e8ab0874f00f455143a3807a349a1cdc03d15d50e6601e8c6a872b00f45f54393807a302a1c8c03d18090e3e01e8b62871700f45b54389807a2d2a1c2c03d16510e0e01e8b5e86ff00f46234379807a2e121b9c03d18990dbe01e8cfa86db00f45e54369807a33d21b3c03d16b50d8e01e8c9686c300f4597435b807a307a1abc03d18490d4e01e8b70869f00f46824347807a342a1a2c03d19010d0e01e8c62867f00f4696432f807a341a196c03d1a450cae01e8b6c865300f464f4327807a3332192c03d1a5d0c7e01e8c9a863b00f45914317807a346a18ac03d1a2d0c1601e8c88860300f469442f5807a2a9a176c03d16f90b4601e8bce859f00f45d842c7807a2ee2161c03d15950ace01e8cc8856300f45aa42af807a32e2156c03d17f10aae01e8b9e854300f461a429f807a331a14dc03d15e90a5e01e8aba852b00f45874293807a2c1a148c03d15bd0a3e01e8b1e851b00f4687428b807a2d92144c03d19810a1e01e8bc0850b00f46804281807a3152138c03d1a3d099601e8c0084bf00f4673425b807a33c212bc03d18ed08de01e8cd6846700f45d54201807a2bfa0f8c03d187d07ae01e87d0839f073c0f5918f0ad63f0a0f5c56d0ad23f1a0e7ced7232907361858030837b00f470e41b58a66147a0d9d46b2c4a414a075c2e501d608ca0abc03d18bd0396072873c820300f4080414f8bde17b404141118cea277433b4033822200cc27885df1de104469708c59215903760d481ad02220372090c03d15a9047e01e984c81ef00f40de40f381e603dc76e82871db103de146828b21b103ce874911f05123bca065c183261502be39989d881431f043c2408b8eae0134371814e80eb06d47f58f3d039e429201eca29007901b6b0880a10ddd018629a92e912f24c4202ac1670b7a048201ec03d000202bc936805500ea17cc8f691d52db6073407b8c74807b000431b865b23da62d49368ad900aa00f403a85f3023e4da40f298c72db647543ea87970cf619dc38480f3143619042a380611eda039c5d785b908761b041e68b6926ee01b46198157233d01868ea86370cb608046bd4055b16a01d48f68061015e0154b3f808a815f62d403a85f323da49b4065403d80ea62d49b487c7015e47b42f9803d023e0154065d6db03d502be03a85f326d21f1c01e8379023e47b493596db107a191c07b403d8cb64da43e398b500ea47b40f8803d00c2015201ec1f1007a00040578535184502be000803d26d21f1c8f691d52fde02bcb6d8c32815f18dc01e800101964da43e398b500ea47b40f296db015e30f45c18a9f18a5032eb6d8adc807b00040d981f126d21f1cc5a91ed046e5b6c07991d52db60a043ea93690f8e1edc31b8525316a01d48f680cb05e60f040018ac711ba251ca8483cd105200f44b88bf681972e740658bbe846f4da43e398b500ea47b43ea82370a6a432a11bc5470a6a323c5c984190a5a3eaa0d9d1ed106e4da43e387b70a4a01d411b80010366032e26386150196200c83b41b3adb606ca11bd8c710765bda0d9d1d515e500f60f291d5036600f40d489752a960b420f8c53526d21f1cc5a80750be647b40f5c83d000207c207bc001152613bc647405580aa) (ReplayFast.packedGroup 6 0x1384178985111da0d241808bfb065d00ae02b8003000200ac15d85db079a0db419287d50842012c147814f00a602540ab81ff01f20744c1f815c812b1d543ea8999213607442a1931c8097000415d83250faa10bc3aa804b02ae299c4cc864903a26244197404b80020c941fb81ff09c23b1c0e8804b0c8e19448a04057800200ac15d842f0842015c2f485eb0bc66244041805303a2151c1b6832508ae1d5432383f709c23b1c0a886511c9d015e000802b0576176c1e682bf012a015c27083f706da0c94147832f02ae19243ea944d029e0bcc13a85ff135a26ac02988b1125e43fc0e197da80af00042ed8341081207fc02b409580020a0c22b83f703fe138402bc1d100970c9402b832e80570b6c17085db057610bc1e682bf148224b40158409276e20640ff83e900960b441768233059e1e3c1c2404b8096110c04a8383083e076c1a3839104de29e41ec82f102fa1b2c198834e812b110c1e483b1078a02541c9836104ca0d6cc1f83bd055a26ac39c892f01b648b43ad8168812b0dec17888ed026e231c6d489888097048409e837b05e20a4c20982951b520252015c2db057600ac1fb83d1125a29042ed842f079a079415f87d5009604743aa815f05220dfc0f8826f077a19244d689ab116224bc15c922d2fb602fc23e81b70eb6058c27a93a3208205e20afc7d507820a4c124989f0529047645a83c1052d012e16d82bb00560f443ea892d1482176c1e681e5057e08cc167838506f2057c1de8755135a26ac458892f28c648b405f847d02c61d6c98893a30cba36ca015c92d14820b6c17082bb085e0f340f2802b0436286c02595c507ee058c2b281a7310205dcb0086411d421fe416882c3070a0de43aa811d105500ae10d802b0095086e52082e1057610bc0f286210cba110c73790710eea130406d806902ce3da2015c3f7125a290416d82df05c210bc0f28a1b2b8a058c2b281a7310258047508243100a086caab93992d8e0dc401587a1078e1dc44fe404b8576102440c8a41276e24b4170842f03ca286cae28163054e012c2b241bb83763da2121c4f51d423c2c18d840d036e3d3200eccd919fa007468141db868e08dc1b7838307221d544ae41bbadb20c640dd40578eaa015a0e5c16d1bf105c6260817082f3414cb6381a3035a18845f6417182da020a0a4c26104b9027e04f9022828314d44e940d5a4ea0ce2035c17901c24252024c41b009100de74a9156806b079401b803500d60354165925f037903567e081bc80d7078c01b86650cde046c28784b303b500de9bc92a5006e205401a866500d6099c131969f10621e5c3d387a5067a2a5201ac03504c605c41fc839f03c60fc406a817103c637e4332866f03b5035601a826300d74dcc9b040358cde00d42f4806b059609ac3c192a5037900d60a48397061e4d84121817130d217c4337974708a2072c22c80370cca19ac0a0800d28a6100c41a87a70f4a284c53f860b02ae0c540bd80350c8a118201ad07920fe3f947c68ecb01aa12ac01a414988b20d643329277037a30740a48fc11569116660e937908b209ac0a4445988b23f041654459a6f206f2228c1cb0f05113e19f835b06a62f241a1441b93b613ac2728ec4881f0d5c41e834287f3098c81843efa41a20021ebd59b257e14d403583cb9fb2091a1bec5d90cf50cde9f3944307ee1c8c13f827d02fe4f7c4ba803113da26044dc8451304615641df431f83ca0012174d6c5053236ca042c387170100662f485eb0bc6082c0a389dd0f0e06a400c81010392006455e92cd01090b962f585e901fe206417e85b305d219dc0cb82e5079e082c2e1850285d30bf4004806b066d0a9e79f8f1b1e5d0a8e29a8178849714cc244421785ba44ea103c12f01fe180cc348f0083bb18c409781df0bde3f3c9d780b303b9078639d863110ea04bc07f8a1117fe538420d81dd144e613c0f080b704560fc4109979883c318c46a581aa80df14ac3a380bb00dd077609785530aaa16ec027414da07e284a07acfd5029a03d20d9c3f5071106260d9837082d311f49d1415b8f1a0fb453640658a6a00ea02fc05f00c9026e9ef954b260d018689887d30fd61fa43f6806126f20f3441783f90136181c2ed86ad145e056c270832b06020c7c18a813704520df469b8a9882b74de43f687eb105e026c30393b707f21fa40028397089621c4b6c96a5149e189403c878a8137026c9bc83f90f4e056c98581e302d20ee40bcd09505d21afa0b4c5350135056e9bc954901361fac41787e9032614d44f1867081374de43f687eb28a60fe44178061013600042708189026e06c41cb85232032191418a409b8fda1faca29937907f220bc03087ed0fd200042709751026e0c541958301063e1914114837d200e4ecc80c4061a73a056c3f487eb102a05a4416882f0526118439d8541013601820b4c15b0fd60a4c3d3927c82b74e743f687e90fd6056c5f18c7d168e09bc1f78ab918fe1d640b480050a6a078c0ef81b10bf25f0c353909482d32f8c22c8b8d05e21a640be8a250d960afcb168c7a82b71fac23087ed0fd21fac1c8834f07960e0c160824b0d961b34afb8284827320643288138820b07740f0806314421db4026403983ca02ec7cd812b024e00e429c846681d71cfc2618a6f14ae049410882170cae61fc40f40d185fa5f4c2328535212a))) (q (ReplayFast.packedGroup 6 0xaca019c041065e0cac1b6803302ae3dec40687df1c3626ac179883f04b617fc0bb80a900a60c52019c06900821ac401584e107ee59eca2193e700661c4413e87972e3e01f41c6868a80d30db402086b1065600ac270832f065a01a40ab83f72cf64f9c147842b0dd23bbc1fa820521dd01a63ef880d1c360bcc4d689ab0bfe20fc72e817704b6152418a86232c5e3ed415940418056138418087f100820bec1c381893061010601584e106021fc4019815706560fd419787df06da0bcc05485ff062a05dc02080538aa2481a020c36d06560fd4197802b09c20c043f8803302ae02a418a88170fbe0bcc2ff8177289a26ac497875504b6151406381e50c42481c0d384470f66157c06c8a2d1bdd00ce01584e107ee0c0c2cf944280570d04019802b064900ce1a083a507e60cbc32481370fce0caca2689ab25ba23b41b680330f260d2c1bb804080670cbc195805306020fcc32487e7289a26ac96e88ed06da04dc49797db04b600cc3aa86390b62176c23e875f14b61b22029c6490fce51344d592dd135a25a43aa83f3026e08a498d8ac3069a1e4c404863880830cbc32481370fce0caca2689ab125e5f6c477825a806723b41b681370fce0d04112834d06ee4a541778860805713841979379079a0184a42815708b60c048f283150c8a0434114832a803301a4015873900320b840f2853b049e18d433d987f018a1ce43ad98b127464a244da84450dbe5d12015c2df00560104041402b8056002c9ef82df05c2094401981731bf241a4029895310f9014e16d81e51b66034c0b1402b81820b7c00589750bb203bc06a87551892209400c82db05c2079415f80950c2601a43ea802b088603f41fe882b135a26a4458925311b604041bf805305410406a3191c1017e11547b140fda7ce1c4419b86be81df188404a40d5801625d4624801905b607941c282b106ce0e3c14b82b714960a2a041c0830bb1034e16d81e502a9030600c82e1001607943ad8535313e4f7c04a80c10cf225dc287409585b6079404a8db281834f7c9bc8953070e25d452580728107002c9ef82db03ca25d40b582e880d32904547404b82ce58340884019925a0062020c00b03ca005c21c403385be0b84005846d27bd006631880188057050c06980fc80330b6c16f82e103ca0064095837c803335ec2cb846b03d1002e0f2842f0056004416f800b125a4e6c2ec8631025a0352005c041002200cc01581e500160b7c15d842f08120064537811506a60d9c1c185d90bba1eec32480c10c2618d431082b1071e131c7d04041802200cc01581e500160aec45a989114825b142048a6f00d212341a98367071e0ac43ee838a806700cc15d802b00220794005840914820b7c0254033806600ac00882db05be03fc21783cd057e010452b905305f629bc08581fd022a176412680830182184c31080ef0c6a0f642e7836e81df1d548d789ab12465dea060c01103ca025633d81632d4a57140d440838eaa080411b87d504de46bc32489ad24464b9c11283710f421fc452587a30822097c36687310f721a5a029c1f1218a0dca019c02b03ca004400582bb068600ac0f2801100160b7c15d803314821024025ca6f0bb24902019c2bb068e00cc48f802b03ca004400582bb085e0da41d4905305f629bc08a822f00d25dec309867b02c65d240a9845c806700cc008802b008229bc525404180560794008800b05761022019c02b03ca004400582db008204a417080ff057610bc1b483a90882295c17d83ef02160934b5a8371004e1e84062989f0f46058c2c8831708ba18a200cd05314c61022008c0330056079400c816101de012c17e801105cd012e0f2801902c203bc02982bb0095014e019802b0dfe295a00cc033005610bc0f280530106040452b905305f63b0c58a82610be200640cb86510221020e015842f03ca020c19a81491f9d020e097802a80a700cc015842f03ca298c17e8ec3162a004423782e511de17c2019c09505aa00ac0f2800109c200cc0b08a6f13ed00ce15d84210002025427083f702ae09d4015842f20a6295c0a483250eaa5b343ea82f505b20b5418783cd03ca102c15f814f02da072c0b88053010612642f4832f0c920ef491189ad13560894458892f0d8e518cbed842b0602030409a822700650256015842f0bae0aec1e681e5068210241d0881914ee298c10c970304f20a74081800108421f6c192832d0eaa02540a7816d032e014c4648083190605742f4833308864dda04ac001064a1d541a086070c8247ac4d689692de2090418040578fbe0e42025c001044500ae025802b0576079402b838505a21f54b6282ab0a6a30ec9cd82c7307e08ca02bc04b005607944cb804b05b600ac15d842f079a079404a835300ae0c743de83d106861a1c4c9881105e660e480788dd07461b7c19f867b2736508431083690c7a63ba04ac641009600ac02b81e5079a10bc015804b05b602543ea8535289a26a446d811d052219ec1798f93282e188422a411d94ce5b149cd8c3b054207c4c1f8372812b22d408e82970d0e60e4a84900f05164a74a9389b11c160e2a02bc3f70a6a0942025c02b00020aec0f28015031619041b683250842015c0ab83f71d8e012a02bc7d5289a26a446d82f30bfe505c0bb943903a1012e00083250faa1084a2689ab25ba26b44b483cd07ee) (q (ReplayFast.packedGroup 6 0x30c22f81ff007a0c7c12082e702b2040418c819901ee012c033431f8002030c18dc103048d0906120831b03e509060008279042e0c2c06182412db20c6c225430b82420c2a18dc0010186090407c806108be07fc01e8279042e0484355881901b60c5418c80f72e6a18542a38259063617ac2f48252863758040dd82d0863317b42f78252862b0004131c12102b90906131958c81870904b3d801510be030a185c81901b50a7e090932902020b2a12cc303261605dc3238e2f109e0962116c2ad045a0a7a17ac1e5002a0bd40e4964c8613064c36d4259acf608665218436811b27547f4408b81fe02342e1403f824200fc04541d5843203b412c8f908383007c0e081d51e290c06513804f024e29942ca41b18362001217cc0c72aaa0be4185881e85f31cfcc3f9555076a05fc40f40918032055a008c0910021035606a801082830504008406b80d6004217bc3d700210196032801085eb39d400842ef863e004200cc01900210a8e1518010827304e400842edacd60042125c24b002104160828010842f085c00840d181a200420f0c1e10021022e0458010810f021c0084005800a00420acc15900210baec45801081c7038c00840db81b60042174c6bf0021018e031801081d303a4008403f807e0042173d6ff0021045e08b801085cb29f4008406980d20042170cdf5002102a6054801085bf248400842dd922e004216dc6b900210b662fc8010801f003c00842d78e0a004216ac87d00210b1628f80108183030400840b5816a004215dd0d100210ae63b88010856f4494008403980720042159cecf00210a9e8018010853b42540084297b04a0042147c48b00210a2e2138010850759d4008426da0d20042135ca2100210996646801084bf3e5c008425da526004212dc9bf00210966c36801084a72844008424f9f820042126c929002109263e28010846b08d40084243939a0042120ca3b002108febff8010845f1aa4008422ba6220042113d7410021088ec58801084374c14008421995e20042102c6170021080e61d80108403268c00841f1916600420f4d8050021079e410801083b71ec400841d1a4b600420e6c4cf002102fe05f801083975d8c00841c9a4be00420ded883002106d6c168010831747640084189ad2a00420bed7f3002105e6977801082eb17640084171ae3a00420b5c7a3002105a6afb801082c755dc0084161aa4e00420afd2e90021057695f801082af4c7c0084155a4f600420a9c6df002105463738010829f1b9400841498dc600420a2c6e10021050e3bb8010827b1dd400841378ee6004209ac75b002104ce3ac8010825b1d5c00841218e76004208ec7390021044639a8010821b0b74008410b8a760042081c5350021040616b801081fb14fc00840f38f020042077c77b002103b63c1801081d707fc16240918a6a077c0f1875b0bf202442f2912a81231d6c2fc80910bca109a06bc51d26da11d206ac0193135031600c80c481a70c240e640c783064f22062c0010021030eb3d823e81831d6c4bb40bf80322e6a00fc1d3003d02a64b581b4814305ac1fc409b904a0512005c00b0405018e03f8062812b0fd41de408584d611b203ec4db01ad01a61f18a5c80a318541ed4039853a27fa019c00b080900be33f80a0805704bc175887501fe18c40f2803903ba06b45da80b7045500569ef800b087d00460088051010a0054a168a5903790056028808505f600cc01583150022055c03484b1070e0c943ea83ed02f60caca2688e31352494c717865100fa184c00a91630ce2079c01780ec810b004495281bd0022021402884b1064a1f5404a815707da01f204ac011010a178c12d81e500a212c419287d5068200ac18a83f72dde626c9ef8ee90656286cc1f863505650216028834103ca02140b083f72dde026cc4d408580a2004425883250faa00cc1b6815705e600ac18a817b0bfe0caa041c6352769014627080110fb60144192865107e601a412c807d80221944019802b062a178c543825b16d24ddc4aa82b280d306f4028d2a5002100ce01583150022191c952832480576244008c02b09c200449b98324802320940de832b00a20c943aa832f0c921f7c1fa882b1352236c01584e100d200441fb8157006605dc37c81d706d900ce195832f00a20c943ef86490066089401584e100d20fdc0ab89b7018602fc0ba836506aa07943aa83f5105626a446d9253135624bc20583a705ea23cc55e82530c9a0c542a49417015605ec26492ab05ee0be4426406983ca0cbc02883250c920cac1fa87df0066089401584e100fa510c0ab89b700d202fc0bd81c90c9a0c5203ec32b00a20c943aa832f0c921f7c1fa882b1352494c4d688b10066089401584e102ee01a40ab967b27ce60841e7817f03060a3caab826d0e3209f418a9223057a00c44c69547057e02fc30984c701e60acc9ed852d133501a63aa882b1352236c0ba86f9057e02141b640518056505427040418f763e82019c02b09c200cca0a832480670cbc3248041065e1f7c195802b09c200cc1e782fb070e130ca0d8a5702ae045412d81fd1c36151422389ad13561eec9738923125e15dc2ba85af08a6184c099836b06e200443d2806927fa0142034c7bb0d620cb421590b90d2e0acc393928880a3184ca0d825b070e292452b821100a2183c18a983f01d6) (ReplayFast.packedGroup 6 0x36c22e407381b601ca053c0db014d09c606d844c84cf036c219426381b610c212dc0db083100ce06d803284b3036c1d4424581b60aa208fc0db023d090606d85ac847b036c1e8423981b626720ebc0db03ad029606d80a4845b036c1d8420f81b60eaa101c0db074507ee06d87f483b7036c20441c581b6101a0e0c0db0805061606d840482fb036c1b4417381b60d6a0b6c0db06a5048e06d8346822f036c1a1410f81b60cfa069c0db0651028606d831c80fb036c18b406781b60b42031c0db172d00e6031804c803f048c002400b802e002c00f8014806b000401c800f0809002e00080390015007e7ab866f0cca0b2c00080c0801703dc00085db0072042401e806700f6002c03f80d90c5d002e005806700f604240008039007a040c7b68f57026a005c088816902ba130406c80351032003c0689879116e112c15c973b03f2197401b400b80ce01ec0848001007200f40818f6d1eae04d42ed80d90c5e01fc088816902c20b640ae84c10236059c03e865d12c6002c00f83ea80fb000409a81031eda00e4084803d0bb6019c03d80d90c5e01fc16c811102ba01f4007976080ff0eb441e83a280fb04240008039007a176c033807b01b218bc30a81031eda04d4207807d00fe0a3c16c82710fba0e8a03ec00100723d5c2f882cb02da059c0d695c505a5019e0008f6d0c6a05f408b4035881e034c21283e70751005e0008173006a58fc00b866905d203b400c82671eda17c47ec839d0c6a44d4310865d01fe001417d822f038a019cbac81a301420562033c0dd01da01f46a5806681bb1c3438a80ee80fb0d641af801e80cf1c2c0878560802f00040b98017049e17c200bc001006a58fc2ed801904ce005c174826d0392070403d8fd9007219dcc4780f70c82019c01e84c70c2a1eec7d0811502c9019e0b985f10972000400c956104ce00d440b807d01ba1e9403381850c1d074e13682e904b6520414541c9800258fc0e481d18242057a0e4c0e700325d620e2c1a12d6605920d8c31d05820d4a0c1c1352902634c153417f8a26096a079c0af00f5037e321810906090366084844280f701ec06d8326815b04440ae409d820603b204cc1b12f8501ee000841702120abc32387d500f60ab400c81492f160a841ea82ab05e617fc158407b868201ec205841680f700041cc8825086a0ac43aa81ff055e003c14d81e5055a05543f0801905de005415583770c8e49bc4d592dd11da08b4b3183d9036a089414481cb0d9631144ab89a502aa59da03cc18304fe11ea035c06101be0f0c1ef406185a20f0c18e403b80d60274312959f00f201ec52796a507f605fc0c195c500c2026440982471d7a02b420383af00760004079403b80761fc47b680d91f9d03ce09a82b6815b0e241fd9555076654ac01887a7089608e41ca80ad192a0d8a035c09d149e0004035409d87f60184409847b0e221c6404e87ab000203ca04cd54929e2026423d41c38532254c917887080c301841fd41b9a152452c0dc90168383047428041bf82060b12011c401004506f633b960d048d06de390827b04ee2aa20b7c387002905261fb8148805b1ea40164155879a052600080d4828b0bfc090820d14262b02099c33b1cd203b2084c001040503e6203801fad4a007a06fc83d0639036e000803881a70d6c41e83948073018401c408da04a41b40e18f66807302340f286550071032e0a481450099023632a808d0c0e032c0b681d126f20ffc00c824f0be218c416d40cb83a2023430393a7037a04cc01c8019049e00540b985f105ca18c403c81c91af500e60468244803f007c01c40899b66272c0d6402387d607941f58089004502d609080da8113012c0448001016a57143359439006a032c7759379007a062422f861501ee178c2218ef92325032e06f81d3038a419c20a93792462103c1f68328816b4de406f80b500024de406f8671033e188431a8631246200f422f840f02f63a2cb1c813526ce0b72061c129067102269bc80df0002030c065819f246216b46d8902d1d82022411e902b01be036c3878111023a179416a40cb81864de406f80cb02f648c420740cba87200f2061d37901be3f7c05ad2310b5902363f6815480cf24cc947988f297625ec1ae81fa80970004081401f8382007c78e81bf1fdd008e0b78022807302347b7400f801e5c0c17e86ab10320004002812114fe00e4994400f84f203e40008121042e018400781e506120c2c36d9329031e012c18c80110b2d012e0008279001e01840f288190db606440ac86ab024207fc07c845f02ee012c0ed820f03fa00f407b85470c2a2a0c12c83a280970004007806103ca077c36d829f01fa09e40c8815902424ca40808183021203e422f830908965f4c0fc80d308c652c2007c0610002012c033800f01860bd405a40c38096019c007800102420574b3d83190635019e07d967b12a5003e000804b03fe018409080f900ce59ec181803d08be03dc06586150a8e096413180c3001e0c6a061c1ad207e0bdc07282d080cf000413c82170616012c32081ff00c203e4175803d08be03dc22583970c2a25c489f8e4b1ebe42a44a381b70846405c4ce911527b20f7c1898fb6801f1aac331973502da17b418c800f01d9012e13c8001042e2064185804b26162af43cf83030b86181a025c00104f2085c18580f900c2)))) (q (q (ReplayFast.packedGroup 6 0x44403d81090d960c3c027801d0136014e11b828513a20dba027c001022254443868103026a0c3c328806503d6146425a927f2c2200e43d9804f06d606140f28014809f00040818651030601ec2e089ef25920fec12091e28073000425a87f302221c342e6806c8063000412781ef096e12ec076402f80b60d8a00fc0010c6a0622006c00d0072099c027817d003e019c3de8173072e00c40698061005e000c0ff807d00a607dc0914053800218c43e585e326f60924343812b04d5013e006803904ce05cc05280478002034201cc001003202b40174031800200bc088804f00a6015c2a787cb008e0064ba7825d042e0a9405982150072179c0959327060211a40cc80310276044c3d687a728ca05fc2ea4053800200bc0068053025a054c007808280a7014c02bc00d001e0962029c1230002043c0b68753001a05cc114802f10ea019c17885630fce013c088820f001e099c3de837b022e017c00c829b210643d44088275054a085c12a86d11196231cb5f81fd042a00e445888bd0a96052c15e8323019a5282027c001005e044400681730e421c64391827904f609dc0b6805f00a6019c02b87cb1d0201a40278099021e08a4037810503f61a6418686cb0062525c083409980020034017871904f2054c041c26504cd01a6000802f03d20004006817302da043c38c827900a6019c08b837b00d101be0e080a7220d015e006825880a700bc006887504b100be000802f001a076c06a8052805f003c0174053805e011e007800d04cd00be000800d005e011c133800501321c4407482a2803f0004097801e808f080c3dc802f0142000400c800d02e61f6c0f2935305de10ec1bb82d7022e09641e6825101da18c48eb85db0d9605dc405932119d100be0178123001a05cc03382f1040602841bd87db008e0184069815500a608941a488cb25ce015c622405380ce00340b9837b008e0184069816d05e20554512925d021d011e000800d02e61f6c033837b05e2028430d8a0d11761b2c36688c5021e072c112834902aa003412d402f801a05cc03380a1040600bc30d88bb118a011c9f18238808f00340b980a100ce186c45d88c5008d00be017807d03fe08f2017c00d02e61f9c03387c105e2028433f880f0a921e5401788cf01a6011e0aa88ec801b003403387bd00de048c3ec810900fa014c08b82f310a605b2006c00105f6011c0be812f2836014c31881090206020c08f833d14de0784106828f0019020e0378123021201f42a480d9008e05f4a0d80d300a6045c1e9807300f63e9413a816c80e70004318822680df011c0be85e3008e05f4000863105bd014e023817d00a6003c050962104060524069881910ba019c02b92ff02d9015e36586cd278e043a029c00100ae080c3dc8053001e0284398807d02460c0c40c804702fa01bc033812f291a355c144816d04fa53bc0fe920d04de05ac0bb807b098e551c4a492e717ca1a5c08786cb047d01be02b82030292014c00780a1024601f42a480d3051205b400087d925fe5bd436586cd114a043c49788030fe24e7c1414057800205240698053001e06c40b6807d008e05f4100807b098e1f2c050812310320a2402b812f11de355c03c8211009e3b8c1a8810f279602bc0bb820880af00041ee820100f6131c09a87cb0fb202842a4806700c20e04081805711e224c44a4842d2a8e07640d793ff2735015e000826f0e66229c5f280570315014e023817d030e014a023c109008d016e0008235036a058400c952c80af054c087404780fa015c091804701a6016c037811700e609fc03d87bb0a8e158cbf691bb04e2251c05082fb124622e2039c0010c6a1944170406f8002015c091806f027201ea037c00100ae048c00780a11032016c088804701a61fcc03e85470ac6137c26386150e660b24033838102da09bc09a865100ca05a40ae82f7021e053c0a887ab0d021d4c165818116cd016e000804701a6015c09187f300fa158c10181eb00e60bec02d807b00de020c0518117001e1c4c32f81030a0e06c4afc82312dd60b346ae40a3800246ec0bd80a1150606dc0fe8158810700042b1807d0a8e015c091804700e6016c13f807b0406040c0328247021e176c31d406f8002080c2b1807d00ae048c023807300b601ec05183210d9a0194087405b8002034c0858635039a02e4041800105f617ac2f48045009a04cc0cd820b1d79015e2b185a10016168403e804701b200040818135048e077c0f182d904064e3c03d8635099a079a023c0010ac60064bc580ad00e5010e3f080568057184c02d802b22a601bc02181250426071a015c05b0056003c0f2810900f605bc023402b801e00aa037c0bb1541016e00081090c2601bc0ef81e3028a00fc006805b00f614ac10d405b8c260424000806f03be05140f1803f03ba0036007800101fe04bc00681e1030a020410386030476016a037c1090c26058c037807b03bb00f430a80f680df003c0374163801e00040ee800d0cf617b40f0400d83ba04bc00680fd02ea094c109969f02c60cd206dc44904b501fe06d807e8363036c0d840d981b6036203cc0db00f101ae06d806a80c3036c030402381b6008a07cc0db01f10a7e06d847a803b036c00e429b81b6113a145c0db081d034606d80d0807b036c01e40f781b603da144c0db0885011e06d804684ff) (q (ReplayFast.packedGroup 6 0xf7c031400b80020074187802d01d600643098025002a0034019805107f60c0c01d839b060a0e241378647009603b417482bf07723f840099761251e06f41128247222e088c014800a80270004187802d003a01441fd80250606005401d80eb060a0e2400686470faa51344d6804b05d20ee4076839b03b2078c8dc975900b208fc0098363007203ca01dc30f005a0074028806a8067003401683e103650076000801d024200540af402184820614344401d800200740008019004200cc01c807b0482061477984e9020645ba01cc0010032184c00a810b29a205e2019c00100320084084803d0516184c00a8241030a05ec72c906b026a040c111819103aa065413680888043042400080390032184c010803300760aec08180298002006401e807b001a00ec1879761251e184c00a864700524e6c33b85e30bda01540b48043007e21444d782188087000409a80d701c23d5201fc00d0c8e131c30980491d7223ac0d784292a8e0d12014c001004a0054174830f2ec24a3c18181e300b20b8c0408029031e0ee2014c001002a0bb403d80190c263a0c332859708ea00a42a6801080770004012830310320054073803b23720b8c174823f010207d4000803b002a4e6c2f1822303a61fdcbaf403b8002015a019c001002a1c3c0af402180020054010822300f500860ee80198002040c000803f000200540198053008600ec02781e300320094187805f10320c0c17191b904c241cc03c80e52c4a48943f9818d0041017e00080150066014c021803b009e006418783fb048206148b9403b8002006400a80fb0cda09b40df8001002a19ac33680dd0032078c18780b500761a1a029c05300020064025824680af042c0a18137138d014e0198025061e059c029813f0bc604c402b805f01c257147d6405f800200cc02985bd0b8208aa02bc0010b8200542de866905b9014e02986310015014e0198167286658940d340438002006418797d08067000418780330072006402583cb0002006456b403f802a03b2019c001003a000400a809d0002040c000802500665a94070801505d2037405a89b306d60a7c0c24033800200e400c8033007e03ec02b403f800200cc01c8019061e3d1c0298035007e0fec859403f93d605dc7a383cd17a219048598187083a0c1420e83890622005400682190faa263469d808f068a178c07b4033807e00ca01ac001003200d201fc00103be00e4333866d02ea03d413080428067000400a826d037e000401c8033002a0ba400c80fb000200e400c8025061e03940c7819b011a0564b7483fa806700040f181df004a0164007803f006642ea02cc00103be078c130804d00325aba02bcabd032e06ea029c7af215100e6000801501390096187802d004a00e4029800f018e017c02c806109be112c1cb8065290202f402b807700e90196225839703da01d40dc803b09d23b9a030c00100b2137c0298039018e0094007804b061e00b4225839703c653c405e801103f10166000805300725554012804b005a005403d8557057601640c882e9053d0166000802500f6014c01c95550aae0aec007830f00960be4110802d08960e5c030913700b200ec0ca811880c300b406d405f8072012c187802d08960e5c06d914680af571408c405380720c3c016844b072e091402883fb226d014600a804f80020742021c18f01c90096000804b061e00b42258397002a03b4174826d01ba00940c9819d038a0edc120913700b20fec09a8838804b0004187802d072e112c07d8015009603b402181c3034a00942a640438002012c00a80ed005a03ec0f980f880730714016c001003b005400c809c802b00742d0801500f6007e000801f017202442668635020604d403981e70016077c1234015801a20f400e800d002a00b401c80ab06ad00e6000801d002a00b401c8957001a190c26387df0d96003c1cd8733188a0eb40a983630d021d44084800d045a291c1c44039801a269404a8436806f20f4006402d821200f200ac0010212040c09a86cb003205c40f2815d022200540a4802d051a0a5421e8372805b000400e8103021204d40b8801902ba1c9c0888015045a131c00686430fbe05240558281052222d433f8a54802b00040f28103061e0054128401d8002040c187801d001a013c03d803700860e44016810906de003401c8345046e03640284037806e00040f280be806f0004328830f003a013c03d8109001a040c09a8397089600e4224936700a600dc8a680350305014e0068647107a0c12027c001023a18d4048824300e60bdc225842500020244b7681c502720fec1209136805b09440f28015adba005200ec001021208b40818135061e007415f8019027a09a401c802d0ca201943f982f703e201ec9b3848f009e091c26085eb013e051c12984c509b2146c183956306e21df411283cd001a20f400683bb07120e6c1b1826f056a1ccc375404f8002006409e865104d20b2c826861d049500b6000801d003200b201cc0010c62040cc64802d801a20f41a2401d8002040c3658315003a18c40ae98c9022200341498285188a255c46c883d30820d140a4837e8043049c01680212c49007600e8001060605240848103026a1b2c126815d04be01ec088804f0ca201940f580390a31013e1448052803b000418a8103026a08140ae825f0002) (ReplayFast.packedGroup 5 0x5940d1905303fa05dc00b8007244e17a44a38923002a15c43658453045e0eb2008c01300520024008800f00ba091a008c0010cda19a414c82fb14de082c0ba40098002040c000800f0052007c0098011003200241238249183a0b2c0c78269003a0082004c013003e00a400780110012006675782cb1b65002600085db0022003c014801f00260454097812901ee17c408483e5007a00640f18c1d023619940c7800901ba0074716808b0045006600f807b098e19dc32080408023003cb578028801f00040148013001e00ac0808011025205d400c801b048e04240c78035048200f4c01828a803700040148101021a004c0088129009a05d4097811500560484013801f00f6176c26093d701de03dc00d81fd019e01fa00cc001005204040868013002204a4026817501f603044be4011800200a40868013002200bc07e866d0cd2006414c402f8002004431886210052009c08680130056003c0178247034605dc0188253003217ac11c8a85068a09144c6887e80630004008802f048e03ec060402f800203ec0148101021a048400082cb03be04d40af80a90f56357c38f4011800200a40808027002600ac007801f00f606ac0d6954903be00d41208175002201c2014c0010206004c014802d85fa0bec1314029800203b4009821f004e0a7414b86cb0052093c1658005005a03c400a81a9012e042455940158002000c00982cb000a047c2ed801f00f6184c310863104ae0c142a38a8104c60d5c00a839b075a1ccc139805b07765dd2016c21f009a02140614029800203b4009821f0d96097c12381df03c60b2c6af826b006200a433082d48053007c084807b0ce203dc320803d13a201fa013c001003e004c01282fb14de009c090800f152202dc02681750052187c159803101c6091c0cd819f048206140e780f680530004009802514de009c05b8a91009a05d405982fb003e053481f82471c8238b42f481c8804f004c0128a6f05f6007c013820b2d5e0322013c0010206000401480b1004e004c0128a6f05f603b413580cb043e0874ac38a13048d00a6000801f002602f40f18005030a007c4e180bd03c6091c0099481004a00a409281a1032a19dcaf8809280530004076801305f6007c07f9053067a3b6c04380290fe60dd404585bd259900a600b83bf26050096009804704c5007e000811d02ae057c00f82690ca207c200ec00105465f0a00cc04520a5000e00080030c6a089a001c0130006630412b8109001a1f54182807b307e0e22001c0030689005633f8681005e0eb2001c00d01be01ec0848305098e1f54116815b0516003c1cd80030e6629541c440138016))) (q (ReplayFast.packedGroup 2 0x291a007c00b003e01ec2638109058d00260f28002800f0314001c0370006004c014802d0415000e0128001001e00243108013002219ac00283050006047c2ed863104ae1eec00f807b098e184c00381150c8e3e82003c001001e00243188013002219ac12b87bb0c420c142a385db0c26009c00f807b01fe) (q (ReplayFast.packedGroup 1 0x3400f807b0c4218c416385cf0465003e00583850006001c0048001001619dc320800d0eaa003c40682eb02ba0504161872702220b3c14387df0cfe) (ReplayFast.packedGroup 0 0x1c00080030012002c00281d68017002c0008385001a040c007400d8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38659 : (runProg 6 (evenMask 217) (s38659,get4 s38659 0) p38659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h60 h62 h64 h78 h87 h94 h103 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38659 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3068 60),(R Z7217 u94 94),(R u1 Z4 1)⟩,⟨Z877,Z4290,Z877,Z877⟩,⟨(R Z1601 u87 87),(R Z5471 u62 62),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2322,(R Z6362 u94 94),Z2322,Z2322⟩⟩,⟨⟨(R u68 Z173 68),Z3469,Z7400,(R u68 Z173 68)⟩,⟨(R Z1070 u87 87),Z4676,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1788 u39 39),(R Z5623 u62 62),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6594,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3642,Z7583,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5156,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1974,(R Z5805 u62 62),Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6872,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3823,(R Z7757 u94 94),(R u78 Z632 78)⟩,⟨(R u60 Z1407 60),Z5335,(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z2166,Z6106,Z2166,Z2166⟩,⟨(R Z2909 u128 128),Z7041,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3208 u94 94) u128 128),(R Z7251 u94 94),(R u65 Z26 65)⟩,⟨Z915,Z4372,Z915,Z915⟩,⟨(R u64 Z1621 64),Z5513,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6430,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨Z225,Z3506,Z7432,Z225⟩,⟨Z1121,Z4708,Z1121,Z1121⟩,⟨(R u4 Z1828 4),Z5663,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2600,Z6673,Z2600,Z2600⟩⟩,⟨⟨(R Z465 u14 14),Z3708,(R Z7644 u94 94),(R Z465 u14 14)⟩,⟨Z1311,Z5189,Z1311,Z1311⟩,⟨(R u103 Z2028 103),Z5856,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2750 117),Z6912,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3868,Z7827,(R u78 Z696 78)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u121 Z2935 121),Z7091,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 (R u60 Z3282 60) 64),Z7285,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),Z4468,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1659,Z5550,Z1659,Z1659⟩,⟨Z2401,Z6497,Z2401,Z2401⟩⟩,⟨⟨(R u15 Z289 15),Z3568,Z7459,(R u15 Z289 15)⟩,⟨Z1184,Z5076,Z1184,Z1184⟩,⟨(R u68 Z1864 68),(R Z5696 u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,Z6755,Z2660,Z2660⟩⟩,⟨⟨(R Z540 u79 79),Z3732,(R Z7694 u94 94),(R Z540 u79 79)⟩,⟨Z1341,(R (R Z5233 u62 62) u87 87),Z1341,Z1341⟩,⟨(R u112 Z2076 112),Z5978,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2786 117),Z6937,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z715 15),Z4132,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1505,(R Z5406 u62 62),Z1505,Z1505⟩,⟨Z2224,Z6222,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z7135 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3359,(R Z7343 u94 94),(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),(R Z4584 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1736,Z5583,Z1736,Z1736⟩,⟨(R u112 Z2484 112),(R Z6542 u94 94),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3595,Z7513,(R u68 Z366 68)⟩,⟨Z1228,Z5114,Z1228,Z1228⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨Z2698,Z6823,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z574 68),Z3783,Z7723,(R u68 Z574 68)⟩,⟨Z1379,(R Z5288 u87 87),Z1379,Z1379⟩,⟨Z2131,Z6042,Z2131,Z2131⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6989,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4202 u87 87),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u15 Z1563 15),Z5433,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R Z2264 u48 48),Z6306,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3012 57),Z7182,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u60 Z3072 60),Z7225,(R u1 Z11 1)⟩,⟨Z887,(R Z4308 u62 62),Z887,Z887⟩,⟨(R (R Z1605 u79 79) u87 87),Z5484,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2342,Z6378,Z2342,Z2342⟩⟩,⟨⟨(R u1 Z180 1),Z3475,Z7415,(R u1 Z180 1)⟩,⟨Z1088,(R Z4686 u62 62),Z1088,Z1088⟩,⟨(R u103 Z1796 103),(R Z5630 u62 62),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6614,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3649,(R Z7595 u94 94),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5164,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2008 103),Z5813,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2737 117),Z6889,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z644,Z3835,(R Z7764 u94 94),Z644⟩,⟨Z1422,Z5340,Z1422,Z1422⟩,⟨Z2175,Z6122,Z2175,Z2175⟩,⟨(R u57 Z2920 57),Z7050,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3221 64),(R Z7255 u94 94),(R u65 Z30 65)⟩,⟨Z935,Z4420,Z935,Z935⟩,⟨(R u64 Z1625 64),Z5522,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u78 Z2383 78),(R Z6453 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R Z250 u14 14),Z3534,Z7440,(R Z250 u14 14)⟩,⟨(R Z1126 u94 94),(R Z4716 u62 62),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u4 Z1836 4),(R Z5670 u62 62),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,Z6690,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z478 78),Z3715,Z7673,(R u78 Z478 78)⟩,⟨Z1317,(R (R Z5206 u62 62) u87 87),Z1317,Z1317⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z5864 u62 62),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u53 Z2754 53),Z6917,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z3882,Z7840,(R (R u78 Z702 78) u94 94)⟩,⟨Z1471,Z5378,Z1471,Z1471⟩,⟨Z2198,Z6189,Z2198,Z2198⟩,⟨(R u121 Z2939 121),Z7112,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3321,Z7295,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R Z4506 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),Z5561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2420 15),Z6514,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u4 Z335 4),Z3575,Z7472,(R u4 Z335 4)⟩,⟨Z1197,Z5083,Z1197,Z1197⟩,⟨(R u53 Z1888 53),(R Z5703 u62 62),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2665,Z6770,Z2665,Z2665⟩⟩,⟨⟨(R Z545 u79 79),Z3738,Z7700,(R Z545 u79 79)⟩,⟨Z1363,(R Z5239 u87 87),Z1363,Z1363⟩,⟨(R u57 Z2095 57),(R Z5990 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z6943,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z719 15),Z4150,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1523 u14 14) u62 62),Z5411,(R (R Z1523 u14 14) u62 62),(R (R Z1523 u14 14) u62 62)⟩,⟨Z2233,Z6246,Z2233,Z2233⟩,⟨(R u121 Z2979 121),Z7142,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3376,Z7351,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z4600,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1746,Z5594,Z1746,Z1746⟩,⟨(R u112 Z2491 112),(R Z6550 u94 94),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3602,(R Z7522 u94 94),(R u68 Z373 68)⟩,⟨(R Z1232 u87 87),Z5121,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z1939,Z5778,Z1939,Z1939⟩,⟨(R Z2713 u124 124),Z6831,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z583 68),Z3789,Z7728,(R u68 Z583 68)⟩,⟨Z1387,(R Z5303 u87 87),Z1387,Z1387⟩,⟨Z2147,Z6058,Z2147,Z2147⟩,⟨(R u64 Z2877 64),(R Z6998 u94 94),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u112 Z804 112),(R Z4236 u87 87),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u15 Z1567 15),Z5439,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2273 112),Z6318,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3036 121),Z7190,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),Z7236,(R u1 Z15 1)⟩,⟨Z899,Z4312,Z899,Z899⟩,⟨Z1611,(R Z5497 u62 62),Z1611,Z1611⟩,⟨Z2347,Z6402,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z206 65),Z3491,Z7421,(R u65 Z206 65)⟩,⟨Z1099,Z4692,Z1099,Z1099⟩,⟨(R u103 Z1803 103),(R Z5641 u62 62),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2573,Z6634,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z431 65),Z3675,Z7630,(R u65 Z431 65)⟩,⟨Z1289,Z5171,Z1289,Z1289⟩,⟨(R u103 Z2012 103),Z5827,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2741 117),Z6898,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3841,Z7783,(R u78 Z680 78)⟩,⟨Z1431,Z5346,Z1431,Z1431⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨(R u57 Z2927 57),Z7071,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3258 u128 128),Z7262,(R u65 Z34 65)⟩,⟨Z942,Z4438,Z942,Z942⟩,⟨Z1638,Z5527,Z1638,Z1638⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6470,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u78 Z256 78),Z3540,(R Z7448 u94 94),(R u78 Z256 78)⟩,⟨Z1135,(R Z4731 u62 62),Z1135,Z1135⟩,⟨(R u68 Z1851 68),(R Z5678 u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨Z490,Z3721,Z7680,Z490⟩,⟨Z1330,(R Z5221 u87 87),Z1330,Z1330⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z5914 u94 94),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u53 Z2760 53),Z6923,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z707 15),Z3886,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1487,(R Z5388 u62 62),Z1487,Z1487⟩,⟨Z2215,Z6200,Z2215,Z2215⟩,⟨(R u121 Z2943 121),Z7119,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3337,Z7301,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z4511,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1706,Z5572,Z1706,Z1706⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6526,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3582,Z7483,(R u4 Z345 4)⟩,⟨Z1207,Z5096,Z1207,Z1207⟩,⟨(R u117 Z1905 117),Z5755,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u60 Z2674 60),Z6786,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u4 Z554 4),Z3749,Z7706,(R u4 Z554 4)⟩,⟨Z1368,(R Z5249 u87 87),Z1368,Z1368⟩,⟨(R u121 Z2115 121),Z6006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2817 53),Z6971,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z723 15),Z4174,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1555,Z5418,Z1555,Z1555⟩,⟨Z2237,Z6262,Z2237,Z2237⟩,⟨(R Z2998 u124 124),Z7167,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3415,Z7362,(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R Z4616 u62 62),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1755,Z5609,Z1755,Z1755⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6561 u94 94),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨Z384,Z3617,Z7542,Z384⟩,⟨(R u57 Z1239 57),Z5130,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1949,(R Z5784 u62 62),Z1949,Z1949⟩,⟨(R Z2717 u124 124),Z6837,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z590 68),Z3797,(R Z7736 u94 94),(R u68 Z590 68)⟩,⟨Z1391,(R (R Z5312 u62 62) u87 87),Z1391,Z1391⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨Z2892,Z7006,Z2892,Z2892⟩⟩,⟨⟨Z833,Z4256,Z833,Z833⟩,⟨Z1571,Z5445,Z1571,Z1571⟩,⟨(R Z2292 u124 124),Z6330,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u121 Z3040 121),Z7196,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3149 117) 121),Z7245,(R u65 Z21 65)⟩,⟨Z908,Z4356,Z908,Z908⟩,⟨Z1617,Z5502,Z1617,Z1617⟩,⟨(R (R (R Z2372 u14 14) u48 48) u62 62),Z6414,(R (R (R Z2372 u14 14) u48 48) u62 62),(R (R (R Z2372 u14 14) u48 48) u62 62)⟩⟩,⟨⟨(R u65 Z213 65),Z3498,Z7426,(R u65 Z213 65)⟩,⟨Z1108,(R Z4702 u62 62),Z1108,Z1108⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨Z2584,Z6654,Z2584,Z2584⟩⟩,⟨⟨Z456,Z3691,Z7639,Z456⟩,⟨Z1300,Z5182,Z1300,Z1300⟩,⟨(R u103 Z2024 103),Z5834,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2745 117),Z6906,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3860,Z7791,(R u78 Z687 78)⟩,⟨(R Z1443 u124 124),Z5354,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2185,Z6150,Z2185,Z2185⟩,⟨(R u121 Z2931 121),Z7078,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3263,Z7269,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),Z4456,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5543,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2391,Z6486,Z2391,Z2391⟩⟩,⟨⟨(R u78 Z269 78),Z3550,Z7453,(R u78 Z269 78)⟩,⟨Z1153,(R Z5069 u87 87),Z1153,Z1153⟩,⟨(R u68 Z1859 68),(R Z5685 u62 62),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z6742,Z2635,Z2635⟩⟩,⟨⟨Z517,Z3726,(R Z7689 u94 94),Z517⟩,⟨(R Z1337 u94 94),(R Z5226 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2067 112),Z5962,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2782 117),Z6933,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4122 u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1498 u94 94),(R Z5395 u62 62),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2220,Z6213,Z2220,Z2220⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7126,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3352,Z7332,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4568,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1726,Z5577,Z1726,Z1726⟩,⟨(R u103 Z2441 103),(R Z6536 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u4 Z352 4),Z3589,Z7503,(R u4 Z352 4)⟩,⟨Z1222,Z5109,Z1222,Z1222⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5760,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u60 Z2680 60),Z6797,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u4 Z561 4),Z3776,Z7713,(R u4 Z561 4)⟩,⟨Z1374,(R Z5273 u87 87),Z1374,Z1374⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2834 117),Z6980,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z758,(R Z4184 u62 62),Z758,Z758⟩,⟨(R u15 Z1559 15),Z5425,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7176,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3422,Z7385,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R Z4644 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1763,Z5616,Z1763,Z1763⟩,⟨(R (R u112 Z2505 112) u128 128),Z6582,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z3635,Z7561,(R u1 Z395 1)⟩,⟨(R u57 Z1254 57),Z5149,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1968,Z5792,Z1968,Z1968⟩,⟨(R u53 Z2726 53),Z6853,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z614 15),Z3805,(R Z7746 u94 94),(R u15 Z614 15)⟩,⟨Z1395,Z5319,Z1395,Z1395⟩,⟨Z2161,Z6086,Z2161,Z2161⟩,⟨Z2904,Z7028,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z849 65),Z4266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1583,(R Z5452 u62 62),Z1583,Z1583⟩,⟨Z2318,Z6350,Z2318,Z2318⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7200,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u60 Z3069 60) 64),Z7218,(R u1 Z8 1)⟩,⟨Z879,Z4293,Z879,Z879⟩,⟨(R Z1602 u79 79),Z5477,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2325,Z6366,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z174 68),Z3470,(R Z7401 u94 94),(R u68 Z174 68)⟩,⟨Z1076,Z4678,Z1076,Z1076⟩,⟨Z1789,Z5624,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6602,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3644,Z7585,(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5157,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6878,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3827,(R Z7760 u94 94),(R u78 Z633 78)⟩,⟨(R u60 Z1409 60),Z5336,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2167,Z6110,Z2167,Z2167⟩,⟨(R Z2910 u128 128),(R Z7043 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3209 u94 94),(R Z7252 u94 94),(R u65 Z27 65)⟩,⟨Z916,Z4408,Z916,Z916⟩,⟨(R u64 Z1622 64),Z5517,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2379,Z6434,Z2379,Z2379⟩⟩,⟨⟨Z228,Z3527,(R Z7434 u94 94),Z228⟩,⟨(R Z1123 u94 94),(R Z4713 u62 62),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u4 Z1831 4),Z5666,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,Z6674,Z2601,Z2601⟩⟩,⟨⟨(R Z466 u14 14),Z3710,Z7657,(R Z466 u14 14)⟩,⟨Z1312,(R Z5192 u62 62),Z1312,Z1312⟩,⟨(R u103 Z2029 103),(R Z5858 u62 62),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2751 117),Z6913,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3875,Z7835,(R (R u78 Z699 78) u94 94)⟩,⟨Z1450,Z5374,Z1450,Z1450⟩,⟨Z2193,Z6178,Z2193,Z2193⟩,⟨(R u121 Z2936 121),Z7105,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 (R (R Z3288 u48 48) u62 62) 64),Z7287,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4480,Z970,Z970⟩,⟨(R u1 Z1663 1),Z5554,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z6498,Z2413,Z2413⟩⟩,⟨⟨(R u15 Z295 15),Z3570,Z7462,(R u15 Z295 15)⟩,⟨Z1186,Z5078,Z1186,Z1186⟩,⟨Z1865,Z5697,Z1865,Z1865⟩,⟨Z2661,Z6756,Z2661,Z2661⟩⟩,⟨⟨(R Z541 u79 79),Z3733,(R Z7695 u94 94),(R Z541 u79 79)⟩,⟨Z1349,(R Z5234 u87 87),Z1349,Z1349⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z6940,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4138,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1511,Z5407,Z1511,Z1511⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R u57 Z2956 57),Z7137,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3372,Z7344,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4587,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1741,(R Z5586 u62 62),Z1741,Z1741⟩,⟨(R u112 Z2485 112),(R Z6545 u94 94),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3596,Z7514,(R u68 Z367 68)⟩,⟨(R Z1229 u87 87),Z5115,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1929,Z5774,Z1929,Z1929⟩,⟨Z2699,Z6825,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z577 68),Z3784,Z7724,(R u68 Z577 68)⟩,⟨Z1381,(R (R Z5290 u62 62) u87 87),Z1381,Z1381⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨Z2859,(R Z6992 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4204 u87 87),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1564,Z5434,Z1564,Z1564⟩,⟨(R u112 Z2269 112),(R Z6309 u94 94),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3013 57),Z7184,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3076 60),Z7232,(R u1 Z12 1)⟩,⟨Z888,Z4309,Z888,Z888⟩,⟨Z1606,(R Z5486 u62 62),Z1606,Z1606⟩,⟨Z2344,Z6382,Z2344,Z2344⟩⟩,⟨⟨(R u1 Z181 1),Z3477,Z7417,(R u1 Z181 1)⟩,⟨Z1090,(R Z4687 u62 62),Z1090,Z1090⟩,⟨(R u103 Z1797 103),Z5631,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6618,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3651,Z7621,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5166,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2009 103),(R Z5816 u62 62),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2738 117),(R Z6891 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z645,Z3837,(R Z7766 u94 94),Z645⟩,⟨Z1423,Z5342,Z1423,Z1423⟩,⟨Z2176,Z6126,Z2176,Z2176⟩,⟨(R u57 Z2921 57),Z7051,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3237,Z7257,(R u65 Z31 65)⟩,⟨Z938,Z4422,Z938,Z938⟩,⟨(R u64 Z1626 64),Z5523,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u78 Z2384 78),(R Z6454 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z251,Z3536,Z7441,Z251⟩,⟨(R Z1127 u94 94),Z4720,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u4 Z1837 4),Z5671,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,Z6694,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z479 78),Z3716,Z7674,(R u78 Z479 78)⟩,⟨Z1322,(R Z5209 u87 87),Z1322,Z1322⟩,⟨(R Z2056 u48 48),Z5865,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2756 53),Z6920,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z3883,Z7843,(R (R u78 Z703 78) u94 94)⟩,⟨Z1472,(R Z5380 u62 62),Z1472,Z1472⟩,⟨Z2207,(R Z6193 u94 94),Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7113,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3323,Z7296,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z4508 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),Z5562,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2428 112),Z6517,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3577,Z7475,(R u4 Z339 4)⟩,⟨Z1198,(R Z5086 u62 62),Z1198,Z1198⟩,⟨(R u53 Z1891 53),Z5704,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,Z6776,Z2666,Z2666⟩⟩,⟨⟨Z546,Z3739,Z7701,Z546⟩,⟨Z1364,(R (R Z5245 u62 62) u87 87),Z1364,Z1364⟩,⟨(R u57 Z2099 57),Z5994,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2807 53),Z6944,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z720 15),Z4158,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1526 u14 14) u62 62),(R Z5413 u62 62),(R (R Z1526 u14 14) u62 62),(R (R Z1526 u14 14) u62 62)⟩,⟨Z2234,(R Z6253 u94 94),Z2234,Z2234⟩,⟨(R u121 Z2980 121),Z7156,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3380,(R Z7353 u94 94),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z4604,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1749,(R Z5596 u62 62),Z1749,Z1749⟩,⟨(R u112 Z2493 112),(R Z6553 u94 94),(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u68 Z377 68),Z3603,(R Z7523 u94 94),(R u68 Z377 68)⟩,⟨(R Z1233 u87 87),(R Z5125 u62 62),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z1942,Z5779,Z1942,Z1942⟩,⟨(R Z2714 u124 124),Z6833,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z586 68),Z3792,Z7730,(R u68 Z586 68)⟩,⟨Z1388,(R (R Z5305 u62 62) u87 87),Z1388,Z1388⟩,⟨Z2149,(R Z6061 u94 94),Z2149,Z2149⟩,⟨Z2878,(R Z6999 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z811,(R (R Z4246 u62 62) u87 87),Z811,Z811⟩,⟨Z1568,(R Z5441 u62 62),Z1568,Z1568⟩,⟨(R u112 Z2275 112),Z6322,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3037 121),Z7191,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3136 117) 121),(R Z7238 u94 94),(R u1 Z17 1)⟩,⟨Z901,Z4346,Z901,Z901⟩,⟨Z1612,Z5498,Z1612,Z1612⟩,⟨Z2348,Z6406,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z207 65),Z3493,Z7423,(R u65 Z207 65)⟩,⟨Z1101,Z4693,Z1101,Z1101⟩,⟨Z1805,Z5642,Z1805,Z1805⟩,⟨Z2576,Z6638,Z2576,Z2576⟩⟩,⟨⟨Z436,Z3677,(R Z7633 u94 94),Z436⟩,⟨Z1294,Z5178,Z1294,Z1294⟩,⟨(R u103 Z2014 103),Z5828,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2742 117),Z6901,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3854,Z7784,(R u78 Z682 78)⟩,⟨Z1432,Z5348,Z1432,Z1432⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨(R u57 Z2928 57),(R Z7072 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3259 u128 128),Z7263,(R u4 (R u1 Z36 1) 4)⟩,⟨Z943,Z4446,Z943,Z943⟩,⟨Z1640,Z5528,Z1640,Z1640⟩,⟨(R u112 Z2388 112),Z6474,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3543,(R Z7449 u94 94),(R u78 Z262 78)⟩,⟨Z1146,(R Z4732 u62 62),Z1146,Z1146⟩,⟨(R u68 Z1853 68),Z5679,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2622,Z6725,Z2622,Z2622⟩⟩,⟨⟨Z493,Z3722,Z7683,Z493⟩,⟨Z1334,(R Z5222 u87 87),Z1334,Z1334⟩,⟨(R u103 Z2062 103),Z5923,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2763 53),Z6926,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z708 15),Z3890,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1495 u94 94),Z5389,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2216,Z6202,Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z7120,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3339,Z7303,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z4512,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z6528,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3583,Z7486,(R u4 Z346 4)⟩,⟨Z1208,Z5098,Z1208,Z1208⟩,⟨(R u117 Z1907 117),Z5756,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u60 Z2677 60),Z6787,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u4 Z555 4),Z3756,Z7707,(R u4 Z555 4)⟩,⟨Z1370,(R Z5254 u87 87),Z1370,Z1370⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2819 53),Z6976,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4181 u62 62),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1556 15),Z5419,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2238,Z6270,Z2238,Z2238⟩,⟨Z2999,Z7168,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3417,Z7364,(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),Z4620,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨(R u112 Z2502 112),(R Z6562 u94 94),(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨Z387,Z3620,Z7544,Z387⟩,⟨(R u57 Z1242 57),Z5134,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1961,Z5785,Z1961,Z1961⟩,⟨(R Z2718 u124 124),(R Z6839 u94 94),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z592 68),Z3800,(R Z7737 u94 94),(R u68 Z592 68)⟩,⟨Z1392,Z5315,Z1392,Z1392⟩,⟨Z2158,Z6074,Z2158,Z2158⟩,⟨Z2895,Z7012,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z840 65),Z4262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1572 15),Z5446,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2295,Z6334,Z2295,Z2295⟩,⟨(R u121 Z3041 121),Z7197,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3205 u128 128),Z7246,(R u65 Z22 65)⟩,⟨Z911,(R Z4362 u62 62),Z911,Z911⟩,⟨Z1618,(R Z5504 u62 62),Z1618,Z1618⟩,⟨(R u112 Z2375 112),Z6418,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3500,Z7428,(R u65 Z214 65)⟩,⟨Z1114,(R Z4704 u62 62),Z1114,Z1114⟩,⟨(R u4 Z1822 4),(R Z5648 u62 62),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,Z6658,Z2585,Z2585⟩⟩,⟨⟨(R Z461 u14 14),Z3692,Z7640,(R Z461 u14 14)⟩,⟨Z1302,Z5183,Z1302,Z1302⟩,⟨(R u103 Z2025 103),(R Z5837 u62 62),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2747 117),(R Z6907 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3861,Z7805,(R u78 Z689 78)⟩,⟨(R Z1444 u124 124),Z5355,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2186,Z6154,Z2186,Z2186⟩,⟨(R u121 Z2932 121),Z7079,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R u60 Z3269 60) 64),Z7279,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),(R Z4462 u62 62),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5546,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u78 Z2392 78),(R Z6493 u94 94),(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3563,Z7455,(R u78 Z274 78)⟩,⟨Z1154,(R (R Z5071 u62 62) u87 87),Z1154,Z1154⟩,⟨(R u68 Z1860 68),Z5686,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z6744,Z2645,Z2645⟩⟩,⟨⟨Z523,Z3727,(R Z7690 u94 94),Z523⟩,⟨Z1338,(R Z5227 u87 87),Z1338,Z1338⟩,⟨(R u112 Z2070 112),Z5966,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2783 117),Z6934,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4124 u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1499,Z5396,Z1499,Z1499⟩,⟨Z2221,Z6214,Z2221,Z2221⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7128 u94 94),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3353,Z7337,(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4569,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1729,(R Z5579 u62 62),Z1729,Z1729⟩,⟨(R u103 Z2444 103),(R Z6537 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u4 Z353 4),Z3591,Z7504,(R u4 Z353 4)⟩,⟨Z1223,Z5110,Z1223,Z1223⟩,⟨(R u117 Z1914 117),Z5762,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u60 Z2684 60),Z6803,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u4 Z563 4),Z3778,Z7715,(R u4 Z563 4)⟩,⟨Z1375,(R (R Z5275 u62 62) u87 87),Z1375,Z1375⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6982 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4186,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1560,Z5427,Z1560,Z1560⟩,⟨Z2242,Z6294,Z2242,Z2242⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7177,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3424,Z7386,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),Z4648,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1764,Z5619,Z1764,Z1764⟩,⟨(R (R u112 Z2506 112) u128 128),Z6589,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z3637,Z7567,(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),Z5151,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1971,(R Z5794 u62 62),Z1971,Z1971⟩,⟨(R u53 Z2727 53),Z6859,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z615 15),Z3806,(R Z7749 u94 94),(R u15 Z615 15)⟩,⟨(R u60 Z1398 60),Z5321,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2162,Z6090,Z2162,Z2162⟩,⟨(R Z2906 u128 128),Z7031,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z859,Z4274,Z859,Z859⟩,⟨Z1586,Z5453,Z1586,Z1586⟩,⟨Z2319,Z6354,Z2319,Z2319⟩,⟨(R u60 Z3060 60),Z7204,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u60 Z3070 60) 64),Z7222,(R u1 Z9 1)⟩,⟨Z882,Z4298,Z882,Z882⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5479 u62 62),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2334,Z6370,Z2334,Z2334⟩⟩,⟨⟨Z175,Z3471,Z7403,Z175⟩,⟨Z1082,Z4679,Z1082,Z1082⟩,⟨(R Z1790 u39 39),Z5626,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6606,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3645,Z7586,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5159,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1976,(R Z5809 u62 62),Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6884,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3830,(R Z7761 u94 94),(R u78 Z634 78)⟩,⟨Z1415,(R Z5338 u62 62),Z1415,Z1415⟩,⟨Z2171,Z6114,Z2171,Z2171⟩,⟨(R Z2911 u128 128),Z7047,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,(R Z7253 u94 94),(R u65 Z28 65)⟩,⟨Z917,(R Z4414 u62 62),Z917,Z917⟩,⟨Z1623,(R Z5519 u62 62),Z1623,Z1623⟩,⟨Z2380,Z6442,Z2380,Z2380⟩⟩,⟨⟨Z244,Z3530,Z7435,Z244⟩,⟨(R Z1124 u94 94),(R Z4714 u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u4 Z1833 4),Z5667,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z6678,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z472 78),Z3712,Z7661,(R u78 Z472 78)⟩,⟨Z1313,(R Z5194 u87 87),Z1313,Z1313⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6914,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3880,Z7837,(R u78 Z700 78)⟩,⟨Z1469,Z5376,Z1469,Z1469⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z7107,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,Z7288,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4493,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),Z5555,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2414 15),Z6502,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3572,Z7464,(R (R Z328 u79 79) u87 87)⟩,⟨Z1191,Z5080,Z1191,Z1191⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨Z2662,Z6758,Z2662,Z2662⟩⟩,⟨⟨Z543,Z3735,Z7697,Z543⟩,⟨Z1358,(R Z5237 u87 87),Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z5986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z6941,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4140,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1521 u14 14),Z5408,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2228,Z6234,Z2228,Z2228⟩,⟨(R u121 Z2977 121),Z7140,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z7349,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4588,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1743,Z5588,Z1743,Z1743⟩,⟨(R u112 Z2487 112),(R Z6546 u94 94),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3599,Z7518,(R u68 Z371 68)⟩,⟨(R Z1230 u87 87),Z5117,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z1935,Z5775,Z1935,Z1935⟩,⟨Z2704,Z6827,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z580 68),Z3786,Z7725,(R u68 Z580 68)⟩,⟨Z1384,(R (R Z5301 u62 62) u87 87),Z1384,Z1384⟩,⟨Z2137,Z6050,Z2137,Z2137⟩,⟨Z2865,(R Z6995 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u112 (R u78 Z800 78) 112),(R Z4216 u87 87),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u15 Z1565 15),Z5435,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2270,(R Z6310 u94 94),Z2270,Z2270⟩,⟨(R u57 Z3014 57),Z7185,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3116 53) 57),Z7233,(R u1 Z13 1)⟩,⟨Z895,Z4310,Z895,Z895⟩,⟨Z1608,Z5487,Z1608,Z1608⟩,⟨Z2345,Z6390,Z2345,Z2345⟩⟩,⟨⟨(R u1 Z186 1),Z3488,Z7418,(R u1 Z186 1)⟩,⟨Z1093,(R Z4688 u62 62),Z1093,Z1093⟩,⟨Z1799,Z5638,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6622,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3671,Z7625,(R u65 Z428 65)⟩,⟨Z1282,Z5168,Z1282,Z1282⟩,⟨(R u103 Z2010 103),Z5824,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2739 117),Z6895,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3839,Z7771,(R Z651 u79 79)⟩,⟨Z1425,Z5343,Z1425,Z1425⟩,⟨Z2177,(R Z6129 u94 94),Z2177,Z2177⟩,⟨(R u57 Z2922 57),Z7065,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3255,Z7259,(R u65 Z32 65)⟩,⟨Z940,Z4430,Z940,Z940⟩,⟨Z1627,Z5524,Z1627,Z1627⟩,⟨(R u112 Z2385 112),Z6462,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3538,Z7442,(R Z253 u14 14)⟩,⟨(R Z1128 u94 94),(R Z4729 u62 62),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u4 Z1838 4),Z5675,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,Z6702,Z2609,Z2609⟩⟩,⟨⟨Z482,Z3718,Z7675,Z482⟩,⟨Z1328,(R Z5218 u87 87),Z1328,Z1328⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z5868 u62 62),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u53 Z2757 53),Z6921,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z3884,Z7844,(R (R u78 Z704 78) u94 94)⟩,⟨Z1473,Z5381,Z1473,Z1473⟩,⟨Z2210,(R Z6194 u94 94),Z2210,Z2210⟩,⟨(R u121 Z2941 121),Z7114,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3325,(R Z7297 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4509,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z5564 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6518,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3578,Z7477,(R u4 Z340 4)⟩,⟨Z1203,Z5087,Z1203,Z1203⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5707 u62 62),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u60 Z2668 60),Z6780,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u4 Z548 4),Z3741,Z7702,(R u4 Z548 4)⟩,⟨Z1366,(R Z5246 u87 87),Z1366,Z1366⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2808 53),(R Z6949 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z721 15),Z4166,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1553,Z5414,Z1553,Z1553⟩,⟨Z2235,(R Z6254 u94 94),Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7160,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3412,(R Z7358 u94 94),(R u68 Z163 68)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1750,Z5597,Z1750,Z1750⟩,⟨(R u112 Z2495 112),(R Z6557 u94 94),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3604,(R Z7527 u94 94),(R u68 Z378 68)⟩,⟨Z1234,Z5126,Z1234,Z1234⟩,⟨Z1945,(R Z5781 u62 62),Z1945,Z1945⟩,⟨Z2715,Z6835,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z587 68),Z3793,(R Z7733 u94 94),(R u68 Z587 68)⟩,⟨Z1389,(R (R Z5308 u62 62) u87 87),Z1389,Z1389⟩,⟨Z2151,(R Z6062 u94 94),Z2151,Z2151⟩,⟨(R u64 Z2879 64),Z7003,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4248 u62 62) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1569 15),Z5442,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2279 112),Z6326,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 Z3038 121),(R Z7192 u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3142 117) 121),Z7239,(R u1 Z18 1)⟩,⟨Z903,Z4348,Z903,Z903⟩,⟨(R u64 Z1613 64),Z5499,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2353,(R Z6409 u94 94),Z2353,Z2353⟩⟩,⟨⟨(R u65 Z208 65),Z3495,(R Z7424 u94 94),(R u65 Z208 65)⟩,⟨Z1103,Z4696,Z1103,Z1103⟩,⟨(R u103 Z1808 103),Z5643,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2581,Z6642,Z2581,Z2581⟩⟩,⟨⟨Z440,Z3689,Z7634,Z440⟩,⟨Z1296,Z5179,Z1296,Z1296⟩,⟨(R u103 Z2020 103),(R Z5830 u62 62),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2743 117),Z6902,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3858,Z7787,(R u78 Z683 78)⟩,⟨Z1441,(R Z5350 u62 62),Z1441,Z1441⟩,⟨Z2183,Z6142,Z2183,Z2183⟩,⟨(R u57 Z2929 57),Z7074,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3260 u128 128),Z7266,(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z4448,Z952,Z952⟩,⟨Z1649,(R Z5530 u62 62),Z1649,Z1649⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6477,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3546,(R Z7450 u94 94),(R u78 Z263 78)⟩,⟨Z1151,(R Z5059 u87 87),Z1151,Z1151⟩,⟨(R u68 Z1854 68),Z5681,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z6729,Z2623,Z2623⟩⟩,⟨⟨(R u15 Z500 15),Z3724,Z7685,(R u15 Z500 15)⟩,⟨(R Z1335 u94 94),(R Z5223 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5954,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u117 Z2780 117),Z6928,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z709 15),Z3891,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1496 u94 94),Z5391,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2217,Z6206,Z2217,Z2217⟩,⟨(R u121 Z2945 121),Z7123,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3341,Z7304,(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z4556,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1720,(R Z5575 u62 62),Z1720,Z1720⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6533 u94 94),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3585,Z7501,(R u4 Z347 4)⟩,⟨Z1219,(R Z5100 u62 62),Z1219,Z1219⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5757,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2678,Z6789,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z557 4),Z3763,Z7708,(R u4 Z557 4)⟩,⟨Z1372,(R (R Z5256 u62 62) u87 87),Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2821 53),Z6977,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4182 u62 62),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1557,Z5421,Z1557,Z1557⟩,⟨Z2239,Z6274,Z2239,Z2239⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7170,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3418,Z7366,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4629,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1761,Z5613,Z1761,Z1761⟩,⟨(R (R u112 Z2503 112) u128 128),Z6570,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3632,Z7554,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5136 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1962,(R Z5788 u62 62),Z1962,Z1962⟩,⟨(R u53 Z2724 53),(R Z6845 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z595,Z3801,(R Z7738 u94 94),Z595⟩,⟨Z1393,Z5317,Z1393,Z1393⟩,⟨Z2159,Z6078,Z2159,Z2159⟩,⟨Z2898,Z7013,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z843 65),Z4263,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1573 15),Z5448,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2299,Z6338,Z2299,Z2299⟩,⟨(R Z3050 u124 124),Z7198,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3206 u94 94) u128 128),(R Z7248 u94 94),(R u65 Z24 65)⟩,⟨Z913,(R Z4364 u62 62),Z913,Z913⟩,⟨(R u64 Z1619 64),Z5505,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u112 Z2376 112),Z6422,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3501,Z7430,(R u65 Z218 65)⟩,⟨Z1115,Z4705,Z1115,Z1115⟩,⟨(R u4 Z1825 4),Z5649,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2598,Z6662,Z2598,Z2598⟩⟩,⟨⟨(R Z462 u14 14),Z3696,Z7641,(R Z462 u14 14)⟩,⟨Z1305,Z5186,Z1305,Z1305⟩,⟨(R u103 Z2026 103),Z5853,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2748 117),Z6908,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3862,Z7812,(R u78 Z691 78)⟩,⟨(R Z1445 u124 124),Z5359,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R u121 Z2933 121),Z7080,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R u60 Z3271 60) 64),Z7281,(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,(R Z4464 u62 62),Z967,Z967⟩,⟨(R Z1657 u128 128),Z5547,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u78 Z2393 78),(R Z6494 u94 94),(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z277,Z3564,Z7457,Z277⟩,⟨Z1155,(R Z5072 u87 87),Z1155,Z1155⟩,⟨(R u68 Z1862 68),Z5693,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,Z6745,Z2646,Z2646⟩⟩,⟨⟨Z529,Z3729,(R Z7692 u94 94),Z529⟩,⟨(R Z1339 u94 94),(R Z5229 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2071 112),Z5970,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2784 117),Z6935,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z713 15),Z4126,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1501,Z5403,Z1501,Z1501⟩,⟨Z2222,Z6217,Z2222,Z2222⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7129 u94 94),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3355,Z7340,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4572,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1734,Z5580,Z1734,Z1734⟩,⟨(R u112 Z2481 112),(R Z6538 u94 94),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3593,Z7510,(R u68 Z361 68)⟩,⟨Z1224,Z5111,Z1224,Z1224⟩,⟨(R u117 Z1917 117),Z5764,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2689,Z6820,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z564 4),Z3780,Z7719,(R u4 Z564 4)⟩,⟨Z1376,(R Z5276 u87 87),Z1376,Z1376⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2843 117),Z6983,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z796 78),Z4188,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u15 Z1561 15),(R Z5429 u62 62),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R u60 Z2245 60),Z6298,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u57 Z3010 57),(R Z7178 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3465,Z7392,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z4673,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨Z2507,Z6590,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z398 1),Z3639,Z7576,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5153,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1972,Z5795,Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z6860,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z618,Z3808,(R Z7751 u94 94),Z618⟩,⟨(R u60 Z1401 60),(R Z5325 u62 62),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2163,Z6094,Z2163,Z2163⟩,⟨(R Z2907 u128 128),Z7034,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z864,Z4276,Z864,Z864⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,⟨(R u60 Z3061 60),(R Z7205 u94 94),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 (R u60 Z3071 60) 64),Z7224,(R u1 Z10 1)⟩,⟨Z885,(R Z4306 u62 62),Z885,Z885⟩,⟨(R (R Z1604 u79 79) u87 87),Z5482,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2336,Z6374,Z2336,Z2336⟩⟩,⟨⟨(R u1 Z176 1),Z3472,Z7412,(R u1 Z176 1)⟩,⟨Z1087,Z4680,Z1087,Z1087⟩,⟨(R Z1791 u39 39),Z5628,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6610,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3647,(R Z7588 u94 94),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5163 u62 62),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2005 103),(R Z5812 u62 62),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2736 53),Z6886,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3833,(R Z7763 u94 94),(R u78 Z635 78)⟩,⟨Z1421,Z5339,Z1421,Z1421⟩,⟨Z2173,Z6118,Z2173,Z2173⟩,⟨(R u57 Z2917 57),Z7049,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3220 64),(R Z7254 u94 94),(R u65 Z29 65)⟩,⟨Z924,(R Z4416 u62 62),Z924,Z924⟩,⟨(R u64 Z1624 64),Z5520,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u78 Z2381 78),Z6450,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3531,Z7439,(R Z249 u14 14)⟩,⟨Z1125,(R Z4715 u62 62),Z1125,Z1125⟩,⟨(R u4 Z1834 4),Z5668,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2605,Z6682,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z473 78),Z3713,Z7663,(R u78 Z473 78)⟩,⟨Z1316,(R Z5204 u87 87),Z1316,Z1316⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5862 u62 62),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2753,Z6915,Z2753,Z2753⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z3881,Z7838,(R (R u78 Z701 78) u94 94)⟩,⟨Z1470,Z5377,Z1470,Z1470⟩,⟨Z2196,Z6186,Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z7111,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,Z7290,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4496,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R Z5557 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2417 15),Z6510,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨Z334,Z3574,Z7465,Z334⟩,⟨Z1195,Z5082,Z1195,Z1195⟩,⟨(R u53 Z1879 53),(R Z5700 u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2663,Z6760,Z2663,Z2663⟩⟩,⟨⟨(R Z544 u79 79),Z3737,Z7699,(R Z544 u79 79)⟩,⟨Z1359,(R Z5238 u87 87),Z1359,Z1359⟩,⟨(R u57 Z2089 57),(R Z5989 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2789 117),Z6942,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4142,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1522 u62 62),(R Z5410 u62 62),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨(R u121 Z2978 121),Z7141,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,Z7350,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z4592,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1744,Z5589,Z1744,Z1744⟩,⟨(R u112 Z2489 112),(R Z6549 u94 94),(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u68 Z372 68),Z3601,Z7520,(R u68 Z372 68)⟩,⟨(R Z1231 u87 87),Z5119,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1937,(R Z5777 u62 62),Z1937,Z1937⟩,⟨Z2705,(R Z6829 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z581 68),Z3787,Z7727,(R u68 Z581 68)⟩,⟨Z1386,(R Z5302 u87 87),Z1386,Z1386⟩,⟨Z2143,Z6054,Z2143,Z2143⟩,⟨(R u64 Z2876 64),(R Z6997 u94 94),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u112 Z803 112),(R Z4230 u87 87),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1566,Z5437,Z1566,Z1566⟩,⟨Z2272,Z6314,Z2272,Z2272⟩,⟨(R u57 Z3015 57),Z7186,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),Z7235,(R u1 Z14 1)⟩,⟨Z897,Z4311,Z897,Z897⟩,⟨Z1609,Z5495,Z1609,Z1609⟩,⟨Z2346,Z6394,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z202 65),Z3489,Z7419,(R u65 Z202 65)⟩,⟨Z1098,Z4690,Z1098,Z1098⟩,⟨(R u103 Z1802 103),Z5639,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z430 65),Z3674,Z7627,(R u65 Z430 65)⟩,⟨Z1288,(R Z5170 u62 62),Z1288,Z1288⟩,⟨(R u103 Z2011 103),(R Z5826 u62 62),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2740 117),Z6897,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3840,Z7772,(R u78 Z679 78)⟩,⟨Z1426,Z5344,Z1426,Z1426⟩,⟨Z2178,(R Z6130 u94 94),Z2178,Z2178⟩,⟨(R u57 Z2926 57),Z7068,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3256,Z7261,(R u65 Z33 65)⟩,⟨Z941,Z4432,Z941,Z941⟩,⟨Z1637,Z5526,Z1637,Z1637⟩,⟨(R u112 Z2386 112),Z6466,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3539,(R Z7444 u94 94),(R Z254 u14 14)⟩,⟨Z1134,(R Z4730 u62 62),Z1134,Z1134⟩,⟨(R u68 Z1848 68),Z5676,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,Z6716,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z485 78),Z3719,Z7676,(R u78 Z485 78)⟩,⟨Z1329,(R (R Z5220 u62 62) u87 87),Z1329,Z1329⟩,⟨(R u103 Z2059 103),(R Z5871 u62 62),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2759 53),(R Z6922 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z706 15),Z3885,Z7846,(R u15 Z706 15)⟩,⟨Z1485,Z5382,Z1485,Z1485⟩,⟨Z2212,Z6197,Z2212,Z2212⟩,⟨(R u121 Z2942 121),Z7116,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3331,Z7298,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4510,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),Z5565,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2430 112),Z6521,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3579,Z7480,(R u4 Z341 4)⟩,⟨Z1205,Z5090,Z1205,Z1205⟩,⟨(R u117 Z1903 117),Z5753,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u60 Z2671 60),Z6785,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u4 Z551 4),Z3747,Z7703,(R u4 Z551 4)⟩,⟨Z1367,(R Z5248 u87 87),Z1367,Z1367⟩,⟨(R u121 Z2112 121),Z6002,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2810 53),Z6960,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z722 15),Z4169,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1554,(R Z5417 u62 62),Z1554,Z1554⟩,⟨Z2236,Z6258,Z2236,Z2236⟩,⟨(R u121 Z2982 121),Z7161,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3413,(R Z7359 u94 94),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4614 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1752,Z5608,Z1752,Z1752⟩,⟨(R u112 Z2498 112),(R Z6560 u94 94),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u68 Z379 68),Z3613,Z7537,(R u68 Z379 68)⟩,⟨Z1235,Z5129,Z1235,Z1235⟩,⟨Z1947,Z5782,Z1947,Z1947⟩,⟨(R Z2716 u124 124),Z6836,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z3794,(R Z7735 u94 94),(R u68 Z589 68)⟩,⟨Z1390,(R Z5309 u87 87),Z1390,Z1390⟩,⟨Z2154,Z6066,Z2154,Z2154⟩,⟨Z2882,Z7005,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z817 1),(R Z4252 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u15 Z1570 15),Z5444,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u112 Z2281 112),Z6329,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u121 Z3039 121),Z7193,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3148 117) 121),Z7244,(R u65 Z20 65)⟩,⟨Z905,Z4353,Z905,Z905⟩,⟨(R u64 Z1615 64),(R Z5501 u62 62),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R (R Z2371 u14 14) u48 48) u62 62),(R Z6410 u94 94),(R (R (R Z2371 u14 14) u48 48) u62 62),(R (R (R Z2371 u14 14) u48 48) u62 62)⟩⟩,⟨⟨(R u65 Z212 65),Z3496,Z7425,(R u65 Z212 65)⟩,⟨Z1105,(R Z4701 u62 62),Z1105,Z1105⟩,⟨Z1815,(R Z5645 u62 62),Z1815,Z1815⟩,⟨Z2582,Z6646,Z2582,Z2582⟩⟩,⟨⟨Z450,Z3690,Z7635,Z450⟩,⟨Z1299,(R Z5181 u62 62),Z1299,Z1299⟩,⟨(R u103 Z2021 103),(R Z5833 u62 62),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2744 117),Z6905,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3859,Z7789,(R u78 Z685 78)⟩,⟨(R Z1442 u124 124),Z5351,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2184,Z6146,Z2184,Z2184⟩,⟨(R u121 Z2930 121),Z7076,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3261 u128 128),Z7268,(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z4454,Z958,Z958⟩,⟨(R Z1653 u94 94),Z5531,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6482,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3548,(R Z7451 u94 94),(R u78 Z268 78)⟩,⟨Z1152,(R Z5067 u87 87),Z1152,Z1152⟩,⟨(R u68 Z1857 68),Z5683,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,Z6736,Z2634,Z2634⟩⟩,⟨⟨(R u15 Z512 15),Z3725,(R Z7688 u94 94),(R u15 Z512 15)⟩,⟨(R Z1336 u94 94),(R Z5225 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5958,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 Z2781 117),Z6929,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z710 15),Z3892,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1497 u94 94),Z5393,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨Z2946,Z7124,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3351,Z7305,(R u4 Z149 4)⟩,⟨(R u4 Z990 4),Z4566,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1724,Z5576,Z1724,Z1724⟩,⟨(R u103 Z2438 103),(R Z6534 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u4 Z351 4),Z3586,(R Z7502 u94 94),(R u4 Z351 4)⟩,⟨Z1221,Z5101,Z1221,Z1221⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5759 u62 62),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2679,Z6791,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z560 4),Z3775,Z7709,(R u4 Z560 4)⟩,⟨Z1373,(R Z5257 u87 87),Z1373,Z1373⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2833 117),Z6979,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4183 u62 62),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1558,Z5423,Z1558,Z1558⟩,⟨Z2240,Z6278,Z2240,Z2240⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7173,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3420,Z7367,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z4642 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1762,(R Z5615 u62 62),Z1762,Z1762⟩,⟨(R (R u112 Z2504 112) u128 128),Z6578,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3633,Z7555,(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z5137,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1963,Z5790,Z1963,Z1963⟩,⟨(R u53 Z2725 53),Z6852,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z599,Z3803,(R Z7745 u94 94),Z599⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨Z2160,Z6082,Z2160,Z2160⟩,⟨Z2901,Z7025,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z845 65),Z4264,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1580,Z5450,Z1580,Z1580⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7199,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3207 u94 94) u128 128),(R Z7250 u94 94),(R u65 Z25 65)⟩,⟨Z914,Z4368,Z914,Z914⟩,⟨Z1620,(R Z5508 u62 62),Z1620,Z1620⟩,⟨(R u112 Z2377 112),Z6426,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3505,Z7431,(R u65 Z219 65)⟩,⟨Z1118,Z4706,Z1118,Z1118⟩,⟨(R u4 Z1827 4),(R Z5652 u62 62),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,Z6666,Z2599,Z2599⟩⟩,⟨⟨Z464,Z3707,(R Z7643 u94 94),Z464⟩,⟨Z1310,(R Z5188 u62 62),Z1310,Z1310⟩,⟨(R u103 Z2027 103),(R Z5855 u62 62),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2749 117),Z6911,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3866,Z7815,(R u78 Z693 78)⟩,⟨(R Z1446 u124 124),(R Z5361 u62 62),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2188,Z6170,Z2188,Z2188⟩,⟨(R u121 Z2934 121),Z7086,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3273 64),Z7284,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),Z4466,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5549 u62 62),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u78 Z2394 78),(R Z6495 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z281,Z3566,Z7458,Z281⟩,⟨Z1182,Z5074,Z1182,Z1182⟩,⟨(R u68 Z1863 68),Z5694,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z6752,Z2649,Z2649⟩⟩,⟨⟨Z535,Z3730,(R Z7693 u94 94),Z535⟩,⟨(R Z1340 u94 94),(R Z5231 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2073 112),Z5974,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2785 117),(R Z6936 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z714 15),Z4128,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1502,Z5404,Z1502,Z1502⟩,⟨Z2223,Z6218,Z2223,Z2223⟩,⟨(R u57 Z2954 57),(R Z7133 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3357,Z7341,(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),(R Z4582 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1735,(R Z5582 u62 62),Z1735,Z1735⟩,⟨(R u112 Z2482 112),(R Z6541 u94 94),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3594,(R Z7512 u94 94),(R u68 Z365 68)⟩,⟨Z1226,(R Z5113 u62 62),Z1226,Z1226⟩,⟨Z1924,(R Z5766 u62 62),Z1924,Z1924⟩,⟨Z2693,Z6821,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z566 4),Z3782,Z7720,(R u4 Z566 4)⟩,⟨Z1377,(R (R Z5283 u62 62) u87 87),Z1377,Z1377⟩,⟨(R u121 Z2128 121),Z6038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6988,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4190 u87 87),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1562,Z5430,Z1562,Z1562⟩,⟨(R u60 Z2258 60),Z6302,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u57 Z3011 57),Z7179,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3467,Z7395,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z4674,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1787 u39 39),Z5621,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6592,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),Z3641,Z7579,(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R Z5155 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6871,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3809,(R Z7756 u94 94),(R u78 Z631 78)⟩,⟨Z1405,Z5328,Z1405,Z1405⟩,⟨Z2164,Z6102,Z2164,Z2164⟩,⟨Z2908,Z7038,Z2908,Z2908⟩⟩,⟨⟨Z875,Z4282,Z875,Z875⟩,⟨(R (R Z1600 u79 79) u87 87),Z5469,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2321,(R Z6361 u94 94),Z2321,Z2321⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7216,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38659 ok38659)
