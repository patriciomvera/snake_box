import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s33748 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353251864604) (lf 6936723457217891975200) (lf 90117)) (node (lf 11611218085) (lf 981902372551442460) (lf 11611218085) (lf 11611218085)) (node (lf 15638077641) (lf 102262098214970) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 1022435876628267088) (lf 8523735119) (lf 8523735119))) (node (node (lf 1384601) (lf 954858787440328750) (lf 999913477492047908) (lf 1384601)) (node (lf 95119232770189) (lf 8412634118803669221406) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 1035944470044786772) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 990888684440387596) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 126452763508814) (lf 122060286918712) (lf 1204243)) (node (lf 12550824083) (lf 954857685445673004) (lf 12550824083) (lf 12550824083)) (node (lf 190221619183690) (lf 846758100450377748) (lf 190221619183690) (lf 190221619183690)) (node (lf 3277113) (lf 936826793187803150) (lf 3277113) (lf 3277113))) (node (node (lf 119859250872458) (lf 954857684640038940) (lf 119859250872458) (lf 119859250872458)) (node (lf 1548465) (lf 1026916380069101614) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 1044959919260631078) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 990906277163565076) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 954849991481524254) (lf 855771894291824672) (lf 1597575)) (node (lf 1035920284480454790) (lf 125351842578460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 1026922976333529146) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 127558584352872) (lf 974931) (lf 974931))) (node (node (lf 42333143965709) (lf 5234933767) (lf 7969840207837843128358) (lf 42333143965709)) (node (lf 26941189349391) (lf 963857189192777758) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307415701) (lf 125352782102624) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 999903580276637708) (lf 3211535) (lf 3211535))) (node (node (lf 14295408787) (lf 117656670568534) (lf 990899682912272446) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 1035922480751755308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832845004) (lf 1022424877619511318) (lf 14832845004) (lf 14832845004)) (node (lf 3227973) (lf 999913476015652878) (lf 3227973) (lf 3227973))) (node (node (lf 10805829775) (lf 1026916379263352860) (lf 10805829775) (lf 10805829775)) (node (lf 97926681079912863791333380) (lf 954875276826345526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 138001326243896) (lf 893027) (lf 893027)) (node (lf 3187075) (lf 990882088041611286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1613957) (lf 783720902088310828) (lf 999903581618815008) (lf 1613957)) (node (lf 15637749927) (lf 774706005782396958) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 954875279644983372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 81604190059559036492267526) (lf 918836587625283642) (lf 7010609521500759752752) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 7822203208151649861676) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653084887) (lf 846753702403866636) (lf 135804653084887) (lf 135804653084887)) (node (lf 3375389) (lf 1044957168736731148) (lf 3375389) (lf 3375389))) (node (node (lf 963853893275631750) (lf 1035953265466703877) (lf 7969930296323065118788) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 8043618181331607306286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811043) (lf 1022424878290599968) (lf 811043) (lf 811043)) (node (lf 3375445) (lf 7969714097152671875092) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 954865381221548060) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 116556688949302) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 891816086956720188) (lf 2056431) (lf 2056431)) (node (lf 8926396423) (lf 972859988790149142) (lf 8926396423) (lf 8926396423)))) (node (node (node (lf 335889) (lf 1026915279751708679) (lf 8560262115688654241824) (lf 335889)) (node (lf 12550791339) (lf 86867861487646) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 1035945568885194830) (lf 62128917192721) (lf 62128917192721)) (node (lf 1908953) (lf 7674566187574735667212) (lf 1908953) (lf 1908953))) (node (node (lf 3288473613) (lf 102263507894330) (lf 1044957171152650288) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 94566456148012) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348809) (lf 124804099670030) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 7231844330904412749838) (lf 3227943) (lf 3227943))) (node (node (lf 14563877015) (lf 837756396002066460) (lf 1044957173837004888) (lf 14563877015)) (node (lf 69823216705583) (lf 95665028448302) (lf 69823216705583) (lf 69823216705583)) (node (lf 1044961022799544484) (lf 124809335046180) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 936830091722686484) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 112158642372636) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 126451354222646) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 138003609010238) (lf 7315693613) (lf 7315693613)) (node (lf 112159246352412) (lf 7969930271034297679894) (lf 112159246352412) (lf 112159246352412))))) (node (node (node (node (lf 286727) (lf 126452897726492) (lf 990883188224344096) (lf 286727)) (node (lf 8412490009117514285188) (lf 117655261069340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 8412670162993851039802) (lf 6107537483) (lf 6107537483)) (node (lf 16040902830) (lf 122059750137936) (lf 16040902830) (lf 16040902830))) (node (node (lf 1138699) (lf 1026916381612605486) (lf 6936768496512700645414) (lf 1138699)) (node (lf 103915728511117) (lf 963857187447881758) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1026938369496318038) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 936825693676175372) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 8456355845) (lf 990896384243122236) (lf 12013707411)) (node (lf 12684927125) (lf 8412679162496524402732) (lf 12684927125) (lf 12684927125)) (node (lf 122610379350227) (lf 1022431474555158548) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391803) (lf 7674692289463813898254) (lf 3391803) (lf 3391803))) (node (node (lf 33537050976269) (lf 1026915279751708700) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 95665968250926) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 1022421580829409328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 1044956069761974292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 86870479077406) (lf 122056528560160) (lf 1335443)) (node (lf 2751782949) (lf 8456634396) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 8486529196882861523002) (lf 130306155323589) (lf 130306155323589)) (node (lf 13651122103079349665842) (lf 6493893502061884063756) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000834017446539126980612) (lf 8926265398) (lf 7674701309857208188966) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 981871588641816606) (lf 61026184060943) (lf 61026184060943)) (node (lf 972894631594852500) (lf 1035953267077333092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178773) (lf 8560172032700990390284) (lf 3178773) (lf 3178773))) (node (node (lf 30238650343447) (lf 1035947767908483077) (lf 7969930293024530235454) (lf 30238650343447)) (node (lf 1405154423445192728) (lf 95662746550318) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967062742) (lf 124809334931478) (lf 14967062742) (lf 14967062742)) (node (lf 3211591) (lf 1044956069359321102) (lf 3211591) (lf 3211591))) (node (node (lf 105014166282391) (lf 112155286749212) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840311491) (lf 112157702848566) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 124808529051704) (lf 909387) (lf 909387)) (node (lf 3416479) (lf 7010510428015306260502) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 837764092583575557) (lf 990899680899006496) (lf 319495)) (node (lf 1044931881915957412) (lf 7895990176750040891422) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12322920481182758551566) (lf 963882478899740748) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 96217938927759) (lf 954865384644313146) (lf 999902483180912688) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 783720900679024684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 1022425976460066828) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178785) (lf 999880490666328078) (lf 3178785) (lf 3178785))) (node (node (lf 1677910037) (lf 125353252077668) (lf 122060556238916) (lf 1677910037)) (node (lf 4094124061) (lf 837765195719196718) (lf 4094124061) (lf 4094124061)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747)) (node (lf 3408215) (lf 7231862348601457147924) (lf 3408215) (lf 3408215))) (node (node (lf 53328528793617) (lf 1026922976333217820) (lf 53328528793617) (lf 53328528793617)) (node (lf 98531217821732469624815622) (lf 117655261069366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 120958896332860) (lf 1859755) (lf 1859755)) (node (lf 94560953008133) (lf 7674692293861860409366) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 79791760605869320014184452) (lf 1035922479140667399) (lf 747687701855387684) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 837756397344473118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912656949392) (lf 8456503374) (lf 114912656949392) (lf 114912656949392)) (node (lf 25502318700) (lf 7231862344203410636812) (lf 25502318700) (lf 25502318700))) (node (node (lf 5436219409) (lf 112159246368844) (lf 120958896013368) (lf 5436219409)) (node (lf 97318524526737) (lf 7896044227642150830124) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691792317210438565912) (lf 1022425976594284558) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3457325) (lf 999887087736193038) (lf 3457325) (lf 3457325))) (node (node (lf 972865490711134356) (lf 963857187447488540) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216672799) (lf 954858784957300782) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798918) (lf 124805710282790) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490145) (lf 7010609506107596963860) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 6443089948) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 7822338323837052616762) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 1022435875822960708) (lf 15906676941) (lf 15906676941)) (node (lf 116553869918213) (lf 990910675344359446) (lf 116553869918213) (lf 116553869918213))))) (node (node (node (node (lf 286739) (lf 8455946245) (lf 7010555469509138186272) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1035947767908483100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 963872581281824826) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 124809335472216) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 95665967710213) (lf 8560081975002093977638) (lf 11476770955)) (node (lf 130303739076749) (lf 86869874950174) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 1026938370301657174) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293449) (lf 7674692288364302270476) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 116557293027412) (lf 990906279847919676) (lf 14161207443)) (node (lf 103366039732372) (lf 981879284283686956) (lf 103366039732372) (lf 103366039732372)) (node (lf 14832853195) (lf 138003608666132) (lf 14832853195) (lf 14832853195)) (node (lf 3522875) (lf 7674701296663068655630) (lf 3522875) (lf 3522875))) (node (node (lf 18144022421519) (lf 95661135872028) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 963872580610506806) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960214593576) (lf 1022435874480783408) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457393) (lf 720658407509721110) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 1035914782559158279) (lf 990895282852429856) (lf 1089541)) (node (lf 3288670245) (lf 7527046288075924013086) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629957) (lf 1035930177333149754) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023603) (lf 990869992742436876) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 8926396470) (lf 999913477626265638) (lf 112711552868493)) (node (lf 91277957880799342247591950) (lf 8486529181489698734110) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48934106488855) (lf 1022395190134030348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 7969930265536739541004) (lf 3293461) (lf 3293461))) (node (node (lf 47832447049751) (lf 125353251864672) (lf 990910678028714046) (lf 47832447049751)) (node (lf 1414164371881812018) (lf 95663954509870) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 14967029918) (lf 1044959918186889238) (lf 14967029918) (lf 14967029918)) (node (lf 3391821) (lf 6936651393026784149524) (lf 3391821) (lf 3391821))) (node (node (lf 12819095703) (lf 119852807667740) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 6443089974) (lf 125908377215173) (lf 125908377215173)) (node (lf 614443) (lf 15235530808) (lf 614443) (lf 614443)) (node (lf 3539325) (lf 990883187553255446) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 918828887084204039) (lf 7969885240535582031904) (lf 1368199)) (node (lf 3154468899) (lf 8486285987109820284958) (lf 3154468899) (lf 3154468899)) (node (lf 53331750412365) (lf 112158642536524) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 7674521151578461880332) (lf 7986798647) (lf 7986798647))) (node (node (lf 783705509597364358) (lf 1026922978548154426) (lf 8560172052492199690288) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 94563234922540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 124809469067276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326241) (lf 7305586271203111387150) (lf 3326241) (lf 3326241))) (node (node (lf 2214797333) (lf 126452293746693) (lf 990910679236673616) (lf 2214797333)) (node (lf 12685107373) (lf 7896125293534955274286) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 138003608764448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277145) (lf 7674593213570546450452) (lf 3277145) (lf 3277145))) (node (node (lf 87046200935750735069642768) (lf 112155421147164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 963880284776317062) (lf 119855223881782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023323630321834) (lf 1044938474623098940) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 95666437472284) (lf 7674701301061115166742) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1646727) (lf 94566926499884) (lf 120957285367844) (lf 1646727)) (node (lf 26941055082509) (lf 837756398552432670) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8456634446) (lf 1728595) (lf 1728595)) (node (lf 208914994790460) (lf 6936723446222775697420) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14026940559) (lf 112159112429644) (lf 120959030247480) (lf 14026940559)) (node (lf 11879686289) (lf 837764096207568940) (lf 11879686289) (lf 11879686289)) (node (lf 14564384981) (lf 138003474399246) (lf 14564384981) (lf 14564384981)) (node (lf 3211569) (lf 990883187016384526) (lf 3211569) (lf 3211569))) (node (node (lf 14698143883) (lf 1035914782559158300) (lf 14698143883) (lf 14698143883)) (node (lf 12819325087) (lf 963865984212058158) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 1022421580158320678) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457381) (lf 8560136008302017871892) (lf 3457381) (lf 3457381))) (node (node (lf 10773096719422698307588) (lf 8456355868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 8486421110491804434490) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 138003609059396) (lf 1957999) (lf 1957999)) (node (lf 117653515763717) (lf 1044957169407819798) (lf 117653515763717) (lf 117653515763717))))) (node (node (node (node (lf 1335429) (lf 783713199668314117) (lf 990888685782564896) (lf 1335429)) (node (lf 127005338443943) (lf 126450683084828) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921869) (lf 981886979791339578) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 15235530972) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 102263507337270) (lf 120957419585574) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 954849989938020382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785941) (lf 1026940569324912730) (lf 121510330785941) (lf 121510330785941)) (node (lf 3244301) (lf 7231979437793722482700) (lf 3244301) (lf 3244301))) (node (node (lf 10182728842672787832836) (lf 116557159055444) (lf 122060556173372) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 94566456492076) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 124804636540950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 999906878945787918) (lf 3350935) (lf 3350935))) (node (node (lf 1288063580436160534) (lf 954858784151683100) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 46734412161093) (lf 1035930175722176566) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 138003608895536) (lf 15638241481) (lf 15638241481)) (node (lf 3391859) (lf 7969714098252183502870) (lf 3391859) (lf 3391859)))) (node (node (node (lf 565253) (lf 86870479208478) (lf 7305766425083811184672) (lf 565253)) (node (lf 7046832169) (lf 774706003769131038) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 112158642389068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 918828891447050372) (lf 8926511158) (lf 936845484885475376) (lf 918828891447050372)) (node (lf 105015240155303) (lf 86869875228702) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110882003) (lf 1022407284762116108) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227927) (lf 990910674673270796) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279848181766) (lf 7516979207) (lf 1044956072580546622) (lf 84023517546408279848181766)) (node (lf 12819341499) (lf 95665967775790) (lf 12819341499) (lf 12819341499)) (node (lf 193520556703776) (lf 124805307629600) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440975) (lf 6493974571253223391252) (lf 3440975) (lf 3440975))) (node (node (lf 14966841503) (lf 7516635164) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 981901273039798326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056429) (lf 1022421581634715708) (lf 2056429) (lf 2056429)) (node (lf 3441023) (lf 990888685111476246) (lf 3441023) (lf 3441023)))) (node (node (node (lf 204807) (lf 981879285692973100) (lf 990906277968871456) (lf 204807)) (node (lf 11611234467) (lf 86866653528094) (lf 11611234467) (lf 11611234467)) (node (lf 53331750395977) (lf 116555749425230) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 6493974566855176880140) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731791) (lf 102263507779642) (lf 8560226095687728234544) (lf 2214731791)) (node (lf 62125695688721) (lf 94564442882092) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 1022405085873045518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260709) (lf 6125039686479826386958) (lf 3260709) (lf 3260709))) (node (node (lf 5972959257) (lf 9060728944) (lf 1044956073788506192) (lf 5972959257)) (node (lf 34638576148527) (lf 954858784151945262) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 124805576065060) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 7674638249566820237332) (lf 3391835) (lf 3391835))) (node (node (lf 10625756950164750401552) (lf 112156629106716) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035945575395639430) (lf 8456503350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194637) (lf 1022431477373730878) (lf 7584194637) (lf 7584194637)) (node (lf 8925921308) (lf 990899680227917846) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 1646725) (lf 837765197128482862) (lf 7969876235535350530084) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 837756400565698590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 1026937269984690260) (lf 14430150867) (lf 14430150867)) (node (lf 210015244697662) (lf 7010555458514021908492) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 11879587985) (lf 117656804573262) (lf 120960238354488) (lf 11879587985)) (node (lf 1532083) (lf 1026915279751987244) (lf 1532083) (lf 1532083)) (node (lf 14564368585) (lf 1022405086275698708) (lf 14564368585) (lf 14564368585)) (node (lf 3424567) (lf 7674638246268285353998) (lf 3424567) (lf 3424567))) (node (node (lf 102265185779850) (lf 94561624227868) (lf 102265185779850) (lf 102265185779850)) (node (lf 12819341473) (lf 1026916379263762478) (lf 12819341473) (lf 12819341473)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178857) (lf 8560145015501272629268) (lf 3178857) (lf 3178857))) (node (node (lf 11342749859) (lf 1026937269984591900) (lf 11342749859) (lf 11342749859)) (node (lf 14027399365) (lf 963872580610670650) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 124809335324742) (lf 7584210991) (lf 7584210991)) (node (lf 8926265372) (lf 7674584212968361459744) (lf 8926265372) (lf 8926265372)))))) (node (node (node (node (node (lf 155653) (lf 125351036682247) (lf 7010510433512864399392) (lf 155653)) (node (lf 125905692598437) (lf 117654187327516) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143177) (lf 102263037739066) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 120960238510160) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646745) (lf 954858787574546478) (lf 122060555976740) (lf 1646745)) (node (lf 103915728511141) (lf 918821192918990878) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 116556689178708) (lf 14430134467) (lf 14430134467)) (node (lf 3416479) (lf 999895883695128588) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 8926396494) (lf 14899970104) (lf 1543675923)) (node (lf 12685041829) (lf 8412670155297269645356) (lf 12685041829) (lf 12685041829)) (node (lf 23220412498) (lf 1022420479438716948) (lf 23220412498) (lf 23220412498)) (node (lf 3309881) (lf 120955808972814) (lf 3309881) (lf 3309881))) (node (node (lf 18143888187405) (lf 963864884028997660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548449) (lf 1026916381008625710) (lf 1548449) (lf 1548449)) (node (lf 62129454243941) (lf 124806381371440) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 999913476418306068) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 963857187447488517) (lf 936836688792453152) (lf 1204363)) (node (lf 1035923583082487942) (lf 125352782102556) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 1035930175722487866) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 138004280361064) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 9060335670) (lf 990895283255083046) (lf 42334217805837)) (node (lf 34637904994343) (lf 963857190132301854) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330671253) (lf 126452293746784) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 8560145011103226118156) (lf 3244303) (lf 3244303))) (node (node (lf 14295441557) (lf 117656804786262) (lf 999906882167013438) (lf 14295441557)) (node (lf 93696104730988573316399126) (lf 94566456623148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510666338508) (lf 1022425977131155478) (lf 121510666338508) (lf 121510666338508)) (node (lf 3293509) (lf 990910674807488526) (lf 3293509) (lf 3293509))) (node (node (lf 12819112095) (lf 95665028186140) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 963882476215304246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893003) (lf 124807320944696) (lf 893003) (lf 893003)) (node (lf 3219847) (lf 999889287296352278) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 783720902222528556) (lf 8560145022098342395936) (lf 1105927)) (node (lf 11879653541) (lf 783713200205316126) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139655) (lf 8043744298613848326220) (lf 44535523139655) (lf 44535523139655)) (node (lf 958549) (lf 990873291277369356) (lf 958549) (lf 958549))) (node (node (lf 81605370651179753903570950) (lf 102259816349703) (lf 7674692308155511570480) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 8043564137036567134252) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 1022420478901846028) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490077) (lf 6936642382528994508814) (lf 3490077) (lf 3490077))) (node (node (lf 963857191877664902) (lf 125353251962980) (lf 990906280384790596) (lf 963857191877664902)) (node (lf 1548349) (lf 837765194645454894) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195)) (node (lf 3424597) (lf 990879888884105236) (lf 3424597) (lf 3424597))) (node (node (lf 18144022470681) (lf 963872580610506780) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630687883331) (lf 117654187327542) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958091) (lf 936852083230507068) (lf 1958091) (lf 1958091)) (node (lf 86863432089605) (lf 120956345843734) (lf 86863432089605) (lf 86863432089605)))) (node (node (node (lf 598033) (lf 1026915282100977708) (lf 122060555943968) (lf 598033)) (node (lf 11745452171) (lf 1026907583170396190) (lf 11745452171) (lf 11745452171)) (node (lf 101553901283135817486237712) (lf 117655261069390) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510681304) (lf 990879888347234316) (lf 16510681304) (lf 16510681304))) (node (node (lf 5435957261) (lf 102263037575175) (lf 855787287454646328) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 7527109346167288709164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348761) (lf 846754801915494414) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260711) (lf 7674566188674247294990) (lf 3260711) (lf 3260711))) (node (node (lf 10805780629) (lf 918821190502694940) (lf 127558248792168) (lf 10805780629)) (node (lf 69823216705567) (lf 95665967972398) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062975421309026468) (lf 124809469263908) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375457) (lf 972858889278521364) (lf 3375457) (lf 3375457))) (node (node (lf 2617548835) (lf 116553870327836) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 126452293746742) (lf 7047028807) (lf 7047028807)) (node (lf 893005) (lf 1044959920871243838) (lf 893005) (lf 893005)) (node (lf 5234720773) (lf 990906277297782806) (lf 5234720773) (lf 5234720773))))) (node (node (node (node (lf 548871) (lf 8926396444) (lf 8560036935707285307424) (lf 548871)) (node (lf 1368103) (lf 117656200593436) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8486457139288823463994) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913457) (lf 124809469624400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1006739467) (lf 1035923578652311557) (lf 7010555472807673069606) (lf 1006739467)) (node (lf 130304812916909) (lf 86867861684254) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 1035945568885276758) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 972854491232010252) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 8926511182) (lf 999903583497863228) (lf 14161191059)) (node (lf 12617924772) (lf 963864885774172204) (lf 12617924772) (lf 12617924772)) (node (lf 14967087323) (lf 1022435872601735188) (lf 14967087323) (lf 14967087323)) (node (lf 3440955) (lf 7969840194643703595022) (lf 3440955) (lf 3440955))) (node (node (lf 1279055281669775380) (lf 1035922479140667420) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 4765294659) (lf 918836583665713206) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 1022424879364341808) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375473) (lf 1044957169273602068) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597587) (lf 1026907583170199557) (lf 1044923081459957792) (lf 1597587)) (node (lf 3288670247) (lf 6420241643651337650206) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 1026922977138868282) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 7010402336126691033100) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098436) (lf 9060483126) (lf 990896382766727206) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 1026907583170740254) (lf 34637770711055) (lf 34637770711055)) (node (lf 990909030104334484) (lf 125352782200932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195157) (lf 7674737324360576057356) (lf 3195157) (lf 3195157))) (node (node (lf 47830836387863) (lf 119855693824090) (lf 990906279982137406) (lf 47830836387863)) (node (lf 171527639466008) (lf 954858784151748654) (lf 171527639466008) (lf 171527639466008)) (node (lf 122610177982622) (lf 138003474464790) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293511) (lf 1044957168870948878) (lf 3293511) (lf 3293511))) (node (node (lf 122606352326807) (lf 5234933788) (lf 122606352326807) (lf 122606352326807)) (node (lf 125908377182403) (lf 112158642372662) (lf 125908377182403) (lf 125908377182403)) (node (lf 909355) (lf 124809065988152) (lf 909355) (lf 909355)) (node (lf 3441021) (lf 7305658333195195957270) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 837764097616855084) (lf 999906880153747488) (lf 581639)) (node (lf 1400875) (lf 8043564129339985739806) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758518798) (lf 981896876469731404) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523800663) (lf 6124994649384040972300) (lf 8523800663) (lf 8523800663))) (node (node (lf 96217938911371) (lf 963872583899070522) (lf 990896383437815856) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 783720901618548780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631495) (lf 1022431474018287628) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 6124994650483552600078) (lf 3211553) (lf 3211553))) (node (node (lf 2214797335) (lf 125353386295396) (lf 999913479773749318) (lf 2214797335)) (node (lf 4094009373) (lf 837765196658720814) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 124809335013408) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 7674584206371291693076) (lf 3424599) (lf 3424599))) (node (node (lf 53328528777241) (lf 1035930175722176540) (lf 53328528777241) (lf 53328528777241)) (node (lf 118210990497987) (lf 117656200593462) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056395) (lf 124809335242812) (lf 2056395) (lf 2056395)) (node (lf 94560953008135) (lf 7969840199041750106134) (lf 94560953008135) (lf 94560953008135)))) (node (node (node (lf 1187975) (lf 94566926385196) (lf 990888686051000356) (lf 1187975)) (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 14027423888) (lf 125351842578510) (lf 14027423888) (lf 14027423888)) (node (lf 208914994790460) (lf 7305649320498383061004) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 122058407641144) (lf 9731956877)) (node (lf 11879702697) (lf 837764095133827116) (lf 11879702697) (lf 11879702697)) (node (lf 12691760790363645214744) (lf 1022431474152505358) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522861) (lf 6936723447322287325198) (lf 3522861) (lf 3522861))) (node (node (lf 12550660243) (lf 981871586225405980) (lf 12550660243) (lf 12550660243)) (node (lf 69823216607263) (lf 8412670156396781273134) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798886) (lf 846767996055027750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 7674692292762348781588) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 125351037091868) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 7896125300132025040954) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 124809335308356) (lf 15906676909) (lf 15906676909)) (node (lf 116557158711324) (lf 999917874599100438) (lf 116557158711324) (lf 116557158711324))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926511132) (lf 7305703374689027883040) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 119854284357660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 8486466146488078221370) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 124809469689944) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624254603) (lf 95666438127662) (lf 846767993437749286) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 8043735266125826129950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237843) (lf 117656200806486) (lf 121510599237843) (lf 121510599237843)) (node (lf 3326217) (lf 990895281510252556) (lf 3326217) (lf 3326217))) (node (node (lf 1466515) (lf 1026937272199315540) (lf 999913479102660668) (lf 1466515)) (node (lf 12617810068) (lf 1026915279752134700) (lf 12617810068) (lf 12617810068)) (node (lf 122610245066955) (lf 1044959918052671508) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195197) (lf 990896381156114446) (lf 3195197) (lf 3195197))) (node (node (lf 34636831121431) (lf 837765192095219740) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161600707) (lf 981886979388424246) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 124809335144496) (lf 15638257893) (lf 15638257893)) (node (lf 3482023) (lf 6936696430122569564182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 1035914784774340638) (lf 999902482107170848) (lf 106501)) (node (lf 3825541157) (lf 774706002561171486) (lf 3825541157) (lf 3825541157)) (node (lf 121509793800333) (lf 102263038017594) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 999877191997177868) (lf 2056419) (lf 2056419))) (node (node (lf 774698310208405636) (lf 7516635143) (lf 122060555993126) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 1026907583976079390) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104419557713788998) (lf 1022398488668962828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326229) (lf 990906276626694156) (lf 3326229) (lf 3326229))) (node (node (lf 84022336846697872777953286) (lf 126450683084805) (lf 999917877283455038) (lf 84022336846697872777953286)) (node (lf 1414164371881812010) (lf 1026916379263418414) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 53332287299617) (lf 1022407286104293408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 7674521155976508391444) (lf 3457357) (lf 3457357))) (node (node (lf 14966579351) (lf 6442893340) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 125351037091894) (lf 125908377247941) (lf 125908377247941)) (node (lf 13355938164704931299370) (lf 16846143544) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3359103) (lf 999890386807996438) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 94567060324396) (lf 990900780410650656) (lf 1630343)) (node (lf 3959808043) (lf 783713204097630238) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 1035940071998275660) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 7969669056758351577100) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206178758790) (lf 1026922978682372154) (lf 7674737344151785357360) (lf 783713206178758790)) (node (lf 1450033) (lf 954857684640120876) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 138003608600588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178789) (lf 7674521152677973508110) (lf 3178789) (lf 3178789))) (node (node (lf 3825410069) (lf 126452897923174) (lf 999917878491414608) (lf 3825410069)) (node (lf 12685107373) (lf 918829987938271278) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293529) (lf 792714902036152340) (lf 3293529) (lf 3293529))) (node (node (lf 10625756950164884652056) (lf 954875276826345500) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1035937878814244998) (lf 125351037239350) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 1044959920737026108) (lf 1941613) (lf 1941613)) (node (lf 95660598853639) (lf 990896381692985366) (lf 95660598853639) (lf 95660598853639)))) (node (node (node (lf 1187973) (lf 94566456066055) (lf 7674701308757696561188) (lf 1187973)) (node (lf 33538393350157) (lf 8412553054010376405022) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 963886876006727764) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790460) (lf 7969741114352389636108) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10805715085) (lf 112157702848519) (lf 122058541875256) (lf 10805715085)) (node (lf 797232803100295312) (lf 837764097147093036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441764505) (lf 124809469083662) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244337) (lf 999890386271125518) (lf 3244337) (lf 3244337))) (node (node (lf 14698373279) (lf 86868935032860) (lf 14698373279) (lf 14698373279)) (node (lf 12819226783) (lf 981880382721572910) (lf 12819226783) (lf 12819226783)) (node (lf 135805324288167) (lf 1022424878693253158) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408231) (lf 7674701299961603538964) (lf 3408231) (lf 3408231))) (node (node (lf 88255274378863047984037892) (lf 963886874261880860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 918836586081779770) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 1044959921273897028) (lf 7584211047) (lf 7584211047)) (node (lf 117653515763719) (lf 6493992592248802672672) (lf 117653515763719) (lf 117653515763719))))) (node (node (node (node (lf 1597573) (lf 86865042718727) (lf 999895885037305888) (lf 1597573)) (node (lf 127005338427555) (lf 7516979228) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 8486484160886587736122) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 16846143708) (lf 958547) (lf 958547))) (node (node (lf 1400971) (lf 102263641554998) (lf 1044926379994841126) (lf 1400971)) (node (lf 8707709974640019669132) (lf 954849990877544478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 119855224062042) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 7674701295563557027852) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 117656670437462) (lf 1044956072446328892) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 1026915280557473836) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733455565) (lf 846759199962005526) (lf 121510733455565) (lf 121510733455565)) (node (lf 3547567) (lf 990900779202691086) (lf 3547567) (lf 3547567))) (node (node (lf 1288063580436160526) (lf 963865983540641820) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 55531042054213) (lf 102262098051126) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241449) (lf 1044959919931719728) (lf 15638241449) (lf 15638241449)) (node (lf 3424627) (lf 990879889018322966) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155205) (lf 86869874556933) (lf 7674701306558673305632) (lf 1155205)) (node (lf 7046897705) (lf 8412490003615593103390) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 8412670172889455689804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 666609714423037964) (lf 1859763) (lf 1859763))) (node (node (lf 918828891648401540) (lf 8456159239) (lf 120958090674224) (lf 918828891648401540)) (node (lf 97318524477583) (lf 783720896786710572) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748167) (lf 1022408384273760268) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 999917873928011788) (lf 3277079) (lf 3277079))) (node (node (lf 118208171548823) (lf 9060614240) (lf 1044957172092174398) (lf 118208171548823)) (node (lf 12685107379) (lf 7527109347266800336942) (lf 12685107379) (lf 12685107379)) (node (lf 827491) (lf 846764697520144416) (lf 827491) (lf 827491)) (node (lf 3457359) (lf 720657307998093332) (lf 3457359) (lf 3457359))) (node (node (lf 122606218043535) (lf 8456159260) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 116554675683382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941707) (lf 882808887701962812) (lf 1941707) (lf 1941707)) (node (lf 3473791) (lf 999895884366217238) (lf 3473791) (lf 3473791)))) (node (node (node (lf 335879) (lf 94566926254124) (lf 999913477223612448) (lf 335879)) (node (lf 12550774955) (lf 954849988058726430) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192781) (lf 116556688949326) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023657) (lf 720652909951582220) (lf 2023657) (lf 2023657))) (node (node (lf 3288473615) (lf 102262098051079) (lf 990910677089189936) (lf 3288473615)) (node (lf 62125695672361) (lf 1026915279751790636) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1022407284896333838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 6493974567954688507918) (lf 3309861) (lf 3309861))) (node (node (lf 5973155865) (lf 774706000279355420) (lf 1044957173300133968) (lf 5973155865)) (node (lf 34638576148511) (lf 95663954706478) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307497435301) (lf 846766896543399972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473755) (lf 990888684977258516) (lf 3473755) (lf 3473755))) (node (node (lf 10805829785) (lf 1026932871938015260) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 1035953265466703926) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 1022435875420307518) (lf 7584194605) (lf 7584194605)) (node (lf 9060139036) (lf 999906879482658838) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1253521) (lf 837765197262700590) (lf 990899681167441956) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 918821190637289502) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 116555749523540) (lf 14698586323) (lf 14698586323)) (node (lf 210015244632126) (lf 7231916387398939181068) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14027071633) (lf 9060483150) (lf 122059749982264) (lf 14027071633)) (node (lf 1466531) (lf 1035922479140945964) (lf 1466531) (lf 1466531)) (node (lf 14564368537) (lf 1022407285298987028) (lf 14564368537) (lf 14564368537)) (node (lf 3178809) (lf 7969786151448175050766) (lf 3178809) (lf 3178809))) (node (node (lf 119857371824266) (lf 837764092583575580) (lf 119857371824266) (lf 119857371824266)) (node (lf 1564861) (lf 1035923578652721198) (lf 1564861) (lf 1564861)) (node (lf 9076870068535266394278) (lf 124809335062566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211625) (lf 7674728321559367811092) (lf 3211625) (lf 3211625))) (node (node (lf 11611185315) (lf 1035944469373550620) (lf 11611185315) (lf 11611185315)) (node (lf 14564270277) (lf 102261024473146) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 124809469542470) (lf 8523735143) (lf 8523735143)) (node (lf 6442680327) (lf 990882088712699936) (lf 6442680327) (lf 6442680327)))))) (node (node (node (node (node (lf 90119) (lf 125353386082332) (lf 7674593220167616217120) (lf 90119)) (node (lf 15369314469) (lf 1026938369496236060) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 124809335406672) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646761) (lf 963865986695086126) (lf 1044956070835716132) (lf 1646761)) (node (lf 97318390243469) (lf 918821193858514974) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 981902372954128470) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 846753699786588172) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 7516831751) (lf 127558113624120) (lf 10134659219)) (node (lf 12685041813) (lf 954857686519414828) (lf 12685041813) (lf 12685041813)) (node (lf 23220412490) (lf 1022424877485293588) (lf 23220412490) (lf 23220412490)) (node (lf 3326265) (lf 122055320600590) (lf 3326265) (lf 3326265))) (node (node (lf 33537319477269) (lf 981879282806915100) (lf 33537319477269) (lf 33537319477269)) (node (lf 1450145) (lf 1035923579323858990) (lf 1450145) (lf 1450145)) (node (lf 57731273498697) (lf 846773493613166640) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 999917874464882708) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 963857187447488519) (lf 972865486348288032) (lf 1335435)) (node (lf 1035923583015338118) (lf 126451354222620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 102262098362426) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 5460875833932270125068) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 116557158711350) (lf 999902482509824038) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 8412697169198452523038) (lf 26941189316623) (lf 26941189316623)) (node (lf 990910679573217476) (lf 8456634464) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260687) (lf 7674728317161321299980) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 117656670683222) (lf 990900782423916606) (lf 954846693886673028)) (node (lf 1405154423445192728) (lf 837765192095285294) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832795852) (lf 1022431474689376278) (lf 14832795852) (lf 14832795852)) (node (lf 3342661) (lf 999917874062229518) (lf 3342661) (lf 3342661))) (node (node (lf 14966595743) (lf 95665967710236) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943860034904068) (lf 112156629106742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 892971) (lf 124807723647032) (lf 892971) (lf 892971)) (node (lf 3375485) (lf 747680005273993238) (lf 3375485) (lf 3375485)))) (node (node (node (lf 122887) (lf 94561624227845) (lf 7305793446681575456800) (lf 122887)) (node (lf 15637749925) (lf 6862972508620426952734) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 8412679180088710447180) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564565) (lf 999880490532110348) (lf 7852564565) (lf 7852564565))) (node (node (lf 81605370723237347941498886) (lf 102263641718842) (lf 7969840213335401267248) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 783720899605282860) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1022421578413490188) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490079) (lf 7674512145478718750734) (lf 3490079) (lf 3490079))) (node (node (lf 963857191810515078) (lf 125351842578439) (lf 8560226106682844512324) (lf 963857191810515078)) (node (lf 33539064438813) (lf 8412553062806469427246) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579)) (node (lf 3490133) (lf 999887088138846228) (lf 3490133) (lf 3490133))) (node (node (lf 18144022470673) (lf 981886979388424220) (lf 18144022470673) (lf 18144022470673)) (node (lf 56630687948871) (lf 1026938369496236086) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 972880880249536572) (lf 1958059) (lf 1958059)) (node (lf 86863432089607) (lf 122055857471510) (lf 86863432089607) (lf 86863432089607)))) (node (node (node (lf 598041) (lf 1035922479140667397) (lf 1044956070567280672) (lf 598041)) (node (lf 12550758563) (lf 86868935229470) (lf 12550758563) (lf 12550758563)) (node (lf 14027423944) (lf 117656200593486) (lf 14027423944) (lf 14027423944)) (node (lf 2056411) (lf 999887087601975308) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 102263642112058) (lf 936852081955274808) (lf 3288604689)) (node (lf 97318524526761) (lf 837764093925867564) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438565960) (lf 1022421578547707918) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309863) (lf 7969714093854136991758) (lf 3309863) (lf 3309863))) (node (node (lf 14563877013) (lf 86866653331484) (lf 14563877013) (lf 14563877013)) (node (lf 34638307647519) (lf 7896161322331974303790) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 1044959919126413348) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 122055723253780) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 117653516173340) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 8456634422) (lf 5436416069) (lf 5436416069)) (node (lf 892973) (lf 1022425980218163268) (lf 892973) (lf 892973)) (node (lf 5234720775) (lf 999913476552523798) (lf 5234720775) (lf 5234720775))))) (node (node (node (node (lf 155659) (lf 7516422151) (lf 792721499105919008) (lf 155659)) (node (lf 30239724216359) (lf 119853210615836) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980291) (lf 954865383100809274) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 138003609157712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 95666438012974) (lf 990888686185218086) (lf 9597722763)) (node (lf 130304007577741) (lf 1026907583170592798) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 117655261151318) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 122055186382860) (lf 3227913) (lf 3227913))) (node (node (lf 1237139) (lf 8456355847) (lf 990899682778054716) (lf 1237139)) (node (lf 12617924756) (lf 981879283209945132) (lf 12617924756) (lf 12617924756)) (node (lf 121510733439179) (lf 124809334915092) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473723) (lf 990895281644470286) (lf 3473723) (lf 3473723))) (node (node (lf 1279055281468375052) (lf 94565516541980) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13356277955) (lf 102259816349750) (lf 13356277955) (lf 13356277955)) (node (lf 13282128667113555558440) (lf 1022425978875985968) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408241) (lf 6125039690877872898070) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 1026907585519583262) (lf 7010609512704666730528) (lf 1597603)) (node (lf 3825541159) (lf 774706000950558750) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 1026922978078392378) (lf 130306960662733) (lf 130306960662733)) (node (lf 2023651) (lf 7674485122781442850828) (lf 2023651) (lf 2023651))) (node (node (lf 95117487743115) (lf 125353251864630) (lf 999903582021468198) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 86868935573534) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990910679573102740) (lf 126452293828710) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227925) (lf 7969885229540465754124) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 119855828041818) (lf 999913479236878398) (lf 47832447000599)) (node (lf 1531963) (lf 963865983540707374) (lf 1531963) (lf 1531963)) (node (lf 122610177982622) (lf 124809469149206) (lf 122610177982622) (lf 122610177982622)) (node (lf 3342663) (lf 5903633724897170210836) (lf 3342663) (lf 3342663))) (node (node (lf 122606352326799) (lf 116553870131228) (lf 122606352326799) (lf 122606352326799)) (node (lf 117111747322053) (lf 117653516173366) (lf 117111747322053) (lf 117111747322053)) (node (lf 811083) (lf 15235514424) (lf 811083) (lf 811083)) (node (lf 3473789) (lf 7674593214670058078230) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1171591) (lf 837764097751072812) (lf 8560172043696106668064) (lf 1171591)) (node (lf 3154485291) (lf 783713203023888414) (lf 3154485291) (lf 3154485291)) (node (lf 12322920480632667160590) (lf 1035940071327137868) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800631) (lf 6936651388628737638412) (lf 8523800631) (lf 8523800631))) (node (node (lf 6420178585566483398790) (lf 102263507648570) (lf 999903582692556848) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 837764092583657516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653068487) (lf 1022435872064864268) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 6493929531958414721038) (lf 3244321) (lf 3244321))) (node (node (lf 3825410071) (lf 126451354222597) (lf 999917877820325958) (lf 3825410071)) (node (lf 1423171021246398492) (lf 918829986730311726) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 57731139018789) (lf 138003474546720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211609) (lf 990882087907393556) (lf 3211609) (lf 3211609))) (node (node (lf 53328528777233) (lf 102262098051100) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023060679) (lf 1026940568519524406) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056363) (lf 122058407960636) (lf 2056363) (lf 2056363)) (node (lf 94567060045852) (lf 990895282181341206) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 1253511) (lf 94565516541959) (lf 8560081973902582349860) (lf 1253511)) (node (lf 26941055131661) (lf 7896044219945569435678) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027391120) (lf 126451354222670) (lf 14027391120) (lf 14027391120)) (node (lf 25502318652) (lf 7674584201973245181964) (lf 25502318652) (lf 25502318652))) (node (node (lf 10805715087) (lf 1026932874152804428) (lf 1044938474622779448) (lf 10805715087)) (node (lf 11879702673) (lf 8412553061706957799468) (lf 11879702673) (lf 11879702673)) (node (lf 12691792317210438467608) (lf 1022435872199081998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3457327) (lf 7674593210272011567118) (lf 3457327) (lf 3457327))) (node (node (lf 14698143891) (lf 86867861291036) (lf 14698143891) (lf 14698143891)) (node (lf 11732696719070832541726) (lf 954858786031042606) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 108203214782563297027211302) (lf 1022420480646676518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391845) (lf 990895282047123476) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 126450682937372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 918836585008037946) (lf 7047094345) (lf 7047094345)) (node (lf 15906480301) (lf 138003474841668) (lf 15906480301) (lf 15906480301)) (node (lf 116553869918215) (lf 122060555862038) (lf 116553869918215) (lf 116553869918215))))) (node (node (node (node (lf 1138821) (lf 8455946247) (lf 7674638256163890004000) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 119855223881756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 963872582355566650) (lf 14698504331) (lf 14698504331)) (node (lf 13577312604388730732592) (lf 138003609223256) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171595) (lf 95665967710215) (lf 855775192826708006) (lf 1171595)) (node (lf 8707709976289488486564) (lf 954849988864278558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 119854284406874) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 999902480764993548) (lf 3178765) (lf 3178765))) (node (node (lf 1728659) (lf 1035944469373550597) (lf 990910677894496316) (lf 1728659)) (node (lf 34638441930791) (lf 1035922479141093420) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070931) (lf 1022405086409916438) (lf 14967070931) (lf 14967070931)) (node (lf 3309885) (lf 999903580410855438) (lf 3309885) (lf 3309885))) (node (node (lf 34636831121423) (lf 918829986595848220) (lf 34636831121423) (lf 34636831121423)) (node (lf 8338874188302428700867) (lf 102261024309302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 138003474677808) (lf 15638257865) (lf 15638257865)) (node (lf 3506545) (lf 7010483406417541988374) (lf 3506545) (lf 3506545)))) (node (node (node (lf 172037) (lf 86868935032837) (lf 8560136014899087638560) (lf 172037)) (node (lf 7046766629) (lf 7822194193255813709854) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 963882476215320652) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 918813498284261508) (lf 9060614198) (lf 846773490995888176) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 1026907584915603486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419557713788950) (lf 1022399588180606988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162391) (lf 999913475881435148) (lf 3162391) (lf 3162391))) (node (node (lf 84023517438318590189256710) (lf 7516979205) (lf 8560262132181328658494) (lf 84023517438318590189256710)) (node (lf 1414163272303001642) (lf 1035923578652377134) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 193520556769360) (lf 1022408385615937568) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359055) (lf 990874391325884436) (lf 3359055) (lf 3359055))) (node (node (lf 12819095695) (lf 125351036895260) (lf 12819095695) (lf 12819095695)) (node (lf 7822338331541218279556) (lf 7516831798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958125) (lf 127558583386168) (lf 1958125) (lf 1958125)) (node (lf 3383707) (lf 8560036930209727168534) (lf 3383707) (lf 3383707)))) (node (node (node (lf 57349) (lf 954857687928700972) (lf 999907979665391648) (lf 57349)) (node (lf 3154468875) (lf 783713205037154334) (lf 3154468875) (lf 3154468875)) (node (lf 62127843434569) (lf 112158642667596) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023655) (lf 990874390789013516) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 1035930175722176517) (lf 990906279042613296) (lf 1187857)) (node (lf 62125695688749) (lf 963864884029079596) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 1044959917515800588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 990874390923231246) (lf 3195173) (lf 3195173))) (node (node (lf 5972893717) (lf 8926511216) (lf 8560262142076933308496) (lf 5972893717)) (node (lf 1548461) (lf 8412634127599762243630) (lf 1548461) (lf 1548461)) (node (lf 130307766132933) (lf 1022408385884373028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342681) (lf 6936768486617095995412) (lf 3342681) (lf 3342681))) (node (node (lf 10625756950164884652048) (lf 963882476215304220) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466154191170060422) (lf 126450683084854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 1022424880303865918) (lf 7584194661) (lf 7584194661)) (node (lf 95666571690012) (lf 999903580947726358) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1253509) (lf 95666437537838) (lf 990896382632509476) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 8486340030305348829214) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 981901274516242516) (lf 6107603027) (lf 6107603027)) (node (lf 210015244697710) (lf 792710503989641228) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879456909) (lf 112159112544332) (lf 936856480001851448) (lf 11879456909)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 138003608616974) (lf 14564384969) (lf 14564384969)) (node (lf 3260721) (lf 6936768483318561112078) (lf 3260721) (lf 3260721))) (node (node (lf 14698373267) (lf 86869874556956) (lf 14698373267) (lf 14698373267)) (node (lf 105015911243935) (lf 8412697177994545545262) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 990896381558767636) (lf 3424615) (lf 3424615))) (node (node (lf 10773348921001831055364) (lf 981901273039798300) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 918836587021303866) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1022431477910601798) (lf 8523751535) (lf 8523751535)) (node (lf 117656804573212) (lf 7010501426313609642016) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1138823) (lf 918821194462494750) (lf 8560081971703559094304) (lf 1138823)) (node (lf 783718705347707014) (lf 8456503324) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 981886980865081402) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 127558584336488) (lf 958515) (lf 958515))) (node (node (lf 1663115) (lf 112159112134710) (lf 7010609516003201613862) (lf 1663115)) (node (lf 8707709976289488437388) (lf 8043744273325080887326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237829) (lf 1035953265466703968) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 7969849200743446724620) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 117656804655190) (lf 1044957171957956668) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 1026915281496997932) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510666338508) (lf 1022420479572934678) (lf 121510666338508) (lf 121510666338508)) (node (lf 3178821) (lf 999907978457432078) (lf 3178821) (lf 3178821))) (node (node (lf 1288063580368977934) (lf 981880382318559260) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 55531042086981) (lf 102263037575222) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 103360737280056) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3252619) (lf 999887088273063958) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 86869874556935) (lf 7969849211738563002400) (lf 1220741)) (node (lf 11342766245) (lf 8486276979910565527582) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 8486457149184428113996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 9060728886) (lf 122057602302000) (lf 1171471)) (node (lf 105015240155279) (lf 6862972516317008347180) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748119) (lf 1022413881831981068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 122060555780108) (lf 3293463) (lf 3293463))) (node (node (lf 711652314142883974) (lf 8926511200) (lf 7674737355146901635140) (lf 711652314142883974)) (node (lf 12819325107) (lf 7822257252446690033710) (lf 12819325107) (lf 12819325107)) (node (lf 843875) (lf 1022420480244023328) (lf 843875) (lf 843875)) (node (lf 3490127) (lf 7010483405318030360596) (lf 3490127) (lf 3490127))) (node (node (lf 122608365592727) (lf 918836583665713180) (lf 122608365592727) (lf 122608365592727)) (node (lf 8412670172896167501956) (lf 1026937269984591926) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941675) (lf 1022424880169648188) (lf 1941675) (lf 1941675)) (node (lf 3506559) (lf 846759197344727062) (lf 3506559) (lf 3506559)))) (node (node (node (lf 598023) (lf 94567060471852) (lf 8560226086891635212320) (lf 598023)) (node (lf 11611234443) (lf 963857187447685150) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418129) (lf 117654187327566) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023641) (lf 7010483400919983849484) (lf 2023641) (lf 2023641))) (node (node (lf 5435957263) (lf 102263641997370) (lf 999917876343930928) (lf 5435957263)) (node (lf 62125695672337) (lf 1035922479140749356) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 6936696425724523053070) (lf 3162407) (lf 3162407))) (node (node (lf 10268893333) (lf 783713199668314140) (lf 122060556402776) (lf 10268893333)) (node (lf 69823216705591) (lf 1026916379263615022) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062977070778040516) (lf 1022424878559035428) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490139) (lf 999895884231999508) (lf 3490139) (lf 3490139))) (node (node (lf 10805829777) (lf 1035940071326973980) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 125351842578486) (lf 4899528773) (lf 4899528773)) (node (lf 893029) (lf 124809335259198) (lf 893029) (lf 893029)) (node (lf 102263507337244) (lf 990900779739562006) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1384593) (lf 918829990421299246) (lf 7969930278730879074340) (lf 1384593)) (node (lf 97318390292645) (lf 7896125284738862252062) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 116556689047636) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 7674638245168773726220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14027202705) (lf 125353386082382) (lf 1044949469739221048) (lf 14027202705)) (node (lf 1466515) (lf 94566456344620) (lf 1466515) (lf 1466515)) (node (lf 977398781112287384) (lf 1022408384810631188) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211577) (lf 990888684574605326) (lf 3211577) (lf 3211577))) (node (node (lf 119859250970770) (lf 918828887084204060) (lf 119859250970770) (lf 119859250970770)) (node (lf 1564849) (lf 95665028595758) (lf 1564849) (lf 1564849)) (node (lf 9076843046387410583718) (lf 138003474595878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3228009) (lf 999906879348441108) (lf 3228009) (lf 3228009))) (node (node (lf 125905692565667) (lf 116555749425180) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 1026922976333381690) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 138003609075782) (lf 7449927759) (lf 7449927759)) (node (lf 9060483100) (lf 6494001599448057430048) (lf 9060483100) (lf 9060483100)))))) (node (node (node (node (node (lf 155655) (lf 126450682527749) (lf 7969741125347505913888) (lf 155655)) (node (lf 15369347237) (lf 1035945568885194780) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 954865382027067450) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 138003474939984) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 1026916381478387758) (lf 792724797640802342) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 954849988058923038) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 981902374027870294) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 855760899175546892) (lf 3383707) (lf 3383707))) (node (node (lf 1220755) (lf 9060614222) (lf 127558247841848) (lf 1220755)) (node (lf 12013838485) (lf 963864884700430380) (lf 12013838485) (lf 12013838485)) (node (lf 190221619183690) (lf 1022425976996937748) (lf 190221619183690) (lf 190221619183690)) (node (lf 3359035) (lf 7010609502809062080526) (lf 3359035) (lf 3359035))) (node (node (lf 33537319477261) (lf 94564442800156) (lf 33537319477261) (lf 33537319477261)) (node (lf 104466222547104) (lf 1035923580263383086) (lf 104466222547104) (lf 104466222547104)) (node (lf 57731273498665) (lf 1022420481317765168) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 122060555845652) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 963857190736281630) (lf 120957016932384) (lf 1597579)) (node (lf 1384489) (lf 126452293746716) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 102263037886522) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 5903597691702104670220) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 117656670355510) (lf 8560136018197622521894) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 981871587702292510) (lf 34637904994319) (lf 34637904994319)) (node (lf 990910679573217428) (lf 1035953266137808996) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293455) (lf 999906878811570188) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 119855827910746) (lf 999907981678657598) (lf 1237015)) (node (lf 171527639580696) (lf 918829986595913774) (lf 171527639580696) (lf 171527639580696)) (node (lf 122610245099679) (lf 1022435872735952918) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 122060555796494) (lf 3162439) (lf 3162439))) (node (node (lf 88521357582479) (lf 102258474139676) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289283) (lf 1026932871938015286) (lf 117111747289283) (lf 117111747289283)) (node (lf 909411) (lf 124807857881144) (lf 909411) (lf 909411)) (node (lf 3391869) (lf 6936723451720333836310) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 94566925910060) (lf 7674728328156437577760) (lf 188423)) (node (lf 15637815465) (lf 7822203200455068467230) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551622) (lf 963882477960216652) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590043142) (lf 954865384510095418) (lf 990895283926171696) (lf 81605370723245044590043142)) (node (lf 7010555477762724118670) (lf 8412499018511429255212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 1022424876948422668) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522847) (lf 990873291411587086) (lf 3522847) (lf 3522847))) (node (node (lf 1253401) (lf 125353386180708) (lf 8560262135479863541828) (lf 1253401)) (node (lf 4094124077) (lf 8486340039101441851438) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 972865487086747680) (lf 1859779) (lf 1859779)) (node (lf 3359063) (lf 8560009907512451268628) (lf 3359063) (lf 3359063))) (node (node (lf 53328528793629) (lf 102261024309276) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 1035945568885194806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 1130522266342981692) (lf 1859787) (lf 1859787)) (node (lf 86870478536732) (lf 7010609507207108591638) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 598057) (lf 1035922481221517356) (lf 1044957170078908448) (lf 598057)) (node (lf 12550758539) (lf 86869874753566) (lf 12550758539) (lf 12550758539)) (node (lf 114912656949392) (lf 7516979278) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056379) (lf 8560009903114404757516) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 112155421147141) (lf 972880879511109688) (lf 5436088337)) (node (lf 11879702701) (lf 7822257251347178405932) (lf 11879702701) (lf 11879702701)) (node (lf 103971162662587912732344344) (lf 1022424877082640398) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3375405) (lf 990879888481452046) (lf 3375405) (lf 3375405))) (node (node (lf 14563942553) (lf 954849988058529820) (lf 14563942553) (lf 14563942553)) (node (lf 69823216672815) (lf 8043735274921919152174) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473761) (lf 1044916484390191124) (lf 3473761) (lf 3473761))) (node (node (lf 11476967587) (lf 119852807864348) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 918836583800078394) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005)) (node (lf 9060335644) (lf 8560226081394077073430) (lf 9060335644) (lf 9060335644))))) (node (node (node (node (lf 286731) (lf 9060614172) (lf 6936768493214165762080) (lf 286731)) (node (lf 56628540203047) (lf 1026940568519524380) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 954865384040333370) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155211) (lf 95666572230702) (lf 999895885439959078) (lf 1155211)) (node (lf 103915460010125) (lf 86868935426078) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623812) (lf 117656200675414) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260681) (lf 7010609501709550452748) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 9060728910) (lf 990900782289698876) (lf 12013723795)) (node (lf 11946721428) (lf 8412697176895033917484) (lf 11946721428) (lf 11946721428)) (node (lf 14832853203) (lf 124809469132820) (lf 14832853203) (lf 14832853203)) (node (lf 3506491) (lf 999902480899211278) (lf 3506491) (lf 3506491))) (node (node (lf 1302559) (lf 94566456066076) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 954865381221548086) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960348811304) (lf 1022431476434206768) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3441009) (lf 6493974572352735019030) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7158066364012550996100) (lf 1035914782559158277) (lf 7674692299359418548256) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 6862963501421172195358) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 1035930176393625658) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7969633027961332547596) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835723) (lf 126450682740741) (lf 990906278371524646) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 86869875097630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 138001326563388) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 990900779068473356) (lf 3277077) (lf 3277077))) (node (node (lf 47832446984211) (lf 119855693938778) (lf 8560226103384309628990) (lf 47832446984211)) (node (lf 11584834534455804051498) (lf 981880382318624814) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967062686) (lf 138003608682518) (lf 14967062686) (lf 14967062686)) (node (lf 3375437) (lf 675621311724306452) (lf 3375437) (lf 3375437))) (node (node (lf 10671546511) (lf 117653515976732) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 119852807864374) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 16846127160) (lf 811051) (lf 811051)) (node (lf 3506557) (lf 7969741119849947774998) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 918828890909671468) (lf 7674737335355692335136) (lf 1237127)) (node (lf 3959791659) (lf 8412499010814847860766) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 112157703012428) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7010438364923710062604) (lf 7986798679) (lf 7986798679))) (node (node (lf 711647915559436422) (lf 102263641866298) (lf 7674728336952530599984) (lf 711647915559436422)) (node (lf 8781505959783715618958) (lf 918828887084285996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 124809334849548) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 6936651389728249266190) (lf 3277089) (lf 3277089))) (node (node (lf 5972893719) (lf 126451354222599) (lf 122060556255302) (lf 5972893719)) (node (lf 1548475) (lf 7822338317239982850094) (lf 1548475) (lf 1548475)) (node (lf 107598678076773038304280644) (lf 124809469231136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227993) (lf 6936723450620822208532) (lf 3227993) (lf 3227993))) (node (node (lf 10625473221738958618640) (lf 102263037575196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 119854284357686) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 138003608993852) (lf 1663147) (lf 1663147)) (node (lf 95660598853637) (lf 999902481436082198) (lf 95660598853637) (lf 95660598853637)))) (node (node (node (lf 1384583) (lf 94566456066053) (lf 855774093315080228) (lf 1384583)) (node (lf 33538393350181) (lf 8043618172535514284062) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912656949392) (lf 126452293746766) (lf 114912656949392) (lf 114912656949392)) (node (lf 25502253116) (lf 6494001588452941152268) (lf 25502253116) (lf 25502253116))) (node (node (lf 11879456911) (lf 1035940071326973957) (lf 936853181466918968) (lf 11879456911)) (node (lf 11879686313) (lf 8486340038001930223660) (lf 11879686313) (lf 11879686313)) (node (lf 12691792317210304249880) (lf 124809334865934) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178801) (lf 7969741115451901263886) (lf 3178801) (lf 3178801))) (node (node (lf 12550660235) (lf 1026907583170199580) (lf 12550660235) (lf 12550660235)) (node (lf 12819325103) (lf 954858786970566702) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 1130506871703568422) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424613) (lf 999902481301864468) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 7516831772) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 8412634134196832010298) (lf 7047159881) (lf 7047159881)) (node (lf 130307430383788) (lf 124809469526084) (lf 130307430383788) (lf 130307430383788)) (node (lf 116557292929052) (lf 1044956069896192022) (lf 116557292929052) (lf 116557292929052))))) (node (node (node (node (lf 1204357) (lf 9060728860) (lf 7969786161343779700768) (lf 1204357)) (node (lf 96218610196643) (lf 125351037239324) (lf 96218610196643) (lf 96218610196643)) (node (lf 1679437) (lf 963872583295090746) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 1044959922616074328) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 95666572345390) (lf 936839987327336486) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 8412670147600688250910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 119855223930970) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 8560136003903971360780) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 116557158940756) (lf 999917877149237308) (lf 1220629)) (node (lf 34638441930775) (lf 94565516967980) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967070923) (lf 1022408384944848918) (lf 14967070923) (lf 14967070923)) (node (lf 3162431) (lf 7305793436785970806798) (lf 3162431) (lf 3162431))) (node (node (lf 34636696838159) (lf 95662746484764) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 1026922976333217846) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 124809469362224) (lf 15638257833) (lf 15638257833)) (node (lf 3359091) (lf 7674566193072293806102) (lf 3359091) (lf 3359091)))) (node (node (node (lf 303109) (lf 86868935032839) (lf 7231979448788838760480) (lf 303109)) (node (lf 3825606697) (lf 8043555122140730982430) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 112157702864972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 8456159237) (lf 855780690384846896) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 1035914783230836766) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419007622332438) (lf 1022405085738827788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211543) (lf 8560226075896518934540) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546404981246148614) (lf 8926396512) (lf 122060556189758) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 95665028251694) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556769312) (lf 1022413883174158368) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408207) (lf 999881590580625428) (lf 3408207) (lf 3408207))) (node (node (lf 14966579343) (lf 126450682740764) (lf 14966579343) (lf 14966579343)) (node (lf 8412634141899923931268) (lf 8456355894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 855787289937690684) (lf 1941731) (lf 1941731)) (node (lf 3408255) (lf 7010555464011580047382) (lf 3408255) (lf 3408255)))) (node (node (node (lf 139271) (lf 963864887183458348) (lf 7969930276531855818784) (lf 139271)) (node (lf 11745468587) (lf 837756396002263070) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192783) (lf 116554675683406) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023639) (lf 999881590043754508) (lf 2023639) (lf 2023639))) (node (node (lf 1140973581) (lf 1035930175722176519) (lf 999913478297354288) (lf 1140973581)) (node (lf 62125695688745) (lf 981879282806997036) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 1022399588314824718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227941) (lf 999881590177972238) (lf 3227941) (lf 3227941))) (node (node (lf 3825475609) (lf 8456634375) (lf 122060556337232) (lf 3825475609)) (node (lf 1564735) (lf 918829989951537198) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 1022413883442593828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359067) (lf 7010555462912068419604) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884619280) (lf 981896874993221660) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575462789254) (lf 7516979254) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 925805) (lf 1022425979815510078) (lf 925805) (lf 925805)) (node (lf 3624108037) (lf 7305793441184017317910) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 1384581) (lf 95666571755566) (lf 7674728330355460833316) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 837756399626174494) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 981901275455766612) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 6936768482219049484300) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940557) (lf 116557158711374) (lf 1044942872669356088) (lf 14026940557)) (node (lf 3959873587) (lf 7896125292435443646508) (lf 3959873587) (lf 3959873587)) (node (lf 14564384921) (lf 1044959917650018318) (lf 14564384921) (lf 14564384921)) (node (lf 3309873) (lf 7010555459613533536270) (lf 3309873) (lf 3309873))) (node (node (lf 14698373259) (lf 783720896249823260) (lf 14698373259) (lf 14698373259)) (node (lf 105015844126878) (lf 981880383795314734) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407143297191) (lf 1022431475763118118) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 999903580813508628) (lf 3457383) (lf 3457383))) (node (node (lf 95119098552483) (lf 116554675683356) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638012103) (lf 954865381221711930) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 1022435875957178438) (lf 7584211023) (lf 7584211023)) (node (lf 119855827861532) (lf 7231862355198526914592) (lf 119855827861532) (lf 119855827861532))))) (node (node (node (node (lf 1204359) (lf 86870478929950) (lf 846764694902865952) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1035953265466703900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827885064449117683724) (lf 981886981804605498) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974947) (lf 138004280344680) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 8926117942) (lf 7674692302657953431590) (lf 1155085)) (node (lf 1433647) (lf 8412679154799943008286) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 125351842578528) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162383) (lf 990896381021896716) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046451145187332) (lf 1035945568885194757) (lf 7674728344649111994430) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 1035922479812231212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832845012) (lf 1022421579084578838) (lf 14832845012) (lf 14832845012)) (node (lf 3195205) (lf 990906276760911886) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 95663954444316) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 112155421147190) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 124807186710584) (lf 909421) (lf 909421)) (node (lf 3449251) (lf 8560009908611962896406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1351813) (lf 86870479323166) (lf 990896382364074016) (lf 1351813)) (node (lf 11879653543) (lf 774706004842872862) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 954875278705459276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126035161941164210) (lf 7231790286609372577804) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 43433863667727) (lf 918836587491065914) (lf 1044931877552980016) (lf 43433863667727)) (node (lf 131403519221903) (lf 7527055302971760164908) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 124803965452300) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 1044956069225103372) (lf 3326231) (lf 3326231))) (node (node (lf 7895918115861830975622) (lf 9060728928) (lf 8560181070686570725444) (lf 7895918115861830975622)) (node (lf 12819325099) (lf 7896044228741662457902) (lf 12819325099) (lf 12819325099)) (node (lf 811075) (lf 1022421579755667488) (lf 811075) (lf 811075)) (node (lf 3244369) (lf 7674566191972782178324) (lf 3244369) (lf 3244369))) (node (node (lf 8191210140627843072142) (lf 102259816349724) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 116555749425206) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 1130511271226540092) (lf 1958115) (lf 1958115)) (node (lf 3539327) (lf 936831191234314262) (lf 3539327) (lf 3539327)))) (node (node (node (lf 204817) (lf 1026915281966759980) (lf 999917875270189088) (lf 204817)) (node (lf 11745452195) (lf 981871586225602590) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 1026938369496236110) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577798361) (lf 7231844329804901122060) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214731789) (lf 102263037575173) (lf 122060556075056) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 94565516623916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 1022413881966198798) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211559) (lf 7010483402019495477262) (lf 3211559) (lf 3211559))) (node (node (lf 10805780631) (lf 86865042718748) (lf 1044956074325377112) (lf 10805780631)) (node (lf 34638576082975) (lf 1035923578652573742) (lf 34638576082975) (lf 34638576082975)) (node (lf 1062977070778040484) (lf 1022425978070679588) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3539291) (lf 846758097833099284) (lf 3539291) (lf 3539291))) (node (node (lf 88521290481808) (lf 112157702848540) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 125352782102582) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 138003474792510) (lf 7315693645) (lf 7315693645)) (node (lf 102263641554972) (lf 999907978994302998) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1646737) (lf 95666571952174) (lf 990906278237306916) (lf 1646737)) (node (lf 97318390292621) (lf 918821191845249054) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1026937270790029396) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7969786150348663422988) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252850316) (lf 126450682937349) (lf 120960775290936) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 8043735273822407524396) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 124804502323220) (lf 1794139) (lf 1794139)) (node (lf 3227961) (lf 999895883829346318) (lf 3227961) (lf 3227961))) (node (node (lf 119859250970762) (lf 94563234840604) (lf 119859250970762) (lf 119859250970762)) (node (lf 1564833) (lf 95665968119854) (lf 1564833) (lf 1564833)) (node (lf 9076870067985174806694) (lf 124809469280294) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 990900779605344276) (lf 3309929) (lf 3309929))) (node (node (lf 15369281699) (lf 116556688949276) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 1035930175722340410) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 1044959921408114758) (lf 7449927727) (lf 7449927727)) (node (lf 125351036682245) (lf 747685502832132128) (lf 125351036682245) (lf 125351036682245)))))))
set_option maxRecDepth 524288 in
private def p33748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa956c03d008212a426e85348eeb1dd43cf8738a55713c426847718f261dc2954c5fb0ad11a363ce868d00d11cfe39f8068a50701a494181f0a54f19042ee853b061e0c340f783430aa219ac952c76f0f3e1eaa15cc2b9043d4a8e25f84c7037d4a3e0eb928f09d91ad63d086b4a53f199494f47998f521e6431452a1896223e2946d28d0d711aae3d186aaa53f14a46fe529d8d2e1a2a3a7c74f0f3a4a6e36681d8a533040c09a529782c204f294ac7b90df31e7c37c479b8f3e1e6c31452938f3a1d3a948c6c90d3f1e8434f528f8e9e4a363ce86cca5171ddc38646978f461a5a944c31923b14a1e0b380f9010d4a1634b87a30d6d4a0e36a868a8d1f13bc034868f0ea11cfe346879d0e7d1b5e3ce86d6929725244a5808682ff03c4043417d82fe008c0be51698c06192c8b45281849e0d1c199527fa2de190c93ec5a30cd149ee11881f0a4f3071c29c527787260e3425247118e221c6c3af525f86ba48ea3c2c65324bd1d2e3cf874a8b6717dc22985b30f0a111a39ec76b0e7949d607e8086a4e71c6c38847778f261dda938c35d23e549be17b835b065d1ece3d9870724db19dc311832ea4d7467c3d252698e62499e3d48764a4cb1e9439ac7b50e6947d629e91f4a4c719242fd8674a4c303bc067525f82620c8a92ec3c50ad1483e3b4920ea4b7179c0519194a4b30d2c884525787fa021a92ac6cf24a71a3c03452518d9a1bfe3ce86fe8f0b1e143d48736a49f1d4c381c7610e0549362fa8756a4971a1c33a51a78bea19d23c3c7870b651a0e34187a68eb3114c30946878f661edc34386830f4a1d648d352498b4619ba8ffc4090bc647fa923c3b3086d1d5e3b48757241d48ae915874aa3cb18f425347578eae19d4343861723c949163da8756a41f141428185a9241d490e03f808303bd49061bf9136a47f180433d5197a32e1cd291ec1311fa948ee32686788ed31ecc3db86870d061e943ac923a8d0b1a143b451d780d2475c195523b8a0a140c2d192398c3619a291bc1c71f3948d60868144a46717d43268674a463137c25a522f8bca489433a44d988fa11fc01744d389b218bc269522d8c0619341b38676a4571e7c3dc52298cd247ec913c6490bf619da2b6c53d0ad919ce3218672a44b47ec3375223848208f42af52218a8a152410f47838d0e1e0c2d9475d8d0a1d7290fc5e3243b486c334918b8f4a1a1c3ab87b32315486e20586010c2e186c33a921988d6140290bc7a90eb14856208840d005d11ae2358758a42700ac0bd5211a3f21ee2907c6210ce948362a38549005d482e3258674a4131eb4399c7930e65481e30892058f4e1ea43c65203a2da1e2a8dfc5ed237d480620491ff8f6e1a0c3ac87b30d0e1e94334861b0a0147f62fa8676a3f747843d951f98f3e1dd28fbc24d05aa0aba8b9d1730b6547d61e2856c8cfb19f48efd1df055d45a6129836122d219f28f9c2f7065d47c62d285b10c260a8422451ef84a647b617b8336a3d711cc25951e98bae19a28f3c44f0c1d47963d28668a3c71d5c8f0c7b50f491bb63c986eca3bf1bb43c987baa3bb08743038220a3b7014410e860723594766194806923af1c04347c7890d1d47561c683d2a3a7014411f82b9043902ce01d82890165474635587a30d95042e06f81ce8213042c084863ea39f0fcc23450578c6218f426850518972130431f504fa09e41441ef9056a09f0f841f5904e899b15d41fb84cca39b15142bb85d0a397079410451c380a6470a8e4c5430a8e0eda8e0d03907c6410a826c23f047a0a52823d1c1209a0f9482e5045a08a0f7c1ee9046a08b413c1f29044a38f17a42ce51c59a860f7c6a251c387220f428e0c3ed07d2411a8dfc66704b61742266c051099946f60bc817b067e145c2e851bb84ae17b420785d0899b088401683d489971334265863ea3730fcc23651b780a60fdc04351b5851e46ba8d9c5ed052946c619c8178a35f00ec05946d58f461b528d5c051235546b611e805103ca08828d5c2210032021a393c7a10e4d19c634387a50ce146a6383870f0d0e1a143d2875d234f140c282861b0b4619c28d2c64d06d219f2385c401010d16be38586710f4a1a1c3838797065e16bc314470b8b421694314832f0f361e7c38551a380f613f28d0c16d02e200ba8cfc7b50e0d467617b864d066e466e8c18676a333329c29a51978f6a1d8a235c6830f6d1196232807f08d546562289191880e108258fccad144a2c7c6178349232145fe2f3917ea32346448c0519386c2180c129867b22d3460c1994b1f995a45a434387a5163d46461ae8be0a2d31ecc8b4518f85f20c428c6c4df0a6915762a1855ca317180420586750c4214028bdc36322d70d141278332994f45b43b14c81875200ba629c201010d2c7e8b58b1f22f619b433786410c86174c2f18ca71902314c8c4c207230f150c1d98562a2f745ac58f91870c8245ea8c3d16b0cd22c7c2ee917ba2f6329a8c0d1810d0e1e9433686170c3a19e48c2c33123071edc384c7a90e11460638387b30662188c33c517f814609ea8bdc25b22f60d0c19e917d840e0c2a8bdc667068645e617c8340a2ef1d5c3ac86870d061e943db91758cd2167c33a51738f521e128b8c2f7066945be23a8500a2db1ed43d9516b8bca19bc1a58a24a2d32f8432686750c0231b28b3c39107b1459620383c5088d) (ReplayFast.packedGroup 6 0x29942978be517ae4d445e492df26654d4633284810cae2ed49a689b8a69f065429c534d97ca190c9a487a522da498c91f8b1f06c615145cd934b85f218fa9a4c66d0cd20d242ee8b9b17ba0be49a3c5430c7d1cfe23d86c30d0a14e429b845109ba2ea428d84a7022e062c4dc44638e7e118a9a2cbe5241e1da43ae92630f5e2c7c9828bdd268717749a0c6410cd14cfe282875d0f5e19b41a4834b17362b7c99ec25b264d4cee12d9178a673099413384d8a66f07ec14a532d88ea4cb299ac3bf09a14ca632a9328a667190c32584df266214da993c34f22f14c162c992eaa2ef0dbc98245a3a2ee14042d185a9264d4cb6321927f22ee14043db932ca45748ac25a53318eca1d8c341916d22e94cbe8b68501265b16a433a532b8b020efc2bc53298b26488a993c675263b1edc3418668a44715e42be85b50c0e488c98e821ca64b11ec2525323a3f619aa990c6070af14c7e33587458e8a1eba98ec1e50abd4c6e1c683d0a6334bb422892c9a5921eba98bc66b24d60cc2972c47909491c4638892e4a62b090410e531383d60872988c64325d94c3e1cf871900d14c3623d83ad0a3612923a4c6830e910ebe2f483af0ab91e663cc87b6a61702540665309859a0b3c12f8220a60f1bdc345530584c20d02981c09501a54c062da855ca3e3039434586f705c1177e2ef91f0a5ff478c33552fd8bca19aa97dc47b0a360ecc252527fa42e1a0c93f52f980261a82923c5e9248d498604a9260a5ef025406752f5821a05e2979c2ed05d6021a978c51b25df11ec28c52ed8bc619a2975c5e9076615723cec4510f394ba62f192c725cf478c33452d581f6077a964c6850a694b1e23b92bf88121402954c2470b394a662058500a4f70bc41778086a4bb043409e52018d161bdc17151f7890214628f8c39d0a9d47be12983368e731ce43a584b2a37b0e341ea51b182ae47628cec67f0d01219e95f8866a2cb06e48de40ab806602aa2d9c4070b651ed630291f08f53193c92e47a38bae48023d0c34923011e7e1ae919c8f3b17f48b247978a7a4b523c9c665258d1e4602392988f1314f495442b980a20ae23c3c65725911e0601b927a8eff17e48fb477d86b247ba3b6c08f2361153e29d854e823300d408c45698a7a15a20f9c03703e507d601b81f483e300dc0f843a180720e821cfc039073d0e8e01c83a2815300cc05440a580660292053c033014d04de0238136826b011c09a4139808e04e2099c0470265047601a811c8183011406040c5808a0312061c0450185031e02280c684270124109421580920852108c0490421047e01a811e874b00e41d2411b806a046a1e3c04b078d0f2602583c88ad714f42b547318f521cc23b5c7a90ed918a63da86288e8f1ed43a346e38f121b8a36cc7890db11a6e3c4869a8deb1e2437a46a58f121a92390c79d0ef91c6e3ce87208dc31e7437046b98f3a1ae2356c79d0d591bae38d86ea8d8f1c6c36347458ed61d12362c76b0d891b0e3b586c28edf1e4c3c347618f261e423a1c79f0e851c963cf876e8e331c6439247558e321e02396c7190ea91c7e38c872c8e2f1d843bf47158ec21c5237bc7610ded1b963b086e48db71d8436d40138f46004a389c7a30e3d1b763d187128cff1e8433f46938f421c5a348c7a10db918a63cb862880d31a4c034468b8d2201a2344c68b00d11a06344806880271a0400952e586c60cc431383330b62188c2d592190ced154629d85508aa714ec2a952d380a64b4a965c54725954a5e0279296a4c3013493051db847a476a8eec05123b902ce07a80b2a447150c91151d580a6475291ac04f24694b8e300920aa2f3199c8bc51cb847a472a266c24109994b8604791b4843b014410e421f80a2087a110c05104410896028822487ab014c1ea43d980a60f621e9c05307a50f4602983d087af014c1eb516780a6459a111c0510445082601f82088a33199428c40b9807602e205ac03b016907b62a481ec872b151c1ca4125807a0492068c04d01a1034e02680d28aff15142bf413f809e04fa0a0c04f0281051602781448287013c0a140cd809a0332067c04d019d02de01d80b6817700ec05d413d809e04f22afc5430abd15862a185608afb15142be457b8a8a15ea2bcc5450af10ede02083b6876b01041da43bb80820eea1dcc04107710ef602083bc8683199c1a045638a86158a910c0512441472602091c88cff19fc00952df838e26e296ec0990ba14b6e285817ca5b30f542a383930c7d4b5e2e4826704ca18fc242c483090a00ba96ac5fb0ad54b4e1c883d2a5a3013402882caa59f4b3c02984d2a107101c2288448a093458c841854d22913fee824854d1ff54b3e32b84d309aa0e4c1e952cd9d3e3dd40c1903ea5970fd41fd8394a59313dc26b52c788f618fa962cf8703063af2961c01d003e05ea960c36106b222e295fc84710820d6442552b38a7a17fc32892c090cf219c4238841109614f42ff8651041e094c959526786c24afa3d3d2670f4d4b06107856aa57f180c3d952bd82a6476295dc6410bba19aa374c7930dd145be205916ea57300f401f918ea3c311dc28147b38cd647843d9473b8f261cea383cf791d46060c82146718ce21c1a25dc4bb0c7d4ade01e803f061d4ad61298359065d4ace2b5928b065d4ac6376870ca55f08a46c0529da53a01a2055c069253a)) (q (ReplayFast.packedGroup 6 0x2d642fa867b0f7a1a14a3a8c530bae19bc33485350686190422b947716ba1984975547785f251dc24b830ca8ef0be45aa85430cce197431f4c5396b2175c33786690c2e1904629547588b614d2a39c9a128e217a49b64c538bea19dc3de868509ba14d422d8c5306920d2c59d8b45157a46262f6918898a7264ca388c53132951c64c9834712ed314e2fa834309f213ec629824b28df1e7c4c84c538bda1f543e8927b05320a540588c52a8db0ecc2554b59910613742eb946716b22d929f5d4670cde19a41a183470c822b045b585eb040e158c2af831307fa059427e4b598bae519c9f587bd0d0a14d422b8b58a8d705cc4cc81c7148d220e2eb84f1110651aa9bbc5eb26ed220ea3383571102220c32b866f06864b5c59e835d16554b5e33392d6a8d7175ca3384f10cae19bc33486170c822dac2a1946b26e22d9aa35c665090218fc17c899906922cf2a34d2030c1d519e32186688223043c08894658cbe18faa31c109289951860a0945f8222043c31f545d84be086c30382c8a8b705e496f80cca8b3127ca26545782060472a2ac5b50b8610ea9bfd37f0b39110622085bb0871514e21a84250ba1514608c8325289f1c0c358544d82c60492a25c5eb0abd512601980e30d01511e2aa8429076d51162b783d2a887037c019804702061a24355943ea88316f42e7843ca87f060c08d543d895e12c40a08fbaa82b0fdca0a543b8e3e1afaa06c04b008e3f7a369d40d0da550e607e846ea86f10bc237543581ee11b2a19c13300220842a18c3f707ad4bc620792f0a85f16d42e1843ca73317b49cc542d810a50ae03e846ca853043494b5427893e4fb60848124a33b175c9f6425587c61a32128c3ed0c1a0abc159825104aa03748ce54258b76173c14a54238caa18faa10c113011e0cec0c0540d8d22084a9fdc0f70856119a8e0c6ad0d4540e61ed9039281a410c8e083ed07d24fec81d541f8ab20ee29fac1130c7d40e681c903d281a4fd2a0ec1030235506e11e821ca83312840925417884e11baa0ac57507a5504e2f4855ea82315d42ce540f820e0492a06d0390cc240f281cc3e7206e0fac81d83db207e109c81c8edf280b03c4234503987ce40dc1f5903b207e109c1f7904307ce40dc1f09039071a0f6c1db85591fea152c1f5903b00ce0f4c23485650aea03dc07e90031cba40440f182a504e2084ca0281f2a817133c1e85409811e02d2a03c09b02f5501634886d2a8070c640f18214a7f740dc1c693fb0769500604580c3014e4ffe34b86a0a7eb410c1f493f5206d4ff603d846ca7f7109c81f53f9811603129fbc49f02494fd624e903ea7e7023407580cea4db45b48cf926ca7e319dc9f7d183065d4fb69038668a4af010492b53eb8c9619e29f4c4d909514f9e952854ea7cb036c06c9014a7c7039c06e8eda8b231a2c38b8590a1b7406486d853321a91e26324922724221e229f0c6310c7a13528dec3f123794f7e0f181f0a7bb0a1410453db877210da914c64124514f663269388a7af19ec9eacca70a714f4e1a593d18bca19ba9d6c50b27594f3e0b384fd00fe077a9e6c47309214f2e0af8142a79304649e3c6ab0d6d4f16047817aa78702540bd53c18c0619da918c451188d1d1e26f874724614efe11a9252a77b0d2c9ddc64325f94ee626f8536a76f494c3a884eaa76b178c33747478a6e1d1c3b145018c4216a428053b38bba4e229d8c7bd0f5e19ec33c859f0c2e19a218fc131063d4ebe600845117e519f6301867ca75b063c29753ab86d248ea9d4c36b0cf14e961b593a4a74f177461553a58c0619ea9a9c35126a54e8e321866ca743169419a539f84ae0a629cec25705994e6e0e08386a733095c2e853978bba179458d539588ea140a9c9c20706214b5e17c92d722f14e4619d863ea71f083c3c2538d8de64e2e37f832aa71319a48fd8678a70f180454753858cb218fa9c1c5e90ab916b62d68500989f178c62753818bca19a29bfc6550afd2e163018b84a5bf0dbc96f537d8c0246929bdc20706254de60ae813ca6ef081c2af5375a4224aca9b9c35b18654dc63b48678a6df10c42e8536d840e158a2d0c5a10cd14dae31487a48c4b18943b75255a4aa073a9b4c2f70f094d9e05f860521054d960988653246311cc91853638b9e0a629b0c2f706614d7e0b08142a6bb03cc21d535b80fa02040ef53458b4e19d293ed1e30a092f86258914e94cb0e9c252473f97c22f5c39f8a6517ca49f489b836306d62e6c59b92df84c24c9a93ec37f25be418a5f0cbd724fa29949a2851b13722ea45f28be125da1eb43d287af0e7645b4342934f17692f8630b864117c22f729acc07b08dd4d165e7927d268a14829abc2f906194d5619c817c9fd73fac0c88f24a69b057c09e527d97ae49f45df934d13714d3e300923f08a24d3c841534d94ca2f9433281c726662f242408657269a2ed29a8c2070bd6158a93ecbbf179e147c93e533f8bd20ee293ec4750c8629945eb873f1372071c83185030eba0dfc3d7927d267d4d2665385368e7f29942978be526a22efc39f86170c822f744dc8be18a861e845cd82f9069e1e4c1858655040e2f8456f85fb26770d2c91747a186c61e8239fc9b90a5e4d445df8a6517ca2f5c0e3853108f6199432b8bb526921e943d7916d0e7e48fc1a1834906960d5c5cd933b15bd4d4e12d8340a6a3) (q (ReplayFast.packedGroup 6 0x1e2650e8a17143252943c44d1fa9ae5252662cde3198a368c6b88d1f047600cc06f8157251133ae06c8ceaa9ef18346a254f5829253ce0818132a9e30c5419254df8ec21d6aa6ed4dd1be60f9470752afa9be4abc6b254ef802207c2a76c15902a2342aa75d2530d5e046aa74c5c90c760a64a4b830ca9cf1c0419554e581d2036c6754d25826a3492a71c15d020a0492a70c42f0169537e11a822f1aa953761f683e91bcd536e0f19282a9b3037c0738ccaa9a310bc2324d03806a00e46824cc3a9a2330c0c18d02a9a30614a6854d7803a01ac05a54d58092011466e54d3811a0342a68c1871965533ea678d9b04563602a67c239045e359aa58c3f52961384e6a78e0b0a66384aa66cd0b0a663422a65ce050c1a364aa64c33103161b0c38754c78d3e0302a62cda91b4a106c65f54c3829604d2a60c04b008e348aa5fc62d0c7215142a383d309ad52f62a28549044152ee6a594b99c0a14cc70854b79a8212346a454b58a86151c24e83b8a9671c5c34554b18a8a151c25f83d4a95f1a5c05254ad884e0fe41db5497807a525aa55c3f907710e96034871907494fee1fc93faa953150c2a2807100de1672a53cccf03063432a52ca190b06286aa1bc0f7286d528e3469484a9434c1c16f549f81ee119aa4ec17102da4832a4dc151045e510aa4ccdfb1c2612c46965497820e5256047920ca927150c2a2808301021672a48c40b0a094e863d687a50ec2467c9d0860ea91f1004a46c0fd08d9522e2da85bd059952262f5855ca90f0e341dc54858d9a075aa41c10502ba0502a40c0f5235d42261559088a8ff0bfc1328340a8fb158c122855c969b116c22b8b4ca8f717a41d48562a8ef17b414d547581ea03f421d535d81f64d72a39cee91f3a065c820547181da4c2a0fbc1f7134551ae3268676a7d7103c28c536d895210cc253535388f218fa9a0c64b08ee168a986d3230ce94a6e23b929a8f5314f43d44edd832e3b7294dc66923c64a620fbc1f7134949363d687610c1d329e24084d098a707ec3e74b758d1a4a6a0fbc1f7133d2dae2c0860e967f47ec91f41f7967e17d433a87b70d0607da5b2c0e105be02945acc6970de12d5633b85ab065d2d162c9866296830f1497187bb0e76111a561d299149f1d74515c7af0cdd26862fa85d908b6183a4bbc24f12ed26762c082d30c21266e2c092ea93330a5414d82f101690ec62eb9341076126561d383949107195430443b1876207dc3e983491685210e318830a8fa7175c33743b18bae220c1d847d1861212b23e7c2f9061506663628198876307dc2eb866f06962b1417c83b08f2f081c2f5829487630c2c1038b78863f1dac3c641f78bae519c0fb92ed0cde190418f8b6b1332519c4218abf05f22cf218fc1f725da185c3d185d70cde0d0c320861d08b61e5ca3385f5063e2afc1a587cf10f221ec5a28abd040e17ac18983b10ac51f3e1a5834305f20c2c3e78b75158e4d4c0b98357149e19dc3de868524f11f3e1a58207158619d43de868524f205cc515431f8fa2175c2fa834328ee19dc3dd87610c1e160430982390f7a1a143dc86f905f226841858663040e195c4bb899b0a6a0b74270853928ee05643e787d300d21a34929872d0d9a1c044c884eb039e0cac18f47a38bea1e8c33a47d186861f444d09471040e17ac2b184a306251f461a187d50fa226744d0947108f617ac103936d094e0ec62af83ab0762048c090859b24ae0c2c93d82fb167602b401741f78bae07dc441c3430cdd07de44185d728ce07dc59e8abf133122262f48437087e157407b859b0b32021a0fbc8830f2e175c4c9899503ee2afc3348b410c824bec5a241f78faa1f444ce8889261a146c23d92bb094a129ca3883a7020e17b4091927b167602c40578087005e07dc5a3c2fb06152cee14e829903f6097401749959676265455fc3490cdd264e2eb924c9107175c441866e9113268497d899c9107220c3cb85d70bea0d0c55f834b0cd2185c32092b905f20c34185812313262d1c1ab937113260cfc4448ac725f62b0a444c5ed040e08044448b75261a021c93d80b105312d1e9a98ac725f61d5c5614abf8686220c2eb85f5132a2afc3ab9476957f17d455f87bb0cee2cfe3268990957f0be4185830d0faa4ae433385d70bea1d8455f934113412b063178662957f04842a183b325d617a40ff85810cb64854307863f089e126421b499396aa081c55f48838bae519c33786690c822dac17c899910870d0c1a5917d15811e5e2eb94670bea1374441879716ca192c33a87b70f7a485c34293eb167a14dc8f0946b16cd1e5e5ac888309ba175c2fa884318a6329c8f4866f0c36185c320879706922cfc3ab8992967f1274a39479789ba2cfc5a2930525d619d45a385810f761ee43bb874b0f2e12d418e8b2493270d0c1ab899306c651c44ce84f909f611ec20785190faa1f444ae927b034a0e1a653cb3b06ba2c9a629d2ed0c2e17d4653484396b20d5c2eb85f50cce314c3ab82f928ea4bb43378641068651dc95c9179069616f42e4825b04ce09944218ac709b2519418684a10ab951d63378357068651dc8bc834b04b62afa653d475194e19d2629c4dd0bae17d433786690686185c32086750f7a1a1429a845726ae125c6298b5ca8f3480c33a5477933a05cc4ae83691321314e333854325d60be4a324b5989ba) (ReplayFast.packedGroup 6 0x17dcb0c561d811e0602b0dd3f503015866229860eac2f193c3cd4127824e136ab0ac58126ed573617d95cc876b0fec1da55cd84b2573214dc5bb0b9e0a6a21cc44107e210e2b09c03f00760a4a20cc4190c255846013802b02f1583e9a8937707fa0ed2b06d0191dfa06447dc560b9eda3a4c0c19030ac13179c3b75607831240c2b02cfcf03223c3a782cf0520513f1610083129e0b3c147e256039cca06247a247598bee1d62b00c65709a9391e0c281871c8d38ee0c281871c7526664cc808f05350c7e18f8610abff03d405d55fd8b6a170c21b55fb87f60ee2afcc5f90c2157de32a857aabeb3c3481881911f9932062f4855d1902157a909c02724250dd61ba95d8abe7157c2b083f1071a17a41da55f187da52caaf7c053079e00baaf6c0f72ad557ae97b82c6ab97572c28c55e9813a023c21e55e7853254b416355e5809e01340df55e3a0ae4a5c26d55e1888210f40209214990307fc6405301a60215e290cd20b08ee486205cc08f0171577617c95dd2bbf041c18655dd85f21f3c1048081024a0c3299bc259266d576e2c08610abb309848bc413f820a04faaebc14302ba0c32aeac1ef0aa317743208550aba705dc0ba8481241a4d2aae8c415005d573e24384130a3146fe20791bea4fb102493e9342ab9b07ec0f655cb8c721742937c66b24d649baae4c3f707a155ce30180bf2ae619daae3c025005205eaae2c02504b226623b5c5d50b061dacae246eb8dd61ec2991d3230ced57162c192b2a49f056c927531d8bae4c72adcc5d72b7154161199504873305441cc551f87ba547aa11c545284553a62db94e8a8a3054ca2852d980a64b622d9c5d90b65466e326919aab8701eca0755a187de5682a81c14b2a05510e0a59442a6f304149bc4b418c022d02addc2f72b7551ae2fa946aab83054c08f550981c25422a8ac0dd2a29544606e9510ab7f06940ef4d1f8076347aa7dc0ef29f550fe0a8943ea803035ca0054478802511a9f4c12127d150660b29418aa330ff4a8c554f8482553a9efc22927bd51161fb94448f5317f43d4540b87e6502a9fcc0d727f14f7612193dca7cb03749f253e381d24f8a9cbc5d7272d1e460a48790857308fc15c54c781b60b84a6386eeaa1f0234a8754fd81de53f2a43c3f1290d534e07594d2a96b0feca5a55bd87e64b4a8edc1e523b547561f891d4a39700fc8e5519b86ba466c93855bb849e0d741974f0583223c1298ed31d28d5562e17e958aab734c8ca354f5f83063d7aadbc20726a210cca3b55b58bae31eaad9c34913ed56c62358676a827167c2d293f089d30ed4a0983b889cb139403284e8ab5f03dc05d55ad87e60f5a24dc49b0c7d56ae32c857cab53157410452dd81de0344a7e92dcab4f098c16292dcab4b03c4ad1c1b725ed568611d959f82b61a32acec1250046549410091ae8e3700e438d868d0017002c1cf559b81ea55aaaccc0ef2615565e34b9562ab2b16d42e28294ab271bd436755918cae136a385c2470e15563e04e809b0ba15636213849d2a81562e17d802ea8370794a0d558982ea00ba9a5c66726951076203841cab0f481430942cf87e60f4a163c2cf0b8a0b1aac2c25705ce522c14c55838f7e19eaac0c383061955fe17c834f061955a6ab48436aafb0d1c4e3533fa67e10f221cc439087a17a4a43557b8f5a1dc42a955798a8e150c1dc5573aae6066aabbc15f24b955d607692f6aae71b143de55718c620c32ab7c163281d55b6079956b811e46ba8a9c2530f3d45367929153088a4532ab4c5ed235e1102ab3c1a50a3147de29391f6a9e7040ca79541d82925072ab2d4ff026552cea59858ca7eb04549fa55638116558a8c3c5e9230d558e06b80a685030a042e8556180720f94929555f803e005c0b283ff010d55761fa8086aab706ac0ef5559a4a61d44276471f8e3e01a2a70c0f729c1555e07880ce853b1974a2f4293852616f414e43998116060c03186970d56029c1cc943ea7d3008c00f801700524fa2aaad43b0791554e0b3950caaa306849f9554f8aea0882aa6c50b0a3d552e1fe83b8aa930fdc1ea554781e610cc05a554581e602d28e8c11923a2073aaa1c0f3235d55061c683f1076954fe1fd84fcaa7b038c20d80a6aa77053411d81332a730ca4a7fc7030d7953ce0a494ff29e554de0cf8142aa6b073c9288328aa670fd41e85531836e4fcaa97c10d028154b604680eb016954ae12291b6aa5304140a05527820e4fda12ac04b04a9549600b801f010d005600a801d010d548e0d9951ca89f513c08f552187fe119e07d8466aa3f012c1c5930e8127100423740918122024c2e8551d89864d7aa8dc3ff02c2130c27e524f89de493c19555198ab20edaa0fc3fd283d545e15580c0aa2b111406140b780fa021405b8027076953ae01a94eaaa2706d49855419820e5062a88c08b083602a2a87c0eb235d543601d80f3010d542e1ff846e8e531c4c39442b7856e0afc2e8550984e202a2a78c22d29e1541e1fb857525a554163818324aa0708cc18b8324a7ef05949fb51a380fe468aa80c47909e212a2a7fd3c70235528e07294a2a9fb025c15b80d0a6370fc498d470b81fa1c2aa7dc2bb043e009406854f9896234c23b5c5510ed61dcaa52c157064d376e6ed85331bb11e265018a1913d20f143c45495824a05943315289812a48326d1d4a5142d)))) (q (q (ReplayFast.packedGroup 6 0x1ea2a34c45728ce1e9c8c65209a41258a28e8c15123a14cd632696aaa5cf0d9cb454c318bae519a617c43b0a49308e02580490ad92ffea71831297331e845104b63ab62478253ac5f70bf22d8a4e5d2030ced23566118c2f1862235453a8b9911aa29d44e581c70f7a1a1429c845717fd30a604a92f497334eac5cc4c1b87ea0f52609c09502f1302e32b866297e317d4a3491a68c43178c310861725ce4afa577d1ff276219e43ae8621257d235e8c386e92c6123566118c311836304c32588d711aa2fc427084df09c6302c5778c2f234e1eec3db87bd0ec21a0c34293430a7217d42eb86130c1e08e407294b295df308c99a87a5268630a461785d708b62bbc3374bf1984630c460d8c130c9630bc2eb91a70f6e1ef434186852686519c33785351852302c22d8aef97e24624577834b13954cd699a8c30a6c3115c2eb85350f4e19a299ad16d1836304c9718bfe9837308c5ff9709266a2fc46188c1b0f4a45b433a864d1731306eb858c0b09e24d0c9b08c2924364bec60d5361a6c219a2b85d46726c3175c617533598622ffc90f8c1b0a4e120422884070bc65c2432b93611816519c32187ad26321cec26e9335088d4d8632b8bff243e306c293848108a2101c2f1970909e2272c268970b077e4d8293fc67b24fe1edab87c52122ad5c2e3988683083a496c9a183972e155c3623c84f109a95c2e577935118515c2661785f518615c1e01280290301536e11494daa8671ae43709432ae0b022c06042898512566ab81c63f27ea143c0c05701828604f432b945eadff03d422056fd88ee4a62b7dc5512df34a949a156f78dee0b7a3e8d18707661f42b7ac10329d5078e11481e2acdf18ecb3756778c8659dab1dc3e92c75581e0c19606ad2f0d54b4b56ad8c965ab29c2c66527095bce2a1934a8adb19242b645df8c8a177a128c5f904a14d8639b8446a3230b9c8c846718ce24d82b78d65d01de06fa962d2c520c55bbe1ad8a5492ef094c4bb56ed848a0c4a937c5e524dd5ade1aa96b688bb039422e56898eee5a22934d2690a695bae228841cadd31d84b7056e78ec25b844f856e5a4d64ad2b71c2f706b60cc2b70c5f708ae183a95ac2f725695b7e129832e8eb317643ac56dd871a0edab6dc4570c255b6622d85d90c255b5e2fa860eac131804b0456d596b20b7ab49c5272d2546ee33285450c0e46eab69c1870a715b4630089e6ad9f0d74b4556cd85ce26761b983868f2f4ddc4ce8796ad7f129425383ad2d7d5b2e0c28f34ac67178cb1956c98b8610fab63c24f0bb61dbab5bd5b7040e0974a3d96b68b4f0bdc23a85a6ad8b40fc0c38e9ead87039492a56c18c0656c2b5fc123010d5af61cb84aaa323095c14a45e78146179c8c846d386e60b220f1c1e30da607d2b5dc4570a695ae612796b8ad5b180433b56ab85ee0d74a09866b2d565ab2b5cc5f52335196632c83cd09a109f613e82870ba14e1e2fa9386ad6f562c8be51538c06454ab5ac5cd05995abe2f492152d5e00bab59d2e318015a4e24086650cb24e14b4984d0ad1f01ecb4756b18c023002b57c3a9086d5ab6a099322ad571e942d5919f24e14e162a29384ad53081c9a8843305255a9e22989e8ad4b1edcb51c6832685043e0878144ad4319c4197526f868e49baadcc5f52b714f0e0db93c2883301ec17942778bb20b5420c8276ad3f14ec9b59342ad3b17d43008c66a4b30d9c92c569b862e440ab4cc5310a315a5e1739660ad2b1574aa09222ad270bec1e791a0a70b12049c25691849e466ab47c13b03b659729bec02902f14cae2298bfa8b5b101c307932b088d07569be8bfa83a71eac3d2879b248a16b202fc1d300be0752b46d1fb25c54a2e3be928b25655a2e2fa931c8f07094c3c1566184ae1e5a2d3d25f2cc21ee42d3879aac13101cb045689ac2a4acab43d42909b5482e300867488d74784235920aad0b17d49055683ab1e0602b30c6750f7259843db5681811e55129f8c3610c06094c9f8567fab1e05e28c2c363230a19dab3ec2d50c211e0e30284070f054a061a3928127754a369468138acf70ea41ca55d1ab9e574428c56798f4a45b48cf8b548adb17ec2b65267868e093c2f29266acef0d243365675868e4eeab39c0c9058d53ee11f94faace308fc179566f8a86472c185566d816a0a4ab35c9d9073a285a937c24f24dd4a069359280acd30c0c31f56678a4e12040d884d4accb00fc01e8310827f057409f4ef7a0223edc0c88ef6acc7083c2b656618f36485c2d656598c065962b2fd343142d59760df965b812a0342b2cc60116b502a604580d70151595e0bb81752419589eac79626acab3c4c7e98191207d594e9a18c20a793040c0a493c8aca3563cb0d564f87f60ef2b26c7610ecd592e020803f0ac55926207843cac8f0a14189564584e241c22d7c2f70c8616bab21d58b0c7d59069bb8a22ac2f190c23996168b5f11cc2d7563f8c1a44eab1ec5e9087558ee2a683a0ac732c742c18b20ac6f19542bc56358c62198ab19c4070edd16be32985aeac6307bc13a444388861dba2bfc05100a615fa371c2110dc61aeab17c085043d1dfe107877eac5b0be41a9917c88bb117406f86130b5210829e4d3c9026558aeb0a8beeac2f14f4b0b562988a61072b13d3f502f1589620a84132b1600bcb11c1fb0615588629e85fd0edd587e240863eac33) (ReplayFast.packedGroup 6 0x2f942f9854317be160c5ec86611bb6254e4a997869bb717741a1837b07064aec69f8ddb23ce1eb24a9c5432e422f7a19bc95307020cda9c5c5450a9208fc11043378b9216fc19b895327160cdc4a997250b9216fc19b92d10c765ca6b1c830eae4b16fc2e48545235a0dec1645639807a15242a38095020e00ba9c5c37b059936e62eb85dd19550cde4a98355066e2b2c2a18b830bba19044a98343069e2d2c17b824f2d4135c62a285491a3b0904110495392a636e431d8d711a3a0c340d893789b0f054c9c54d719b3e18ec2a283191ada46b41854953866e18ec1858953195b32b46b883491b0e0d2c5654d878c7645dcbcf8af29ae318ec6b889cf22ee2692698cd171a62159c69146d38b7e17243694d71995a0d1c4c74cad8c760c2c0f7831f29d12c865a5834913490c7e2a1854505a60b9c5c18b892f621774bc4831e92a715148d685bf0b92150c2a4806f009a225c10482e705950c7e18f8550866f0cdc2a28549053e08942a18953041e35c41be837f06f634d45908c2d2f0e19040f7876b18652c866b68d6706e22c846568cbb04e6061c4c74cad8c760c34654d49700d655aa590c5c91ada16dc14c8b21030a33f49bc94971a2e013441f819119b92c869ab8817292d254e19b854512a62354b928ca92e520dec51394e90a8a2c841a58d872c7232b2b94c5c9264d5c962e4863b06fa0e041a04ca98a8a0cdc46a85c9264e15142a18ca90c760decb7d92b383de0c2a19bd7252e52094c17b92b30ee61c2419b572585ee15142a18ca92f765c94b6f57bb8a8a0d2451357878c760c2ab94c25305ee0a7c2a185452f76083c65485dd0c825ca4bc357bb865a15142a482251ad235c411d837d06fe0dec1bb8d671a6a35b40c780e502ae0d24bdcc32b24a2073abdbc3592f6b23541078b4aaf675e7c4c7563985aa58e2bd8c5430a8a2e1c5c4858317055ebe650858319495eaebd58df4af5b0f8c1f08e16a95b150c2a394acaf57383c2b38d76aaf71774320957b26855ea61f483ef1bd15e9e2a2854707a55e9645e8953041e225abc3d787145152dea5b8cf8af4705ac0b7920caf435e7c4c7834915e55e7e1a3834b139d5e762a185492ef55e6e34192baaf334db41db5797996e34dc1388d32843f090410f57959b0635641388cbe9aaf08cc11b8d56af270e5c25442e3846e039417157919ad2159c6d3578f88560edabc6c5450a8e131c1ea578b89425df28f3c76123cd5e262fc85f3170d5e1e2a18545144e160c5114d13830a344ca938e1caf0b0d541044c6f8be617dc637578384824882bc0c5430a8a5dfe03f807d0b3909a62a2854704d158e62a185452c715df61fd95788507150c2a482832ef7090c10454cba9963872a7bcd5329ee34daa1fc29904114a266b0854d1bd51a4e006943e86db071c51442b1821a4a22156c15723b20ca40e480d901ca1bec15682b10d26094c1b6566587fe11b296bd66525ad5de606f81510306073a0bfc3ff02fd5dde2eb921c8adb498c908856caeeb17ac2c9855eaee71e743ba87a8aee305f40bc847b004a5742bb7d1571e4e11148a753eb89024faaac8c4812b215db646288cf09ba5db432188c909e25dbc46585350ec645b497188e49683101c5a0576f88ae2372bb6c8cf09ba4d8446e56e98bba498c2c196e90f755dae0c89053088a4162bb4c4451da95716ae791a0a2e717948b9552b807e54aa0fec5eb03fa5712bb3c04f00a6136aaf1c6312bc55d960518c54aec748b45eb52f9a5f2030a093c649041e48b41b387bb0f721ddc37c81270ad95d86278852498a74834332863f090e314c017557386d655ca10ac31904295576029955caebf03d407e9440aebb442474f81891ee944362f2974e856744347b6848d22290ab615985ab05595d6e2a482251afd0abe2ff82aeaeb30d1c12783612eaf180c3d957558bca0d2c33545af86ba16ba9b4c35b26d15d4e0c18e8ea3eb193c8fa526ba4d659dab21c6650b8e1054b2157518f4a19baba7c24f27de45c2ba6c5530e4a1eac95d574b81ee024a0ecd25103b14fbe93987b10cdd1ece3d9974b0c3a4fbaba5c6770c2e1ecaba4c3472b755d1e1ae946a9457175c51557458bae19aa5aac64d16a95d0e1a385e5049e1c3c3d797418cd6187419a52b18dd21eb433742af86b24ad410792b1055d5cfea0d830aae7b0914104573b9e0e40b40c88fc6ae730eac25551f58bfa47d2b9bc41307295cd6325930cae67023c01752298bba48a2b0fc6652c3d11362b6877508995cbeb97866aae6302540df572fa4d60cd2a1dd43b02651d1e0988746a367096c1a991b2ae5b08c416f86f30dae1a3400481f0ae570124a6d572986925a82b93d2052dc1189e3138502ad475a8c3c65725a4d64aeab91c34913e95c860f796faadf30d24335426987ee0f4a0f3c1e704d14a962ee96f90a9d177e95285deae3f173c21b5575834255d25abcb5706ca2eaa997c369164d4a969529310a4334914997440988124862b8ec36b06ce257ab8dc34b068e2702b8cd1fb0cf54f3626f93ccae2f093c8b8571586c219eab89c0f5281145ce1269172ae23093c1b18332a5ff4bfc8b7570988e65c22b85c7bb27495c2626f848e824f0c8c1df81268ce30d241ae8670ad570d249918623262d48262ea839d24124c422d3c64d0b4d58c6325932cab6317d433d54b38b06)) (q (ReplayFast.packedGroup 6 0x37aa2c2d4a91bde18b431c85430a8a19846f48da502b613946f383eb0b0a362c95483f70a5e14a40d984d68b0b379c6f785450a8e08dc074858519ce1aa48eb804b008e37945c38d208d53001c682803d0b8e16dc0198cc7011a54b490684370242147a2c2cde701d208dc0038d05008a475c0199497198d1396bc08379880211b20d1c04d2c7104de24f851e800f37bc1bc81a3000e331c6a08deb29a213946c580e51b4a054c28585851bd2548c6908103026e0474245851e8b0b37ac08b863909ba12a428f41a3822e18ecac0400786f2001c0c18d410312068a272c379000e13946638183116d13961c28379000e35040c282891b790de66d28117046e08cc6c587251ab9001e0038de71b4a054c1bc8d210206046435781370db2161209bc103008e379c6d28153006a15142a386a90d5e1ad492983db29ba0f7c6f283d5095e04dc18c8d711ae50de60038de71b4a054c08b8035009e0de427286af1122225467380450d121b546568d5d0232040400881f119fa331c13889531b1533f62a4854700765cca656c0071bce224401a83791b4a054c44a8ce7008a1a2434b84e50d5e013c08b85bf0b92150c2a48547007e1c946c5811902020034017808f198e0294135973d239637cc6b982cb0c1a0a944d1489589ca1abc0278da502a604640808cad0561224607480e7116e362a272c0071bce1b64272858581d203742c28d8b19ce35cc2a7c23f05764882272c035000e379c1bc8da502a6494c0248d73022e18ec2a291ad061d0de61ed83eb07be22446f441a3870636f2003c1170c760c3c0038d4119fa331c6898da502a62254673837903463754272854e86f32254673863b022e0c340038d411b4a361c69083791b3e4f226c3c0fb1a2f057c0ef4379832e0de46ea4d1381c20e146c54007800e03646894895ab4a37ba003cda5000e150c2a28227047637cc200859c800f36940a98d9b039e345c6ea818f1b0e1a6400381170edb18ec1874007822e36940a980350c76150c2a4830d1b3e0c94a2887010202001c006810324a61db46908895198e37cc052826b2e79367e2a185450a9246b46b983191a42043409e80812f09361e6c38da49b37369408b8d7f1aba1c946c582371b0e1b326bfc6cd0dfe35b60a98233065535962a1854906aa5cf268bc1951a2737bcad28ce699fb53446f54cad80ea06bc09e42bd857a544a5e0c1b5260516166f385430a9203a406e80e31b16339c66393dd0b0a357413593de970f133c1ec4b83809208bc3444b218356050a2a7cce7031e153cb8291c10231254e31d8725061d22ee01991d8916f0e146a041bd837a134244ac3db2f520f8c448d78d1bc91c9631d828306191616046948081670234059454f8a9e06e46f74211845a0c64108454f8b7e17242a7856b85a24e2c166454f99ce3754272808b01ae063c2a786a30dc200442a28549044a35cc2b58d21063a08441168da48ad706cc6f744e58a8a152414f82ab09c9153e2a285490182545c14f84e5844a35ca19bc0d901ca337a18fc04d00a20b42156c5450a921c9411282ad066e0d5c2e48543264e13942a78317062a345c18f8d670ad62e1c4488b83112a161439285450a9208942e4833706ae4c9c156854f062a0c5c68b84e5009e0c7c2b58cad1ad9161611b863b06120e0c67e92a71a6a054c2c2858323e115ae6b382ad066e0d641b282a714f233740dd8d7e863f07bc15683370a861514bce831f06b223546168c330c821daa2a7c7250a8a172419b8357264e0ab42a482251ad25edc2a797b10ad5153e2a287250a9208946b485c9066e0d5c99382ad2f6e13942a1973d06aa2c846cf44e58b920cdc1ab93270a8a152439282250c764adc156854306160c3c1aa88b70b02153c2728d692f6e08a418e97b52f4a2e0c5658d1906b61774a71810502ba0504906808909e22dfc6d5838107065a8c45d8d392f1214cc30748bb9b065e54a63950f19c1139619b82ad116e16042a7863b06160c3c2a285490e4a089418b83150466345ca71810502ba0504257848b09e235e41c1815b1a6a0cac382872d09ca13ac29983e71af635dca568d72916f18ec18785c9066e0d5c99385450a921c9411282ad0c5a22dc18b83151a2e538c082815d028213c433148b7866e0ab42a28549044a15ac3168d692f6e0c745c38d192f2204140ae8141098e198a392c33706ae16fc2e4863b0a8a1c9496882c9059a46b4b944725866e0d5c17383810b7e172431d966f06165e74164456b9b6a0c546c0454f9ab2359418a8d711aa90ab65f282ad070215145f1854f167217fc2a18bdf0bba0b4c31d85830c221e3c39292b30aa1153e156863b05ce5e741c0830a855b2f94156854517c622dc45d854317be18b42c18db51b3608dc2b591ad0a9e5e1c689864f07062f2c6a9866309e203948d8978b17820e6c6f9456b855a366c19b83570b7e17241648d8105462ce22a7c54517c617cc2a18bdf0b06082c8d6856b2f0e1dcc1a1979a855b16044a9854317be19042ee85bf066e0d5c2e48d7105922ce42c0834307064aec3d687710dda1d842a8854f0a8a2f8c2ff8d710b0222dc45d833717ca1844307823105460f945ec8d69055a34d2689c54317be18ec95343378a8a0cdc5f1854317be18b45f285831bb6198c6f1837b06fe374c6a98d131375376e2a2833717c6) (q (ReplayFast.packedGroup 6 0x1ac46cb82711ac533561fe8cb508c631ac2e485b707060a6265ac0ed009a0ff463585430a8e0edcaa585c70b9216dc0b184a324ae10f4a87824507060a52659c6ad01da001c1fe846c932f0dfc16446b19baa2c22356c007132e0ff46358d05000e031466c8cb30a86265c1fe85450b3a34e469b82371a8a03a467c8153006a151c2a1954b09160ff41db804d0082171c2db85490482091469a8d3300921ab46a494b5087a02340178101023a1abc35892532a0a471418c978d1a291ab60248d3701d233e401a84dd07d6118c35694da9967151c2a189972a96128c6a54b618c760a241884997932e352a5afc4dd0cc5265e31694b50cc51ab62a1854904d65cf4bcb428381da18b431c8545237a13540d38d16818b001c14180c50d5a001c4cb85470a86552cbbe8584932f151400391d50c5a171c31c85430b6e151c4cb8c6116be5e2c0b184a316c20edc21e80f303be556cab384d70a512d865af978b07fa16125afc54523aa318431c8b5f094e150c2a38b6124860edc28d852e96cb08ac13982a516c92d862a291d5034a31825afc54523aa31842e385430b6e151c1fd94b5076e10f42a291d51b4a35724cbcd21000d1ab62a291d50a86151c6a184451a8a353c1fc94ad18be55e41db8cb70916105cab186990d5a4a4c4cb978b1a920f845af8d150962053c2754b5f83664de24cbc48b0c7233e4253941d2a463452062c283018a001c2a291d50a86001c5af83fd0a8a167405e85bf0b92091c1208d8d1aea0b2c152899696bf366c6ff85430a8a27b46f789ea96bb47546fa40c58506001c6c38d53018a32cc1df85bf017a17242a2837f1bb22d749c597ab1aee0b441558b5e96bb376470780bd0b7e17242a185451b1e0b341538b5d16be160c5b04cb39966150c2a383f9076e105ca00818f254932ce62f80fb008a33541f18385197a036c11c8cb302be339a659c3f92af2122c62f8cb51ace32cc6c4c1492de9359e62f8cb507f25e2c66694bf0962279265dc6e50d4d03161fe80c501ae036c6b38c5f18d632f2062c5430a8e0ff41db8417018a1a6435195631ace52b407d8c5f18d632f465d80c7031e47c265dc29f054a5e0c65d4d678a86151c1fe83b7017a359a062c5430a8e0ff41db8417008a02f4062818f280247046b3cccb0866379c3f3950d048e09046f48d8f054a35da062c0bd1ace3624062808b1bd24a96a5680fb23e1031605e8d891ace150c2a383fd076e105c02280c50d421a5c0538de92383317c35685470a86552c24583fd0a8a16741138245197e32e401b95c1238232ccbc58ccca3e3379c0ef4de98a86151c1fe83b70b7e172466584330fce379c4cb8de92a1936261fe8c6a9acf0ff414f97831ace35dc1528c6b1b1d359e14f978307fa317c6358d67006632ec1528cbc9acf362407d829f2f0601146b38d69046e47046b98d789b130a941558d88a3830f84acf4d898a860ff42a292a906fe36226a9c5430a8a151c6a283f918be0edc65b84170066022c06b80a70d321a5434f80c5053e354cbc18d35054a4aa469b4d53808a354c1f191c11a925e2c67c8d3902a608ec34651c1808a568469c4d878506361c2a189eb238216046ea51c18a8a27b42a189eb1bde354a6c3c283000e361c8e08e19034a379c63651c1886627444f4845b13dd361e0038283077e113c8e094b523e206946c392daa3e318b431c84d11ba652644f251e7894655ba8e0c54513da150c4f585c70b6e151c21e83b707fa37bc70e4df3868e19aa6f7c58313dd37ae31c85430a8e0eec1db83fb094d37a612082ca9bcf010431c85430a8e020c040806d00f6059cabc96bf076d37969a18bfc9bb7058c0ef4dbd862e54ea62fc5430a8e0fe4bc74283850636f470c80070a8a52b48ea8c5f18c3382c2228dfa98bf001ca5a854523aa18e431684d11ba652642a18c5f18c2376c2c18c629bb7001ca5a86390c5a15148ea84d10a86317c6eac6412549374e0af95369b7b0a0c6a74da5809e043467e4d05a95a352a141cd05000e18e414183f9295a55e42538d4b034a367e07d8d7382ce077a141cd05000e0a0c6b98d9b87e25e9a6c3c5c90c760dfc1c183409ae7069492195792aee35760d2862d0c72150c2a38d87076e357426b84a70a57142c2954d5d8b8e16dca5a8167087a31b607981de98d7150c2a292a88507001c14194b51a950a0e68280070c5a0a0c33184638c72150c2a383fd2f32552a141c545000e47546a18d491a0a33e42a18547196e062469e8d4b0a163574abc83b70916105c65b8d4507d633e40aa80dd006a0a0c67c80350a861514954859d0482091469a8d332f2e5caa141c08b1a8a11141f580dd008a354c23194f7050634cc11a944900d21a7c396951509d6063c257852a88c7150c2a28c6b18da161c2314d5d8a420eb428f4d05800e041c68284a31aba35cc6a581071a0a128c2e385430b6e151c0d28d87076e10f4af48ca902f2362e1bf933c9b0f06949214d73820e34142518e189abb041c68284a31c32352c6a0c163034a4b52690c3f91a2703ec2364d05aaf2020c0924ce7833e077a663d3ff014932b6acb86ca970f18b431c804f00a6135a45bd3f70c5a03eca26851b0126198a44ac355235d224624f8524800f37ac6f7850b000d1b6621785248d53041490645858c5a198a003c5850c5a198c0038d05026e) (ReplayFast.packedGroup 6 0x122c2a2813d0d52040ca0e81910d5e530c34d84af2ac646f466446a9800e04141fd86a91bf65e3469646a9a962548c69146939b4a001c62f80c50776054401a811f020a52d434986af1c0a364c69480471c3252c46fc83df24a608dc6d64693818a0eec0a88007020a5df424594b528ae34a2053c007020a5df424583bb018a1aaca5a978b1bd6105c053941d0d2636946944693800e0414a5a8cce814f1a5c3558693014d161e1138007020a5df411b822b1b6a35a4bc0805109f6495a2a7c23b0472360a158c661020904f60828007027a33a4a588cf2827b15148ea95a51bf5047e0038105296a32fc6fc80c5000e0414a5a811f199e037c1fd978b1bd631ac70e83bb02a200d409e841707c60ac467795630d3233ec12a42b1800e0414a5a83fb023e31ac70e8ccf07765df424580c5008201342a782b11af6526c694411f818a0eec0a88007020a5e2c2a4854327ba1ab409e977d091652d408f86af0b0e1aa46b08dad1c3208cca588df900961fd61ef92528d53001c0828c5f296a381234ac3e324a5161e003846398be0414a5a89fb01890eee00381052f1652d4686413d800e0414a5a978b018a529c1448d0d000e0414a5a80c5030a372a082c0070b0a0ff42a2854325520eec0628007020a52b42a185470b0a0ff41db843329b2552c20b84a30b0215142318e011a1633346d58d791b2200d40c182370092161c09e83df23aa37da2c3cdd5142d118e0038105295a16141fe83bb018a150c2a383b708665364aa584a329da122c23185870d2a0fac6738227048a32fc3568cd50d1d1a5666581831a11161e29994cd0306332a231c007020a52b42c28581018a150c6ea8a1708c614cc6c74463818a001c08294ad0a86151c2c283fd076e10cca6c84172a9615144018a170ffe14cc6d48ccb046e04f41f08b5c877735c42c242bd8a861524a6793dd255d0a0e07782bc827b001c08294ad018a122c25194ed299a1a240c18697014e0034a75410588c6333c1418105018a04f40e581cd0c72001c1dd83f92af2129c0198e111c3a36b41f7823b034633bc02291d6827b18e400383bb07f255e4253848b018a04f401980df1c2205640d18cef1b5a01141418e1d07de08ec3474283818a041431c800707760fe4abc84a7034633bc04581871b9636b406f85430a8e0edc20b8c6b1ae20c246c98d7b1aae358415282712daa542209ec463199d04161dd800707f204142a18545285a1672082c3bb08c615142a4810500fa03f41108586820b031434a81590a86151c00383bb07f20edc20b86392af2129c23185450a920a0c67587f50442089c6678d93020a52fc8de8ce52982068c6764105818a118c1dd85430a8e001c1fc83b70d2a1fd46678545235a32cc2a48221044e0204112828319d6056420b86392af2129c02081050d5204f404480cb014e341465c47f58506118c2c3cccf299e03142318ceb0d2a05642a18547000e0eec1fc83b7082e18e4abc84a7008215140198b83297e46f46728cd50d121a5c05395630112161c090920c8b0f013467742838d2a118c2a185452716345c0278053170e202440287f51a620a0c25885871a42332268bc00707760fe4abc85430a8e0edc23180411a2e333c690d38b018a1a540ac85430a8e001c1dd83f9076e105c31c9579094e151401980df170652fc8de8ce519aa1a2434b9563034633ba5c1c0c501be00cc0ac800700821aa404480a70d2e38746bd83ef170532e665c929c9a2f18e411396be9a0b1514025804523aa33a2676c0330a861a34055869904d609c4ab191cb19b532e6003854523aa339234ac5430a8e001c1dd83f9076e105c31c9579094e118c0628ccd1a2e1a5434f8cb918d636446908ced01be35c46bc82a52e0a063c0c88d049a430eec00383f90c7255e40d184a69a0b4de46934cb98c72001c1dd83f92af2129c2a18547076e105c2318ccd018a037c68b8697197e00cc70b8d0519ca35e465c8b829a2f558c68b4d058776118c6668cbf1c2e37dc06285430a8e001c1fc83b7082e18e4abc84a71a0a345e0d18cec9a0b037c01985450a92558c34c8221044e32e412a4cbf9b36001a1ddce11018a381407380070a86151c2db84630b8e10f41db83f107b60eec24594b902b232fc27387511a0a333c6fc8033009633ec9294d05800e150c2a385b70b8e10f41db83fd1c3932fe0628e05000e150c2a385b708c6171c21e83b707e20ff41ed80830776122c6f58e1d197e33ee11d8dac997f12bc68294b919f600cc9278cbe9a0b54a4a604cfb82b2039ca5c868e93f7039c70249e393e627ec1e289e28d53013c35444638b0a150c00383fd08c615142ce806f292d339e2a18ce699d7039406f8cbc99cb5eb46fb83ef1bfd335602580491ae932e60ac8cb582ae36aa659c037006632e24cbc22724424aba358c0e719d51ab601a803719f50a0e70b94f91bfd031600386ad018a18ec1c185852f160c32062c007018a1ab414183fd18d6337c67085430b0216fc2e4837f19ca0b34bc18cdd05460c546ea8b328507001c1fe8c6b0a86151c1db86ad0b7e171c2e485b7009a03b46598283296a059c21e925703420234120899701990a0e00386ad196632d41fe8c6b0a86160431686390a92118c66a973d1a0a4d6c0d381ad09aa0a0c3584d058a86001c1fe8ce78a8a1672358d49919a2))))) (q (q (q (ReplayFast.packedGroup 6 0x15842c9858107aa0b6c308878b22da113216dc03d007600fc02082db05ba09bc1398e691c9238d473583dd008e36222c3c1d30bea179403a8073007e010403b80792d220f342b091870b26158c2c091ab0b6a16f42bb860f0c220b4c164836f117e116c46645778f1a1a0c337456d880a074c01f8041114a244c48b85630bea17ac42a81d325be231cb8d96908acb19d48d386011205155696f88d888d319049764405a686074c3d2916d080a229432686750c0223da202c1d3080a1934020803d2a021e948b691a703a61e948b6892125c6240a226c1d30c9a19d4931860112011016020803d2a021e948b681d3114e4b8c44f43cda5be23421c8c5d726190b8616691dd058d0b16254847b0a4107c6300930c83a707c40e98041007a11ec255851b11ea178c25484dd127a01d4039803f00ee01e44aa845b12164d842fb92ad0c821d9c4a5876116d615820e9c92f11720b1447a81f1007e461c4a48041007a5404492865308ee19042ee8813256e4b7c17a88e103a65be2162c1f1008200f420b82c50a4212aa162c63d256d0b062e985dd0bae592c4a1428d88ee2b0a145c63d09510a1e2eb946883e3246401e803f11724b7c18988e106860d544098871277a093c3d2919f22e1033e7fd906480bb055c7b1405b8bba179442f40598116035c663970480af0f4c26d405585ce584a004c051009a173c2e182d0800b0124022940d1f663b5c004805500b6395c02e80570bd2472c02c8fa31fe2033c7dd827110da2184002854d1fca10a47ed40cf81de59c202bc0451dae503402b8fe5013303c48e7405780ae3fc4002809880af015c02e805b1cae015400480451dae01247d982410aaa155c7ed8fa3083621441388fbb01de0bca04cc05d00b6395c43688f30146203202bc05d00b6395c0248fb3281a472c02c8fa31fe200144a288f30a9a015cb6e8fda80bb016c72b800900923ecca0685ed0bd601647f8805d07e6015c7f2800511e5017600485eb0bda011476b940d2dba3f6c02e94051fc90176a0680491f6600242f580591fe217b402d8e57000a106c479405b80aa0114a698ed680b309041fb941080af0fcc1f88fe508363f6a02ac09904d601247d9805b235a3e8c0228ed705763eec14f805500ae016402e972c813301247d9805b235a3e8c0228ed705763eec04c82712a1e395a04cc05b10d221cc024804b0ad9025e1f896dc80b750340248fb30aea3fc40228ed70aca0aec7dd800900b618347f280f107e611a42168fec80b70a7c02b805d00b60b8437987210b1d00260228ed700923ecca068d2f1a5a00240788fe5012e0b0416182c501923f542e895071fe2001439f895706d220da04bc0451dae00240788fe501d6395c0778fbb00fa01247d9940d043a088ca0d81e90aea3e8c14b8ff104e200144364009808a3b5c0248fb3281a34bc0048096800b00143068fba812f03440138025012e02648e6962f07a500260228ed700923ecca068d2f1a5a0b0415d82c3058a569c7dd8fd50ba2033ca838ff1001250341c8840500861f0448282870516459c10d88b303e200ba145c0450092012c1e6894f12ae17f422642878f820e4496983d1043657bc45981f192ae0d740b588da8013503430691b91fc900160248fb3008a3b5c6968d2f281a15dc0248fb3008a3b5c15d823f01de0bcc1468e5705163f3c0228ed704d6001402b805b00121b5c34c80a5030e0e147ce400980923ecca0680091a5e34b42bb826b050e07c47d14577857653ec2bb92dc88c70a9416f43bba3ba4e7410e4337892e18fa167c64d134d04f609e83bb059e56bc217950f08c6161a167c3bb059e0eec3168337020a198a19bc3370d261a6c09e80d50b0e16dc2e482950c760c340b1820103be52f436994d28d370e0c19b469387760cdc09e842f2a4204f41dd842f0a4a035405a80230c72148419b8007072e22dc25445879b26036c67743bb8776118e1c2833687770cdc09e955129ca337c06e8d8e866f029c09e83bb066e35121ddc13d014e150c2a480dd01d2336469b81a327ba2d8219bd4d11a9504f609e833701c2035c66f80a71a6e03540d092f6866f0cdc08283bb0b090cde19b813c877704f4167833781c6029c6a280e1070a363a167c3ff01aa11b209ec13d059e332c074895319790b3e66882cf2b4a32c2167ccd1014e32dc06e80db199632f416781050c5a059c33142cf814e32dc06a95be827b04f466580e9197a029c1c28cb6827b029c65b8d4119a1029e06f80d9014e536465895a519a102ceaaa8790814f04f405386b1016615242a193dd2f0d04f609e80a7020a161209ec0d9027a047c6748007014e041467b85490a864f7466d854d0a8a0b3c66b938b19ba159c670831917b50b3e1ff800701b204f408f8ce90716029c0828cf70a92150c9ee8cdb0a9a00ec06a804f02c2021c11f8cdd0ace0ac4391963b082e527a158c06300c21c5c2c6413d814e023406a80d105ce566a08fc5450a8e0b3a082c40118d503163718132814f0394073833719d6363c04694e11b25001e00380c5023e029c2318cea814f001c08294b5014e34a4a918e18814f001c08294b50562387409e8693199e0eecbbe848b018a510c1f180a6827b001c08294b5023e364c2a78586814f031400381052f1652d434994a7014e1adc2db8deb0b8e10f41dd84172efa) (ReplayFast.packedGroup 6 0x14c2419c39d2285209e4398879105a207c414885b0bba20e4b748833110e14c441392f128d22082443c40f00a60144010806f00e21204ad5937f0b6a21b49ed4879903e221c449888d1132013443c48999052207c443887308ae22340c9923f0f6e1a0c9a18946912701b403581de911b014c026804f2ed23f7243cc8791dcd221e43e881e910b06540cb8f96910308ac983846290fb0134027887c903f21cc40f88fd2d4a4eac451487d9fc63c7c43cc05310fa5daa439c87310f121f6029804d009e2204222887d1fb92206029804d009e3f8c43ec19706fe1ffa43cc01f10eb00740bc4873905201b40358053009a21cc43a88e9103a077c3f081c710f2414c2228ee690eb0be42a1885b009e21d440f887d0a6223e47f68131114521f632b961e90f301b4035804d009e3f8c78f819103be416243ac82910e601b40358053009a013c2288fe31e3e077ca6b834f2ed641647599111030e1f1a439c85b00d600742f496492c5a46ba438c40f248d20a642d88fb10aa14c42408829122221b6029804f09e221ae32b84d6905324ec321882905b622aa434c053009e564242dc52f10b5219e7ef84451fc92186026804f10bf06540c98ed690b72154026804f103e3c9c7f68191032e2166920906290af014c026905b1dd2111482a485580a60134bb74851986247ecb42484f849e0d1cba0484782ca127c423884b8cae13f2423c165284d21064208eb107c23aaa420c3df07d63ab239ec73d0f2920de1389509001e07ca19bc165066e4fb2409c153030635fc085480d87160f741d1480b8066038c34548038066035c3404801811e142c0bd477588f2195c95545698ad21dd422347ffa24a3c4c222912a8ff30ffca1c47eb87ca0fb489f47dd82ca125c9f646e3802e595cb0f45ad8bee1d8439d84530b59161e20385f7088d15de11683190adb0ca4a7f81388acb0a9c15290aa8ac73bf477882a31e25141e173939d058e476caca42c18bb6093416a82748147009c015818080f30d4c1854077829e053487f4075812a06040bc81b725e101ce5578a6106ba29c202dc037277d01060a78134807f116c995403d8e1e49cc3ae87b12492141a01dc31729e900c68958e9f0836448200cd4ab087d005e01d80190c8217740188017007a00fc95b831305ea0d0c1aa86e311264b04b50403b8ada00c447040198ada005c039803b003200fc020807700b621e446882c10ac24d4410e8899117e212c17988d905aa164c3ee88d50146083c737405b806201d4039804100ee01e402d93511295016e02d885f108e0bdc01f80410ac216042b680170b0e164c433405b80b6158c1a387eb0bf20b542bb803100ea01cc03b80790aca252a3f5c3470ac622c49f792b48ac7005c018889280b700fc02085d30ac6016a3ecc5cf08751f060ca81971f1d1c8612982ae8dc7005c129824f10811ac610791f48d5b3d5c73c818320211aa693987bf2b61159601f80412c9615842e995da880b14440c040318ada10142b286ad0062005c35488792d9e21d2354c56d0d511ab632186410582244a2b2c56d080a00c400b86a910fa220443c93110f4a45b42b246a9880a00c435488c71132190c97346a98062175c1b08699069210143f580310bea190c98e87d88d37190cb45469986c21a6a2b2d74710e910162b284050f4a45b401886a9234d159620287a522da00c4b42922d114e00f40209500880b101401885d70bea00fc9a1866f068615943dd87610d32461c40092b9157e234234cc017007e010443e88ed0ac24d442c0967d109d15960188459a3d2185c8d3440588b200c42fa85652d0a005c01e80412a0210122b2c45b0bae005c01f80410f761edc3b086830c1e184c234866f0b020b4c1a185612c26221c16a885e88b300c42eb803d008254043fc84590f6e1a0c9a1866f12620d2c9a8885a88b3246c3258564880b221491688a68063005c44686030f82101448b86990bc600f401d8031003200fc02080772a0208744588921245a10243db87bd12561a0c342847b095224dc40584dd0a6e19bc9568185030e07340e5834b08b238d4a6d8e368d53005c01e80410c965404442469b84a65d5a34cc699007a00fc435835506251a662028017007e245c44688f1230e250c32092670ada2362349c3470f65163e32192fe880b22c400b888d245a1edc3419311268610122c3c03d007e0d0c189456d807a00fc1a7918e8aab469c226d1fb23d10b6e2fa83692639074e3d28055a2da48ca00bc2db00aa0d1c12780172cea1e948cf92b705ea0cd202ac05505b6005c32181d310d647a43d2916d2e8e211a16dc2db0aa910164a182c111e10b6e00b864303a60b6c1a197450f4a45b496f923311310f567a28f830a663e121e6c7bb0ec25b5a16dc03d007e0c4a160c03f008217a42b1401b8bea184200bc4050ada005c020803d2a02074c01f88ad114e15848c38581113a22c416085f52d0a1eec3b0860f08b622a200bc56d080a005c00d82db10be01561aa805485b7074c2fa8041007a540401f8561230e158c2c985eb10ae213c204885908f6113442d87bd08b61a14956401b807e01044a185630bd621aa00bc405002e006c3db8041007e11344a185930ac1006e0e987092e92155200bc5e500ea005c020803d0ada54040a0840503a6006c01f80790bea161c1a58347079a)) (q (ReplayFast.packedGroup 6 0x9a426b4d0b84a6466a684cc7515fe5ae45dc4d0580a20904043483f82ae20fa67dd1992b6133de12791ec99db06240c38f4498a703c40da930b06de05f258dcb1b1cba40b40c48f3c96372c6c0c28c5299d72df42298b5a99cf116c22889ee99cb286cb5389d883b308ec0ab81d9065533861b381f6957b3a547b78183206501ce03983631579337e50a89c506ba26c266ec1031b79336e03f808505e5335e32b970c999700fc9d78c24807f00fc5f6845717cd2af65ec835b184d0c7e2de85b5063d28ee55e8367159926264c48a3a995b32b46138bd906b22dfa656ccad16860d9c5ca4cad86c20d745984b1d86be2e741b58a5696272d2c522836916492c3e1ae96ee86bf0d841ac835f14cd2c2665697789607070429b4af9a086153481b4aed893a593a56dc0152a4a0602563c085010213f22c8c54d07d2164251dcae106b22b2a4c4c36106ba2aea431cb1315b62bb466b8b0f131205dc6658b0308f62c2458e886302e605d451d88f1038e4d2c323836f158e55cc57c4cd988b64f5266bcb1d16120d5c9d8875d241d2b6e4c48b1d1612335c51d8adb06e62b1c12986030692466a66bcb1d0f42262265cc901010e07741c34b1baea63da2584cb13163632e46658b03272e2c6c4c48b1d10c6333c584865709e2198c2c096d70f1a1a0c3378abf068622cc5764ccf8bea5a143dd87b70f7a1d8434186850c2619bc29c82d306864e6a665c643163a2b6c3268b1b265a0b6c587968b14760d740b98aec998f0bec1044cbf846e2dd2199c25306c20cca65ec41312951e9e29c87a70cdd32e622b8af8996718fc2528397000d32c62288c708bff17fcb314c399962314422b8c389963116c2298c6899032eac22d8bd898bf2874514845b13c1314e79e81871c792f6e0c48e5a8c2b176422d8614970f020c9ac4b85848a0c3a527c5e3149e4b1a5c1c44d2d091e0690c87a48ddf17ec2fa8b848daf0ff41c783b8801f036c37986ef0dae1a7c3c0800f01812dae989830a96c700cc070925296c303b4ad14b5d829e0f8425884ec91ff17dc22b88fe884b16ec2e184250122551259dc347139129d6a43945493f70d3c4594501a76219e433d875d0a01031611594330d460304006800f0189255e0b284a12a7d254626181ab027d04e60c9831702712536975865f25f525061b093c09267090c185426184c20dbc16649298caa13c41e784d703661dd248fc15b23b124562f1834b256245fa47fc5352c9a183a477c1dd03b6021a466c2d52bf122be1d58121005d21be07e948f075e11b2424c02b005a0e5426c8124908b00cc01b8039006a3d3471a84331e911f5e3eb834b10891ce632e88b68b570d3c3028355068616ac3e4884910de1ce42fd919b1089222e2eb92252d091ce601980350b4a19bc3d786c3031916ae39c85ab049e237c324922e8e73179401980370e71154e01b80390bba154a432c583105120be0478178883f00cc01c84070bb2114c20f48298f5248449714807826248ac8d2478381ea0bca397c3671199181630288650bca201c1a5872f0cd61e948b688af129a48cc4a8472f8c0a2194403834b0bca00cc01b872f12ae2352397c643122a181443288070696179447f8039000e199c17c8829123e254491292e28c0b181401b80392af65a5c4a0460591fe00cc01b80391116181447785e3126655ec8ca89410e5e1ccc3d692ed0c321e0cb1688d48c0b25444a685d70bda20bc47f888b0c0a00e4003921d0c1224a4332840f02e6174446a824b06c227ec3d9482f929a175c44588ff105e24cc4a893a50f761edc3b8873b0ec21a0c53a93672dc230c44a088ef0b024bac48a4a75806e00e42a9c6410aa527ee1a4880692af093c39cd2b104f5193e08381b702f117f61118225010a00b41e9417f8c9e0f142fe840b08ee1ce42234017802e05fa4aac0172f45253e00b8c529297005cb214949802e55724a3c0172ee1251600b95c49287005cb5f493d802e5a4a49bc0172d5d24c600b96b6925f005c8d0492b802e5742492c0172c49248600b95ee9237005c6404919802e574a48bc0172b15244e00b95888e17005c385490b802e5272482c0171675240e00b93389113005c4444485802e1212480c01725e523de00b927a91eb005c94348f3802e485226cc01709b123c600b920c91db005c8db402f802e00ba043c017010d2386333866502f922b630188ac919b083c46648db95ca0d244bf48d98532097412d817891a318e4b5e8006919b47d490896ac918f005c1ff9274917f053409940b7810a10ac05b8203077911762ec845c8feb012c3fa48b986ca4e3a427c5e5109d20de118883688c7036c23148b782ca4fb2459c2f925ad22c631e95e2915b192c5b148a98c825a7a3eec6350fb9161e2298586914f100467348a58bca37ca44fc5452eb504660a4811880f30be403c489d8bea29d244cc0d72e0921b623c886c800b011c002488d834251c213bc5b104ed221e12b95e690fb563c8b248798cca572a439c0392a3d216e2ec962890ab005c2018247250d20fe11b94a28233040c08c48338aea4b62416c2852b351fd607387f49053195c9a9482786925b8a410c0172cad207e23c84f1094d207640e890f107e21f440e893f121e115c4ac481d90e620a442d802100e2207c43c882d104e20741db84511066208423d885510da) (q (ReplayFast.packedGroup 6 0x334e1538e488c6b06c491a439f8cc613ec27881408423133c0a2401180220842055c0ab1aa218d40a886650b9616e43338e0d0a66385470d851f0a42122c24e84171be210ec1f28cd31bfa0e2c1cf87190d66023c0c081010239334e332866719a60434b0e4d1181460f42669c6650cce028c1fa862b2e1a0f4231ac6651c1a34442998e15026e386a055ce0d1e923d5c69780ab0916199431a838519a60fdc1fe929f094a148470a8d991b6637c420b80e9046e056c4394cd38c56198a055cd2f1eae38343328385070638546cc8db31b9e0fac074823702b6386c29080ab1bfa37840ed88e08157105c245804b10e637c425184331a22334c0c48273015537863328e0d1a5e385470d8f49070a148420b8db302b6366411b80e907d63d5c2458de103be068467a83d1263601141c48df100724c3a6f0c5cb0b724c6c9ae4d2f9eae3834697838509f2198471181671b3218341bf83831bc23da49ad8f629ed317342e086672eda4b441af888e9ec7373c6f08d990b9a17042dc950d010e334c14c80ed04e633d416682a7159134be0c78f491ba634bc1bf8de11ec604040818d1128b2386a7b1cdb30cc236f47114f578cca147c70d4f499e92067c4704f4d8c6a18ac20183f709a13d2670d862b0cca5c3428f4f3d8b6e171c21d4ef1860a0cda76cc3070c7d3ab602480451db13a5674a90bb046241c274ac233046e41aa737ce6f1d2a08e4115909a9d2b39bc843822f217d39be116823b046e4242735c22f04763ffa734d00b045a40aa72dc1e523a539260e79291018138f64a48403264138de0d984d09c6b08fc10e413384660c5ca8186fb0dfa1ad436a94ef02651c5638a834c9c2f052418b95390075384685e90fb0c1a441a403c64b100d383e1b5932e999f51fc1b895c6973f115c5cf40c5854a03122bbc14d0aed317e1cb96ea86b70be44e382f9139e269c02a863124761eec3b089cd06b626f44d0845b0b02198c26e8cfa86b70be41ad89c90c7a01544d389cf24761edc34189cd18622704975918707660c1c33084a8936f0e9c017435b85f201544d389cf06075a9491d40cb82623ea202ac2f90196269c02a81f706ce273a02ac2f9019627344d387df06b60d5c17d89cf138e01544db89c118be198466789c31aee0c0c4e489bf0bae1f7c90e96e9138a24f446a4d778246337e09d8d32999f16042eb89cf2d0a1eec3b096e1137d317e17c80cb139a175c1ab86310cc613c44e18b830c82272497589bd08b6333a4dbc2f90196269c3268929939a190c2aa4055939e1f7c31882d300aa198c4db890109f213d449449b789f613dc494c9c110a2270a02ac5d70bea160430880550f15235e22b85f70816111c93291e88c2b23cc21d455f8bae5c9c8f443cb87561582065c3cb06ba18541aa898f0bca0d0c50e8359134a205c1ad835705f60e0451488d7019616041818a2312524aea181c5990b26166c68e9673010d032e30a83cb06ba0d5c1ac89a507020c0c40b835b0c62198c4db86430c8227fc51185610abe0eaca4580cb122d26de26e83cb06ba28a450e936113e1235e1e5835d1452287431888d70cc613ec27b89ff14160a1c4f848d78c2a0f2c1ae88d706060c1450e835b05f2160433081690276282c4db86430c8227fc51191870b2635dc513977313e126de1e5835d0c2a0d0c1aa898f0bca28a450e974512535b9c3d648d7870618561e5835d06b226941ab861511ae263caba850691af0f2c1ae8a29143a0be4bcf86150bb607043d3845713e118561ab83cb06ba0d644d28a1d05f218c41c382d305da0bac1738a29131e175c127979f11ae35dc62f866f0f5a1ba43b082750c2a184c0f785810be60c4c3318a2702ca252499048d787960d7417c8359134a0d5c1c382e7131e5e7c51485d705a60bd4127972f066a190c320870d13fe235c51143cb879626e230fc6010bc60d1c127922f0cde187cb0487ac8ad337ec66f43cb937626cc2eb85f50fb60d6c1ab82fb05fa18f431883cb1352116c6fd8ccf136226bc293892b125e14944d5877509e224a420383bf0cc626dc2c086490ad10f2e4d985d706c226443ed835b06ae18c46fd89b11c22383c26e8663079626bc5c184df199e19044d6844f136a21c628d887087970bec31e86310a4e24bc82b84d50796553c09d81af12020b1a708c5d706b60d5c7088527135e26ac22b8cce9c2316043ed82fb05fa18c49788171135a246c32189b51706160c4d789b712424c82707c5d711fe26aa6fdd21d13550d6e6fd8e0f06c60d6c4dd4e0f92ea0d744af4dfb85f225844d38369139d37de0c09737005d37d62a185eb0ba137ce9ca91e327751a4e127869296ab467c8b682f706ba2d526f7c5f51bcd37ae95d866f0bae327a6f4c5e52eb1379e1278347233537669ba922c9b57041c9e24da987f250e26cdc63d0949364611d803502a609520aac15502b2056c79d4d8f8932147a6c4c09501360b326c3c595010d35fe21994089af703f40494d79aada041c99e882e96d7059c27e4a3ba83609045b54419810210624c4c989147508860f582209aef26a44f0835d1379359e1ac89ba9ac72b640988b069ac32f4c0988c889abb3b8c80282a52029354e0a981571e5934d61ee91d6978f1934324864b178d28ee51d8af29a67076c0b444ef87d613ba693c0ef010d3486b9881809a2f) (ReplayFast.packedGroup 6 0x290a946c05103d626da7c0ce671d7e18347c091649b7b34ac70f8ddf1b7a36ba101c20328954a1e01a92bca50317d45e3927ba8f2184a93ac5d50bb6218a2b2c565215d499e078930aa49f041c0c04947a5e2060243ac875128d3fbe07d96649d7f3afc8324de19bc2419a714cfef203537f66fe8e28a493468cb324e259c4a580c8194e25957a061c0c28db31c493fbe7f78fba9cfb39f480a4e51a69605f2716ce51032238b279cc50b26a90c7618e8fb685ff0bfc0174a7f811e0cec0bc49719e7240ea4aec35514fd0abe4b0895f12ba256c4b88977055d37f60728dfca48317b414c50d18b6a5b2277ccef921a1435621b80f7087d0c7618c831d216d42be86a90af01b63c7a062c0db018941de01c803720ed429e11690a6a15f42bc86a522b846e4952846c597010d15965a685638aca158c84690ca9d9f064c0ca8ece9fa33f447c751ab92c2259c940895a9ff341647c0cf8103063aca7e8d2cd0326459a7c7cf9b032e3b9a79cce9b03063dca760c60d1d82060c7c54e77a0563f4470bcf8f1c2e153272cd0c723564062157c2d5055d38e672c8e771c72061c7aa4e59a01e39640c48f389e5709c47fc4de19bc23caa857cfe321f242bc78f9221829a34fa73bc183030a39da90ac1b126bd1f662de87d8a4235df49b7520daefa47128f8c441004e104499f51ed859a522c3ec512f854e44ba8e9c5f30bee27b2723cd071c8e40aa7c4d1ad04420c3a75fcf8903063afa8e7c4a10a8640d42b04e67a39a4062720ce411ccd3f760238fdca287450c76351cd9d02060c7ad51c58b6e171c21b51c18b6e171c21f4cc7998e0c324dbc8f3136e44fa663ccc7062546de82c9111030e3aca8d5c1871d0115ae2e4856aa11b0aac84651a18a1614828cdc9170619456686c81be951701c403684fc94ff0c34189863b0501114e53d8a7f08a62a2a69fc319018933166628d3e9e5b0594a074f1787be3cb4ab081911e2d38560238e149f570bec1874f619cde3eac3464e7b807200cc73d4f598a1e147a1c7c3fb071e13a2744cf6103063a2273ece7d03063d6287ad13d22b13dc61f490f49e7f3acc02c8f1e851b175c1464e979e7e391e0c48e609c83391c74b81831ee1341e0c281871c8133fe0038d0719fe055c439517f848e349a8b3ce5503063cd28b2d0652032183482c45658aca158a757c1831d5d2dee18b91d896e70a4c88d903482ff2d6c5b88b7b02fe2dca7a5c15723ad39b67a58ff9030639b288dc5b70b920a6281ac307066d3d1e8328ebf030e446a797d569016916ee2dd93629c87390c7978f429c87582c0c381851c853cbeb038e629ccf40d47a381891ccd39ae7978e6a99cf3394673845713a10f5e1fa83d6a2bf17b421e5143830638c2849c0ff002931bea9781be84c717d4637425f858e0b3402885cf04be098c89f4fe7a25e43f418b8fe69f7b3ef4871831d21250a061488280a27f00bc26c8394a27b0fa41f1913c9ecf05440ab8f66a20b05440ab8f60854309b41508058a1b30584a974ffb82ae54d271fc035007200cc71f4fd79ff64362788c19303223c4270ac04b1c293cb61ef83e51fad39ae7358f2d029a3cea53fca7b14fd43fe11382231cdd39ee7528e7aa1bb01240238f8c9ff703947fd50d99ff603a40708e60a10b183482d47eb87be1faa838d08520e13f467cb8e1720453efe7df90ef1fa20c648544fbfa1b23efc18a8faca1b30c5c18e9096a1330c5c18e90989fff0c5c18e8ffe9ef700d401c8f7a9f3f16f4b8f4f8f9f1e18347cf4ecb808e3b2a442ced3110a3f427d5c0471f553be60728ef8a05740ac79f50d3862a3e32868cf571df13cbe0a88f2ea19f052c94681ce9eaf03a47ab50bf812a555a754c08b0322042c72486cb05aa52ba752cea90c1a3a9281bd03707ca0fb4868506d846608ec836502b9e7218347a34f679ea618347b3454da01a183481543a5806e15341f483a4a177200c34f93f89f57012c0248faa9d9701240228ecaa0e341c411a9104a10b08cc11d908495f32be47fa509b80a208fc0435091808a3b52843cf49040a025a474c45b08ae23a2835c53321b938de71b84d69aa308ec6a8405d82aa017209ccf011e2204e47694e6b82a605440a48f909cd339ac734505387ca0e8a693c04d1a4d3ff61168ffca06f43641f490cea05b2c3c59c501184860c4a7fdcffb01be039c73e4ffb9cb2038c80a4e299c523b6c06b8e589c4f4044713902c94f7116c22b8a7a9dc73fec7714e2781c60374713502d9cc2035c771501181be039c06c8e2ca01707e41875005a1b21a548694ffb910a40ea7f7c1911dfd3cbe0ab814b1e5d3be69f293e31df138a606f80d91c513f7e5e38676939717d4b6b8bc713953ea61fe838d012e164c1e94fa385f60bf448b892107293dbe2dc85cb08793da695d864127cd3cce79f8f3303223b126a9c23716a605346a94f63846e054c5a94ceb846e33aa2bfc6070afd33ae0a9944f06552d4e9c682de969b2d346758b529eaf036c7714f4980a60fc40434f379fde064c89c4ed182a2073a711d1590a66457a188c051062138560228ed09bfb036c0708e2687a34c6c1e88393095537c61f7800524a537860c88ff08623245c01781e5062136ce0c88f369b33064472b469580961a52005c03906561bf438087130016494a6a8c3ef23ad34be0ab818f2f71)))) (q (q (ReplayFast.packedGroup 6 0x13c428f8665108e149420786572c3e120420b81d50686063c0b981710a4e4fd4af2891b2cd20bec48b927507120ba4a8781af1062136c25c89210876334c87f8c231cfa25c40e7869499a70a7c8428f89044e1a54611ccdd0c1a3b0470b46959cd63f5c73e89711cda39dc7448d53065609c437e8ea51d6e1c4cb1d42e989e21494422851f0a4e57940b8891b24ea0bec0b9848109ee13d477c92a31bee10cc07f8087044e1a5441882e91cfa25c40e78c228d2b3be414f883118460ba66698d03203a0ba481590131fe635b40a986950e01340e7418183254d334e3068ec120cd308e77c8e7d1cda416c7578e8916a60cac13887011d561a5475b4831a7de2caa0eac38303a917c641e8c23106115ee16a8af283ab000c27885252a9a147c332842d0cae1204305857b2c4e4fd42f896112c3e0bd427a84270aba113c1a184dd06aa49d445883d30c0e334c6568deb0f5a1e943b0916d233e184c1988f6714e207545ca4cd3a4ea2dbe964866e96570bd41ad8055066115ee00184f10a3e05c432b84812a9a5d9c33293f50c161494213961f002e0dec95184bd85f637da1ddc10d278902a67308f2b2029000e0548661299602a4001837b07061984278865709ea0eec3328481116e12f42bd43bb800602a41dd4495ac0a40ca1c7c495071d01760a8805c961f17747b44a7f86b22c3a202c09d080923362ed88cc8c9f02543274a458bae5b82401c0451005118e1158462845308a4a0141498292515a2b5c5bf0ad525de23e9738925708dc836488181ca3d5a40cc3551f89204e0b18c6c884b172c21247dd881a59ea3e0c62f0fb9080e2cd82028d53012444045a986c65aaa13bc5a904ed15eeb0f84810cca1aa467386b90af51aa602a912a8af719948f886a8897b1ae47c043bb8cc214bc1dd40a989ea13c40548465286a12f2054c4f508ca005ca1a942d1fde204c2bd84bf0986199432b84811de213c427a80030cc20dec82893f50c1602a2157cef70f823b340c98eda815339ac32b84af02f2022415792cd1fa23afc7338239259a38546fe84170152450c71082a701820f8c3518b6f10321a32157c179004a2dbc10e82af0ac626922fec3630bf90abe2fa8179004a0d0c1aa8b6f043a56ac157892b259a252e1b58363162524ae1ad8977232651ba157ca45055d204e7f784f5286a005c00188130a5e386a409c00309ee13c432b88b72e02000c29792c51e8d1ae631f93f514fd1aa69fa860b02f11a96305817c8bfb1aa4198457ba7d611922bcc04b1fb913062dc85cb087d12f6bbe91c0897357eca43848309b50eee8ab90df0c1a458a00ac015207509562ba85fc839f0b544c4401781e25992001c003035e06dc02684f50cc2197400b866502da12048fb95cf121624ac31f84db07a6170c0f5857a802f06d40d78095031e005ca6581cf069e06020e7c1012085005e27b804d285a005a001c383000604e62788f2c802b3dcc74d90ef102641ca001c0030a4e47dcae784810cba21a44a5400389e20dec00184c1099206fa001c0031df2063c27a866109ee0054027810d097a04e42bc8181011e03fc7c0808719ce089c7038f8120b23abc0e786cd0dfe532c31f8055065643ba09cd20d0c16587435240158cc213d495180031df2063c73581bf1c2a12e435c801504aa182c02894d723925374a7b8d03294e533c92a4015831e000c27a8661037e1ae427b92a3095e028c1da801520ba023c05c807d030200a41dd82c70ac9005670a8e6b1df203fc7c08e7b19ce45940e786c90d6a04e470380150302040469293f4802b073c3678089002a39241139255200a44f489746b98972483430586a52842023c8288181020236f2352d1f11ede586a305c6672721000e27880028af3199c2bc40c78d921b3434f80c71e063b1c7948d911e3515e619d89550c7d000e257966500d61a94a8d84bf0372095423284172cca03541ff9435285a063c0018e6719a50956333833b12aa4142001c4170152028c735865d0cc20ffc22784dd0af24b3475f914322ce388411c860b054e2dbc595826b05be1bcc35c82550006530a595c343195a262429a8b2b0eca1a0c9de457996de42f491185792bf64342054cf431cc63b9c0548f9a99a73a047dc8efd1eb6558c9428790815302a43c84b6f858e4c8498491dd23b6434401684e88d4b2dbc83140a98d6e1aec34b86a501520b5444c4b6facca03541ff9435031e0dec96290df22063af489b8f2702ae022c6694b3d862e0c547d84b2b96562dbcb488b3ca17b088c2b181f6a0bb023ca04956b241a0dec1a8818102020434821cdbd27e93dfe31b863b1de1337666e90bc9ecf2c6416a8b7e8837455c75e841b22913abe7b391049c433abc7bf4e17a0ba40ac70b9042851f0a3c8da807d0411382e7058d970c1a388200dd1fd2406006a955d12d2c7e4332842c5b50b7a0b22811d067210a406a2a6c54d01ce039486b454da03603a482d411b82a2046a174c54d20450b9617482e5010d3eee7dd8fe50c1a3fc2953cf5d1f1618347c1511da1924474306911299bb3eec8668f5d19ba43827fdc15702963f0a007c00f05bd3d1e6fe8f2721be3af488190631fda055c7544e59a36e39643068f46968f0c5c7fd4225a8362d1c11252a5820e0be40c0529d8486331a948d59b1c85291673392cd13120b54521ca45161e) (ReplayFast.packedGroup 6 0x7b477e8e830a2a3aac3328883126e46dc22b89a38696236a49bd7b312262cec02a900b0c7e388c32a85831ee6115c4f6491392f60d744bc4883910623661a5834915e118d60f68f1a8b37192c32689ae83db096413f81ed070e166c8168173070e03f4169827f089e199428a846506f211b4b1a808307f2508c2528889281e4a4431a888323a63dccbd98056910726e44e6835d145118d688488831ee65eca2cdc1ed070e09fc298902c89133e8c7db43f3ad8a44220f6c2592bda09fc227835703da0dc40dc8373223214649778ac10b02166cbd9848907e6164c2eb89ca8b374464721940f00f639da244d7b307e649d41e643f39372268c8a989cc83db236431a835704b257b413f85310a324bbc2448ac10b26166c0f6836f02f202541bc83f300f6503c72141ed84fe146431e95cf06ee088c0bb833f122607fc0f643f3a35624dc7b483f30f6e1cfc4e6898d0e1233da49bd7b32be90fcead887b70d0630c41f991811381236613f825911b20dbc29885190c7a12245608179004a5cf418548d984fe0ddc9ab85310a324bbc560940f08024ff2441cb1f144248a4514427f881e119212cc66511b20e1c173902b1d063aac77e85170a2a2ff4298817302e205b44418593201618246fa825904fe24dc83248839106512a5fec8d920563a0c28a85171dfa3aac1c382e705de0bc413586652086063c0b981b320ba160480590670bda457c21b8285072e495c0a3805520da416422b83491baa2ff282cd0591fc641fc09990f8a0db0d246ea8c2aa0cf3aaca04906580aa46dc1a48ccaa0bb3a0c28b866520a33abc441c663110609f2821d02b1e5121be4378464a05b1464a478ac0a05723641c384650bda103c178837908da0fe421f82851d5d4076b4289ae91b3236478dcf1b1d05405623489dea017196c31f48d991b20df423281b9128a17b499b48d988ca0df42f6900b09122b0446c9013880250d2805c465081e5a627f9c47b094d0f361e695b09fbb03dca044fd1978e19d2658cc3919613ede39f937315713e8e39f835d1f453a967528e629c47388c8324fa386d229da7b9d27525013a2e7458e53063239ca77dcf7301ca036477d4f73a02e036c7724b13a05a2c4a6a8c15b1aa13dbe0a68f989ed32f1c33c4f5d99b650e27adc97506ca26ea7abc1730a613d0e29892f09e571cbc46a4f298a623a0a78dc1b90a610fceb8d898083f30fe41f9839483cf07e418540918ba202440f34f03a3020d748c989909d273a4c44c8f0c9dfb44c48958533207d3bde2de82ca9dd30eac9924edb8c9619345e14ecd88ae46da049d77f01253b060dc92f09d6f30e46524eb3940627a450b864b0c02177498640779ff601dc7cd4eafac6a0c2a755d115206214cc8884e839d06418a2c8c2350b213a962998eb29d1309640174e83a2ae14cc8ae4e81820e59fa73ed21b268139de83181872ad63af2736c641261939860dc933c9c933ba40cb8f9c8b9712042e54e2daad64b1225cc4b928aa5942710c2fb2015385e7ae81831d0534fe79090d721f642c469f8fe49c0f02bc4db4dffa2863b9a6f5cf8721be440c8318ed12b260b8a658ccb118a9378e2f28d6c9b7b2c3c6104d91961e32826b6c24f2e5d35966b2819303223c4a6b2cfd3032a3b5269ac0e501be3a0a698c239046e441a541ca83203203847314a8381ca037c74047eb8fd643d2410c00707d20f746ff46e38402021a001c003150615242a38d3510621b8c410806b2cca2072371cd3500062a0c31d86570dc6142c43448318a4e21a44974003950634d427a84f10b8e18e42a28547000635b48fb85191e5a0f4c26183550a8a2c7c156863b0a860d0c1878d65239634c441890990e7d35b61aa8d350a162a0c15683811a6a001c31d85430a92151c278800310d224bc796830f1aca472c104807d26b60decab595eb26161cfca1494d50d2a378c1f48cc49a6b0e045418007007213c428f8d931b5a08dc70c84c3097e04f469494c11bf2053469a4d53a4e6560a3d3c5e308a21e9a692d3ab1771340e90d918b0cd9334e3d089fc984700949be4a83869e334c278865700060d0c1aa8a8313fa2c146118c0c9507190c9d187a5248a2a0a66ed33517ad2a0e66e9335241e2b7c5e785e5049e2a0cb0f4cdd95e217945cd864d03e23002669c4f100060d0c64193a30f4a467c1a7834318660d54591824f167d308e2f28abf0f4a2d545df4b3fa2e22f92541c2f52e5d29fe5418451151d20c68c08c0d18022cfc9d146b9983a0d745e7460b8b8616d421e9455093a147a0e7c5d7240e1f4a08fd0631fda064479340578bae561c3e940038702073c3168003023e182c2a286390a8e13d4278954d00ad182ea5a8da51e7a5d8208fc003039e182c316863909e2553408f84da8d2b29fc1b38b128c1715242a3804f09e2147c497942887bf3edc85b8577211502ce1ef80b28b973e8c9c244b98b72172c21d438981e2542a174c38b07ba0f22157c7270791073e33081ce83ab1b2cbbc41cf8706000c1bd84f509e2147c33288470cae587c2408525082e075427b834309ba0d540e7954d0c164fd435c961102f259a40448095285222c4af984e901fe39ac93a9455129247b411382e91bc20abc782860d06563b8c37e8e2d0d2e542484042e9906219bc3d78685184625c429a8cac839f0d54001837b09ea)) (q (ReplayFast.packedGroup 6 0xbd427487dd06aa36c461088d50b0636f21c7c40f0a1e121c1c783b925c2156c21e44bd881e3d1c33293832ad25c0c28782f5097a0f5c8dd92751b6230446138c21180e17d43258645261936c63e987a5233e0cc419a824f1be9365e0d78e0b2bca05cc7a3890b02e205b4563808712920f6c1fd8d970af339ac0c785252a5a25142bc8e3f1fae45940eb86cd1ec21a340f290709b2f199420795692e06143c25e4d2da5e2502244fcdb119e6365c6968f5b113d3e8e02290ba9c170dfc7054f9f9e1e43ac7e790c91eb642927c7cccb069233927bcc3192159382e7f78e0a9ee73c5487990cd1faa42b47adc0db24413d5e15382ab211d382e3308e0a983330948b48b7c978f309c5e38c189c173d5c0b9816f070606941c2865d1eb6199c7059357254a0cda7adcca5191a3254b4e846a9eaf374c0d08383034a0e140028f5719d609ac2838cad1e2a44b489d90cd25563f5406e823907da24d46468bd7025a48027abd10b21d644747e7831717ad3d1e6528a1b191a319c6128c7b25c647ecb3b4f3d82e205b44a2849d1bed3a8e7bc81891d453c6e5ca8f1b18413bee32093409d935ebc6514e93888a319a2d7cca5191a31ec5eb85af18491e663cc8a1c9cef175c9124bc7978e492a5b2c08b16c936ce3e993a31531366631c9793000d32ce00383971e79313e88d8ed905252d1e31d863919652c7611b823921d929fe1c6951894f729ec53f487987fa341243ac36516391bfe2eb8c4e8d931bd416f90048d570c5c45f40779b663b2200cc01900ee14a470c4077803217242e385b70b7e21e42a38549125e14c200cc0190d9201dc88c90630dfe4d5c43a9357020e44640b981772b9e4bc409f802f0f9e503c7f686ab03ca440c03d90b31cee0c644d946ffa0c644649ab86ff10eb3a4c88c933d2c5a0dc46d58ebd030e3bea37fc107223205cc0bb95cf027e00bc7f686ab01723af40c38a03136604c44b646ab83f601e212cc4d914ca00ba0ecce651b3238ca02fcf151faa064482040198d9201dc0ec86c922320064364807700be1aac12c8a1d14062834b1889f68d5717b405197070dfe041c0c088f3011e57a421f890507f203f435546ffa3ca0c3202fc17d031e418c12c8a1d1406271c506805f13b24b1c366875d0dfe440c50d87bd2e8e529212cd06304b2061c083961d1d79177e047924e80331b2400c807703b1006600c86c9128a0a6e17d9622803301dc00c86c903b333ac88c40198d92573c03b8875168e00649bb82072c1e166414d8293291a457a00cd5cf03b2103c2f6801922bd076683191191d7a440c0c380df03b227dc50b85df13b121d67f9810710e93c8eb4e86748d933c8c3644f13830e3952364cf1300ee14c478f86c89d273a4c96f834b161a2c1c58c8ad9115a2b12749ca1d140628345aec9b325be22b44cf46c9837206cc0c78ceb222a40c47e68f0d2212056406c81d70d921b3434f929316ba443c656829f1d2602e4acd95ed26363e7cafe82cc99d733ac794c34b06922baa789cf131e4706dc2984efb9df625b2789cf13036648d2789c5311e263c7e0b98528915b0d9c4564f1380ee14c40dc8507031e32b46ef9131207e3f4c78980d902b2075c36686ff25262d7489285290a2e0e1c8789051294a0c6412a90aa9e371904b454efb943a26cc50d8a170c820b6a772cd651f1e5952754c64d1c3719049c44df596322b641ae8aea8f33280c4e389b31436283450b84770c960bdcb42853b0c821e626f7ca1d130e271c50d8def136533aeabe898680e701cc6138a7106d22e52629c3490d312de66108b7922a62f4a5acc5dd0c825d325a3c82f0226577a584c2852539053e0a7815b1f212a0e01c80371fed20ce77d90171dca40947cc9221200d0b8e0ab814b1f8107b602a830c82173c7c791407783da01dc0858e83106648d40c781af05c6105ca418e431d7a418c7c38b091e4d0b8e08582e2906754bc0419434821706cc296407783da042c79491191d0637d403b91371d7a2d647f6906322ba386c881819301be0c5c5a390cf047608b425891632166453c200865b00aa20ca03bc07722310b8e2328e8280ef3af4741810706fa314c03b8a8321be33ac1398ea906e2060404482e316b3061c83142e395063d1c052906322062d641714ea99fda418c79381871d5225ca6fac107011e36acaf681811bd70dc499e4bfd86922e6c5a4836718651aae0918df4821707b4794911917fa390c75e8fed20c645747c3814b1bd644dc0c9810b0d921b2c35a86ab0f22137ca0e4deb9d7a418c06f8e8306fa314c7a390df023e09cc6f54bfd9e523a0c88c8fdd08562ff412c8f1b226d2ff688c837d04b22ff2794c1ed0a513c7e78f85331dcd3c6e7c3914920c645747f6848d03265a6ca794ee9861a5bb4b1a4df58e16021c1218eae99d7063c09f811e97fb437c8ae91031f0e45242468cea93db0d848f74937939a0d1c4c6491386c60f32441c08327f918d61b48363134d096683181851f0d07b612c81ed0c6a0e1c77e8937110605cc0bb817528fe00bc77492df0832272ca079290910724dc12c8635070e566c16981ed1dfa3a0c28a8eab0cca220c794817102da27b446d8457236e244cbd949ed8696176cbcf8055201618fc48d865519ce4a0249bc1ed1d063d5c49b49cb83ee5c747ad493784b218d41c3959b05a6) (q (ReplayFast.packedGroup 6 0x15143398c271b222f6465082f7072e194c29d864125761eac3cd847108ee12a464b879302460c1465c46738bae0e443208c2117a62d54ba843918bea3b6c1c84517995a00542cf85170b5f0d246128f1b184d145e00a859f195a145c6138ca519422f642eb864105ee5cbc1298b7e8a2f3b6cb2c8b790bba145a2cfc65516890a361468c688a2f190499144bda56a2f62247c9d923121e6222ac65305ee1e6a221c64b0c92322a0f5c63128c1075e11b8b52818f1bfc3374015818e280c50d801502e6283450e85f508d500560638a1d1406192c00a81b91c16075c4fb8a1d0bea175c321930d19d6156c173854c83af031c5018015036e06e470584fb09f2271c3fe8a1d2d0a1edc3848683109e261c47b83550ab6141c78141478692175c33940c7802a14a40f580152a4606dc0dc8e0b031e142c0b981710a2e3cb48d184dd2492031c6478ca518fa309c2398147072e31f42eb83490c864c7c24741479e5e55a461c8ff8818f492479691a3018e55ac6758e431ff216bc33083811d7e183473340c7ad3a492479691a3088617b4ab4964907f64c6c27e8e15028e19847a381d7018e301c60886430bae5cd20ebc3432c8e156a063c5ed2c9209ac8c984bd23760b9c1c391b51df245942d581d71d2a1b3436780c70d1a115436444bd897a2dc2221d40906aa390a0f5c1eb002a110c6468c9523c21d742cf8349069630947308b168b3f1ef43d78ca5191a192c33a84b38b3e19ba221c01503d6110c2598c8f184e325c23b85030eba1ebc7308b1906961f4a259c1eb096617d427d84f90f121b8c325867506961da449388f716191b8e0f586e28f1300540f58e0b0372156c371c88b096519161a78cce8af30ecc44444438886323c64b834908ee140c3ae8a2a896717d4259455b86860e1a221c5f5088612ce64285d70ead110e1a4888a879717d473b867487731a0c3e941eb82e607ac6088c8f069246041ae8bc283d705c40b68173002a142c27c84fb036e06e470583b912763294612890b0c960d240f5890101d72df4075894083d7309449d86650cba1e4c17a855b16fa0b1c0f5802f0cba3c8c1c387b71de21a0c4bb92bb193d0ee60b984f909f613741dc82d30796233c6138bfb120223dcb4e864b2d0a175c25e8ceb15d61eec3dc930d049a1d843a5861b0c32184c22184b287970ee41e582e7057e217449f824f2d3a1e7c45543cb802a13e41dc948d0a1613ec70584bd0692175c1c08699127e23dcacd9291236e50642208c38877311ec0b881730cca00540dc8e0b0cba0ee44678c2712165a143c987b70d06245c1c396690cc20d0c1e592bb1841156e4a08511a30627b21dcc0150372142c0db8349077200540dc81b7058e1974028890b0f260bd414f81730a22181c9ce8db08a23382c00a865d00a2242c3c981eb041611ec0b8816d02e6142ca9181b7031e0f5c6fb89b7072e12842328ef90cc21f4c73591650f5a075c3998777018e216c8fa8c4c87730d2432e83b9097b2dfc5ad968d07610ee62b1825300a2242c3c982f5066a0e3e93987b10fa50cce6a78d0f03063342198ce1720350ca675a8f830306416a0bfc17f157903ae8c18332802b00541be80ea82ff33b473281851c8903ae330817f01d6059427d8161002a382c0da8ef906e20dcc0c7837b1e8e0c4ca0d8e6f1f3e4a9c7089023030a34ba0bfc01506e20dcc0c7844f08ca492400b942d25d63b043cc92152e0e028c10e953309ba19741bd857d1f3e05fc1a48c11184e2e547958bfa81d700541b8837306f603ac675832881d700541bd865d036a0dc470580eb281e549c08384f90662060400e808f052603fc3714331892e199476092ef16e6535c65e40eb802a0dec32e80eb06e20dcc1ab8e0b10320c3418993770c7a044c17d941b06622a2c8d184fd12920fec2be8df70f1205c4047851f1c850cc67058e6b002a0dec0da8ef906e213e41988181011e424a198c18f1d823e7c7c78d3e865344741c740eb802a013c0a094830056008c1bd919a802b198400a80eb07fe523215fc4fb09f2240210bd0f31ef23f52075c0151c1643640df80ef2de20b9cab59731070203ac96f81811bde33ac0838abc81d7197400a83811c1643640df80ef2de20b9cab582bf29fa5cc4af2866502e605b44858def19d603ac27d81651c8614942889211097903ae1738ceb1bde19741c0956b12020fec27c940f097a149472140158cc2085c03d8e0b002a03c46374015842e468c03d8e0b0cba0e1c1a195e5031e0ca4332817325e211ec4858ef10c7e518417a9669037e03ac0648cad002a332c19886ff27dd0ca61dc83291c2208ec69890e0842f599410b454d943a267c4d99153138d0e3e6468c191949085e10b838f09f6382caf284f9010e089c1c38343031e0ca61dc92ab1c220ca418b90d91f750ee66468ca5192a5a74325924a86531534708902302ae0ca492881d6842f382c1c3865d042e0e3a1dace7503063d4a10bc4fb02da1994af2847b121605cc27c8087073e59a4b2e82490432085c1eb8f3c871f382c0c7838f0a3e3cb4881915722c6437c7c3906307da183401a8939107d0e3e705838f21b259721c7ce0b22b2382caf281731e8e0e1c32e890b02e205b479681af1b2e020c1c78e0b0a4a573ca9983b50fd615e21c7cf470cca0d0c25e839726364c841c7863f2cd2) (ReplayFast.packedGroup 6 0x3dbc812445388a62ab264bc107105d323e07c8dda9917173414c4c898a3e3664a29490382de00ba41fc903107d3216a808fa90ee931a67bb81832081318e1f5893a9823195c6084315862a3ef47e38319213931467b58e91030640ba626c3b309510a5ea4582968af715ec5a54c359da6118c7d64bc7978e440a610c1831d75306603d8d2c9823335c7ac84d497f708ec85343159f7a0c5c18a8fa697b700e401b907a97ab15d410f43a5846a0e925e3cf2721be3fb47ad90b29763426459e8fc292ef3e1c0c48ebc8d1b1a3471d897696f33cc47a78ec31eb63d52454c8a91ec925de4bb901e96e311e426b49038546240a493d0e3124e43025aec3ed1ee12d6e18a8fb296a708c411b822b20d11e063c09116969b014c1c6892e968f39c47a7818320012d0e75381831ef915b60038cff10e6060c66444c5829a131214bc25716860a5a262c3170ad912ee26284ba968b5b2c7e64b0d9dce40247cd90271eb64062583cb0d160e45541f49140961b0fac5864b43a73a476c163405d80ba05545a14abda52652124a0cb9b0be62f920a7c159029d080e4a08f9283fb2af488e4097871a025ca6b820303fa3d24056802e9687409458ac15302ae3d02586c3e507da451a583c3e707de451249fc93f21892af6953818520452a2e27b84f5010d29962c9855c8b2b16548464a2ba1a63e42506c0f1237127b66838e96919f43947e490c3119e3c224cfcb4d166d25de5ed8f3a92833cc40c18e4c927f439c7e58f0b1eb6428249dc159251d24e60788378924f3c1c7e38f5b2139240e1538eea919f3d6c84f48cd99623ada455d0a322120aac78648a9a052060c7464889a8fe5c1a354c0db0d51219626992cf09aa0fdc560485d82924f1ca7a483fa1123bd2414c7b70d062afa3f5c52922311e7e3268bc88f333364b4247898f1230d422d8c628f13115c9184781a22614cc819472188a249a492d46ff86c2354cb6f46e38b022912366c2d500ad1b26232970e8b330e3c95a4437886e11dc3c044b3a686218a21bc4b324950ebe2cc83ae88234c6c21b8411238601fc8d7468d9d0a3d7c80f4393872654ca339c6072c6d165e2c088cc84f3176c16a824d04f1086610c85972bed17ce1b085f28bf707bc3b545f386ba2cda2d7c35d0c9a16ba2d9c2072ee916be17b85ad869211c22bfc3490bae47f434c854d8f6e123e34183b088e32d54a099750851b4c9c481934a817b17b4140843a802b00541468a0d017a28745ae8a02851b05cc05ec0151bde005405e8a0d143a280c50d85f52c62102424789f6817b00541468343143a280c50d96850f761dc405e854d0bda095cb4b82e723760a5450b8da32ba902f64ec8a1b143a5a143dd873b0bea27a46728407089202f42a6846b86e6141a146c015138e286c00a8a1d0bae1a644cf8015143a5a5c50b86411d65005600a846b191e11c40b98c9716320d2c1468ca4897b11f4532446b802a11c42358c8d160e0d2c3e987a522da12f496f8b70897b48b45e1446b8c9611c400a846b162e17941a58173192a11dc90c975088d7005423885f502e6222c1a5846b161911c66f580148887195430381478bb216b2075d35109464e4a063c62d168d005600a80eb018e309c1a4844319460dcc6528b7f028e32845ec8b7f256a1c8438696891ecd110e1b98c2706922dfc0a3859f1941051e95d87a5233e12f2075c0eb002a031c6478c27194a0d242388ca317b20bdc0a384430a524bec6348c51078a1f4c93285868887328c6478ec919424aec3d687770f5231a2063c57f018e309460888d52d0a1eec3db87770d062e543e98f2908863084b4b93771686156e2c08dd8888752cc5fd40c78afe110c00a855b163e0d242fd926324961edc64a868325763d1c64f92fb018d156e2bf84430ab515fe00a857f184a3044b4287b70d06167cb29457f802a15fc5eb8349266a19042cf8c9e8aff3b6c2adc5f50cea1edc341839186921f4a0a3cc7d2c2e1eac0a340eb88e203ac1c88349184d0e467948349184a304446a83912d2e2fec4328c2087230d2446a8b95195a2d0c6ec96150b5d03ae23880eb0722323c6138bd91946194c17b853d0afe31f4652828d0ab64bc464b457f8c8611cc9b596768ab731a46528ca30be614f46288eb7018e101c02b87ad2d8e0b4c3bb8b190f520d54b308ec8872311c40758391184a2f5c58f93350bf61904b488c9f2d2e2c5a1c8c4710ab616041c886430afe16cc603457f88e203ac1c886410bea15fc28b8bc310522ec22adc47101d6156c3398c070c860e42339c5f50722190c3398bbb2d2e5a44580455b8ab616ce46a8c110bea2fec5e392f1007e2d045f6455b81d617d41c886190c8215fc2ad8bc319125a44b4b8b068ab717d42ad969725d616cc5aa87a5018d16ce5d88ad9174a0f1412785b28ab72f4c1ae96910ab6218a2bfcbd5193a5a44b4b8b1481d732b40758c27194a2dfc5ec8ca30e423d9c2adc355221503ae76d855b01d630922add6591db632b473b86768a2f2d543d287d288e3145c30386550afe00542388f2905ce095c9ce855b0592032433181db0432361a238c0150b3e11c46528c2517ae327c320933488e311c400a859f0ce60e446478c2718fa2f6465084730ca60bdc45446738c86190463c4471802a167c3398c8f002a195433185970b2a16042cf85170afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5ca6e82bd027215142a380930006306c01c8d4b1bf2364c70e804b04720b267a58dac8347532c003854313fa28841ce89de8273024c00181390126059424f81250046468c563955f112222546594139812604e4001844f09ba003c1568543034615149318a1f1432281c29a864b0c824cc20d1c7b70f7a1a0c34285352cbd04e61c0876d0b7e031c0498003000e0e5ca6e85c906f6068c03e823d02724b8416490d92cba15142a3809318363354007935f139633120d1c5430a925e1209cc50b0a5104160808140818f1984049c0930b0a003c00383970b8e18cc2db8105018e503c6978081292e229c21d8332820b161427280930346041c2c285810272003c00383970b8e150c2db83d90876389c8d085251c26122c26789d908c60412144c63b0619024e049858505121394a5d42899b32553436c8e12812718ec18685850b02003c1c08d990272001c01c8543099e285c3fd89f703de024c1cd8289014e2dd2267d6fb142d118e11994c4820b003c3fd87fd020a022447843d9a92e33cc70987fc866752ec1994143899e050a199c0070a8659ac4fb42bd814e35140748d36820b0414007800700721a2434786971c0254f466642899aaa355c1188d58827334e465a8d48820b001c1f283e71c01024e0038397296d003e049800f1fde041400780930c76150c2a48661070a0c2c09c911b2cde0824037935b12aa0dfc36982891b96532c5fe8ddc851318ec0a5d527061904e6049863b020a0f6418641058706003e0498007072e18b42e386390c7618cc2db8549020a0ffc09c800f0296549c21f86610ff20c2c627942b2b51052e09c8093292e052c4368f2c829704e40078093020a068c07b9409082e369409e8ca904d6525c028816507fe001c31d85450a8e306c27e848b0cc2052c1858821057a1c6c439882d0de633a46ba84631b19003e049813902ca04141ff800309fa04840a080070a8a151c0498003183604e40b2810507fe13f424f800f1bf20f7418483970b8e16dc21f848b007204f4a60814b0cc21fe470e854f05120a3e344871310190a2600383972511003e049813902ca04141ff800309fa122c2a285471836001c07b81a3292e32a46d2828928124b84028826b06a604f40a5841718c2325c2ef8873031e3b046a18ce91abe36340078dd68273041409c8cb129a2372c6a581851a1904e608281390c761c1c07b92e1061d04e609c8333027234540499523027a142c08295a50a8a151c0018c1b000e18ec8d0851f082e122c330814b0ad60c3c39290ff0ad904e6049810502670ffca1b410581260a3c09c8093051e3cb427c81050a8a151c0498c1b051e001c1cb813329ba171c31d85b70a62227c21d89970616548ca9381b9298246dc8d68cc50126548c00a8529121636b459e88e8932f001c1cb85c70b6e10ec049828f0266537401c83091122346479681a3037204f4a60814b091615ac4cb868b1bf21c0c439832b2989227e049828f07b3001c1cb81072a4e227a147c3d9051e0cca1ecc3d9051f18ec2a18549011e0c34147830e913f471468f43d9800e0e5c2e385b70e0e10ec8d041338cc2024a082c16509fa127c70c40938c76024c0828585114e0e0c09941058c5a198c0828093000e0e5c2e386330b6e2e141ec843b2952242c29080c70a4a38621ecc0930c5a2e140c7810507b2058c31c863b01e60e0c1c2830b048a54aca5e84d10da6534ca41889e84d318b431c8d16820b161404981a51709024e1ec809303461614272862d0c72384c13484d1002a04fca4c8c5c81270f6431d8cf30b0a024c08291a11966229c099c24506150416083863b0c66150c2a480c71a5e049418580832e7a31aca7440938b0a0f6467980070a8615141848d07031e06e40d9813d029635c46a981052f02524c8dc809318c2503c20b848b10e6350c6d38cc91abe348c6c681331bad341e2c283d929260d3c6834d538b0a0f646798107000e0e5c2e386330b6e10ec8d080c729260492679c1070c66525c6548d2f018e142c4008e610bbd31866a98d54985f10bcba543d98c7656041ec4b858a861514921935b0b390f666c18e190c5a0f6433186d98c762e1445343d987b2366400383970b8e16dc61743d99b06366431686390a8a151c36c8da51c26135400a83d90c7218b46d284d51c2652649f98c5d98ba31846794d839b06161208ec48d0239360e6c187072026360c3838007072e023c2e38f2f0c5a5e043314d839b32553269cc15b02b234e26aacd571b05354e118822b1aa9024614080909a9f14cc0c38e8a91d323a445a4285850a57fa69ec10d105d34c611b8ffc9a5f007c03681249a5b05f4a0391789a33548c31980c729c61c1a68ac1b91e71052e0a58d39029a34520a5c14b02ae3462687c1b325b5341e00383970c724b6c252940e94f7506c7d5821c88a729ec2294cff9dfa0a9c0854a83807200dc83b8a830a6641e267cc049008a3ab477685331ddd04ce138813299db17142e685bd1d01339625184270a4932de0ab8cb681b31364253400f81b20a9c00745098a12363a66cc63702265a0a668c6311efd330e285852e99730c648044cb7829a056c7cc4cb1998632dc69e818919f115b62b688731a851c1ea538d4a8d5b1ab430687069947408418c90029943142c7214c9da222111478642e389e605a20a7c14f05c6) (ReplayFast.packedGroup 6 0x1c1ca8745858a161612433c8671dad2a56299910094fb08b49db4a2f867257d24fbc0031815276668e866293ab46b40f291dd2c6d256e30391d492233f9487d831921611c961a4834712b51bae392929684eb179497e86eb04e91ab635696348d4b142c35286570a5923ae3228c7c81970d94065464593aa301c4758a9502e605bc00a89110c8a247a475c9f7145e2da41b589d5180e56d447587b70d0619bc9a1834b13b231e2528c4490e765c2a517c9d525be301a4ecd62d1601275663d8bbb18fa17d4ba38de70f6e2c0434189d52d2e31e4ad992ba93ab31f463d8bbb06ba19342bf89f6934b195c40648eba47e315a3aec5d92c3116b61a4868686070c0c3ae81730b5a2faa3aec9d5188614844d28beb0692189c57b835511d64462313c3492352093cba183350eba189a4d2c52113aa0c0c1b8834f05f24b7c99e8b5115ee0d2c88c81b72e7e22aa475c3030a4223ac2d68beb0cce0d3c17c957f034a0c2c00c865d10e90c0e53e89d5134a2bdc62487a117d64cf4b16835717460c0c62249a594fa27544d28beb0f4231224d2cc4725be2d444ea834b0fa61e948b693a5189116b66248ba30c9a0d7417b85ad13a9265e32b876a917f175c94d4011862e0534a7882ab0df61ad43488011117d0c9e0a69565064d264631e8499061920fe028883f062a21da41fc83f124d0af617b82bc92e332ec44c442984ba3a22211c429084617424aad2df19c1254e4fe963114250d7e1af89a51ace273a1afcce1134e0d844c842ad96260d7c1568a788bd7190c3208c7e8b27164c2f59694929f520c18646cd8bf21b3248fc657090a1f9a358ca0b137627c43588a26921745b4481c633203923c65a1904a8a8f1ed42a34007800e3362468c00719d907ae00381ea8977001c25d428d800e0a3205ec007017922de0038ed8914f001c80544b9800e12e244fc0071de102460038090912b001cb3f46a5800e1a92448c0071ca1221e00394608503001c140487d800e594243ac007206921ce00396689093001cb414425800e109239cc0070e7109f6003827c8f83001c3e04337800e0cda423c007108d208600388b6901b001cb0f4809800e5c0a402c0072b1d1fee00391be8937001c24d47e7800e4d2a15bc007056d1e4e00393f4853b001c14e476d800e4fb23b5c00726a51c96003945e8e37001ca314707800e4e62088c00702211bfe00394648de7001c3c94109800e0422265c00709951b66003887c8ba3001c2e8463f800e18fa369c5d72dad1ab69bc8c848d2758b458246898bea073a31dc38b079118e62eb85e313bd0d069da83408c6b0eac10445a9869216a430b861d230918ce1b4946a8c4b0d2c312462da8fe240a312c349145d18867ef92270c0629422e4c12302d1171e619921d180116fe31287ac8b6f467c413873e8b2317d4b8c87d28b0b041c9e143118622573203bc0771e8915b631a92df139515ae7f5905e8a9f0254a2d454986fa0dec71c8e410c1a391c6284547847252822a2cb1b12e20e043564543a49a1f4a272c2411f11133e902961888c73ccc1ecc18520b50e761af8a56873708b448f43418fa6277a199cc691d410b262fa860113dd0af630186fe8043009c01042af821e575a156c18f10e9031e04180c68513056c58a42198c0e0862134d1ff0c42469a117c0671e2d068e0ac8df082970be44a7413d806e1642010c021109104e68428886818f021471e40bb8bca1a4a056c2af0d01029e2858ada81270dfc1a0404391aa0d1c4c54007800e024c007c06b00e211b2003c043000e0e5c8e28093001e1ff43f387e108a23812021c0a70126007c021863b28b25602053c09329521612049c043014e3fbc04940a78086024c07d83790b09024e0218385018e04e404985b70086003c2e4863b0cc2029c27c837f068202b414c8dcb299624da056c007072e47140b385c70b9216dc0798f2f0176008c05682948273010c1c28093018e010c0b384dd0382001c1cb85c70c7616dc2a282ad027a127c292830b26ba10ecace91ad1bb613d43698138827b024c14441398dde00549a48fd0818f031c2c280430b8e18e4bc0949303be3864ab3813c818f16140498007072e16fc2e385c90c66150c2db85492f02524c063843b0272147c64497872e7a54ac0908e06827b06ac134852882735e0402194931216077a063c0430b0a5e04a4981df12161482053c007072e47140d140938706010e09c80930cc2029c028814b00a62084021813d12a6549c16440a7827218ec053830b2f3a024c0638165281e13e447b414b829608ec1178d68829736d41168d80827304e40038397029647148e080f70126029c31d830d02ca0ffc18581ef057a56740908cfc857b003c2df85c90a86151496888050fb620243ea86410ed6203a0a5c0930c76029c0a54139814e024c31d839b012619842a28547066613c460d882109f613e409c88d1014e18ec15e830b024202b4b3794cf19aa0b260038039059102b688d820129ae021c05688f08667029c049863b06660e6e18583ff0b92150c2db85492a16527c03e943e85930b246a543338126198409c81a3801e068a09cc0930a4a127c063c289014f0e0406381390a8a151c04980031836003c00380391a9637e4053804b07ba19846d68e1d0476055c92a818f26be34a40c88e192b4a33ba063c0c7000e)) (q (ReplayFast.packedGroup 6 0x25aa1a0c27512e630c44b389750e7a1f0c3e2896308d24bb44b7861706821e8c1a1896b115e25a45c28cd706b64de49bd872480131994ae792ef08f618fc04e80088e7b226c4b98c3112ce228c39e8530915f5a143dd87610c9617d422d879913425b643ed80e502b208e41f792548e7b13c497d89650e7a258a451cc3112ce25d44b5852d04d2195c23c89630fa60ecc9a896f30e4a258244dd34312dd225e32091e88e0f029c38342ff82b24eda004c00905fd224e0048aaa83cf00240f3488f8012298243fc00913f510a6004842890f7002448f462d801218b206cc00901b11656004859490ef0024545486d801223ba15fc009057d0a36004828c8af300242bc4259801209622e5c0090b950066004801885cb0024172486980125782433c00923352186004913e90af00244db4855801237da429c009115d213600488c6907f0024aa94839801221520a5c009029520760048cbc902f00244a247fd8012250a3f0c00912791f5600489308f9b0024497470b8012249230ac009123515de004891889b3002448b448580121c2a237c009116510f6004890486b3002492b43398012121218fc00912010af600488f6816b002447a40a7801223ca043c00909b100be004802e80e30024043406d80da3ffc651406d94563e52035c33311520c5c5ad4053a0d6435a028ca9521f5013e89985332259013600484a30242185200fc2f7065d004629086f30a49003e29085250de611ec18284a88013007c05a87ef00da228c036806b0012003c05a805300a20134027845710ce42c4790914b21f600442bb88bd00df12c467d406d80d6007c237806d11f2243c3298555111619041a5834911fa214cb1688c480db01ac004800f00a2013c22b891080d7007c05a846f1072248c48389590c9639f4971892d0f6e22d40b9868311ba2afc17b834906ba504a004c7d50012007c78f401d869e0e1a004c7cd067200741ab80090ff900763e6806f00d60024179801f016a1fbc007806d00a201340278071003a0d0c1c180a70ffa1f84857835908ae0af200ec7cd00de01ac00482f3067202d4026804f107d0026237806b003a1f348d787d5003e02d43f7800f00da0144026804f00de01c41b98009063e0b1c1c28381014e46dc21e8339062a23a23e6c7d5009a1f341aa846a8f9b1f341be835708de0d5400f806b003a1ff41a488dd11ca232c44d8b830d36190446488d32312081cb3647fd8ffa23742c888e48ffb11bc15e85d70b22225c1c788bc857b256445a82bd111d1f363e6846f06aa007c05a87ef001e01b40358053009a01bc03880a70fc20d248848f0d221e444422283588fc3003c472889b2eda21ec1b38efc8f9b11bc1aa801f016a1fbc028804d03820dfc1c288170692237447288cb10f62e0c3cc85630c822304b5488d289a7115c7df433988de0d241a5884c803f21b4697957f003e00740bc801f003a1f840c040b5831e003c40e80b5031e142c96140b580d601c4236806d08de063c0ef8053009e02d426987fd038e247447d80b5031e014c00f801d009a013c8a68867096204c478e80bf032e1f340bc836f10ed02d605a833925e201b4038886909f90ce60c792c2816b063c449806b003a02d40c7801f16d24fdc19c481780da01ac02781df031e01341c2883e901f0cdc18647fd80a6013c82a8f9d20be215c950433988de007c00e818f02f2013402781d900ee05fc0c1833928e51fde82f8c211f091fbe00a82748fc3149c43447df8bea49ea3edd1990ce91f36029804f224e3f54258913286b3228c43f835911891f1e1b1923e88df1f3440b880f0bea01ac028804f00e21f1c1ab867b0f6e1a0c3ef92c30fb61ff461887ef25e21f84237845b12211f1e3e687c7009a013c3ef87f700be218472447f78f9a224a3efc7cd0fab01ac03892c30a1611b440e47cd902e203c2fa85d70f9a1f7c0b987570fed1f365f58817101e17d402687db1bce454c3e687d5180f0d542834beb902e0dc41b987df03ee454c3ed48298bca1a640fb473d8cae2034278873d0d5a335a39ec4f10cae12043f3880d0e7a0efc26b93790a16207a39ec2750bc61144331858117d6161c39f8ab914ee20a492f4587948a1cf42c34beb92e625d402a83cc8ca317dcb6d45ff8ca217fa5c2c4810cca195c9a342ff82260bfc0bc4aaf844a0c52556d6e50cd92aae48b863e83cf009448b81e6871f0d24b728abe865f093c1a3838f065d29c6376877e94c309742148109233529461a586cc949b44dc85982a321bd28e630080bf14a125b68258f1903223f6a442cee31e222212308c237047618424a5c94b05591bae0768dda8dcf025424a45998dd613249af4275955a25b413a8a7106921b9c526859914c11b9e4b6827514e20d2455686e714722abc2fa969114c11b9eb4b8aab0c8225b413a8a7106922e14556427584ea4b7c5264275955e09d4530922d0f6e1a0c9a18bea84eb2abc51c92df149a2ab416a824d12da0d2c5dd81ef058209d4373861714c245b41b391fc97d758b45554bbb869e1f3a5d1c58109ba302a5c2ca6100e656e45574b75802a25b224dc559060e22dc24d86d696d301ac038846f10391a2e1f5815b0d152d4600191a285870b0c0f293149687000c4ab4b3d860a18fa58ac1e52a9d2c4e2008d04960304340cf934c95ef1e4cb0e4adbaa5a) (q (ReplayFast.packedGroup 6 0xd945bf42db96620dac5ec426d93660b6c0fb8a1b143a17d413689c71bce261c1e29697142d0f1650d8a1d04da22f44e342db84da271c50e9153136509b650e83c516ea280c13689871366286c2fa968505b60da43dd861b0c824b7c3768807142e07dc3bf84dd0b3e28621e2c9b314360b944758643143a2554b4542e58cae11e43f3426da67a287450d85f5136619341ab86770f6e1a0cb16965e84af506c3e7415985ca095c2f69241052a02c41008070828f056446283c5083627fc20385f70bb24c4490484cf0f5a288c2c087330ec210742108613072e1574a4485b5131e09b4b108a270caa051a20dc3c50836105c291844302b2101c2fb88c50bb2487c90484cf262216043d687330ec210742108613072e1f94136963308ca380a20dc54b0886107c1e28159118a176498892e30f5a106c0b988c08837149c20387330842027c20e8397082e1194292841a8a97110c3db86832621110e20f83c502b2231490f89f50886152c4f9828f0c89152e3f687e90c91110e0b989c12e8e26b220fc3c50682107c221854b0fd21fb4324863313591926257916d0ec619122a5c6ad02b2110c2a586432412287c32485548a97105c1e2852508ca110c1a08159080e17dc46285d90a964c442678e030f5a1e943d785810e661cec3b0876f22da1a1420e84210c2609b49a78397118d1ab6221841f0cae0d040ac88c5080e28e40fb8607028e1eb49884443878a27fc3218159083e28742678ba32631107e1e28159083e27fc50582871439107e1a08159080e231451c81f712060f140ac84070bee23143dd87b70e761d8434184470da64c441df85810ce6278a1e2c159080e17dc46283c509ba13c420f858714062dd49718b4114721eec50c844303ed161e3ed86172631107e20385f70bb2287450587c50b0e4c6429a88ff144e0efc30c87670b021954990876f0e761d8435643c582b2231420f8a1d0bee17642c383bf078a282c32b847916e21dd43f387350eb61eb497684690cde186c51183432f3e4afc4c78a1526f6149c9bc47358bb21d84464860e8b0f101c2fb85d9088e161c39b87350b021cc4341878b10b61084234866f0c260e5c51182732912263a1e2c3bf078a289c3f887ad08d24ca451147f18caa17dc2ec87610c1e1604331441f8916056420385f7118a1fc425792e316821eec39d8761088e1b4c1df8581051e2dd450c8a390caa4c840fb428f8bb2192c3ef92e30f761d843698239080e17dc39d844901b6111c1e0804b0e66107c3db86830fb611a442d84e3051d1fc646987f30fe2280c45a916d0ec5234e462845911971d8436988c98b02302a22cc7ad0f761162162c2c50959133e2ec84cf2621231e50b9489130d1f96507948913091f8e97291d516e10a8620385f70bb21ccc39d87610ede108484182a10ca11ab63da81f684d34d0c4f5415993e217d40ac87e50fc623142ec841708ca27a413489e50c965a143cc87bb0fbe1f6c072876105a61b4c2c08d511c2109a620b82690a4214940ac846513d202ac2ec84f1132e335c35689ab13e217d40b989bf2e8e0d746f387bb2d1625fc3b0864106aa0eac4f5426982b2105c23288c522ad056613488c70bb227c4462864b0fbe5a143dd87610da608e43de8685095e1f943f189e90a621e6429a818f01ca05642709254918f1f943f189e50a4e27a44f883410ec645b49d589aa84d3279c13489f0918b105c67348c1941628242fa89c31182260c6f389ae8c5b05ac31648c1935e230450285b326ee5a5c50385811bb207da460c8c1267a0dc44578a029183270c4d788bd8c825b3a1d5d351040e1e5c1d5888f9086173444748b5a46626ba459c363017522be45783030bae0d044f28531243a280497889f30c860b6c4d748af86821fc43f9890b0ec7116c2ec85f50ec61e2c3d285350a72184c307931107de05640728239276d0c0623f83010c7d228e4bb911890b3115c3248bf08f8b11443ce91970a69074e5a48b4b03ee0ec40e98b248a9b1534b424725815e10f2288c5110e491a663c9882e8b272e1c74144bb86c656c2028c05120510e4e6208393169e30fc96f8be9097647a43d2916d2e8e2e8225dc393169e4b7c5f48c3f0bea190461d969715ea379c5d0439390b230fc2eb85930b020a7c1c98be90f8a1a621c9c6550cc6199c17c8bbb0fce506c2be84bb0725164e5d0859317d20d8414f8c3f0c9a15fc4e9459390b22e845dd81ef187e175c32a864d06ce48b400d87bb05aa1dc457a85510b2630ea42ccc3d114630f461f8583187621645f485f52c5a2bd412682d51742083c1b391df2459216661f8c3d0bea0d8405d8af5115e16042c18858915f30f4451cdd91741226e240881d0a4a47da42cd37718751f161a489d28f8731dc3e187c518091f0e96f8b67177231dc32686030f862bfc99d89f48f871f0c63b47c58f8a2bfc1a38d088f8b5c8c3e247c3a67a1f0c1b8852e8f8b1f143d2916d113621646f58c0490b31f1442c87a491373494549485996aa2ee23e2c7d318e91f0e475851f13ea1f0c6028bb90f8a2a4c1b481c710b11f161b892df267a0d3c5b3925915fd1f0e1a48bb90c9a0d7417b8b5528261e9455f47a39a6a406c0708e648e7b14cc811434192e60d043d2916d12ea48cc4af47258c065c521a0c9750e7a25cc2eb85f51862259c1a092f10eae) (ReplayFast.packedGroup 6 0x33625787ee80971c8c3728143019a122c0258dc5091a55bc680404b8e461b940a187190072011468d80470252050406a80f9009505060a08dc302ce1c8c37281430e3a1c9c01c853d028a37041748dcd095e069429841458e321c8c0228d1b008e04a429e853b07ea2524113806901ba03a46718d8522fe0ac46e8414182ce1c8c3728143019a122c38e87270e2e011468d853d0a7603ec1ff807116d6089c257858d05d237446e08d050281050e0228d1b0a7a0f9c1f283e907ba37146e18dd11b82059c07d8b13028354ac6b58d9d0452356a066c7190d66011468d80cd02923402095ccc1011655d4671411ba7e6338a066c0390e3237340d280451a36011c0948ddb191e0354025cd85053a01a2022cdcd0096057c0228dbb0a7a06ac0a19379279654746e08d01095e37141f0863b0e5208fa025c12b1a76033402593791a0201146dd812907ce123411f87130e9a139c257923480974de468080451b7614f40a08dc3011a012c6e283e7091a08fc6e6871d0e321c9c359811b020248d410884af0c7637020a0c533019b3714025d51d1b99008e9a6802300564de4433404582564de46808035008a36140258dc301d204a45809429246a34ec6ce8dc5095e14cc11b83eb019a1d4c3a886db0e2e1fd492983c5067637040248d5b1ba22c546b5412b83663732088c4af2635012e0258b011a7504161e28d5a8097012c6e28161195e04140d380451b0a03940258dc50a7a13246e484270cc22bb46e88b1d244618140a940adab1a3722025c3f9008a36140948b011a7604440a0812b26f234040468d9d035208dc072804b07c202b49298cbf095e1abc26f81450202046a056c53f0a7a0f840564141806a00cc6808cc102ba03dc038412b825637441f780451b0a08e45808d3b03c606a2095cb011a7601146c28caf037604ac6b581411b8207a40f1829d846e36720f4ccaf0a7a00d401b86051a02356c2b9849a83c7012c0c780e5025214fc29e92530d021b3c39383c9095e520c68081c5811a3b420a0c38d288a511c0a0412b845604aa0a0d54f0aea07a4ade85d0822301146c28b011a7601f40408227022205046e88b131ad604ac0ddc3e1035337040d3c38d281637320a0c2270a8214ec1f7812b1ad608f46ce8d5b06761dec36a81f48257063c0728129025606ec671412b8092150429e82a504261a4437086810d460004060411181024972082c29d028101160228dc9084e36a2066c12909d902360c18cc129a23722022cdc3011a34ec07380451b8a0fac29980cd095e04140888d01030633046e480f51afd0446094937929c6063c2458abd09cd041669d8dc31b8a14cc1f580e71b8a34ec094874f09d90336086808d1a76370c0228dc50a6600540a240b5a6363702022c08d1a7636746e18caf02c20fec0228dd1016a04440a040b589863732022c16101ce04a42a0853f04760fb405a8d5b048601c469380f519c6330402280332892022c0a981050cfd02d611d803702a64362046cd9d0a7a14ec0468dc507f620e405a81c51ba22fec1218d6b1ab603349af81a9034e36dc67182ab03c5033601b853d0a7604ac0a982b10e55023607c815f1b3a370c09485410a7a0fac1f8909b00e235ac1138247048601246e88d5b067600dc3bc87550e2e01a4348880b01ba084c6608ce3053e02340d380cc87e30fac0af853f0a7a0ff41f88dd11b820cec3bc8727079212bc5908dcc837706ec6e643c58a8214ec0fa43a5848e0d6219dc53d0a7608ec1f7858c847f14fc29d848d0745071611f80b482a7131c6e0804b025204ac1f1871e825714fc29e84af098e37041f183c8825304a469d81571b3904a66ce815b02a605346e28d011a3625446e6403184ea041c9bc8129006204ac0e28e5d100240fa0e2d379025200c413a81c503220cec1d2865710fd0e9613a812b0a5a142c6b293f31d3d0cee0838c9702f2025471541c584ea04ac0838e4f2a6220046b2412b80be4fcc750403182524de413a826d025600c419d9527208200cc0e281c300be44cc87983c5074a08dc11690cd215a0aecacc43c587d642fc89643a5808e0f148d8433ba26e00c69bc81290256011c01988e104ea09b420d83f3006240e4810814d067640f41d2841f2ab2494c09887010649107e11983091fe90e9606b80e31dbe569481d433b9e5a1f04a0c84f119a21bfc1848af90ac23582018c3f3013e00cc08381c503863b94ad293c30c9e44ac28a833b083e3cb4a0c86ff09160c2489080311e6e0e9483a441fa1e2071489883eb06123d2c119907487e7027c1f9441b820e142c28486a51a5904ae1368f95030e3f1c7e98fd50a121a92094d3792ade204c6ed8c8f01aa03ec095803302523f54879814d219a08dc896804706561c0438195610d1644cca0c91228257122c7278e791d0e3a6c023814d046e0cac38087052ac21cb474c84ef09423a72094d3790836195c296850b1fa6106c32b852d0a1619543188ddb01f6323c13a912b083e1084094812b1785107e865841f046e08ac83791ad2129108620d86570a5a142c6ed80d5191e2384865804721e200cc317863106561c043818b630d160fb4453865d2269107e0f7827106160d546b1441b991e204cab788e1051a05f496d86f30a2a0c146278ceb2211101e32b876d132e0c141c343c58262556216dc2db06d2)))) (q (q (ReplayFast.packedGroup 6 0xc02088c1af1851041631b81ea818f01fc06340f981ce08ba071c89f16e5037e27c84fb00e103764d3834712f1035e1a4834b1599033634a82ac8183506c18a40999762026205bd10b1eee062475040b586264044584820705e502ce1a58862815b13644499623067102668558bb11fa60c64878408d862e0c9a034c62f08f21db2033c4031a09018e076854e80c3029cb1e404b85fa0c2a022d3fb286e1292020cd2b1b5e33c46ca8f5b1af900eea228422802700b431a400d9b920184009804b1a7603ec0068dbb07f2505a009c0451a36018c680810300ce371405a80410d6e14fc2a080451a36018c68081030076011c009800d1b7601841fc93fb1982022c6e48ce3084e5012033c06100ce338c0068dbb0712109c6e440678a7e15040228d1b00c63404081803b008e019c660808b00261adc350867f00d23704094808d01321e44a7a889907820a7c401820d1ad6506c6ad82331b39026604c8060811b011468d80631a02040c01d804700ce330404580d700c2023404cc04b1fde34ea034c00d1b7602b40304067801a03046dd406380c200346dd80631b92109c28e850b1b9900ee0068dbb006a340401d800d1b76018401a8d01006e356c0198cc100ce10ac29e860507f2167c1de406781ee0fe40b284a1016e01c2030c00d1b7632bc29e80611b8a019c01a86051a02128432a882080cf373403381b700d201846e28dc92a4e142c680852d00c237146e180451a3612bc25f80b31b8101a66e693ad1b91019e0338d3b1b86011468d8ce3032201a468081030132022c6608dc900c237146e1800d1b76011468d849d086635fcaa08dc1016612bc8d1406980c201a46e240c19b921274219852480cf01846e2800d1b76019c24e8dc880cf00346dd80611b8a0fec03384af16d5019e0228d1b001a36ec0308dc5011234040818035008e150429f80c10f221adc35d801300ce04ac0068dbb00c237140448d01006a0fec6e180451a36011c094883f2aa2089c67180dd24a5019e0068dbb008a346c6e180611b8a022468080c101663704aa08417071a1e4435b86970d7a1b6c2a0853b00ce0fb46e88839283e36146ad81f3106e09acab68cc0816714fc29e80b28183063c0068dbb00c237140448d01006a059c6e180451a36011c094853d0a7631b466080e30cc203046ce4089894255ba030c0611a7602240228d1b019a0184aba8d3a819b338c0cb837f1b6d02260308d3b001a36ec0448d0123ce372204cc0dd001a36ec0228d1b008e04a42a0853f0026023435b8445026a04446e04089801a36ec0228d1b01320222046c5410a7e4be2044cdcd008a346c0818035001a36ec02385410a7e1e4435b801301123724aa38cc101162d8467140619b860fac0738533011a34040308cc101f203340228d1b0f22037c35f40f9808a346c0c781910235018601a818300c202d406f406182521b4403081d081bf04a439684ec811b011468d808d0322338c6e685851b9102d60068dbb008a346c04cc4af096202d2046cdc30a66039c1f58063127613740068dbb008a346c25784b11b8246f42cf948680c700346dd803b89463722006c00d0076371429f853b07ce0e8420b83a3091603e201dc00d0a7e14ec0318dc307fe00ec69d808d0742105c233408d80c6370c1ff803b1a76059c07d8071044e0fa41ee81431ba2370436f952b0daa041201dc0631b8600ec025c0450096346a01dcd9d1b9214fc29d800d02323304046841707420f746e080631b8600ec68080451a36040cbbc86cb07322834671408d81be018c6e180451a3600ec6808103007202341ee8dc10132338c1cc81d48233018c0998dc2811b02340228d1b008e04a491587f91b0903e62928dc88183374411d95f080c714fc29d800d07ca0e848298dc9082e122c292403b8076374429d853f001a0fa41d1848b1e5900ee29d853f001a00ec1d1848b195e197c410403b82ca150429d806707ca0f746e18dc1007634ec0a180fb0dbe54ac36a81f51ab500ee0228d1b0076012e0c88ce32b4a373201dc03b1272338a01dc165090a361420180451a3600ec6828d9d1eb635aa01dc5410a7a03dc660803b1ad60a944b8821280775054016954e801b00e40228d1b0e461c7438986e50d3e1b2c0258d3b001a0f6c033806307ce0f941f483dd1b8a370c6e88dc10076361407c8d01018203c407b8ce31982064444c829f054a09546b540f9808a346c02385410a7e040c0e2867f031e0644044955719c503060228d1b0a8214f40b28d051b3a08546b5403b801a0fa46e883e5291e370a006c00d1b8a00ec6808069aa4e372201dc0390e32012c69d80610e3a1ad40228d1b008e04a40608069053a36146ce80451a3608cc116803b1ab635ac72d8db68183012c69d87190d66011468d80e71b86023408c4061808a346c02381290322064c6718db7050636140728069045608e41188d6b1ba20b0c6ad400d8e321acc0228d1b0252003468081030239003629e80451a361c7439381411b8200e438c804b1a761ad434f87230e2e1b6c023812901f201ec6ce833b1ba201840348233045a08dc6ad8d6b1b0a07942ba8bd505720a7c15d8db719c6064c355800d0181050625882e880c3150429d806101ca037c6c28cc12ad620b413581f31ab503e6a078dc91b9a142c24587130e9a04a427584af0a51) (ReplayFast.packedGroup 6 0x61c7458e7f1ca638bc0628e7280d3041c17c86670fce00440bd801904ea164c034421985f2199c10ac65d101d072e11b822d211d070e96f941a82f7070c0bd8095023d070e23d817502ee1494ae781fb005d055ea3f8c2281a7205c690404f8902195c40e91f70cca18fc1ad82fb00aa05c426c82f502da09b4293817301a6146c02784d509b63cb427b800309ea19841e783130c2a46b409d815706e607dc8f792730f624d0c51191531369055e0c78387034221b41638927103207dc06e91532f6504ee15e977a809f120432b881d23ee09b4332863f00aa034c28d82fb02e2136429381730362538c09d819f0222070c65386630fc2055c1fb838d2a9e072c189947b07025dfc163846d03ee013c6ae41cb87ee0914a958873238e51d41c341c3800613d42638313070e1f7415e929c82af113c05240d38cae149c44d846519ae13c40d8819f014b013c820408b9352051c4dc4089863e0e1a031c089011605cc044926126ae018c1c34089814a034c044933d02ad034e05281731f9a034c0318f9b1dca0d040c38e55267a566a069c0a502e60e147cd8ee5168a0d02052c37d014a034c0ab40a581a63ee40e180a481a74d5c7dc837f1f3609ac76a80db06de072c06987fb2366476c7d88fc31ff60862069d40901a6570a0e5cfcd1f723954149818716ca506c7d840d386fe3e6c7fd8ed51f7205d406d833f0e1601e4148822b25dd022e0b9817706de034a044cfcd1f7205cc1a08177065a3b5477280890116070e0b983411f9a09bc1398fa11caa55b4a878ee51daa0cf48bb81f7283608520abcfcd069602960bb8173065a3ee476a8fcd01163e6c1148157014a070c0e58274814b3e6c76a83411dca06541b7897903ee263c15282a90c9a0c8494a91a48117036c03195431e6a39540c4808b014a1c5434e42298452018c9ab422982e63ee476a8f9b04520d04772836f067a07dc152973f1f6108a67e18ed51f72036c7e68b45030e3954ab580b92b8606ac17c830b239608a2115c26b020e34ac4cc86d91f86476c114cfb104330a940eb4215854a3ec2044c26b1f723b5406d80631e6a3f4c1538f631f85018e08383851f72085403183851f723f0c1bf8fd31daa0a9c1088e5507063f3413980e1046e0b7c0448fe31a823fb210ac37f042239541c18fcd04e63f4c070818f03423b5415388991f861a9c11b96f6842355bc0838d792ada5a0404781a5267a251a044c6f10d2e1bdc0198ed503e654443458fd901123fa20fad1091f9a065c78641f3808e42420f5c5150fcd079e0f3898e83d34bac1d985e9248e404c21f41e7931a06ec2eb921d12fd06ee06c81e7035607a4431826d03d60d044c685d5131e07cc4bf845709e2195c33181bb0b02244c4bd41f383d63d0c0f341eb83d226340f481e7131e03644bf840f23ee260c97187bb0ec21ddc0b9897b25e206dc0b681711d8209b40d588630baa52ccb7086511316160416986550de60bd428881f728ba19cc10c948b04b24c6c86a80de83d3079c06c81ab081e07ac0fa821103e607a451189c90a2e26d20f9c66505f205d40bb81bb132e197400c825906fe51fa0f4c5db0cca08544cb81f30b3617d40f442158bb60bd410a89cf0c8235b210ac2f5042a269c12785fd066a0d0493991f70f7e5a1446042158bea19340f4421184220854bd080dd24661eec3db87710e1208a4379835b00aa33da114c6551086010c0f785830aa1085610882f90de6191c32a82131376289c3209177061617ec0fb4213ad4a469a108c0d9035619945118b3b02e60be41a089970de645dc4e589b5120619540fb87bb14e2287a0fac1eb069e0d0c2ed826d03ce103c33280d9035607cc2fa81f5068215b4ad887b7041a1c242cd971103d22722106c997060a207a0fad1f711825a143db87090d062cac3798655109e26fc46a96e9139107ce51189bb139e190417b8d6c83d7079c514840f0cca036416481eb23ee0d0445989cd05f2265a0f5d2f10a6205cc4e68a290592379c4dc41e98bc239b20f3c9851426176c4f38a1504da079c50796e9142219540f48343068e2714abf8bbb0fce0474667973d158107a632085f7261a19344d841e7a60a4bac508858110b1036628d80d9142a03640f3832d06b6199c4cb8a0b03d21dcc90b91e083d303640f3832d06b6199c4cb92df069e55fc5dd81f7132222dc32a86b083cf079c06c97a1131e27c42f2824f081628a42fb93d10b7e2b0a0f3c9cf01b303640f3897f2eee26320f3c0d90bca0b243ab40d983ce193406c851b138a261428d96d10cea1eec3db87610d064b7c9a181f7141e4bac2cb8a1283cf146c4d889790bca37ea0eac6570fcd036619680d903aa078c1a388da83c70d7417b864d08e1075606c89aa83a3192c21b40d98a3603644d8832d01ba340a06cc601065a146c6f3925f130a1edc681868309664c14975898d008616042eb885904d9021e25e85ed266e021c12e842902420362043c5ed266e0a5414c8201015e02c404387fc838b0b5c16c925283770be437941ab881e15e427d92fa8353145c58c41a783724bba0afd0ad219a0a9478a4153890e0e520a5c27505b600c206ec0d701b9052601681e6828b236449b414391c222520a0d1cf104104d61a9814a8267063c4a5412b847a2752094c4f31aed04763e087e6823710344ca41198cce)) (q (ReplayFast.packedGroup 6 0x104ca9981210b86097c20a802f103a067c0c7952110860794224d0af0132158c4cf43f18cca1ce2112c163281e068429495210f82089416dc65d0fcd08961c18015033e02ac090849f0942028c0c084490136028c44495332ede0894a458d89058e0b84a3e91db0cc2112a112c19f014654cc16d83f12e7e0894a0d86312602112e3f590490165112607195850c625cfca998447aede0b6a137c6310cba09ba222c18f06664de402f41979cae065c719444382fa34b4083957e886f4d0c8f48c90885726ac4df89f122a607da188c51f26da1482014c5270031009601280290621108e289881c884329245238a5510a2294a20fca6d111629da20dc6991c851036332879302f2142c37343f98a1606fa1faceab0a161e020b2c16302c90fc60b3806687db30c43a4936487d73c146a8856a879b28fcb168ab28323064478942c39dce05f41618ee5145e06140c38ec71b5638c2161d379077637fa15acad904172b841058acd056a28b43d08978856b0ad410580dc856b2b8456882c30f4a45b415a8ade84170f3456b820b02e628b2105cad104162b7a1e6cadf15c25ddc568436b95c20dac56b8e7d15a10dae257897915c22b5456892e3047e1eec3db8ad30e761a0c23d82c32686035c43187e7129a4b7c0b98acf15764d9c51642c3a7a21f4c56f42b58bae487456b92e3234e498c56a861715ba4d8426e87e084172b841058abb056a1f1c96f8acc856b115c1f587bc8417115c2fb85d7017e28e49d2836b0b621eec1e686ed0e76160415a844b0416159c1df82c315b90fae342927912f10f8e4e8814713dd0f863298746829305244be427b806e00cc13d87c880b30f8402c810a87c3398c75c85331e7d0f7e0b7887a815b00b401280ac87bb4aa42ce82012b290f6ebb28b228793143440e43c5ae262c6a1e0c161110d0ef622886010b0d06663878131038e06621d1cdb90bc631541d0c51b03550e6622b83cc87130d74add918324750d468b693450c510d363888502867f265c296433b8bae19a43d786850f5a1d8422b86512dc24d8429c823907de138cb6140dba2de036a19cc36f06a2141a190ce290c1a378201ec66d0cde186c30e85a5007a0cd2180cf210a663c9217fc17111250b7e2ee8a2082bf0a640af42db8ac6026459442d9a5be0372161c6550af90ac6299860d22c10a5629080d90a3d014e029901a84e70ea40304249ae0e5dea0a4c1e71301031e070809384e6075a015c19f070a076c0ee818f095e0e0c1bf8657018e069466b82db0cc221dc0498295049255ac0a482c30a3e12040b6804f02e20684a0784db124250b415891ad00550ac61ef8927028a3a8c30682b08493195c2f682d90402092216cc23d05b2413214ac2db03ba21dc0cf81a519ae031c32b8383070a076c16f823d029200ac2f6829505b3173416c402b834a07740cf956b05b613d43308cd7018e195c1c181db005620c4274851f09820b62015c19f034a335c1c1802b289a0c4a049c1dd05b621dc0cf81a519ae031c32b837f0706024c31681732ad6120c206851f09b650b421c42df8cae0dfc1c1846f03ba0b6c43b8385033e0e0c1bf81a519ae1984124942d03de031c10082052ad60bfc1af82df2bee29d4ad542ff86fe0e14174c1a1058d0b7e4c4834b27a62abc3d682a912821ba4b7d82c10b062cd216dc1a50cae067c0ed81dd09aa2b042ca886485b31db418942d78b2a198a063c19f018e1484292852719ad031e0d282c30cae0dfc43f8383095e067c1c281dd031e335cab7830d062618f4b0080c710ee026440c80dd218e43a41168fcc85870dfc257819f070a063c8788fd32196053411b832b0df61ad43c88f75034a335cab742b993ae051c50942b19f7e037446742ad8b825ad2063c23d283646b443680c70cb10aae082894e85532f740fdcbdf0bea26d41548a630bae16a45cb866705f20ac43218bbd132e2f141568bd30f6e1ef40e386830d0a264c9e985370f3255fc5dd8bcd10c613745d3812103f605dc28d825885530aac3d282a913690aae4da82ab22da56c41ab8bd30cae175c43f8b97157e1eb43d786851766115cb5d84dd11950ac68f487a522da175c2fa92df16664e9453181730eae2f32156d68517890aae5e296850f6e1a0c154c5d7157e4f4c5cb8deb10c50a9e2a9882a85473cd40c88ec6853b0a4401740fb81f6376a14ccf571de60a8c77f4291802656a203bc077030a062473242658b9e099c132886082cb059400c4283828e2782137c62b132e0062130c4f10cae207c9bc8b7081b7175c20585f7148a115c32896fd0892111c29a85390472036c1f182fe84bb4654b6987d284ab1f9cb088892847f190c999864b25c608bc3db93cd0d0606149d1423386960d02118c7ab0f7245d2117c7410e8645b43d59174845b08dc262422b8cc619547c442298b6a3bda10cc21d23ba0982049c25b05f2024a0e1cfed21660c64881417b8caa46b2034c25b24820a4c196826b267a55fc0e1837126f2362c10c814f00d2196c32b8e6f0032149424584a308ca3f5c583817b000a08a43c0805106561bf438086dd24a60d3401c8033038e397a114cb071fae053c11492530d1e1c041959100845339ec49a417b960e3f5c737814f068209d43c0805106561c040bd92530092011c86e881b1a9e3eb20bdce7b106903160a78833127e) (q (ReplayFast.packedGroup 6 0x175c3dd87b70ec207ec522899b1549028619780a1117e2e0c55440a1865e4bc4232827508ae382497885f70bae47a45c193610f5a20f441d8a8509c61384399873b0ec20cec92d91952c661d643ae80a10a8d0cbe547832f23d21e948b68a9124662962197ca8f065e199c3218a8705f2265c5448641151a58b451983410696222c548432f94d2296454882df8b5e0d0213ec27d050201a2155c67b24fe47fc1c942839f9e43ac18b910a84bf0fbc1f38b0e8473409c65c8f9a815b0f7c32b80ac844b126c33141fba42e1a0c91c9298828f483c01ed1e30079010e02188c08117022c02a8a2881170d04167808b028e07ec15a824f06820d8c39f85d70bea1eca0fdc341011603740a3c26d059e010c46086570c9a4eac0f187bb0f6e05143b08683068e04e62eb946705920522045c0431182022c32b813925be37ac2bb89cb0e7e284c326937082730b3c4dc835d089a288416f8ea881b71d8422c408b81165a5c2eb8043118209b402a82cf068212ec3de86850f6e1a0c3dd8761090609a2045c1f70086230402a82cf0cae05f440682f50a21015616789bb05ee01540fb835f03f6022c1e5858114464a2c2d98a2680ab0b3c4dd82f7008623041368815102204e451382250e761d840a3898f2f660cbc9e880550f4a1ebc4d292450d0a036a0a3d6971446160c1554139828e04e4112c7ad26861f4c51196972f41051e16789bb05ee01540a381fb865e263a0a3c2fd05f618dc3038707050504e602188c104da269409c835522fa097c5114139942a1d8439d88151022263cbd993d10f4a08943d7408b87965902021c08b145209b402189f1028e0a1c4f089ff02724bac1e58a22827328a44f88581148a1e3c3c691f90d061ea41f88a270b66288a057c5ed24824cdc0578200811704e4021808b137207ec42889ac83f726e48c481fb0c822e0a045c08b0273010c167835d02720d4c31c845d0472277c2268a13144219049744239859e010c1aa835d0c9617d48fe87bb0f721edc3b08683075608e49a18a0e847311dc204823913b511764a9968b0bea190c3e1840907250d4e09c82cf00860d541ae864b06a6254c2fa91fd0bae1eec3b083e306ba09ecb45435380860b3c1ae864b23120d4c16f8e1b14410d4e167864b06ba04e48fe87b70d064d0c1a9435b8bda4cdc392802e86a7010c8c48a0f1cfa27aa100c02f0242219a09cc2cf00860d541ae864b027217b41a985f523fa175c3dd87b70ec21c241f1835b0a361df40fb82e7273e464404380b10402037a1f1c2070f2e51ec447435b8c9609ec2aa4353859e0d7432586790f6e1a0c233804282730b3c1ae864b008604e42d9865504da19e43db868306a64054510435386ba192c33c87b70d061eec3b082c92686276a164c5f51342116c2c08b5f0fb504e609c81f7245a1edc34182cf06ba0b241f181470e5e277209cc66500860d5417381392b2a0a4ca12831315b611ac64b413980860b3cb4b82e706aa0d748d6813906e60d049d581310f761ee43db87610df21d2c341936904da18e432593892686186c4ed8a1f144212dc2b389a084f7190432189f8847314ec320845480870b3c021823906a628a440a85e5049e0d1c97e87ad0dd209ec13689bb24de0cec4f84353868e4bf43d2916d266a5a144dc423980860b3c11c83470c82123211cc2cf00860d1c32182390712222c4dc423993fe28a41a98282808709b44c687cb0f92263c42885f50bae5a1432581490f761ee43db845b0e661d8437c86830f322e0c44587db0fbe183c1ad845d0c3a137427184e10472167ca5096c3056a22e4021448d94460e2415444718c8608bc24844698c32168216fc5d705bd0d6e431846902910b3e13689cf035727340a38161137e06ac4e29777139906ae4df82cf0cca146c23d81ab13922734b7488d50caa0d6c31f42cf859e11c2241d6bb17465b82238c929138111be058807085932734514846f131a0b2405d446f937228a4233c44d26862882226d6970b664ddc0fb855b14490fce1c782b486c343041f9959b1d1d094e12983610c0649b21c6c2fd05f613641c6885688970d241a04415a2ee4c0a1a9c26d1452175c1a986690f5a1d8451492eb0b0209b452289f086a74bac2c0861b074228544f8929929be2912056c66706a602b206dc0db14290fc644b8a28879709b4514864113e20aac2c08583144e195433184dd26c10aae1368a290c82157c4f8425f84da20544088a1526861eb43d287af0e761d84112d2450d0a036e06d89f082c305845c541e586ce074a0b0c9bd02c223545f381e506962b8c5f98bed0bae2fd4b74962b10b10846b4b93770ab6074a0f2cbf317ea19341e541ad8f4a45b48d3416197ea05844de8bf324661edc1dc834b035a2b8cb4b8bee835b1904226416197ea074c1b38bf3137a2fd4a3587b70d061f4c1a58ae30b664d0c5f7414da9060c3415581612c6904f67f68be122b90026004813d03ba14c2004c13d2346127c24b865d03ba0024448413d9bb60794136838506fe3fbc09e86670cca02ac09b81ac827b1ce424f81e51fde376c0cf838506fe255c32e8661066e21d402a912b22423f4c86590f120ea44e40748047029a183409e41ad835a0ab41af8dde83cb0dfca939665070a07944ab821108810796b40837f1ae655d41c18957044a0fc43e0849f2ace) (ReplayFast.packedGroup 6 0x3292024c26d162e4ef43d2919f00922df40558ca522f64b7c61240ab84da2c5c1a585e50c8609d465280ab192a163c63340ab82e62f5c3388c24809309b458b93bd0f4a45b4bb18ca4801701248c391890232056c03881450016126418488b7047a373a005c15500924bac982943100e2146c8c4811902b6002c07b950f253e08f40558e0d1d2633d20aac11902b601c428d800b15ee03de1d985e90971002e975840100e211b406a8d1310de012428d842f23120a5433083b3082e122c29488f10fee0f9c0aa88a9001608dc1984071a30e07fc9758245076617a40e4946d095a11fc20180a7248e10fc07b888300e107268c381ff0242029c0f4415b8cb64baa08cd18703fe012497583b30bd2199c98294310232197c9f480a704ca174496f860882330d3c8c381ff260a012497594310232215c1d980a70fce17a40478991087d012617284790766461c0248657116e5402024d189076617a40a28a65230e46b4257918725d609141d9848b09e254041d78123061201c46d08dbf1b8e35bc06a803902b60f9c0248a7c832b009c1c340fd83923d2a06cd0331e1e065488540d78b8a56dc33183f707b9034e1c0808d0c6e18c43c9802705f2060404d961d0c7a0e147218307024651dc06980fd285a59943fe40d3870202341c28e4306fa0b4c22083ad09420c7c068c0b51d5632b41b040b5ad8a016606b97a101a60792013c63d081e0bec013851b02e21f341c681f901b1009e1c0808d05fa05cc3188385004e142c05a805905ce4a42013c63d06fa0bec3e682fd081e0e1428c80d129c60494b78807b0702220c01341ed80fe01ec07e8273027503461c0808d062620b41c0838502fd02d61c0808d02e618c41c285270a1600a402c91a3016a390a013c0d10c7a18c431b81e70146146c01382e729020bac053808d06fa0e140f68061198e538c9fb954d07f2135415d801507ea029402880d700da0c5c0c38e5683db146c17382eb06fa0e1421883a9056e331ca7183f881a3009c06882e729020c2c139977a81a3009c06881e706fa0e140f6851f07f2538c18641ed8a36028a0f3c37d2bb237ac17c893305e50366b7f9568811b0e14046810103da010c1678479048603640f3826d09e212941d6948d068e3aaa121c1ed00860404046838504da13c40278c0b0a4235ec75581452f66264c15c41ed811a0b94046837d0c5a07b423e82da83db05cc0808385052a0062080cdeb011a0bbc17880df0086302c32b84791c6e04a4476408d811a147c027817300850236046804326ae0df40b581252bb237ac20c408d84da07b4121837d0cae063c04680830cae0df41c2887f059e52347558efd06be0b9c16c835d2f650236a71876d024a34ac6ef8daf020202320f6c24319be0df41c281ed1816121477e424386fa0e1427b84f5063e012c121884d1a4e4a8ca07957f03da1ffc21540d3868e262204ed4870b3e4752025c31300960c2c42187cf00b318dc41082fb29c60df41c28059192e177c01480d280b3049431b88210c7a538c1be8385013a0bec06980290302026c05181b7031e01ec041863d05ea18dcb1a80190f0e50548dc83d3013247c42cf856f0552212416885d30bde09ac1f782cf079609b4288805887df46dc4668ccb18a6267a04ec12500f6020c41094e306fa0e140bc854f013a022c00c8787291a10e48db8ee508a507e60fc948c87bf10a492043d18dd60d0c1e89261070d0f461e88bc087af09d41a58d6287a30d0c04a810702f20cf48bb439d9cae061c7ce43938092011c86e81871c950d8eab8825485430da41b28aca819b03341ce82a086a7063c96d8ee486770d3c61342dda5c62ed211ec3a10a510866533888b14b9065e26e8b028313010c29695c7043204ae16382dc810b019c0cb804280cf00240c481dd033e0dfc033808502ce06940d0812b04ba05c42078ac716d625241fd8153067504ae1c282c72afe0e140af81d3047a0d2409542e98132158c11ecb2f166e264c59c412b87060c52042c12b03120774a85819f031e00241c2837f00ce021406f85252aea1122042c18903420e140048189002a067c0ee950b025602145638e21047a1484332849d09262064abf818f09ba0704174816d02e221541eb865506a621cc1b188cd2f42233a1b1c15f1ee614dc0e98765091e17ca174c1a5031108f61e89575034a111a095c18903ba00241c2837305d2019e0b3806706a604ac11e894886a70e0c189433b8706219a0c4c5310311077e52a854d149106260c48197801255fa0c4cdd302ce077c07692d5279e03cc004833b01420e141bf86610706447495392ab0312065a19dc00906fe0e0c24480b685bb057c0fb42a18266290a147c027014e054c28f956884bb069497841fb868e378a070c7d326864f4c1a48ab5148258b453c40a1865e17dc13a853108ae028441288231546175c90e8a9d25e20c0c23283bd1c121164399873b0ec258cc15090fb232a10742f38a450eb218443da815b01c20fa4a5040a1865e09d422b80a103f64bc423285d70c8243ec1478a85156a0d0416e878d0f2a1cc4341868504b90b7641d883d148a1d642c0937714821c8416e8d50851f115c2459685051e1eec3db8a810ec21a0c52283410b024f4c9bb8a3083f7028413a832f08ae190436485d706764b8c5548ab503f64bac3c686e28677))))) (q (q (q (ReplayFast.packedGroup 6 0x191c17c83690dde19dc3db868302b607dc9e9922900c62b240758b8082b703043f3865525be02ac02480e702622c7c5dd941b001e063cabf813f069e050e1078fb3275a018a073c0ab0182003c024800d01ce2a6423d8ab906824b7c3f38a530caa0d9c55b86210f6e1a0c9e992290799039e060817301550306060800f0092050c6198a7727561edc341804326864f4c07380ad15e1050e02480c10912003c0a18c93194a2ae40218199104d050e024800f0b5e010a060c00f009200340a180c118e63034641865305ee4cd49f883890bd62db4b4b8b048183050c0078043002a030402482f70156078c1d1866f071e1e945c4919f06e6056c97881b7066a093c6038b2282b719bc3d6873318aa31c423288cd232a0f6c1aa87a716de070426e83f48183003c0a18c151866030495d93b502a330ac0058bf28287003c0248043028a0d2460a8c33015a30ac9a180c18f4a45b4b5940ad842216cc46a40ab81562a9c05681431bd6066a056c0ad183a02ac553800f00920dc496f834f2afe2eeca4180c0815b02b419686b9193502b664d804905ee003c64386532cf202b2055cc95001e321c05580ad1936063c296804906d20d0c09882af247a284c1bf92368287050c60e40ab80921e948b693ab1935003e00780ab001a0b943e141438692284a055c00f183a012464d85af1425003e02480ab009e05cc0078ca50b5e3092007c1430a4e05cc09492f10056120433286570de613c43ba881d05f6599c3318b4d07ee47dc6428465001e101c1fa80a5063e2ff20a1c173001a320c60685af009d02ae024800d0156320c54c93ab0f6e1a0c07b8cd3181903de00689fd26864f4c3498c7e8157046402480ab0912050c91d87bd0d0a03dc045834914ee3094665927881ef12240a1923b0f6e1c2407b85a50bc649c45f941438cae1bcc17a84891572329462a8c7118660e8c51481c706925b8ca64870d022e1ccc62f950081ef1224912923a81cf30ac5cc8ab2815713c432b86630b021204332851b00161e4c253932526f20e5c3f184d70ade050c2f6814503762c3c0558caa809301245e7873f001a2efc29392f102e62f945eb89b917522e6c1a485e3276a1eb43998465176a0ef422896eb09ba444c8ab83970cae003a024c049179d02b600687c325764ed464c800b18950126024873e815730ac3d08ab2809305cc5cd800d177e010c1a4847b0cca2f5c0248355041602b45da80ab0c7e039c5d4851b02e20e3425540e78c3e2f92056cbd700920d541058173001a2efc0218b9b069211ec3328b3d176a02ae3238be50c0248ba024cbd702e600345df804317360d245e480490242048c0558bb517ca192c05686010f6e48bc341836b276a4aec3858ba90af20aa2055cbd702e62e6c1a4800d177e146c0558ba8809305cc5cd8043069201240068bbf0a362ea45eb80ab976a1194228850b222501260b9800d177e010c5cd834908f63fcc2558bb500ce4c6c721910f223206dc9fd8c9c801b02ac0c780490c86003407b847309be4ccc3258471045e4cc411881512e1246343a583e501ce47ac25a838b0206056c8e8823f030a4e8c3d2916d0cf2498c18d943b078d056e11883510f361e9423440f7815607240ad852702e600ac07b8343001a190c24581d5069223645cd864d0cae269444d802727d60e1c3ea8357276630aa0eac15b0156013c0e4c15b01ee00340e481d50692190c50985a7137107563218c1d173611d432685a2839302ac1b88deb10fe191c996819b94260d2c588415b801a190c0ad80ab01ee05cc60a8349141103de00680ab0c8603dc0cd8173182a4cd45e4419b81ee0034321815b990e11d43cf85a281ef056c00693a30f4a45b40cd80f70c9a48b49968b768337003496f819b01ef03dc5e7419b8c9a078c9968c1c82b700349d187a522da02ac0b9815b0c9a078cb58867482b7122c02480ab02e600349d187a50c862e6c1298b3706e605541aa820b176a17946f1862303e105560158657134a0e1c013889a81ef00346818bb4801b02ac07b8deb186628a400687ab2ced00360aa8c9308e603dc1aa80ab1bd630cc5148349001a190c22a8be482ab02ac07b8deb186628a41a483550c8600ac5f28aad2d9a2e2207bcb23015603dc6198173193628a41a58df281ef2c8c32188a50f4a467c1278347167d02ae0aa80f700920db40aa8a2902aa03dc05586430692056c08b8be524de5b8c591927306aa1ec4189866b040e36e20adc0ab069203dc0c585b70d81055605580f70f420cb404540f781562ae416f873e8157190c0558a7701ee1edc341934327020f3207bc0ab15721cfc32680bfa70e19d2055c73f01ee02ac0248155193628a40e393950ebe1b1c96f8b8906ca066c05f8c7082ab190c326836927b24cb42f285dd162258b464c40ab81ee0124321811902aa4eac32682310f6e1d2c3419365015505560248a291926071c1f041198902075207bc6431866122432693890bca17745788c2b042216cc58f40ad85ba2f22055ca090c865d54585962d086d0126321826d009202ac13a87ef194a02b4612834919b902ae0558c9508ea325407b8c2525be2f5c5be8365192a3294281864d2d8103de1368349069a3292055c26d01560d245eb926b2dc502ae0248c250c862f5c96f8b7d05f258b44d28c9f191a17741b286532712) (ReplayFast.packedGroup 6 0x182413e415b8cba18fa034d33d06fa55fc6d5852f00d1050e050852d00bf050c02f415380a6142c86d4145a4ba30641dd414390be392209cc6411baa4d842c18afa825f23546048bf72dd2303a044c373011104b632181fa824f2d64587823525050466b9d80eb9d9e3b747c940d98142036460993f3020e05fa055c1850545007e24a888324b9006e21285ba801f0284007837100360d5c5ec8b19003e309a00dc37106e60d5c2fa8ceb002a006c15a8aeb1a162b1200dc5d70bea02ec0e98b9505aa193434d801b11d6160409f400f81420dc41b9837d06ae0dfc1bd800f00aa5e84075857b0bae02aa075d0b5201e175c07582b515e60e3c56540eb8bae19bc3d2919f0f5a1d840e6916b03a6238c46f85f914a2184422f8f4a801f0dc41ab800f0bea175c07582b528d61eec3db87610d061944b6c8c3102922afc57240eb8bea02ec167834b0b21003e2fa837106e60d5c00782b505aa02ec0e9400f86ae51ac3db86830fa60dc41b98357001d01be16a834503a5003ea3587bd0d0a1edc34187bb0ec21934037865701d606ac007813881d7175c9e9848311b5038609388d480df51ac3db86831862175c3dd87610c9a010c1a483b127a619a49a18ae915ce1874059806f11aa195498282c902c101bea3587b90df21eec3bb864d1bb2083c2ff860d00de0c8a056c2b50c9a15fc4458ae881571f4c3d2919f01560fcc56540ab85aa093c8f98b388143002c13a80ab015a2a8c0508a9b050e0cba050c0ad014102fe3218c310e8a4f32056c2750bae02ac0568a9b027e0d042c080eb01c102b613a8c310f5a1d84321832f26c22e8c52240ab84ea02ac00585d7015a30c442887ad0f4a1ebc3b0916d0d0a5d1c0a28a5c815b02ac225800b0bae02ac13a80ad017e04fc1a08581157e03ae3d68761028502fe05581e314b502b6055800b11160d042d78a5c815709d405580bf015a002c1a082e501d6086452e834b17060ad4320962d055103ae1a092df05ca077c23d87e70caa2eecabf8647069e05dc91687bb0f6e1ddc34193d301d658b40ff8a3d0402214c2ff83bf00c903ae91687bb0eee17c41b3968b0c8218743dc86f90dda1dc454f82a71562376410785ff0b160c8c1e184b1025a04bc1288cfa815b02fc055827514ae1934005834101d604fc2c080ad042629ca056c34114ae0e8405681610c4a4ed490289a081d729b420f8b830c4a19040568a72817f02fc52b80ab05f2296c0058851134a297205fc0bf01d64b7c08c8a47245a1edc3419343152e58b41198a3482334b7c321811900164b9c2104119823202aa075ca6b0c8619342aa800a817f19346d987a522da02fa055c15301d602ac5378a5f25be292c91687b70d064aec552962d146e4f4c1a0415382a60b7c52f4153828e03ae22580eb00165ddc19740eb868629bc52f82f925be55fc5dd8a4b26f2506c916800b0f6e175c34194670f860b941a0852d06964d0c0e18a3701d62a920a8c4812d0e329a0a2c483065d050eb70832e823b0a8415a40af86e20d3c993947f013621ec0b9837103ee4c9c04d834f0c5a4cf417c818f2e7e039c0d283850342067c0ee80852a8604740a1851f074e02bc8dc87d88287228c25e956e823b14845e340e7a64e026c1a7816b0c5a51fc0b9933d003a10640738cdb290203bc63781432342006494884fd04de04720a1c5cf0b7a0d3cbaf81ed28ea147c251918e82373a9475c40f9a2123f340fa81932aea40c207bc02d052101a61a7806881cf0d3c0f340cd82660332060c6650f2502be23e811a80cb104c0a9404980ca03e201ec37f0a91003e1a38828801b2cf4627400b8092002c01e87a5248a003ca488c708017002c1a4800c8017002c006c0491451002e060834b06860124591825b0016003c024818f09fe0034b16933d1906484c655837d24fa02bc62a40c1809230ca031c76927490126005818f0e7e19341b49371001d00f695d93b50091002e006800b190600345df864d007a482c62c403d8ed2003a005c06308f2195c3f3803d01ee003c0738a210016050c90e80c1176a30dc1ae8aee8287002c31c40e7801e177407340f789e203dc58f859f02860d249d380c08287003c6818147180104fe2788c0a81ef003c93187b70b5a47fc341934302a100f623c86570fce30cc0078c711452102c1a4803d0a09039e90e89ee8183171c00740ab9a060cba031c063154203041a08a77001e0d2405540c1801e018c550834115724d040e8864106960f32055c03d23c1018e0318a291926003c0558049149e0d241a58c331bd62c8a055c00f26861e9492291e080c70054007800d00c631cc50480ab0d0e051c2809263182a0d5c58f8655051902ae1a4834b182a37ac5854063801e13fc006934103a219041a18063008627f45108deb06e24c9c6678bbb051a05bc0b585bd040a196c14e4063801e4d041a1864106920d2c0318c2b028a02b45cd4063801e37ac1ba836b115a2b22024c00d190631540058caa801f012400680c101ce003c64193ab23f603da007c0c10156039c23d87e70caa003c0248b1f00c6324c50483691ed21edc914868319224f4cb168b0a80c70304055847b0fce195458f804925be2eeca0d800f01ce063cabf813f069e04c403181431711018e073804902620304055847b0fce195458f800f031e55fc09f834f25be)) (q (ReplayFast.packedGroup 6 0x3892039c00b0cca0284009844f00be4fcc6098113020e229c0ad830d0a8a0e04039810100a5018601e800101b601840508377246a4c0c02f4061807a000428780a101b6004c28d844f00d21f9c91a865d0cb60074005957f069e0df4a07807b261655ac2b58495073a1cf41eb403d8002143c06d803d00c205dc332865704a9018605080130cca0ddc099865704aa023c04a8444807b0004050806d0a1e146c332844f0cae09540a88095007a580404e810d0cae329c2079611184620bc21d80610cc617b4a0a973d04520e045ff406d86de007201ec0010142036c33084f709ea002ca14831f064100060008013031e036c28d844f0016195c036800f2cce549c33084f709ea2064237803c80db269417a81710cca120432b8893001601b40b9844f070e0d0c001835513ee21cc59e93e10fc213442c0947b00ba211466f81112efe139413192751df223b4163822700de23ac6568643233a4c5c7b381d301c22e52037c44f08be014467c91d680db009c4d2400182e6004c06d851b0cca113c00a80eb01e61e04000805300160df4013845f08c20144186830b01fa538cb98850f105a20244538655235a0e4c03681870a663aea036c0511cd201b445d8e64800303a4169844f01b603ac00a80f30f0205cc009818f0a3619944ce800b070e014422b845f00de003c07e823703ae0cac37d87010d3e040432d8a3b01820d6c24381b503623b2c0e29561006a00041ea80c3001a0c042198ee082031834169844f0e7a0ac483040f381e6002a07eccb729c60a22079c0db089e005407580510702014c11b80e9068603ca07bc88b2d722cb2079c01508be115c06d844f00a205cc009851b01e603dc4458c5b176e242460184df274611cc321865305ee3d2c6a3936a81ef230c48685af114103ae32e800b01d60dcc00a845702e6004c06d851b0cca0f04079973110120bd4013838706860d5444580f198b6300c0968afc81d7002c33095270026036c22780eb06f60df40fe40eb8a36468c06d865d0cca0f04b2e40db801603c4075801302e6067c06d80150382146c22b837f070603da07dc173061a3ba431e82fd05f658d41ac817111da215207bc0f301ee5a145db8c0306920a0a07bc7b70f7a1a0c34293b907222fda079cbf9175a16bc63240f1834a03aa048c435012103ae1bf80db0a620e0c28d956f0142013cb08838510ce02de61180a10026026c0478063016d036e227850b0a3602ec1c1956f16024f8418640bb870600ac28580a1009e059c28d92431096199440782fb05fa35cc42380f326b60e14240801304aa58440a8835b198e17a4030880512b60dfc05bc133016d01de00980a1182620bca1480770819013e1bf801d809e05d40bb801d031e4d6c3338069070651fc017848705f24c9cabf8bbb114e16f407b956e809f00740c783830885007600e818f070251fc96f9327267a566413380bb10f6013c0a140cbaa9a142c19f40af86ae023496f80af019656641c340cb815e02541ab947f019502be1ab947f015e02840b780cb8026023496f835710f6039a057c08d25be0d5c0c780af24ba0e1c99e8418815f4b7c04680eb015e04741a58012815f063c034408d815e4d6c00992df01420d5c1c1947f264e4cf4abf87cf0886092c08e956f01f607bc104891510e20232057c383070a4b7c05782f92e7e22340d282988177497420c8386811b383c5ab4055914e0152031c0a1011e0254031804281170de4a1680f105c1018e9ad82e080ab004c9f995571f01013e0098381083205dc0ba948100863284285812504de07aa021c18f0026017c9bc817e8027002c02a80a1009e010c17c866725be0d3c15781f7139617e4045859b27521eec3dc87b70f7a1ba43b086f90e961a0c362826d115e55fc5dd821503de004c00c8b8308d2186c30e808d00d2041c031829502ee143c45380bb0b9206ec06581310306201c3c2819d096e0df4152943c819717e415a89a904ee45ca05dc5250c2a09ea046c055009e010c1a782f90cce0854009852b0031004e027804325be01545dd941b05f2199c1a782152afe0e141bf8ddb26b61bac6c5812b264e055cae1818904ce330c10080132649022e02a804f008626ec0508a0b0262205440892df03ee0d3c15782f90cce09b41f68bbb042a27fca0d808b13221f9c4538655144e083c0658fa51f5e3ed41bf823b09c203f47c6408b809e010c17c8667069e085402a92df139607dc0348019131e0e141bf82d521950156027804302e60d3c04692df03ee37ac1b882f92e7e007414a81a51499013e045865703260154045865703260b3c02785d701760d742b440bb8bea022c32b8193059e00ac02780bb01b604044c2927f15de052206dc08b009e09b406d85f5031e175c1bd800f033204fc1d585810732279c28087b70d0609a20ccc19913621a6c3e141998bea175c93f82ab135a0f8c13d93d883270dc443f408b8142195c045866705f24b7c1a7957f177621fc4cb89a503ee272c66793790e36041c6d58125292a0df428f887b00d25774041807b012a155cb06846d10d20b544be898f15de2612080c35502020e1a0c1c18f06d248d491e416b867a106a09acb9f174901e68278183108101a617c806906aa1052034c3550cce0ce499e837f067a01a40ba8177042a0a6c03c81350e1621ec32a80190a16) (q (ReplayFast.packedGroup 6 0x48429080cd184605e428588d100c5007e016802500520284921804f061a0c4c31e801f040e00bc01180651fe612a428d9611076d0196050804f061a0bf41c280650a4a58441ad4065814220bc609829700c9008e0128029005e007c050804f004600b49ad9243070a019c43b883f01da0a5c05d806582665d72017c37f0049007e012837f0052028400f8025009e33ac01697a101ba4eac3de86850bea4d6c663819701420da418682fb0c7a18c40118313038258d42cf855913b212a404c852501b64f5a014c025005a00ac07d4025805a01dc01785251c86502405c807f00f6019401288170052149c27e4065803e01dc01785251c863f74a0480f500f654b405c802d0cca028492e80ab22ca01a432d841a805f007c042802d000201f4017850b0a1e55fc032407d885a10d44f640658cca584418680c106c6044c08785992c6a2014a2288b0805f00b4042840f00ee19940b6817100ca01f4012802f012202c4a688433051e0c344ae86312c6a15bc06b4091805a0214285817e80fb063c0078195061901960168171031e0214285850f0cca007cab8807d012213dc0328433012602bca87800f037d02be0588fc510ed0196207850f259619940b981711012063c00089ed084e38fc04985cb00ca599400b942d03f2088495180d51d96003c149820702b25dfc735868d21fe02ba048c02d081e0214287866502e201f4965800100ee007c27e8091110627b2057ce41065602bc380409180ee00b4042850f02e20c4c8d18ac7000253446bf91af105a09ac1c381b51df2037a042c02d081e01dc721808f010a47dc04891a3235e0a6c40b81b9062620b41c340918052573c4334085805a021400c8481005a199404280190cae1f9c20d40859c8600b49f980a12852047c28a80a1005a199432e80d9003a106a03bc02d0cca11ec03b851b1c8612ac04783a700fb55c44494077805a007c03b80850a1611944f69409017254b403d807d058a02440b680970eea00541ec83d4812327b4050814508c501f600f807708ca27b405c826b2812035403e952d010a0244016847b09e2127406fd0d9003e27b4047802d0cca55c412a83f9031e3dec1b986611cd629ec73780df212e3c0485c80e10d51037e7658f7b06561c0437a9253208e40dc0c28c351d8a3d6c7a840afa4a616241a488d481235c4c4f68da90ff20b1203bc077010b390c05c940901ea00b47f9847b0cca0e1c13780d90f261c2c0d34077889e00b423d86650a1601dc4538661058a01740428387067a0c4cb768a7f2a32415cb088015036a0dcc22b846102a6116c0288a7b11ce08dc03740858a165c4c0bf4077805a142c042837d078a02bc186813f0c62044cb1a814d01be01da042c02d089e142c0fe402d810a03e40c7957f061a18dc318810d0a4200b407c830d0c6e55fc0428631021a148428f8af706265c1c1c38091036614a4a8082e3075a0ecc09d409182fe021607c801f034a0214abf830d0c6e18c457b8976810b03e428f8521061a00ac0ed81dd010a18c431e828b0cc63ba462683ad0b2a167200fc01f012203e6abf817c8123007c0c7830d062618c4048802b033e076c0ee80851dd2198c1ac837f0b2a0a2c8d6851f01323db47e682b310b9024618686310c6e55fc0c7801f021a1484048802d801e0df401640918122007c18686372afe18c408685210a3e18f418982fb05fa0e1c05b84f12a0204a462683ad027502de2948d208123007c18686372afe18c408685210a3e18f417e839f0cc25bb418884a9189a109c6638d0f00ea06c41c3958505e21e041d2968f0029007e00f830d05fa0c4c31880b70056149c04881b1070e055401395010eea29fc1cf4091803e02dc18686310c7a20748fb803d0a4e00ac18981730cca03e426d8cd701be0f3c29283730c12024205bc01f016e03ee0ed81dd010a03ea05bc01f002a0c4c18682fb016e03e40828387020606e440b4105804e0a12081c37d0a1653443c0866103f903e600f830d05f6063c72182030d1a037c007837d036a0dcc40c821d168e2de418c8103064d037e186838707f2009c80880ef0a4a037c0b480fa816f007c00a830d0c6219941e08105029a006405b8ca10f0206c40ca8b86816f30bc1fa401f81f202dc00f80a10a1648d424a93f302fd03e605b801f014219947218019246a4fcc24a81190a2a03660ad865d02d502de00f80a1009e4f2c18682fd06fe02dc60981f4816f0dfc050804f061a0bf41c281790a1602da00fc01f0046036405dc50b19ae30442928d9f01750366050837f01f1007e32b8665003e390c20d811d1c864fccafa80a0803f120432b86650a160544095801f1846584412a80d9061a0bf404d809506ee0df403b86632a9e5114165401f8a160284036801d067a00440008c5124ce007a095c665011e095208ed25d00f601a4ab5402d8f26028c57b83de804b00b4012410d95ee390a024ce15064a47643808049208903f62ca821e81e7063c442817d27e6304c0838ff90a160ca2075c3eb1bc103a61da900c81c32d7487e83e521ed030e70b82371151024e26484c700ca00f2030c9a3002500062858000807b199428782fe8003000401e850f014201840368665089e036c91a829f00e60dec1be80c12a4e325c083814f1fae304c78284951c52024c0ec40c18142004c1b1808f012a) (ReplayFast.packedGroup 6 0x3042016c2d3009620b48db8441007e30e41a486888053538c79684af031e0e1c1b99667037206d451d85df0a3e3a0c0628dfd215e318c58640238066004432b818f0036008400f812309e211e409f8e3707ee00a404785df0046599c15e8386805338dc1fb8089147616040c7802d05a60df415e802919d600bc02c80a4805f06cc0174029913a073a007c0330022195c00d8021003e506433183fd0052048c251800f01120b4c1be8247057a1e0c06840298cae506433180290ab20c2c31e809d1c6d00ce008818f0036007c01c865709e200cc09f4039803e220ca0740338802048c23c8045090a00b2007c18f070e003c32b812308f20484251802d010e025c0de886a8053538ca4386d710d5008e0079481070d00460c7801b0042007c008862b0c5e195432e865b108646b400c802300520e1c007829b0066148428f81210946029c1ad83952b5a182405e40338042063c00d801f002218ac32a865d0cb6210c0148387001e46b401180192906053c00a8107080a142c0da8609050203146fe802b0e7a34fa015c88308ca146c0924029a35a008c00c948306fa00a41fc80ef2cb500a628f8121016d008e00c8373070e0b9c01185210a3e4bac124402380320054a4183f9020e101415b8033085a1192008c015003e520c00d802100460dcc1c382e705da00a401386630022042401583f905760de4019c02f07e900c60008789111630e2017c0dd09a60182015c373070e00a417682e70a42147c09184a300ea55ac017848528aa1f641684011804e198c2dc86370cca0c2c008851f105a048c2518485097100a600c82bf1e59009e9fb81370cca0422011c01f2906006c01194190032198c251802507fa147c2928665005610cc31f80270019008e00f818f003600840118029004a549ca68866308025234016c387001e00342dc8c8a8053063c0b28019281e00a41c381b9001e00b414d8816805b041c2ef80a3087a16e4071402987fe0af47ae884d01a624ca011c01b0042007c011802902ca0064a0784f91a22007c00d8165281e006427c87c1002a520c40e86f3034e0bec1c38027057a566c71a91b70132116c09a40298046005400f9483031e006c0129527029e198c51d83f700521994285863f116e2a0c015802d070e054c0da888116a601bc69f402d804e0af409185248057063c00783f9070e10648bf40298046008400f95270cc6028cae44023803e041ca41818f003600840118025080a0e5401e85df0a4212e42f6800f016d008e00f8107002a520c00d802102ca0064a0787c10cc213e401182fb0de65c1a011c855011e025472c91b708820af41be8e3508b6026405a88ab164d008600d802100520dd40c980228053008400d8667003e02849bc806d003a0df401482f9132e0cdc3b6814f010601ec034930b0f9e55ac3f382570aee08946fe8025023e57d416184cb08da46dc0c882390fae409c11c8d31009100a6050801d067a008400d8667003e0cdc00c87e7004b12647ac40218036195c31891770046028432a80210102088c03d865d0032007ca41865b0cce032c034930b083255ac7658dfd03b200cc07540218c6245dc32b801b0042008e1b880e68043007c00d940f0f9e008432d865d005a195c00c84a3290618c48bb86670142032c00e837d00463b2c4b68dfd007203aa011c3d124ce4472010c6570cba00643188667105a0e1c1b880cb00d236ac97880b880370dfc00f8163070a008c0c7802b033e0774004802f003602340d281a11ee5006e00f81630046077401580090036195416b401b804600ac0cf81dd0052007c0b18009005e006c00a81c1022e008433186470062013c01283490bae19bc3d687a50e7645b4131867517562f8c5e5879d176d013e5c88b9d0f3202fc0b0851b171d00c600f801503820c5401880010a363efc67293830a721d943418349186204ba018c465009e00fc7df4021804600ac0cf81dd0052007c0b18009005e006c332865b07921c6c251803128620082018c02303ba00a4015819f003e058c004802f0036196c01e402f805a165412091ad04420c2a016c66302f63aba00dc01f0a3e128c0908521002a058c1c281c1022e00bc00d918906b600840168030809f0d2418a403180622e4c5c88b9d1df60aa2018c3bf006248cc60f8c2d0c82235c60140318f6e1ef434186850a72115c6f2402f805a00bc06e97a124661ef4342853908ae0182017c31517262e440e88b9c805b0d243e987af0d86062a014c01f004600a41c2802b001207740cf8163034255bc12e8071010e00b48e5830b1d5e21e46cd402d858e0ba2014c023005a1194014402d804600ac00a801f001207740cf816308b60c0c017802d2add00be0d2813c805b00b45608eaf210e1292016d2770b2a5522014c1a522ad008e00f8163070a02849ad86eb25aa013c0118c2311a200a41708133225500a600f8163070a4d6c40986eb25aa028402780230052308c46882e1029604cc22d816106924422014d379014250bca209241059a04cc611821d2212026406e4023803e008c22180258a3655ba011c0a1009e007c1c280230062149425192431bb6238442385210142013c06a816325aa1bac409935b26f20e14611850b11a243cc75082e100660874765802508b6085c0af8b26804b447c7df90a922520f9c1cd40238a4a)))) (q (q (ReplayFast.packedGroup 5 0x260068383014200740be800900be304c08a8073217e03ca004c003001a0e0c050801d07024b6c772817d0a2a4b6c4708c13012a044c02a4003801a0d3c0068381060a041c1a180030cae27dc406838306f616040be85df0302028c04a800929c605740d9876b0eea0ab47a683b90f1a175c00c844f01fe16541e94019913a183a004c107001a0c140018657101a060404d817d031e5c1c2ef89f70b020dec1c1835507020c241a18d210012113c44184650116503c8c3889d24ea150a004c095013600344fb80ff00120064a078083010247c417093150ac900664fb820d0246010415680fc80130c1401291a12a9a229c2dc804c80070034a41838306f6002400180a106a6017a001c0090006520c0068383029e0dec1aa838106120c1400a8019089e115c22f801b1d2a436c0858cff0c1a3e8c711811b0cb6177cab586f32b85006e006838306f6520c00d81be803300341bd8383290600240df801900370fe42944019802a063c0048003290600341c1814f06f60e041848e9503e6006487c8fe321b63be477e915120fe0c5c116803709c2476200cc009290607cc006837b070606fc1aa83812bda37f429480150006520c0068383029e0d541848305020e045c1a1866502e2145444184650c7e503c3e882590caa129493a81e10b560e5c00c88630272097c093401984c619bc5b780570f5a1ebc3b086c30c1e06346a89644801300341bd83832906000c083864f1826348400a800908f6143ca0788831d050026006838329060dec6908665002a0d54a87814f07020c24182863f114e19542d580090056014c7eb8051020224ac195870100320ad4054801b0346456a00dceb104e241f200cc051014a3f9c18b8f9703463f82008d16d16aa48b40e9400f83a603dc59c40099d0609fc28c4003801a000c5a187c121b2549c668800906122f6c1c08e9507020dec330815b1c3e37b46958d4d1b5e36546ef83e9008e3fec0728b7a801b004400f800f003600849bc80a111c2041c64b8c130046006477295f50f821974330895710ea05041be800d016633ac0e380ce8047041c6098c9726f202849fb92db029e1254782805f03b20df41bb8e29053e031a008c01f001e4de405080210036041c0be8c130022120496d80228023004400f800f00422384083961111a2220c232812509e204fc130803b25c900460088657003e003c9bc80a10042006c4708107192e05f46098481001a008c96d95f500c23b3467540238cae047c01396008023007c00793790142006c010837d020e325c60983530085003e00d8021003e004432b8033001e008c79694e30cc61604014802d2a9a) (ReplayFast.packedGroup 4 0x4a345a8400f9f02142c8d0860b1091001600281bf2a1e005c45487a320460ca4953845f018600d47a54007801200540068383069e0d541c080030686001c0d981af2a5e020403d956b1c5a0ccc007948b058e0ab411584e50ae2196c43e888300620ca2007ca7b1312057c008800e800f002400a800d07060d3c1aa83810686001c00d82b5003a2ce45ce82d50d9a189c227815317a100764458b2d1bd22e4200dc34f06aa0d0c00c80118bb619bc3d29245233e0044b8b81d30af6305c36691e1089e054c60f4019869e0d541a18989015a2b2c57985d7071d001e00180091a6600540068383069e0d541c083430036160400e801909ca167c10d8571239649d40034019858e06dca87806a800f006418781bf29160bd4003850b1fe619bc3d687a50ec245b4522923301e10076006800307020d54004838300361604699834f0686007427284cd0b3e086c2b891cb05523624187863d05fa21541cb8b0e803b005416381b72a1e03241bc88a9000a072c3d1859507aa50c403c9286803701740c786632c6a195418791ad058e39bc0db950f0fee22a400287a300d60cac2d586fb1aa21ad47c594f51fe10066272931501921652004c0a1003a308c0be800d0702000c1c180091a7a497491a811125ea0204240809b05c204cc96686a50889)) (q (ReplayFast.packedGroup 3 0x19340d693d0800b0d0c886833a80070ad40d48aea800300341c18009069e0e040018343002a001c26e90d91cd6001400780010022074c12682d5002e19341b3831d0cf9005e16a85f90bb6238c3378b6f0f5a073c230845f0dd209e4160809f00b608d4a7380e88003176c337801d16de1eb43d78b39173a3204374868505aa189c13c853717a2027c00091cc8023176cba7400f86aa006415a4005800e1984006838307024364004801506aa000c00280070cc200341c183810cba4364004834f06aa000c0db948b058e0ab43c9852902e20fe4211851502b60044007966508ca2d441c6843e802357b4ab580b90822) (q (ReplayFast.packedGroup 2 0x17dc22b93a0800b00341a185db000a19bc3d687a50ec2467c5228bb72e2e300a002c5db001a0d0c33787ad0f4a1d848b68a4524662e3433787a5233e093c0a3833505ea26945d74003801a0d3c1aa83430006176c0028b9517b2093c2fa93d10f4a467c19a861d0c464c32002c00d06860d541a78003000a) (ReplayFast.packedGroup 1 0x13001600341bd800d06aa0d0c1a7800113ee16040018005056a001c28b8ae50bae5c9c337400786aa0ad41a7834315e6175c57e866f05ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33748 : (runProg 6 (evenMask 217) (s33748,get4 s33748 0) p33748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h77 h78 h90 h91 h96 h103 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s33748 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4026 u78 78),Z7413,(R u1 Z4 1)⟩,⟨(R u90 Z901 90),(R Z4868 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1863 68),(R (R Z5538 u103 103) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z6654,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4214,(R Z7554 u47 47),(R u68 Z171 68)⟩,⟨Z1108,Z4996,Z1108,Z1108⟩,⟨(R u121 Z2121 121),(R Z5779 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z6825 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z387,(R Z4534 u103 103),(R (R Z7724 u47 47) u92 92),Z387⟩,⟨(R u121 Z1280 121),(R Z5150 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6129,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3585,(R Z6986 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4758 u78 78),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5299 u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3800,(R Z7159 u46 46),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4084,(R Z7435 u92 92),(R u65 Z27 65)⟩,⟨(R Z967 u91 91),(R (R Z4890 u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),(R Z5566 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6702 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z243,(R (R Z4327 u91 91) u103 103),Z7592,Z243⟩,⟨Z1132,(R Z5025 u120 120),Z1132,Z1132⟩,⟨Z2177,(R (R Z5842 u112 112) u127 127),Z2177,Z2177⟩,⟨Z3384,(R Z6853 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u90 Z476 90),(R Z4606 u120 120),(R Z7772 u46 46),(R u90 Z476 90)⟩,⟨Z1366,(R Z5186 u127 127),Z1366,Z1366⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6202,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3635,(R Z7024 u47 47),Z3635,Z3635⟩⟩,⟨⟨(R u77 Z733 77),(R Z4778 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1735,(R Z5444 u91 91),Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R Z6496 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3866,(R Z7211 u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4122,(R Z7458 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4920 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,(R Z5671 u127 127),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6742,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z302,Z4376,Z7643,Z302⟩,⟨Z1167,Z5063,Z1167,Z1167⟩,⟨Z2221,Z5989,Z2221,Z2221⟩,⟨Z3451,(R Z6881 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R Z543 u91 91),Z4673,Z7803,(R Z543 u91 91)⟩,⟨Z1495,Z5227,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6318,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3707,Z7077,Z3707,Z3707⟩⟩,⟨⟨Z758,(R Z4816 u78 78),Z758,Z758⟩,⟨Z1770,(R (R Z5472 u91 91) u127 127),Z1770,Z1770⟩,⟨(R u117 Z2743 117),Z6541,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨(R Z3959 u120 120),(R Z7243 u92 92),(R Z3959 u120 120),(R Z3959 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4167,Z7481,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z4959 u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2050,(R Z5720 u103 103),Z2050,Z2050⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6787,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4418 u127 127),(R Z7685 u47 47),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R (R Z5101 u91 91) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2247,(R Z6058 u92 92),Z2247,Z2247⟩,⟨Z3501,Z6938,Z3501,Z3501⟩⟩,⟨⟨(R u68 Z581 68),(R Z4737 u78 78),(R Z7846 u47 47),(R u68 Z581 68)⟩,⟨Z1568,(R (R Z5264 u103 103) u120 120),Z1568,Z1568⟩,⟨(R Z2610 u122 122),(R Z6386 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3756,(R Z7122 u92 92),Z3756,Z3756⟩⟩,⟨⟨Z811,(R (R Z4848 u78 78) u127 127),Z811,Z811⟩,⟨(R u4 Z1827 4),(R (R Z5499 u91 91) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R Z6592 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4004 u78 78),Z7278,(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4032 u78 78),(R Z7419 u46 46),(R u1 Z10 1)⟩,⟨Z913,(R (R Z4872 u78 78) u120 120),Z913,Z913⟩,⟨(R u53 Z1879 53),Z5545,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z6661 u47 47),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z175,Z4232,Z7568,Z175⟩,⟨Z1116,(R Z5003 u103 103),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R Z5796 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z6833 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4549 u103 103) u127 127),(R Z7737 u46 46),(R u65 Z421 65)⟩,⟨(R u90 Z1331 90),Z5159,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2322,Z6146,Z2322,Z2322⟩,⟨Z3591,Z6995,Z3591,Z3591⟩⟩,⟨⟨Z669,(R Z4762 u78 78),Z669,Z669⟩,⟨Z1659,(R (R Z5309 u120 120) u127 127),Z1659,Z1659⟩,⟨Z2672,Z6458,Z2672,Z2672⟩,⟨Z3823,(R Z7168 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4096 u112 112),(R (R Z7441 u47 47) u92 92),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z5572,Z1962,Z1962⟩,⟨(R (R u57 Z2929 57) u61 61),Z6719,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z251,(R (R Z4342 u91 91) u112 112),Z7599,Z251⟩,⟨Z1139,(R Z5035 u127 127),Z1139,Z1139⟩,⟨(R Z2186 u122 122),(R Z5856 u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3412,Z6861,Z3412,Z3412⟩⟩,⟨⟨Z499,Z4629,Z7782,Z499⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5211 u91 91) u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6218 u46 46),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3644,(R Z7032 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z737,(R (R Z4801 u78 78) u91 91),Z737,Z737⟩,⟨Z1744,(R (R Z5450 u91 91) u120 120),Z1744,Z1744⟩,⟨(R u53 Z2728 53),(R Z6510 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3875,Z7218,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4133,(R Z7464 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1018 u92 92),Z4928,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2001 u47 47),(R Z5679 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3010 57),Z6750,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z315,Z4384,(R Z7649 u47 47),Z315⟩,⟨Z1177,(R Z5069 u120 120),Z1177,Z1177⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨Z3469,(R Z6898 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z548 4),(R Z4690 u127 127),(R (R Z7812 u46 46) u47 47),(R u4 Z548 4)⟩,⟨(R u62 Z1510 62),(R Z5231 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3718,Z7087,Z3718,Z3718⟩⟩,⟨⟨Z767,(R Z4820 u78 78),Z767,Z767⟩,⟨Z1789,(R (R Z5477 u91 91) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z6553 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3977 u78 78),Z7251,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4171,(R Z7490 u92 92),(R u4 Z158 4)⟩,⟨Z1070,(R Z4968 u103 103),Z1070,Z1070⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z5737 u103 103) u112 112) u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6798,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4472 u103 103),(R (R Z7693 u46 46) u92 92),(R u4 Z353 4)⟩,⟨Z1211,Z5106,Z1211,Z1211⟩,⟨(R Z2265 u60 60),Z6074,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3531,(R Z6943 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R Z595 u92 92),(R Z4742 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1572,(R Z5270 u112 112),Z1572,Z1572⟩,⟨Z2634,(R Z6406 u92 92),Z2634,Z2634⟩,⟨Z3762,Z7128,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z5522,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),Z6610,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4009 u78 78),(R Z7283 u46 46),(R Z4009 u78 78),(R Z4009 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4045 u78 78) u127 127),Z7425,(R u1 Z15 1)⟩,⟨Z938,(R Z4878 u78 78),Z938,Z938⟩,⟨(R u117 Z1907 117),(R Z5552 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z6674 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4249 u127 127),Z7576,(R u65 Z207 65)⟩,⟨Z1121,(R (R Z5011 u103 103) u127 127),Z1121,Z1121⟩,⟨(R Z2159 u46 46),(R Z5803 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3357,Z6842,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4564 u112 112),(R Z7755 u46 46),(R u65 Z428 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5168 u120 120),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u77 Z2330 77),(R Z6160 u47 47),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3596,Z7003,Z3596,Z3596⟩⟩,⟨⟨Z710,(R (R Z4769 u78 78) u91 91),Z710,Z710⟩,⟨(R u65 Z1698 65),(R Z5422 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u60 60),Z6474,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3829,(R Z7191 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,Z4103,(R Z7449 u46 46),Z35⟩,⟨(R u4 Z982 4),Z4909,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1967,(R Z5580 u127 127),Z1967,Z1967⟩,⟨(R u121 Z2938 121),(R Z6727 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z270,(R (R Z4354 u91 91) u120 120),(R Z7620 u47 47),Z270⟩,⟨Z1152,Z5042,Z1152,Z1152⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨Z3418,Z6869,Z3418,Z3418⟩⟩,⟨⟨Z512,(R Z4650 u112 112),(R Z7787 u46 46),Z512⟩,⟨(R (R Z1470 u13 13) u61 61),(R (R Z5215 u91 91) u112 112),(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6226,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3672,Z7043,Z3672,Z3672⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4805 u78 78) u91 91),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1752,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1752,Z1752⟩,⟨(R u53 Z2735 53),(R (R Z6522 u47 47) u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3879,(R Z7223 u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4143,Z7469,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),Z4932,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2032,(R (R Z5692 u112 112) u127 127),Z2032,Z2032⟩,⟨(R u57 Z3014 57),Z6758,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4398,Z7665,(R Z330 u103 103)⟩,⟨Z1181,(R (R Z5091 u91 91) u103 103),Z1181,Z1181⟩,⟨Z2236,(R Z6018 u47 47),Z2236,Z2236⟩,⟨Z3475,Z6910,Z3475,Z3475⟩⟩,⟨⟨(R u4 Z557 4),(R Z4705 u127 127),(R Z7833 u46 46),(R u4 Z557 4)⟩,⟨(R u96 Z1528 96),Z5249,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2582,(R Z6340 u47 47),Z2582,Z2582⟩,⟨Z3729,Z7101,Z3729,Z3729⟩⟩,⟨⟨Z780,(R (R Z4838 u78 78) u103 103),Z780,Z780⟩,⟨(R Z1813 u103 103),(R (R Z5487 u91 91) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2752 117),Z6561,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3982 u78 78),Z7259,(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4186 u127 127),(R (R Z7518 u46 46) u92 92),(R u68 Z163 68)⟩,⟨Z1088,(R Z4972 u112 112),Z1088,Z1088⟩,⟨Z2083,(R (R (R Z5749 u103 103) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6808,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4498 u120 120),(R (R Z7701 u46 46) u92 92),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R Z5111 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u124 Z2271 124),(R Z6088 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3546,(R Z6967 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u77 Z640 77),(R Z4746 u78 78),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u96 Z1582 96),(R Z5278 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2646,Z6414,Z2646,Z2646⟩,⟨Z3780,Z7135,Z3780,Z3780⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1848 68),Z5527,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R Z6620 u47 47),Z2806,Z2806⟩,⟨(R Z4013 u78 78),(R Z7290 u47 47),(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R Z7430 u46 46),(R u65 Z22 65)⟩,⟨Z950,(R (R Z4884 u78 78) u112 112),Z950,Z950⟩,⟨Z1928,(R Z5559 u112 112),Z1928,Z1928⟩,⟨(R u57 Z2916 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4314 u91 91),(R (R Z7584 u46 46) u92 92),(R u65 Z214 65)⟩,⟨Z1126,(R Z5017 u120 120),Z1126,Z1126⟩,⟨Z2169,(R Z5824 u120 120),Z2169,Z2169⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨(R Z461 u26 26),(R Z4586 u127 127),(R (R Z7763 u46 46) u47 47),(R Z461 u26 26)⟩,⟨Z1349,(R (R Z5177 u112 112) u127 127),Z1349,Z1349⟩,⟨Z2342,(R Z6190 u92 92),Z2342,Z2342⟩,⟨Z3613,(R Z7013 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4774 u78 78),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨Z1723,(R Z5426 u91 91),Z1723,Z1723⟩,⟨(R u124 Z2706 124),(R Z6484 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3835,Z7197,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4108 u120 120),Z7454,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4914 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,(R (R Z5662 u103 103) u127 127),Z1972,Z1972⟩,⟨(R u121 Z2942 121),Z6736,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4366 u91 91) u127 127),(R Z7637 u92 92),(R Z279 u78 78)⟩,⟨Z1160,(R (R Z5053 u120 120) u127 127),Z1160,Z1160⟩,⟨Z2216,Z5974,Z2216,Z2216⟩,⟨Z3425,(R Z6874 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z518,(R (R Z4659 u112 112) u120 120),(R Z7792 u46 46),Z518⟩,⟨(R u77 Z1476 77),(R (R Z5221 u91 91) u127 127),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6306 u92 92),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3683,Z7070,Z3683,Z3683⟩⟩,⟨⟨(R u77 Z747 77),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1762,(R Z5465 u91 91),Z1762,Z1762⟩,⟨(R u117 Z2739 117),Z6534,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3883,(R Z7234 u46 46),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4158,(R Z7475 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R (R Z4955 u91 91) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2041,(R (R Z5713 u103 103) u120 120),Z2041,Z2041⟩,⟨(R u121 Z3039 121),Z6781,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4406 u120 120),Z7676,(R u4 Z339 4)⟩,⟨Z1192,(R (R Z5095 u91 91) u112 112),Z1192,Z1192⟩,⟨Z2240,Z6042,Z2240,Z2240⟩,⟨Z3493,Z6933,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4720 u120 120) u127 127),(R Z7838 u46 46),(R u4 Z564 4)⟩,⟨Z1564,(R Z5258 u103 103),Z1564,Z1564⟩,⟨Z2602,(R Z6358 u92 92),Z2602,Z2602⟩,⟨Z3735,Z7112,Z3735,Z3735⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4842 u78 78) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1817 u103 103),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2756 53),Z6578,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R (R Z3990 u78 78) u91 91),(R Z7268 u46 46),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4198,Z7541,(R u68 Z167 68)⟩,⟨Z1100,(R Z4978 u127 127),Z1100,Z1100⟩,⟨(R u121 Z2112 121),(R Z5768 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6820,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4520 u103 103),(R (R Z7719 u46 46) u92 92),(R u68 Z377 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5142 u103 103),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u124 Z2282 124),Z6110,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3575,Z6976,Z3575,Z3575⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4753 u78 78) u91 91),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u96 Z1635 96),(R Z5292 u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩,⟨Z3793,Z7143,Z3793,Z3793⟩⟩,⟨⟨(R u90 Z892 90),(R Z4862 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u68 Z1857 68),(R Z5533 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),(R Z6638 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R (R Z4022 u78 78) u112 112),Z7405,(R (R Z4022 u78 78) u112 112),(R (R Z4022 u78 78) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u78 78),Z7414,(R u1 Z5 1)⟩,⟨Z903,(R (R Z4869 u78 78) u112 112),Z903,Z903⟩,⟨(R u68 Z1864 68),(R (R Z5541 u103 103) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R Z6657 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4216,(R (R Z7561 u46 46) u47 47),(R u68 Z172 68)⟩,⟨Z1113,(R Z4998 u120 120),Z1113,Z1113⟩,⟨(R u121 Z2123 121),(R (R Z5785 u120 120) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3331,(R Z6826 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4538 u103 103) u120 120),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u1 Z389 1)⟩,⟨(R u90 Z1319 90),Z5151,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),Z6130,(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z3586,(R (R Z6988 u46 46) u92 92),Z3586,Z3586⟩⟩,⟨⟨Z663,(R Z4759 u78 78),Z663,Z663⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5302 u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2667,(R Z6450 u92 92),Z2667,Z2667⟩,⟨Z3801,(R Z7160 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4085,(R Z7438 u92 92),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),(R (R Z4893 u78 78) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1951,(R Z5567 u112 112),Z1951,Z1951⟩,⟨(R u57 Z2922 57),(R Z6704 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z248,(R (R Z4328 u91 91) u103 103),(R Z7593 u46 46),Z248⟩,⟨Z1134,(R Z5028 u127 127),Z1134,Z1134⟩,⟨Z2180,(R (R Z5846 u112 112) u127 127),Z2180,Z2180⟩,⟨Z3385,Z6854,Z3385,Z3385⟩⟩,⟨⟨(R u90 Z482 90),(R Z4608 u120 120),(R Z7773 u47 47),(R u90 Z482 90)⟩,⟨Z1367,(R (R Z5189 u120 120) u127 127),Z1367,Z1367⟩,⟨(R (R Z2399 u78 78) u126 126),Z6206,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3639,(R Z7027 u46 46),Z3639,Z3639⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4780 u78 78) u120 120),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1736,(R Z5445 u91 91),Z1736,Z1736⟩,⟨(R u53 Z2724 53),(R Z6498 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3868,(R Z7212 u47 47),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4124,Z7459,Z88⟩,⟨(R u68 Z1008 68),(R Z4922 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1978,Z5672,Z1978,Z1978⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6744 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z303,(R Z4379 u103 103),Z7646,Z303⟩,⟨Z1172,Z5065,Z1172,Z1172⟩,⟨Z2222,Z5990,Z2222,Z2222⟩,⟨Z3456,Z6891,Z3456,Z3456⟩⟩,⟨⟨(R Z544 u91 91),(R Z4678 u120 120),(R Z7804 u46 46),(R Z544 u91 91)⟩,⟨Z1500,(R Z5228 u112 112),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3710,(R Z7078 u46 46),Z3710,Z3710⟩⟩,⟨⟨Z759,(R Z4817 u78 78),Z759,Z759⟩,⟨Z1779,(R (R Z5474 u91 91) u112 112),Z1779,Z1779⟩,⟨(R u117 Z2744 117),Z6545,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R Z3973 u78 78),(R (R Z7244 u46 46) u92 92),(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4168,(R (R Z7483 u46 46) u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z4960 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2053,(R (R Z5721 u103 103) u120 120),Z2053,Z2053⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z6789 u46 46),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4419 u127 127),(R Z7688 u92 92),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),Z5103,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2249,Z6061,Z2249,Z2249⟩,⟨Z3503,Z6940,Z3503,Z3503⟩⟩,⟨⟨(R u68 Z583 68),(R Z4739 u78 78),(R (R Z7849 u46 46) u47 47),(R u68 Z583 68)⟩,⟨Z1569,(R (R Z5267 u103 103) u127 127),Z1569,Z1569⟩,⟨(R Z2611 u122 122),(R Z6390 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3758,(R Z7123 u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4849 u78 78) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R (R Z5502 u91 91) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6594,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨(R (R Z4005 u78 78) u103 103),(R Z7279 u46 46),(R (R Z4005 u78 78) u103 103),(R (R Z4005 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4034 u78 78) u120 120),Z7421,(R u1 Z11 1)⟩,⟨Z917,(R (R Z4875 u78 78) u127 127),Z917,Z917⟩,⟨(R u53 Z1885 53),Z5546,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2866,(R Z6662 u47 47),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z176 1),Z4233,Z7569,(R u1 Z176 1)⟩,⟨Z1117,(R (R Z5005 u103 103) u112 112),Z1117,Z1117⟩,⟨Z2136,(R Z5797 u112 112),Z2136,Z2136⟩,⟨Z3352,(R Z6834 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4550 u103 103) u127 127),(R Z7738 u47 47),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z5161 u120 120),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u77 Z2325 77),Z6150,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3593,Z6996,Z3593,Z3593⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4763 u78 78),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5419 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,Z6462,Z2673,Z2673⟩,⟨Z3826,(R Z7170 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4097,(R Z7442 u92 92),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4904,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R Z5573 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2935 121),Z6722,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z254,(R (R Z4344 u91 91) u112 112),(R Z7601 u46 46),Z254⟩,⟨Z1146,(R Z5036 u112 112),Z1146,Z1146⟩,⟨(R Z2187 u122 122),(R (R Z5859 u120 120) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3413,Z6863,Z3413,Z3413⟩⟩,⟨⟨Z500,(R Z4634 u120 120),(R Z7783 u46 46),Z500⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5212 u91 91),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6220 u46 46),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3649,(R Z7034 u47 47),Z3649,Z3649⟩⟩,⟨⟨Z738,(R (R (R Z4802 u78 78) u91 91) u103 103),Z738,Z738⟩,⟨Z1746,(R (R Z5453 u91 91) u127 127),Z1746,Z1746⟩,⟨(R u53 Z2729 53),(R Z6514 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3876,Z7220,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4134,(R Z7465 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4929,Z1023,Z1023⟩,⟨(R Z2002 u47 47),(R Z5683 u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3011 57),Z6751,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z321,Z4388,(R Z7656 u46 46),Z321⟩,⟨Z1178,(R Z5072 u127 127),Z1178,Z1178⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨Z3470,Z6904,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z551 4),(R Z4692 u127 127),(R Z7820 u47 47),(R u4 Z551 4)⟩,⟨(R u62 Z1520 62),(R Z5234 u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2560,(R Z6334 u46 46),Z2560,Z2560⟩,⟨Z3719,Z7089,Z3719,Z3719⟩⟩,⟨⟨Z771,(R Z4821 u78 78),Z771,Z771⟩,⟨Z1793,(R (R Z5480 u91 91) u127 127),Z1793,Z1793⟩,⟨(R u117 Z2749 117),(R Z6554 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z3979 u78 78),Z7252,(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4174 u120 120),(R Z7508 u46 46),(R u68 Z160 68)⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5739 u103 103) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6799,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R (R Z7694 u47 47) u92 92),(R u68 Z361 68)⟩,⟨(R u96 Z1213 96),(R Z5108 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2266 u60 60),Z6078,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3534,Z6961,Z3534,Z3534⟩⟩,⟨⟨(R u77 Z637 77),(R Z4743 u78 78),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1573,Z5271,Z1573,Z1573⟩,⟨Z2635,Z6409,Z2635,Z2635⟩,⟨Z3763,Z7131,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4853 u78 78) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z5523,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),(R Z6614 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4010 u78 78),(R Z7284 u47 47),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4046 u78 78) u127 127),Z7427,(R u1 Z18 1)⟩,⟨Z940,(R (R Z4879 u78 78) u120 120),Z940,Z940⟩,⟨(R u117 Z1914 117),Z5554,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),(R Z6678 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4250 u127 127),(R Z7578 u92 92),(R u65 Z208 65)⟩,⟨Z1123,Z5013,Z1123,Z1123⟩,⟨Z2163,(R (R Z5813 u120 120) u127 127),Z2163,Z2163⟩,⟨Z3359,(R Z6844 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4566,(R Z7756 u47 47),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z5172 u112 112),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2332,Z6162,Z2332,Z2332⟩,⟨Z3599,(R Z7005 u46 46),Z3599,Z3599⟩⟩,⟨⟨Z711,(R Z4770 u78 78),Z711,Z711⟩,⟨(R u65 Z1700 65),(R Z5423 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2694 124),(R Z6478 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3830,Z7192,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4104,(R Z7450 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4910 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1968,(R (R Z5583 u120 120) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2939 121),(R Z6728 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4355 u91 91) u120 120),(R (R Z7627 u46 46) u47 47),(R Z275 u78 78)⟩,⟨Z1154,(R Z5043 u120 120),Z1154,Z1154⟩,⟨(R Z2210 u47 47),Z5958,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3420,(R Z6870 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z514,(R Z4653 u112 112),(R Z7788 u47 47),Z514⟩,⟨(R (R Z1471 u13 13) u61 61),(R Z5216 u91 91),(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨Z2472,Z6294,Z2472,Z2472⟩,⟨Z3675,Z7047,Z3675,Z3675⟩⟩,⟨⟨(R u77 Z744 77),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1755,(R (R Z5458 u91 91) u103 103),Z1755,Z1755⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6524 u47 47) u92 92),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3880,(R Z7224 u47 47),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4148 u103 103),(R Z7470 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4933 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,(R Z5698 u120 120),Z2033,Z2033⟩,⟨(R u57 Z3015 57),Z6759,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z333 u103 103),Z4400,Z7667,(R Z333 u103 103)⟩,⟨Z1182,(R Z5092 u91 91),Z1182,Z1182⟩,⟨Z2237,(R Z6020 u47 47),Z2237,Z2237⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z560 4),(R Z4708 u127 127),(R Z7834 u47 47),(R u4 Z560 4)⟩,⟨(R u90 Z1531 90),(R Z5251 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2585,Z6342,Z2585,Z2585⟩,⟨Z3730,(R Z7107 u92 92),Z3730,Z3730⟩⟩,⟨⟨(R Z781 u32 32),(R Z4839 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1814 u103 103),(R (R Z5488 u91 91) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,Z6562,Z2753,Z2753⟩,⟨(R Z3983 u78 78),(R Z7261 u46 46),(R Z3983 u78 78),(R Z3983 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4187 u127 127),Z7533,(R u68 Z164 68)⟩,⟨Z1090,Z4973,Z1090,Z1090⟩,⟨(R u57 Z2086 57),(R Z5757 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R Z3184 u46 46) 62) u64 64),Z6813,(R (R u62 (R Z3184 u46 46) 62) u64 64),(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4499 u120 120),(R (R Z7702 u47 47) u92 92),(R u68 Z371 68)⟩,⟨(R Z1231 u120 120),(R Z5114 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2272,(R Z6090 u47 47),Z2272,Z2272⟩,⟨Z3547,(R Z6968 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4747 u78 78) u120 120),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u96 Z1587 96),(R Z5285 u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2648,Z6418,Z2648,Z2648⟩,⟨Z3786,Z7139,Z3786,Z3786⟩⟩,⟨⟨Z887,(R Z4859 u78 78),Z887,Z887⟩,⟨(R u68 Z1851 68),(R Z5528 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z6622,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4015 u78 78),Z7399,(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4063 u91 91),(R Z7431 u47 47),(R u65 Z23 65)⟩,⟨Z956,(R (R (R Z4885 u78 78) u112 112) u120 120),Z956,Z956⟩,⟨Z1937,Z5561,Z1937,Z1937⟩,⟨(R u57 Z2917 57),(R (R Z6692 u46 46) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4316 u91 91),(R Z7586 u92 92),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1127,(R Z5020 u127 127),Z1127,Z1127⟩,⟨Z2171,(R (R Z5834 u120 120) u127 127),Z2171,Z2171⟩,⟨Z3376,Z6850,Z3376,Z3376⟩⟩,⟨⟨Z462,(R Z4594 u112 112),(R Z7764 u46 46),Z462⟩,⟨Z1353,(R Z5179 u120 120),Z1353,Z1353⟩,⟨Z2379,Z6193,Z2379,Z2379⟩,⟨Z3620,(R Z7018 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z4775 u78 78),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨Z1726,(R (R Z5427 u91 91) u120 120),Z1726,Z1726⟩,⟨(R u124 Z2707 124),Z6486,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3837,(R Z7198 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4117 u127 127),Z7455,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4915,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,Z5666,Z1973,Z1973⟩,⟨(R u121 Z2943 121),(R Z6737 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4367 u91 91) u127 127),(R (R Z7639 u46 46) u92 92),(R Z280 u78 78)⟩,⟨Z1161,(R Z5058 u91 91),Z1161,Z1161⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨Z3427,(R Z6875 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z526,(R (R Z4660 u112 112) u120 120),(R Z7794 u47 47),Z526⟩,⟨(R u77 Z1479 77),Z5223,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6309,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3684,(R Z7071 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z749,(R (R (R Z4812 u78 78) u91 91) u127 127),Z749,Z749⟩,⟨Z1763,(R (R Z5466 u91 91) u112 112),Z1763,Z1763⟩,⟨(R u117 Z2740 117),Z6537,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3884,(R Z7235 u47 47),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4162 u112 112),(R Z7476 u47 47),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),(R Z4956 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2044,(R (R Z5716 u103 103) u127 127),Z2044,Z2044⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6782 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4407 u120 120),(R Z7678 u46 46),(R u4 Z340 4)⟩,⟨Z1195,(R Z5096 u91 91),Z1195,Z1195⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z566 4),(R Z4733 u78 78),(R Z7840 u47 47),(R u4 Z566 4)⟩,⟨Z1565,(R (R Z5261 u103 103) u112 112),Z1565,Z1565⟩,⟨Z2605,Z6361,Z2605,Z2605⟩,⟨Z3738,(R Z7114 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u96 Z790 96),(R Z4843 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1818,(R Z5494 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2757 53),Z6582,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7269 u47 47),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4200,(R Z7542 u46 46),(R u68 Z168 68)⟩,⟨Z1101,(R Z4991 u103 103),Z1101,Z1101⟩,⟨(R u121 Z2115 121),(R (R Z5770 u112 112) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6821,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4528 u103 103) u112 112),(R (R Z7720 u47 47) u92 92),(R u68 Z378 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5143 u103 103),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u124 Z2284 124),Z6114,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3581,Z6977,Z3581,Z3581⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4754 u78 78),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5293 u112 112),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2661,(R Z6434 u46 46),Z2661,Z2661⟩,⟨Z3794,Z7146,Z3794,Z3794⟩⟩,⟨⟨(R u90 Z895 90),(R Z4863 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1859 68),(R (R Z5535 u103 103) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z6642 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4023 u78 78) u112 112),(R Z7407 u46 46),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4028 u78 78),Z7417,(R u1 Z8 1)⟩,⟨(R u90 Z905 90),(R Z4870 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z6658 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4218,(R Z7562 u46 46),(R u68 Z173 68)⟩,⟨Z1114,(R Z5001 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5789 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,(R Z6829 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4539 u103 103) u120 120),(R (R Z7728 u46 46) u92 92),(R u65 Z415 65)⟩,⟨(R u90 Z1320 90),(R Z5153 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),Z6138,(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z3587,(R (R Z6989 u47 47) u92 92),Z3587,Z3587⟩⟩,⟨⟨Z664,(R Z4760 u78 78),Z664,Z664⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5303 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2669,Z6453,Z2669,Z2669⟩,⟨Z3803,(R Z7164 u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4087,(R Z7439 u92 92),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z4894 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1959,(R (R Z5568 u112 112) u120 120),Z1959,Z1959⟩,⟨(R u57 Z2926 57),Z6713,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z249,(R Z4330 u91 91),(R Z7594 u47 47),Z249⟩,⟨Z1135,Z5030,Z1135,Z1135⟩,⟨(R Z2183 u122 122),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩,⟨⟨(R Z488 u78 78),(R Z4618 u127 127),(R Z7778 u46 46),(R Z488 u78 78)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5208 u91 91),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6210,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3641,(R Z7028 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R u77 Z735 77),(R (R Z4783 u78 78) u127 127),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1738,(R (R Z5447 u91 91) u112 112),Z1738,Z1738⟩,⟨(R u53 Z2725 53),(R Z6502 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3873,(R Z7216 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4129 u91 91),Z7461,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4923,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,Z5674,Z1984,Z1984⟩,⟨(R u57 Z2954 57),(R Z6745 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z304,(R Z4380 u103 103),Z7647,Z304⟩,⟨Z1174,(R Z5066 u112 112),Z1174,Z1174⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨Z3465,Z6895,Z3465,Z3465⟩⟩,⟨⟨(R Z545 u91 91),(R Z4679 u120 120),Z7806,(R Z545 u91 91)⟩,⟨Z1508,Z5229,Z1508,Z1508⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3713,(R Z7079 u47 47),Z3713,Z3713⟩⟩,⟨⟨Z760,(R Z4818 u78 78),Z760,Z760⟩,⟨Z1782,(R Z5475 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2745 117),Z6549,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3975 u78 78),(R (R Z7245 u47 47) u92 92),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4169,(R Z7484 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z4962 u91 91) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5724 u103 103) u127 127),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6790 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4420 u127 127),(R Z7691 u92 92),(R u4 Z351 4)⟩,⟨Z1209,(R Z5104 u103 103),Z1209,Z1209⟩,⟨(R Z2263 u60 60),Z6066,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3505,Z6941,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4740 u78 78) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1570,Z5268,Z1570,Z1570⟩,⟨Z2613,Z6394,Z2613,Z2613⟩,⟨Z3759,(R (R Z7125 u47 47) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4850 u78 78) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6602,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨(R (R Z4007 u78 78) u103 103),(R Z7280 u47 47),(R (R Z4007 u78 78) u103 103),(R (R Z4007 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4035 u78 78) u120 120),(R Z7423 u92 92),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4876 u78 78) u112 112),Z922,Z922⟩,⟨(R u117 Z1903 117),(R Z5547 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R Z6664 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),(R Z4238 u120 120),(R Z7574 u46 46),(R u65 Z202 65)⟩,⟨Z1118,(R Z5006 u103 103),Z1118,Z1118⟩,⟨Z2151,(R (R Z5798 u112 112) u120 120),Z2151,Z2151⟩,⟨Z3353,(R (R Z6836 u47 47) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4551 u103 103) u127 127),(R Z7744 u46 46),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z5165 u112 112),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2326,(R Z6154 u46 46),Z2326,Z2326⟩,⟨Z3594,(R Z6997 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4764 u78 78) u120 120),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5420 u91 91) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2690 u60 60),Z6466,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3827,Z7189,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4100,Z7444,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z4906 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,(R Z5576 u127 127),Z1964,Z1964⟩,⟨(R u121 Z2936 121),Z6725,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z257,(R Z4346 u91 91),(R Z7602 u47 47),Z257⟩,⟨Z1150,(R (R Z5038 u112 112) u120 120),Z1150,Z1150⟩,⟨(R Z2188 u122 122),(R (R Z5865 u120 120) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3415,Z6864,Z3415,Z3415⟩⟩,⟨⟨Z503,(R Z4636 u120 120),(R Z7784 u47 47),Z503⟩,⟨Z1447,(R Z5213 u91 91),Z1447,Z1447⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6222 u47 47),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3651,Z7038,Z3651,Z3651⟩⟩,⟨⟨Z740,(R (R Z4803 u78 78) u91 91),Z740,Z740⟩,⟨Z1749,(R (R Z5455 u91 91) u103 103),Z1749,Z1749⟩,⟨(R u53 Z2731 53),(R (R Z6518 u46 46) u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3877,Z7221,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4136,Z7466,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4930 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2003 u47 47),(R Z5688 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3012 57),Z6754,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z328,(R Z4394 u112 112),(R Z7657 u47 47),Z328⟩,⟨Z1179,(R Z5088 u91 91),Z1179,Z1179⟩,⟨Z2232,Z6010,Z2232,Z2232⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z554 4),(R Z4693 u120 120),(R Z7824 u47 47),(R u4 Z554 4)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5247 u103 103),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2576,(R Z6336 u46 46),Z2576,Z2576⟩,⟨Z3726,(R Z7091 u46 46),Z3726,Z3726⟩⟩,⟨⟨Z773,(R (R Z4822 u78 78) u120 120),Z773,Z773⟩,⟨Z1799,(R Z5482 u91 91),Z1799,Z1799⟩,⟨(R u117 Z2750 117),(R Z6557 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z3980 u78 78),(R Z7253 u46 46),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4175 u120 120),Z7510,(R u68 Z161 68)⟩,⟨Z1079,Z4970,Z1079,Z1079⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5743 u103 103) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6800,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4490,(R Z7695 u92 92),(R u68 Z365 68)⟩,⟨(R u96 Z1216 96),Z5109,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2267 u60 60),Z6082,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3540,Z6965,Z3540,Z3540⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4744 u78 78) u112 112),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1576 u32 32),(R Z5273 u120 120),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2639,Z6410,Z2639,Z2639⟩,⟨Z3776,(R Z7133 u46 46),Z3776,Z3776⟩⟩,⟨⟨Z859,(R (R Z4854 u78 78) u103 103),Z859,Z859⟩,⟨(R u4 Z1837 4),(R Z5525 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2789 117),(R Z6616 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4011 u78 78),(R (R Z7287 u46 46) u47 47),(R Z4011 u78 78),(R Z4011 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4047 u78 78) u127 127),Z7428,(R u65 Z20 65)⟩,⟨Z941,(R (R Z4882 u78 78) u127 127),Z941,Z941⟩,⟨(R u117 Z1917 117),(R Z5555 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2885 u64 64),(R Z6680 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4251 u127 127),(R Z7579 u92 92),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1124,(R Z5014 u112 112),Z1124,Z1124⟩,⟨Z2164,(R (R Z5819 u112 112) u120 120),Z2164,Z2164⟩,⟨Z3372,(R Z6845 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4569,(R Z7759 u46 46),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1346,(R Z5173 u112 112),Z1346,Z1346⟩,⟨(R u77 Z2334 77),Z6174,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3603,(R Z7006 u47 47),Z3603,Z3603⟩⟩,⟨⟨Z713,(R Z4772 u78 78),Z713,Z713⟩,⟨Z1706,(R (R Z5424 u91 91) u112 112),Z1706,Z1706⟩,⟨(R u124 Z2700 124),(R Z6480 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3831,Z7193,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4105 u120 120),Z7451,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z4911,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,(R Z5654 u103 103),Z1970,Z1970⟩,⟨(R u121 Z2940 121),Z6734,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4356 u91 91) u120 120),(R Z7633 u92 92),(R Z276 u78 78)⟩,⟨Z1155,(R Z5046 u127 127),Z1155,Z1155⟩,⟨(R Z2212 u47 47),Z5962,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3422,(R Z6871 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z515,(R (R Z4657 u112 112) u120 120),Z7789,Z515⟩,⟨(R (R Z1472 u13 13) u61 61),(R Z5217 u91 91),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3680,(R Z7049 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4807 u78 78) u91 91),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1760,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1760,Z1760⟩,⟨(R u117 Z2737 117),(R Z6526 u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3881,Z7225,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4150,(R Z7471 u47 47),(R u4 Z143 4)⟩,⟨(R u53 Z1039 53),(R Z4936 u127 127),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2036,(R (R Z5704 u120 120) u127 127),Z2036,Z2036⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6760 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z334,Z4401,(R Z7674 u46 46),Z334⟩,⟨Z1186,(R Z5093 u91 91),Z1186,Z1186⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨Z3489,(R Z6913 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4718 u120 120) u127 127),Z7835,(R u4 Z561 4)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5252,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2598,Z6350,Z2598,Z2598⟩,⟨Z3732,Z7108,Z3732,Z3732⟩⟩,⟨⟨(R Z782 u32 32),(R Z4840 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1815,(R (R Z5489 u91 91) u112 112),Z1815,Z1815⟩,⟨(R u53 Z2754 53),Z6570,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R Z3984 u78 78),(R Z7262 u47 47),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4194 u91 91),(R Z7535 u46 46),(R u68 Z165 68)⟩,⟨Z1098,Z4974,Z1098,Z1098⟩,⟨(R u57 Z2089 57),(R Z5764 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6818 u92 92),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4510 u127 127),(R Z7706 u92 92),(R u68 Z372 68)⟩,⟨Z1235,Z5128,Z1235,Z1235⟩,⟨(R u124 Z2276 124),(R Z6092 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3548,Z6972,Z3548,Z3548⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4750 u78 78) u127 127),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1593,Z5286,Z1593,Z1593⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3787,(R Z7141 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R Z888 u26 26),(R Z4860 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1853 68),(R Z5531 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z6630,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R Z4016 u78 78),Z7402,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,Z7432,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),(R Z5562 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2918 57),(R Z6694 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4322 u91 91),Z7588,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1128,Z5021,Z1128,Z1128⟩,⟨Z2173,(R Z5838 u112 112),Z2173,Z2173⟩,⟨Z3378,Z6851,Z3378,Z3378⟩⟩,⟨⟨(R Z464 u26 26),(R Z4596 u112 112),(R Z7766 u47 47),(R Z464 u26 26)⟩,⟨Z1358,(R Z5182 u127 127),Z1358,Z1358⟩,⟨(R (R Z2396 u78 78) u112 112),Z6194,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3632,(R Z7019 u47 47),Z3632,Z3632⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z4776 u78 78),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨Z1729,(R (R Z5430 u91 91) u127 127),Z1729,Z1729⟩,⟨(R Z2715 u120 120),(R Z6493 u92 92),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3854,(R Z7199 u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4119 u127 127),Z7456,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4916,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,Z5667,Z1974,Z1974⟩,⟨(R u121 Z2944 121),Z6739,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,(R (R Z4368 u91 91) u127 127),(R (R Z7640 u47 47) u92 92),Z281⟩,⟨Z1163,Z5059,Z1163,Z1163⟩,⟨Z2219,Z5982,Z2219,Z2219⟩,⟨Z3428,(R (R Z6878 u46 46) u47 47),Z3428,Z3428⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4670 u112 112) u127 127),Z7797,(R Z540 u91 91)⟩,⟨(R u77 Z1485 77),Z5225,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6310,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3686,Z7073,Z3686,Z3686⟩⟩,⟨⟨Z750,(R Z4814 u78 78),Z750,Z750⟩,⟨Z1764,(R Z5467 u91 91),Z1764,Z1764⟩,⟨(R u117 Z2741 117),Z6538,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3885,(R Z7238 u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4164 u112 112),Z7477,(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R Z4957 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2046,(R (R Z5718 u103 103) u112 112),Z2046,Z2046⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6784,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4408 u120 120),(R Z7679 u47 47),(R u4 Z341 4)⟩,⟨Z1198,(R Z5097 u91 91),Z1198,Z1198⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3498,Z6936,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z574 68),(R Z4734 u78 78),(R (R Z7843 u46 46) u47 47),(R u68 Z574 68)⟩,⟨Z1566,(R Z5262 u103 103),Z1566,Z1566⟩,⟨(R Z2607 u122 122),Z6370,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3739,(R Z7115 u47 47),Z3739,Z3739⟩⟩,⟨⟨(R u96 Z792 96),(R Z4844 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1822 4),(R (R Z5495 u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6586 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨(R Z3994 u78 78),(R Z7274 u46 46),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4206,Z7552,(R u68 Z169 68)⟩,⟨Z1103,Z4993,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R (R Z5773 u112 112) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6823,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4532 u103 103),(R Z7721 u92 92),(R u68 Z379 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5147 u103 103) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2290 u112 112),Z6118,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3582,(R Z6978 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z4756 u78 78),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5294 u112 112) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2663,(R Z6436 u46 46),Z2663,Z2663⟩,⟨Z3795,(R Z7149 u47 47),Z3795,Z3795⟩⟩,⟨⟨Z897,(R (R Z4864 u78 78) u120 120),Z897,Z897⟩,⟨(R u68 Z1860 68),(R Z5536 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R Z6644 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7411,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4029 u78 78),Z7418,(R u1 Z9 1)⟩,⟨(R u90 Z908 90),(R Z4871 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u53 Z1874 53),(R Z5544 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2845 117),(R Z6660 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4230,(R Z7567 u92 92),(R u68 Z174 68)⟩,⟨Z1115,(R Z5002 u103 103),Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R Z5792 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z6830 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4540 u103 103) u120 120),(R (R Z7730 u47 47) u92 92),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u90 Z1322 90),(R Z5158 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6142,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3589,Z6992,Z3589,Z3589⟩⟩,⟨⟨Z666,(R (R Z4761 u78 78) u112 112),Z666,Z666⟩,⟨(R u96 (R Z1653 u92 92) 96),(R Z5306 u127 127),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2670,Z6454,Z2670,Z2670⟩,⟨Z3806,(R (R Z7167 u46 46) u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4088,(R (R Z7440 u46 46) u92 92),(R u65 Z30 65)⟩,⟨Z970,(R (R Z4897 u78 78) u127 127),Z970,Z970⟩,⟨Z1961,(R (R Z5571 u112 112) u127 127),Z1961,Z1961⟩,⟨(R u57 Z2928 57),Z6716,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z250,(R Z4334 u91 91),Z7595,Z250⟩,⟨Z1137,(R Z5032 u120 120),Z1137,Z1137⟩,⟨(R Z2185 u122 122),(R Z5853 u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3388,(R Z6860 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z4624 u112 112),(R Z7779 u47 47),Z493⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R Z5210 u91 91),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨Z2440,Z6214,Z2440,Z2440⟩,⟨Z3642,(R (R Z7031 u46 46) u47 47),Z3642,Z3642⟩⟩,⟨⟨Z736,(R (R Z4799 u78 78) u91 91),Z736,Z736⟩,⟨Z1743,(R Z5448 u91 91),Z1743,Z1743⟩,⟨(R u53 Z2726 53),(R Z6506 u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3874,Z7217,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4130 u91 91),Z7462,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4927,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1998 u47 47),(R Z5676 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2999,Z6746,Z2999,Z2999⟩⟩,⟨⟨Z306,Z4382,(R Z7648 u46 46),Z306⟩,⟨Z1176,Z5067,Z1176,Z1176⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3467,(R Z6897 u46 46),Z3467,Z3467⟩⟩,⟨⟨Z546,(R Z4680 u120 120),Z7810,Z546⟩,⟨(R u62 Z1509 62),Z5230,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6329,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3716,Z7080,Z3716,Z3716⟩⟩,⟨⟨Z762,(R (R Z4819 u78 78) u112 112),Z762,Z762⟩,⟨Z1788,(R Z5476 u91 91),Z1788,Z1788⟩,⟨(R u117 Z2747 117),Z6552,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z3976 u78 78),Z7248,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4170,(R Z7486 u47 47),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R (R Z4965 u91 91) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R (R Z5734 u103 103) u112 112) u120 120),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6791,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4469 u103 103),(R Z7692 u92 92),(R u4 Z352 4)⟩,⟨(R u96 Z1210 96),Z5105,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2264,Z6070,Z2264,Z2264⟩,⟨Z3527,(R Z6942 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z590 68),(R Z4741 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1571,Z5269,Z1571,Z1571⟩,⟨Z2623,Z6402,Z2623,Z2623⟩,⟨Z3761,(R Z7126 u92 92),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4851 u78 78) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z5521 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z4008 u78 78) u103 103),Z7281,(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4036 u78 78) u120 120),Z7424,(R u1 Z13 1)⟩,⟨Z935,(R Z4877 u78 78),Z935,Z935⟩,⟨(R u117 Z1905 117),(R Z5550 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4240 u120 120),(R Z7575 u47 47),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1119,(R (R Z5008 u103 103) u120 120),Z1119,Z1119⟩,⟨(R Z2157 u46 46),(R (R Z5801 u112 112) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3355,Z6839,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4552 u103 103) u127 127),(R Z7750 u46 46),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5166,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u77 Z2328 77),(R Z6158 u47 47),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3595,(R Z6998 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z705,(R (R Z4767 u78 78) u127 127),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5421 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u60 60),Z6470,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3828,Z7190,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4101,Z7447,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4907,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R Z5577 u120 120),Z1965,Z1965⟩,⟨(R u121 Z2937 121),Z6726,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z264,(R Z4349 u91 91),(R Z7619 u46 46),Z264⟩,⟨Z1151,(R (R Z5041 u112 112) u127 127),Z1151,Z1151⟩,⟨Z2189,Z5914,Z2189,Z2189⟩,⟨Z3417,(R Z6865 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z509,(R Z4646 u127 127),Z7785,Z509⟩,⟨(R Z1469 u61 61),(R Z5214 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6224 u47 47),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3671,(R Z7042 u92 92),Z3671,Z3671⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4804 u78 78) u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1750,(R (R Z5456 u91 91) u103 103),Z1750,Z1750⟩,⟨(R u53 Z2732 53),(R (R Z6520 u46 46) u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3878,Z7222,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4142,Z7468,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z4931,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R (R Z5689 u112 112) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3013 57),Z6755,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4396 u112 112),Z7661,(R Z329 u103 103)⟩,⟨Z1180,(R Z5090 u91 91),Z1180,Z1180⟩,⟨Z2233,(R Z6014 u46 46),Z2233,Z2233⟩,⟨Z3472,Z6907,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z555 4),(R Z4695 u120 120),(R (R Z7827 u46 46) u47 47),(R u4 Z555 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5248,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2581,(R Z6338 u47 47),Z2581,Z2581⟩,⟨Z3727,Z7097,Z3727,Z3727⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4825 u78 78) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,(R (R Z5484 u91 91) u120 120),Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z6560 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3981 u78 78),(R Z7254 u47 47),(R Z3981 u78 78),(R Z3981 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4185 u127 127),(R Z7513 u92 92),(R u68 Z162 68)⟩,⟨Z1087,Z4971,Z1087,Z1087⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5746 u103 103) u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6806,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4493,(R Z7699 u92 92),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5110,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2268 u60 60),(R Z6086 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3545,Z6966,Z3545,Z3545⟩⟩,⟨⟨(R u77 Z639 77),(R Z4745 u78 78),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u96 Z1581 96),(R Z5276 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2645,Z6412,Z2645,Z2645⟩,⟨Z3778,(R Z7134 u47 47),Z3778,Z3778⟩⟩,⟨⟨Z864,(R (R (R Z4855 u78 78) u103 103) u120 120),Z864,Z864⟩,⟨(R u4 Z1838 4),Z5526,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6618 u47 47),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,⟨(R Z4012 u78 78),(R Z7288 u46 46),(R Z4012 u78 78),(R Z4012 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4048 u78 78) u127 127),Z7429,(R u65 Z21 65)⟩,⟨Z944,(R (R Z4883 u78 78) u112 112),Z944,Z944⟩,⟨Z1924,(R Z5558 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2914 57),Z6682,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4252 u127 127),(R Z7582 u92 92),(R u65 Z213 65)⟩,⟨Z1125,Z5015,Z1125,Z1125⟩,⟨Z2166,(R (R Z5822 u112 112) u127 127),Z2166,Z2166⟩,⟨Z3373,Z6846,Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4574 u120 120),(R Z7760 u47 47),Z440⟩,⟨Z1347,(R (R Z5174 u112 112) u120 120),Z1347,Z1347⟩,⟨(R u77 Z2336 77),Z6182,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3606,Z7009,Z3606,Z3606⟩⟩,⟨⟨Z722,(R (R Z4773 u78 78) u103 103),Z722,Z722⟩,⟨Z1712,(R Z5425 u91 91),Z1712,Z1712⟩,⟨(R u124 Z2701 124),(R Z6482 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3833,Z7196,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4107 u120 120),Z7453,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z4913,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1971,(R (R Z5659 u103 103) u120 120),Z1971,Z1971⟩,⟨(R u121 Z2941 121),Z6735,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z277,(R (R Z4365 u91 91) u127 127),(R Z7634 u92 92),Z277⟩,⟨Z1158,(R Z5047 u120 120),Z1158,Z1158⟩,⟨(R Z2215 u47 47),Z5970,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3424,Z6872,Z3424,Z3424⟩⟩,⟨⟨Z517,(R (R Z4658 u112 112) u120 120),(R (R Z7791 u46 46) u47 47),Z517⟩,⟨(R (R Z1473 u13 13) u61 61),(R (R Z5218 u91 91) u120 120),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3682,(R Z7050 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z4808 u78 78) u91 91),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1761,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1761,Z1761⟩,⟨(R u117 Z2738 117),Z6533,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3882,Z7229,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4154,Z7474,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4952 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2038,(R (R Z5710 u103 103) u112 112),Z2038,Z2038⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6761 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4403,(R Z7675 u47 47),(R u4 Z335 4)⟩,⟨Z1189,(R Z5094 u91 91),Z1189,Z1189⟩,⟨Z2239,Z6034,Z2239,Z2239⟩,⟨Z3491,(R Z6914 u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4719 u120 120) u127 127),(R (R Z7837 u46 46) u47 47),(R u4 Z563 4)⟩,⟨Z1553,(R Z5257 u127 127),Z1553,Z1553⟩,⟨Z2599,Z6354,Z2599,Z2599⟩,⟨Z3733,Z7109,Z3733,Z3733⟩⟩,⟨⟨(R Z783 u32 32),(R Z4841 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1816 u103 103),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6574,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨(R (R Z3989 u78 78) u91 91),Z7265,(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4196 u91 91),Z7540,(R u68 Z166 68)⟩,⟨Z1099,(R Z4975 u120 120),Z1099,Z1099⟩,⟨(R u57 Z2095 57),(R Z5767 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6819,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4514 u103 103),(R Z7710 u92 92),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),Z5129,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2278 124),Z6094,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3550,Z6973,Z3550,Z3550⟩⟩,⟨⟨(R u77 Z645 77),(R Z4751 u78 78),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5288 u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2658,Z6426,Z2658,Z2658⟩,⟨Z3789,(R Z7142 u47 47),Z3789,Z3789⟩⟩,⟨⟨Z891,(R (R Z4861 u78 78) u112 112),Z891,Z891⟩,⟨(R u68 Z1854 68),(R Z5532 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z6634,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨(R Z4020 u78 78),Z7403,(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u103 103),(R Z7434 u92 92),(R u65 Z25 65)⟩,⟨Z966,(R Z4889 u78 78),Z966,Z966⟩,⟨Z1947,(R Z5565 u127 127),Z1947,Z1947⟩,⟨(R u57 Z2920 57),(R Z6696 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z228,(R (R Z4326 u91 91) u103 103),Z7591,Z228⟩,⟨Z1129,Z5023,Z1129,Z1129⟩,⟨Z2175,(R (R Z5839 u112 112) u120 120),Z2175,Z2175⟩,⟨Z3382,(R Z6852 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z466 u26 26),Z4601,Z7770,(R Z466 u26 26)⟩,⟨Z1364,(R Z5183 u120 120),Z1364,Z1364⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6198,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3633,(R Z7023 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4777 u78 78) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1734,(R (R Z5443 u91 91) u103 103),Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R Z6494 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3861,Z7200,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4120 u127 127),(R Z7457 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4917 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,(R Z5668 u120 120),Z1975,Z1975⟩,⟨(R (R u121 Z2945 121) u122 122),Z6740,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z301,Z4374,(R Z7641 u92 92),Z301⟩,⟨Z1165,Z5061,Z1165,Z1165⟩,⟨Z2220,(R Z5986 u92 92),Z2220,Z2220⟩,⟨Z3430,(R Z6879 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z541,(R (R Z4672 u112 112) u127 127),Z7801,Z541⟩,⟨(R u77 Z1487 77),Z5226,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6314,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3691,Z7076,Z3691,Z3691⟩⟩,⟨⟨Z756,(R (R Z4815 u78 78) u103 103),Z756,Z756⟩,⟨Z1765,(R (R Z5469 u91 91) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6540,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3886,(R Z7242 u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4166,(R Z7480 u47 47),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z4958 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,(R Z5719 u103 103),Z2047,Z2047⟩,⟨(R u124 Z3086 124),Z6785,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4417 u127 127),(R (R Z7682 u46 46) u47 47),(R u4 Z345 4)⟩,⟨(R Z1203 u32 32),(R (R Z5098 u91 91) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,Z6054,Z2243,Z2243⟩,⟨Z3500,Z6937,Z3500,Z3500⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4736 u78 78) u91 91),(R Z7844 u46 46),(R u68 Z577 68)⟩,⟨Z1567,(R Z5263 u103 103),Z1567,Z1567⟩,⟨(R Z2608 u122 122),Z6374,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3741,(R Z7118 u92 92),Z3741,Z3741⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4845 u78 78) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1825 4),(R (R Z5498 u91 91) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z6588 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3996 u78 78),(R Z7275 u47 47),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4212 u103 103),(R Z7553 u46 46),(R u68 Z170 68)⟩,⟨Z1105,(R Z4995 u112 112),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z5775 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z6824,Z3317,Z3317⟩⟩,⟨⟨Z384,(R Z4533 u103 103),(R (R Z7723 u46 46) u92 92),Z384⟩,⟨(R u121 Z1279 121),Z5149,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6126 u92 92),Z2295,Z2295⟩,⟨Z3583,(R Z6979 u47 47),Z3583,Z3583⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4757 u78 78) u103 103),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5297 u112 112) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2665,(R Z6438 u47 47),Z2665,Z2665⟩,⟨Z3799,(R Z7154 u46 46),Z3799,Z3799⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4867 u78 78) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1862 68),(R Z5537 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z6646,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4025 u78 78),(R Z7412 u92 92),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33748 ok33748)
