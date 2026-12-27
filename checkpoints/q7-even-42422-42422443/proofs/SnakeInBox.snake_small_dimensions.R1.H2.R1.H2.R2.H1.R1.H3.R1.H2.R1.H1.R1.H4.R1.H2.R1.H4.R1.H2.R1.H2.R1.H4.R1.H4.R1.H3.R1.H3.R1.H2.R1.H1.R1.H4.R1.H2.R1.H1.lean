import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s33862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 8191246162823429537812) (lf 90117)) (node (lf 1318945) (lf 1035945570965700694) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 13825163342) (lf 12819226783) (lf 12819226783)) (node (lf 135805189808295) (lf 1022425978875985968) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646725) (lf 3473761) (lf 7674566195271317061658) (lf 1646725)) (node (lf 15637815465) (lf 16644292728) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 963883577471844430) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 1044959922616074328) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 136350046134392) (lf 6789194542823244169252) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 7600869301964008489006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777875) (lf 1022399588180606988) (lf 1777875) (lf 1777875)) (node (lf 8121147479) (lf 1153022669072302092) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 13825515598) (lf 8560226100085774745656) (lf 12416458905)) (node (lf 16577405095) (lf 963869282746941492) (lf 16577405095) (lf 16577405095)) (node (lf 16711884953) (lf 1022425977131155478) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106334) (lf 8560181040999756775438) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335429) (lf 3473723) (lf 1153006177068728342) (lf 1335429)) (node (lf 8338730055520019054755) (lf 9060712538) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 17046683738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1022431476971077688) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3457387) (lf 8560226083593100328986) (lf 9597722763)) (node (lf 1417261) (lf 117658348388438) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1035941172315209806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 5682263784414951669772) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 810743599498428462) (lf 1153049058962374692) (lf 3422740499)) (node (lf 797232803100295312) (lf 927837186790375470) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 140752723214348) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 5682263785514463297550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008776331) (lf 15435874309) (lf 8560226103384309628990) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 9150611980239078457396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699579599) (lf 1130517866014703642) (lf 140202699579599) (lf 140202699579599)) (node (lf 3416479) (lf 8559964871516177481748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3260743) (lf 7231871356900223533078) (lf 1155205)) (node (lf 8412526040113757855876) (lf 139647037456480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1015920) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 140754334220348) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 3187075) (lf 6936768493214165762080) (lf 774698310208405636)) (node (lf 130304812916909) (lf 136350046060664) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 9150611998930776129622) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811091) (lf 7674521151578461880332) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 12080685108) (lf 1153043561538371622) (lf 12147925139)) (node (lf 1482805) (lf 95665833902126) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1130517865209397262) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445854497302812360920) (lf 7305586271203111387150) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319053) (lf 17046757502) (lf 1153049061244076102) (lf 1319053)) (node (lf 105016045559987) (lf 102261024456762) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859683) (lf 1044959918857977888) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 6789140490831622602772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598023) (lf 3424599) (lf 1153024868766679062) (lf 598023)) (node (lf 3825541159) (lf 837768497341087796) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 8322236492) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787))) (node (node (lf 7600770206283894702214) (lf 9060614149) (lf 7305793446681575456800) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 136350985551916) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 1035953265466703968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 6789140486433576091660) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 1116991672560844852) (lf 7969930285327948841008) (lf 2214797335)) (node (lf 103916265447589) (lf 927840484519936052) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1130511268542185492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 1153011674090078222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87421577519247) (lf 113258758094926) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 1144016568389943354) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 140754334023716) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 7231952420594004721684) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 8560226080294565445652) (lf 155655)) (node (lf 158336117121040) (lf 1117010364258517078) (lf 158336117121040) (lf 158336117121040)) (node (lf 1144019321196232862) (lf 13825441870) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076843046387410583718) (lf 1130517867491098672) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1384601) (lf 3391845) (lf 6493992588950267789338) (lf 1384601)) (node (lf 3154485291) (lf 10603987020) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 113257214591054) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 140754334498910) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 11543085061) (lf 1153018272636338212) (lf 11879456909)) (node (lf 62125695688749) (lf 11677564974) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728661) (lf 1022408384273760268) (lf 1728661) (lf 1728661)) (node (lf 17114800375) (lf 7674701295563557027852) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 14362001415) (lf 1153025970828460092) (lf 1269787)) (node (lf 12013854871) (lf 9371909858729212428340) (lf 12013854871) (lf 12013854871)) (node (lf 12765696389844702937114) (lf 1022439171270885398) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9408965512754617893054) (lf 8191327224318187470862) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3244351) (lf 7231844335302459260950) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 125353251864672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 16643981408) (lf 15369543875) (lf 15369543875)) (node (lf 108807751456828358694338600) (lf 1044959920468590648) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403045515) (lf 3408241) (lf 6789140497428692369440) (lf 10403045515)) (node (lf 26941055082509) (lf 10604118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 117654187360342) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722499121) (lf 6789068428839538032652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403111059) (lf 95666437718062) (lf 1153018272770555942) (lf 10403111059)) (node (lf 1466419) (lf 927837189072076846) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022401787338113038) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956299993) (lf 7674512145478718750734) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12684894363) (lf 1089648) (lf 7674737355146901635140) (lf 12684894363)) (node (lf 16711622825) (lf 1144013269855240244) (lf 16711622825) (lf 16711622825)) (node (lf 139652943757518) (lf 140752723329050) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211529) (lf 8559982885914686996500) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3391821) (lf 6936768487716607623190) (lf 1105927)) (node (lf 10847144904496058220550) (lf 1117018060839911524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 17046683772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 1130517868430622782) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 8560081971703559094304) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 7600869300864496861228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 1144031961552912470) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007267) (lf 8559982881516640485388) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 98965106819124) (lf 7674674293757002055728) (lf 1237015)) (node (lf 33538930286629) (lf 7600896326860307644468) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 140752723230734) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 1153003977508569102) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1548429) (lf 8926265420) (lf 1153049061915164752) (lf 1548429)) (node (lf 105015911276699) (lf 927843785336537146) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 1022413883442593828) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 1153011674492731412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598033) (lf 3227993) (lf 8560172038198548529174) (lf 598033)) (node (lf 7046766629) (lf 12483543098) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 8322285644) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 1294343) (lf 7674737335355692335136) (lf 1187857)) (node (lf 97318524510375) (lf 963864884029259820) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912791167120) (lf 126452159529056) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121131109) (lf 1153011673955860492) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 12483354682) (lf 8191327243009885143088) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 1026919677798481972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 1022435872601735188) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 7674638246268285353998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606218076303) (lf 1035941172919189582) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916332548268) (lf 102262903799866) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229092) (lf 1022424878693253158) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 1153022669609173012) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 1153043560330412052) (lf 286731)) (node (lf 10805829777) (lf 8926265434) (lf 10805829777) (lf 10805829777)) (node (lf 13356277955) (lf 14362214486) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 140749300326448) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3424615) (lf 7674638252865355120666) (lf 1138699)) (node (lf 11611234467) (lf 113260301598798) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 113258019946574) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 5534662810227242549260) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 94566926254124) (lf 8560136017098110894116) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 11677728814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777813) (lf 1022421578413490188) (lf 1777813) (lf 1777813)) (node (lf 17114783975) (lf 8560181039900245147660) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064576834265106) (lf 737287) (lf 8560226102284798001212) (lf 1270064576834265106)) (node (lf 1107989974287270054) (lf 1116991671688183860) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701915) (lf 1022405086678351898) (lf 69825498701915) (lf 69825498701915)) (node (lf 2105598) (lf 5903633724897170210836) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1335443) (lf 3178821) (lf 8560009908611962896406) (lf 1335443)) (node (lf 99517413499043) (lf 126452897726560) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 15301738596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 1022431477239513148) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624369291) (lf 3506545) (lf 8560027928508030550048) (lf 13624369291)) (node (lf 97318390292645) (lf 126454441230432) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 1117010363385856086) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 7969660049559096819724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 95666572050478) (lf 7674701309857208188966) (lf 14161240211)) (node (lf 12550840499) (lf 1035923578652672046) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1022413881966198798) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956283609) (lf 1153002877996924942) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269909) (lf 16643981319) (lf 1153040265016705092) (lf 1269909)) (node (lf 1116994424494424216) (lf 12482986042) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690018337) (lf 1022413883174158368) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 6789122476433113088020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3440975) (lf 8560081966206000955414) (lf 581639)) (node (lf 11745419427) (lf 126452897906790) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 1144027563506122828) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1022431477776384068) (lf 1941731) (lf 1941731))) (node (node (lf 113809185431691) (lf 3539325) (lf 7674674284960909033504) (lf 113809185431691)) (node (lf 8707709974640019669132) (lf 11543347244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412305) (lf 1035953265466703962) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023651) (lf 6789122472035066576908) (lf 2023651) (lf 2023651))) (node (node (lf 1252047976952643590) (lf 98962489376775) (lf 8560136023695180660784) (lf 1252047976952643590)) (node (lf 64324987297813) (lf 12080332852) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1022407285298987028) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007707) (lf 7231844330904412749838) (lf 1007707) (lf 1007707))) (node (node (lf 105014166282395) (lf 8926396492) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224218816401005428890) (lf 963872581281824826) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1022425978070679588) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 6789194534027151147028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 1153030366324899862) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 1294412) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1117018059967332428) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 1130525566220091472) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 113260301967438) (lf 7969930276531855818784) (lf 5435957263)) (node (lf 131403519221927) (lf 1116987273641558060) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027391120) (lf 9150621013826612281444) (lf 14027391120) (lf 14027391120)) (node (lf 16712114405) (lf 7231916387398939181068) (lf 16712114405) (lf 16712114405))) (node (node (lf 5973155865) (lf 102261024309253) (lf 7674692312553558081592) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 98964368621620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900403601495359512) (lf 140754333892628) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 115457101795695841518534718) (lf 1153022669206519822) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592727) (lf 1117005966212005966) (lf 122608365592727) (lf 122608365592727)) (node (lf 174830805049402) (lf 737356) (lf 174830805049402) (lf 174830805049402)) (node (lf 57731273252903) (lf 1022435873809694758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 1153024868632461332) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3309881) (lf 6493947550754970746902) (lf 548899)) (node (lf 11208532131) (lf 126452897726554) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 15435874394) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243881) (lf 1022420481854636088) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033271307) (lf 3309929) (lf 7674674281662374150170) (lf 5033271307)) (node (lf 12550791339) (lf 1144027565653999694) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 9150611994532729618510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 7674485122781442850828) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 94566926385196) (lf 1153029267752779812) (lf 1812111379)) (node (lf 97318524526761) (lf 11677958190) (lf 97318524526761) (lf 97318524526761)) (node (lf 1613973) (lf 1130517865075179532) (lf 1613973) (lf 1613973)) (node (lf 2023655) (lf 1153040261258608652) (lf 2023655) (lf 2023655))) (node (node (lf 12550660251) (lf 786439) (lf 1153049060572987452) (lf 12550660251)) (node (lf 1107989973884518550) (lf 98963563479092) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232909938767) (lf 1022420479841370138) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227907) (lf 6936651393026784149524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106501) (lf 3293509) (lf 7231862349700968775702) (lf 106501)) (node (lf 6641602578041397330052) (lf 8322285573) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486189767) (lf 136354877866086) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129196200) (lf 1022439173821022268) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 7674593220167616217120) (lf 9887797105876965343236)) (node (lf 103915728511141) (lf 1117018062517633124) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606491791) (lf 117656066457686) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 6051207673089068548108) (lf 958547) (lf 958547))) (node (node (lf 1243006692703223812) (lf 95666438012974) (lf 1153030367398641702) (lf 1243006692703223812)) (node (lf 1466531) (lf 1144009971320176686) (lf 1466531) (lf 1466531)) (node (lf 103367511432038389123694614) (lf 1022424877082640398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956185305) (lf 6493929531958414721038) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805747853) (lf 1015815) (lf 1153035867104346182) (lf 10805747853)) (node (lf 34638576115739) (lf 136351925076026) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315872) (lf 1022425977802244128) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3211601) (lf 8560117995003019984918) (lf 1630343)) (node (lf 8486285992611741450374) (lf 94568603975724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 117656066375756) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1044959921273897028) (lf 1958115) (lf 1958115))) (node (node (lf 113810124955787) (lf 3441023) (lf 8560136014899087638560) (lf 113810124955787)) (node (lf 34637904994347) (lf 11543511084) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418129) (lf 8322416730) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056403) (lf 7969714092754625363980) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 1035926879268028468) (lf 8560172052492199690288) (lf 14429708439)) (node (lf 103916265447603) (lf 12080513076) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 1022420479438716948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 1153009475066789902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122606352326807) (lf 139647037456460) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860085) (lf 102261024571450) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 1022435873675477028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 7969786154746709934100) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3318163) (lf 1153040261929697302) (lf 1646727)) (node (lf 11879653541) (lf 1294432) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 963883575995449422) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 140752723771472) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 10604306528) (lf 1153040262600785952) (lf 3288604689)) (node (lf 131403384938639) (lf 963864885774172204) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 124805308178464) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 1153018271025725452) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 1089612) (lf 7674728341350577111096) (lf 14563877015)) (node (lf 12819308711) (lf 927840486801653812) (lf 12819308711) (lf 12819308711)) (node (lf 14564384921) (lf 1022413882503069718) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 1153025967741452302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8191210140627843104918) (lf 117656804606038) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 16643981388) (lf 17114325179) (lf 17114325179)) (node (lf 135805324288199) (lf 140754334040102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309861) (lf 7969876226739257507860) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 1153030366190682132) (lf 155653)) (node (lf 158331889188880) (lf 1035945571099918422) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325167) (lf 13825212494) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 936845486160740400) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1253521) (lf 3490145) (lf 7969714100451206758426) (lf 1253521)) (node (lf 15637881001) (lf 1294460) (lf 15637881001) (lf 15637881001)) (node (lf 113263322349706) (lf 963883578277150798) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676909) (lf 140752723837016) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456911) (lf 139648581017726) (lf 6936768495413189017636) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 8486313017503677579310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 1022401787203895308) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 7674692288364302270476) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 13825531982) (lf 1153035866164822072) (lf 14563942553)) (node (lf 16577405079) (lf 8412679166894570913844) (lf 16577405079) (lf 16577405079)) (node (lf 1117012018962432152) (lf 1022431474689376278) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445881521099734106302) (lf 1153030365788028942) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1138823) (lf 3522875) (lf 6125039690877872898070) (lf 1138823)) (node (lf 1351717) (lf 139646903238746) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 15301640288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 1130517868027969592) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3506539) (lf 1153035864151556122) (lf 10403029131)) (node (lf 26941055131661) (lf 1144031963700510806) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609573945547) (lf 113258020077646) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718415) (lf 5903624713299868942348) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 11677319173) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 97318457409680) (lf 927837187193028654) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106587207) (lf 140754333827084) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164280) (lf 5903624714399380570126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 837756402512576650) (lf 15436128358) (lf 1153035866567475262) (lf 837756402512576650)) (node (lf 1405189058262794264) (lf 1026919679409291316) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122609976598687) (lf 1022435873004388378) (lf 122609976598687) (lf 122609976598687)) (node (lf 3514795) (lf 1153003977911222292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3293511) (lf 7305658333195195957270) (lf 1220741)) (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 17046683760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1022424880303865918) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 3219847) (lf 7231916398394055458848) (lf 1171471)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 9371972927815693402198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 7969669056758351577100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220755) (lf 12080021511) (lf 1153049059096592422) (lf 1220755)) (node (lf 31339638579237) (lf 1035923580129165358) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 1022435872199081998) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445854497302812360888) (lf 7674521152677973508110) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1548449) (lf 113258623778892) (lf 8191327260602071187536) (lf 1548449)) (node (lf 105016045559963) (lf 102262098198586) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 140752723378208) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 7231862348601457147924) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335877) (lf 3490135) (lf 1153025968278323222) (lf 335877)) (node (lf 7046766631) (lf 12080889908) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 125351037239372) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1022439174492110918) (lf 1859755) (lf 1859755))) (node (node (lf 7600842263877932630150) (lf 95668115922990) (lf 7674728328156437577760) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 11543740460) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901350691461298454544) (lf 125351842578528) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224480056518695862450) (lf 7231862344203410636812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410071) (lf 1116991671687872519) (lf 8191291214212866113584) (lf 3825410071)) (node (lf 101716973625493) (lf 963869282075770932) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1022425976996937748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 7305658328797149446158) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031895) (lf 113258623926350) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107381) (lf 102262098362426) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 1022413883576811558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 7674674278363839266836) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3260721) (lf 1153035863748902932) (lf 286727)) (node (lf 1297089471455625232) (lf 117656804884566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 139651802185806) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1022435874480783408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3424613) (lf 7231862351899992031258) (lf 1646745)) (node (lf 3959791659) (lf 126454441230412) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 113258019897422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 140753059471464) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 11543814188) (lf 7674674287159932289060) (lf 14026940557)) (node (lf 62125695688721) (lf 113261375242286) (lf 62125695688721) (lf 62125695688721)) (node (lf 14161584277) (lf 1022413881831981068) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 7674728317161321299980) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738707979) (lf 14362402902) (lf 7674728343549600366652) (lf 50031738707979)) (node (lf 16577454231) (lf 98962489688116) (lf 16577454231) (lf 16577454231)) (node (lf 1826911) (lf 1044959918186889238) (lf 1826911) (lf 1826911)) (node (lf 17249059064) (lf 1153040261392826382) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1204363) (lf 3309887) (lf 7305631311597431685142) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 125353386082400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1015904) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 140752723574840) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3441009) (lf 6936714450018637217824) (lf 11476787339)) (node (lf 33538393350157) (lf 10604216410) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945487) (lf 1026938369496268886) (lf 122609573945487) (lf 122609573945487)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 95666571935790) (lf 7674674288259443916838) (lf 12013723795)) (node (lf 3959857203) (lf 9371873826633658515502) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022405085873045518) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 7969660050658608447502) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319067) (lf 1106032) (lf 8560181070686570725444) (lf 1319067)) (node (lf 16711622809) (lf 12482871354) (lf 16711622809) (lf 16711622809)) (node (lf 122609909481630) (lf 140754333941786) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227913) (lf 1153006176934510612) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3457357) (lf 7231916392896497319958) (lf 122887)) (node (lf 10847144907794660253702) (lf 1117018059967332359) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 113256140750924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1044959920871243838) (lf 614443) (lf 614443))) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 1153018272367902752) (lf 9961593105863934074886)) (node (lf 8707709976289488486564) (lf 810742497369554988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 7516979290) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 1153006176397639692) (lf 2007251) (lf 2007251))) (node (node (lf 1252013892092182534) (lf 927840488345157684) (lf 8560118009296671146032) (lf 1252013892092182534)) (node (lf 33538930286613) (lf 12080218164) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 140754333843470) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 5903651735997144842254) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 846764701211852940) (lf 6443073543) (lf 1153043564893814872) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 927843786141843514) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 1022418281489170468) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 7674593213570546450452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335897) (lf 3277145) (lf 1153029266813255702) (lf 335897)) (node (lf 3825606697) (lf 102265185206330) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 139646433230924) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 1130522267685158992) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 1294471) (lf 7969885240535582031904) (lf 1140973581)) (node (lf 97318524510351) (lf 94564040409132) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912791167120) (lf 8322416736) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566565) (lf 7305658327697637818380) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 102263507484730) (lf 1153040263674527792) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 1035926877187440692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 1022439171136667668) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 1153018271159943182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122608365592731) (lf 1035941173053407310) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 1144016568390123578) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 1022425978204897318) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 7231970434992514236436) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 1153049057888632852) (lf 548875)) (node (lf 88521290481808) (lf 9060483162) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624713411) (lf 14362312790) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 140752723509296) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739467) (lf 3457383) (lf 7969786158045244817434) (lf 1006739467)) (node (lf 12550774955) (lf 113260301647950) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 1144027563506270286) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 5903597691702104670220) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 94564442800135) (lf 1153024869706203172) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 125356003328046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443449541) (lf 1022424876948422668) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 1153030365653811212) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270064576834265098) (lf 1106010) (lf 1153035866433257532) (lf 1270064576834265098)) (node (lf 1107989974287270038) (lf 98964368736308) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332690001999) (lf 1022408385213284378) (lf 53332690001999) (lf 53332690001999)) (node (lf 2105592) (lf 6051207677487115059220) (lf 2105592) (lf 2105592)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1153009475603660822) (lf 1597587)) (node (lf 125906229436579) (lf 8926396512) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425576) (lf 1130517868296405052) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 1153011675298037792) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 10604216416) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609439694991) (lf 117656066408534) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488242360368) (lf 8559955859918876213260) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 95666572099630) (lf 1153025969352065062) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 95665028546606) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1022418280012775438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283577) (lf 5682272792713718054926) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684845197) (lf 16644104312) (lf 1153043563551637572) (lf 12684845197)) (node (lf 1531963) (lf 12483035194) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1022418281220735008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 6936696429023057936404) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3457359) (lf 1153018271696814102) (lf 1171591)) (node (lf 127005338427555) (lf 8926494832) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1026938369496236108) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1130517868833275972) (lf 2056429) (lf 2056429))) (node (node (lf 113810124972175) (lf 3359103) (lf 8560118000500578123808) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 113261241024556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434513) (lf 125351842578522) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023635) (lf 7231844329804901122060) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 98965106982964) (lf 1153024870511509552) (lf 10671546515)) (node (lf 93089501971846011145191444) (lf 12080382004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 1022408384810631188) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 7674566188674247294990) (lf 1007675) (lf 1007675))) (node (node (lf 122606352326811) (lf 9060614220) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224227823600260169882) (lf 963872582355566650) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930430971973) (lf 936838889090973732) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326229) (lf 6936768486617095995412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3440987) (lf 8191291199919214952470) (lf 1187975)) (node (lf 11879653543) (lf 13825720398) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 125352647884876) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 1044959922079203408) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 10604290138) (lf 8560226086891635212320) (lf 2214731789)) (node (lf 105015240155279) (lf 94566322110508) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1035953266943115364) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7674638245168773726220) (lf 2040053) (lf 2040053))) (node (node (lf 10268893333) (lf 102263641866298) (lf 8560136028093227171896) (lf 10268893333)) (node (lf 12819308723) (lf 927840485727911988) (lf 12819308723) (lf 12819308723)) (node (lf 12691900407449987383320) (lf 1022405086409916438) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304358953183) (lf 8560136005003482988558) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122608365592719) (lf 1144027563976278094) (lf 122608365592719) (lf 122608365592719)) (node (lf 1432213954964701230) (lf 786508) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 108203214782563847118798918) (lf 1022439172344627238) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 8560145015501272629268) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 6789095455934860443670) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8926396506) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 917594) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1022424879901212728) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3342697) (lf 1153022670011826202) (lf 1812062219)) (node (lf 11745452171) (lf 117658348109910) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 1026933973060452430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 8559928838321111941132) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 94565516541959) (lf 8560226089090658467876) (lf 3422724115)) (node (lf 97318524526737) (lf 139649654702126) (lf 97318524526737) (lf 97318524526737)) (node (lf 2007189) (lf 1022435872064864268) (lf 2007189) (lf 2007189)) (node (lf 2023639) (lf 1153043559793541132) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 1106016) (lf 7674737351848366751806) (lf 12550627475)) (node (lf 1515577) (lf 98964368785460) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 1022424877887946778) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 7231799298206673846292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3342661) (lf 7674584207470803320854) (lf 172037)) (node (lf 8412490009117514285188) (lf 8926494816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 15436054630) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117020815994978472) (lf 1130525564877914172) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9887797121270329483268) (lf 3408249) (lf 8560036935707285307424) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 1117019162029260902) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 1144031961552781398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 6493929530858903093260) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 95666572230702) (lf 8560226090190170095654) (lf 10182836929063844724740)) (node (lf 1466515) (lf 1026916379263762478) (lf 1466515) (lf 1466515)) (node (lf 122610110882003) (lf 1022425976594284558) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956185273) (lf 6789077437138304417806) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684894357) (lf 1106044) (lf 8191327255104513048646) (lf 12684894357)) (node (lf 34638576050203) (lf 12483264570) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 1022431475360464928) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326221) (lf 8191075026037589147668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3244369) (lf 1153022669743390742) (lf 139271)) (node (lf 1384489) (lf 11678236718) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 6443188300) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 140752723673156) (lf 2056431) (lf 2056431))) (node (node (lf 113811198697611) (lf 3473791) (lf 1153024869437767712) (lf 113811198697611)) (node (lf 26941189349391) (lf 125355869110316) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192777) (lf 139646433362010) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056371) (lf 8191075021639542636556) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1035926879402246196) (lf 1153029268558086192) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1130506870495608852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347516) (lf 6789140487533087719438) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282383) (lf 963883578881130574) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 102262098313274) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 1022439172210409508) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 8560081965106489327636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3375457) (lf 1153043560464629782) (lf 1187973)) (node (lf 12416524453) (lf 15302115428) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 963883576398102606) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 140751448006736) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 126454441484390) (lf 8560289137286418513952) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 94565516918828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 127558583541864) (lf 1728659) (lf 1728659)) (node (lf 2007221) (lf 7231952416195958210572) (lf 2007221) (lf 2007221))) (node (node (lf 10805780629) (lf 622599) (lf 8560172056890246201400) (lf 10805780629)) (node (lf 12819308695) (lf 9150512901047276126260) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043081) (lf 1022418280549646358) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358756543) (lf 7674728318260832927758) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8191210140627843104910) (lf 117656670437462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911243935) (lf 1015884) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805324288167) (lf 1022418282294476848) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 8560172037099036901396) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 7969930269934786052116) (lf 286725)) (node (lf 1297089471455625232) (lf 117656670568534) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325151) (lf 13825343566) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 1022431476434206768) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1384593) (lf 3514795) (lf 8560009910810986151962) (lf 1384593)) (node (lf 8560118009301034123428) (lf 17046945918) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 9371909873022863589454) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906668716) (lf 140754334449752) (lf 15906668716) (lf 15906668716))) (node (node (lf 14026940559) (lf 139648581034110) (lf 7674638258362913259556) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 810743597954924590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 1022405085738827788) (lf 14564352149) (lf 14564352149)) (node (lf 8523800663) (lf 8560136003903971360780) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 14362001413) (lf 1153049060304551992) (lf 14564139161)) (node (lf 12819259559) (lf 963869283820683316) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844703002698) (lf 1130517865746268182) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099733975230) (lf 8560226076996030562318) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204359) (lf 3309885) (lf 6493974572352735019030) (lf 1204359)) (node (lf 55528894308389) (lf 139647037456474) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512800755716) (lf 15435874400) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642313) (lf 1022435875017654328) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3285391) (lf 1153040262198132762) (lf 11476770955)) (node (lf 24741897609229) (lf 10603987034) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 1144027563506401358) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 6051198665889813790732) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 11678031918) (lf 7674638259462424887334) (lf 10403094675)) (node (lf 97318457376912) (lf 8412643134799017001006) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106587159) (lf 1022398488803180558) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 7231790287708884205582) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797013) (lf 15436144742) (lf 1153040264614051902) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 1035926878664048692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699579551) (lf 1022439171539320858) (lf 140202699579551) (lf 140202699579551)) (node (lf 3383707) (lf 5903651739295679725588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3342663) (lf 1153012774138593302) (lf 1351813)) (node (lf 10846892702916925472774) (lf 125351842578437) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 16644014200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 936853182742134846) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 7674638256163890004000) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 1035945570361720918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023669) (lf 8559964867118130970636) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 12080701492) (lf 6936804530807277813808) (lf 12147925139)) (node (lf 33538661834789) (lf 95665834033198) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 1022439170734014478) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 8191029986742780477454) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220749) (lf 117656670355532) (lf 1153040265822011472) (lf 1220749)) (node (lf 103916399648923) (lf 927843783860142138) (lf 103916399648923) (lf 103916399648923)) (node (lf 843875) (lf 140754333990944) (lf 843875) (lf 843875)) (node (lf 3293455) (lf 7674584206371291693076) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204817) (lf 3178841) (lf 7305793441184017317910) (lf 204817)) (node (lf 3288670245) (lf 98966650322996) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 126450683084876) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1044959921408114758) (lf 2056395) (lf 2056395))) (node (node (lf 7600842271574581174406) (lf 1294341) (lf 8560172043696106668064) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 125352647884896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007157) (lf 7674584201973245181964) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 12482723845) (lf 8560226095687728234544) (lf 5972893719)) (node (lf 134702591025317) (lf 98962086920244) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 936830092997951508) (lf 1777753) (lf 1777753)) (node (lf 69826975096895) (lf 7674593210272011567118) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 122606218076311) (lf 113258758144078) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107373) (lf 102262903668794) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 1022418281623388198) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 7969822183543728963604) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 8560262109091584475156) (lf 548871)) (node (lf 1297089471455625232) (lf 1144031962022789206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 14362034262) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1022439173015715888) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3457381) (lf 7674584209669826576410) (lf 1646761)) (node (lf 3959808043) (lf 136350046027852) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1144027563506221134) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 140754334580840) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 94566926090284) (lf 8560118002699601379364) (lf 11879587985)) (node (lf 62125695672361) (lf 117659421818926) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777861) (lf 1022418279878557708) (lf 1777861) (lf 1777861)) (node (lf 16712130775) (lf 8560172032700990390284) (lf 16712130775) (lf 16712130775))) (node (node (lf 1270046982567772170) (lf 737285) (lf 1153029269363392572) (lf 1270046982567772170)) (node (lf 16577257623) (lf 1026919677798596660) (lf 16577257623) (lf 16577257623)) (node (lf 53332690034775) (lf 140752723296278) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249059064) (lf 1153043559927758862) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1335435) (lf 3350935) (lf 7674566193072293806102) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 126450683084805) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 17046683744) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 140754334187576) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3457393) (lf 7231862355198526914592) (lf 13624270987)) (node (lf 33538124849165) (lf 139648580960346) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 1035945568885227606) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992464) (lf 7305577262904345001996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 927837189810274350) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 3557187603) (lf 963865983809404974) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470535) (lf 1022407284896333838) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775456441) (lf 8191020979543525720078) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094669) (lf 16643981317) (lf 1153030369411907652) (lf 10403094669)) (node (lf 136901614280873) (lf 113262180548666) (lf 136901614280873) (lf 136901614280873)) (node (lf 139652943757470) (lf 1022407286104293408) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3359055) (lf 7674638250666331865110) (lf 188423)) (node (lf 11745435815) (lf 126452763590758) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 1026933971449659468) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 140754334236734) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 6936804522011184791584) (lf 9961593105863866925062)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 8322285658) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 6051252709085342334988) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 963869285229969460) (lf 1153022671488221232) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 113261777895476) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 1022401787740766228) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 1153006176531857422) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615255) (lf 125353251864652) (lf 1153049062452035672) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 9371873833230728282170) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 1022420480512458788) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 8560036929110215540756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598041) (lf 3342681) (lf 7674737329858134196246) (lf 598041)) (node (lf 7046832169) (lf 102265185370170) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1035953265466703948) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 999913473130086480) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 10604290124) (lf 8560181050895361425440) (lf 2214731791)) (node (lf 105015240155303) (lf 94564443062316) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027440272) (lf 139646433362016) (lf 14027440272) (lf 14027440272)) (node (lf 8389566517) (lf 7674593209172499939340) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 927843786880041018) (lf 1153043562209460272) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 98963563315252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 1044959918052671508) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 7674674275065304383502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014031999119) (lf 113258624057422) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 13825065036) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 936839988602601510) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 7674692292762348781588) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3227961) (lf 5903651740395191353366) (lf 286739)) (node (lf 1335331) (lf 125353251864666) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 139652339056726) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 140749300523056) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 3506535) (lf 8560081968405024210970) (lf 1812045835)) (node (lf 11611234443) (lf 113260301779022) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 8486529207877977800782) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 6493893502061884063756) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 7674701308757696561188) (lf 1204243)) (node (lf 11216124826914795094032) (lf 126455514972206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564237461) (lf 1022425976460066828) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 8560226075896518934540) (lf 2089207) (lf 2089207))) (node (node (lf 10671579283) (lf 786437) (lf 1153040264479834172) (lf 10671579283)) (node (lf 1107986675349635222) (lf 1144013269855060020) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825498701911) (lf 1022413882771505178) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 6493929535256949604372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3227973) (lf 6789140491931134230550) (lf 1597603)) (node (lf 99517413531813) (lf 9060614240) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 139653278580836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1022435875286089788) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 3424627) (lf 6789149504627947126816) (lf 1155085)) (node (lf 97318390292621) (lf 139648580960352) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439662223) (lf 1144031961552732246) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312604388730732592) (lf 1153002877862707212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 1026916381478387758) (lf 7305793449980110340134) (lf 1220629)) (node (lf 12148170899) (lf 1116988373153300526) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1022420479036063758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 5903633721598635327502) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269901) (lf 1015813) (lf 1153049061109858372) (lf 1269901)) (node (lf 34638710399019) (lf 126456320278586) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287299617) (lf 1022420480244023328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3490127) (lf 7231952421693516349462) (lf 1237127)) (node (lf 15503515811) (lf 139647037456508) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 1035945568885194828) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1022435875822960708) (lf 1941707) (lf 1941707))) (node (node (lf 113811198713999) (lf 3383707) (lf 1153022670414479392) (lf 113811198713999)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 126452159529050) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 7305631306099873546252) (lf 2023603) (lf 2023603))) (node (node (lf 118208171532435) (lf 1026919680013271092) (lf 1153025970023153712) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 125356405981236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 1022413882368851988) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 7969714093854136991758) (lf 2089211) (lf 2089211))) (node (node (lf 88521357582479) (lf 136348368306252) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548349) (lf 963872583160873018) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1022431475628900388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 7231916391796985692180) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3473755) (lf 8560226081394077073430) (lf 1253511)) (node (lf 12416524455) (lf 14362591318) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1117019159478976588) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 1130531063778312272) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 10604306522) (lf 1153035864554209312) (lf 3288473613)) (node (lf 131404458762415) (lf 927836087681400876) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 1117018060235931748) (lf 6107619411) (lf 6107619411)) (node (lf 16712114357) (lf 7969786150348663422988) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 102263507779642) (lf 1153024871048380472) (lf 10805780631)) (node (lf 12416606375) (lf 8412643138097551884340) (lf 12416606375) (lf 12416606375)) (node (lf 14564384969) (lf 1130491477466808342) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953151) (lf 1153024868229808142) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7010483411371519295630) (lf 1144027564110495822) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 15301640268) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 1044959919260631078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 1153025968144105492) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7231817313704694988822) (lf 1138821)) (node (lf 12013838499) (lf 9060614234) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 16643981402) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 1022425979412856888) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885902347) (lf 3359083) (lf 1153024869035114522) (lf 2885902347)) (node (lf 12550758563) (lf 117658348159062) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 1035941171509903438) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 1152999579327774732) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 1116987274514333740) (lf 1153035864822644772) (lf 5570207763)) (node (lf 797232803100295312) (lf 927837185985052718) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443285653) (lf 1022439170599796748) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 1153049057351761932) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 15301910628) (lf 1153030369009254462) (lf 12550627467)) (node (lf 66524279119913) (lf 1144013269855109172) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364451407) (lf 1022425977399590938) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3162439) (lf 8560027923010472411158) (lf 303109)) (node (lf 8412526037914533249156) (lf 9060712544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 139653412798566) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1044959920737026108) (lf 909421) (lf 909421))) (node (node (lf 11610988683) (lf 3424633) (lf 1153012774809681952) (lf 11610988683)) (node (lf 130304007577765) (lf 126454441410662) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 8486529212276024311894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 6789077436038792790028) (lf 974931) (lf 974931))) (node (node (lf 1243022085866012676) (lf 1116988374160179246) (lf 1153035864956862502) (lf 1243022085866012676)) (node (lf 12550824099) (lf 1035923578652721198) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 936826794463068174) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 6936651389728249266190) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319061) (lf 17046683653) (lf 1153040265150922822) (lf 1319061)) (node (lf 94905178124558541550665770) (lf 139650460008506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738332016672) (lf 1022435873407041568) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162383) (lf 8560009907512451268628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204807) (lf 3359063) (lf 7674692293861860409366) (lf 204807)) (node (lf 2751782949) (lf 95668115439662) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 7516930124) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 140754334285892) (lf 1958091) (lf 1958091))) (node (node (lf 113811198828687) (lf 3506559) (lf 7674701306558673305632) (lf 113811198828687)) (node (lf 34637904994343) (lf 126455380754476) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 136347764326490) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 8560009903114404757516) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 98963563118597) (lf 7674737344151785357360) (lf 1253401)) (node (lf 101716973740181) (lf 12080611380) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1022421578950361108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756220) (lf 7674584203072756809742) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 122606352326799) (lf 963883579015348302) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810925) (lf 1116994970223067194) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 1044959919126413348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 1153018271562596372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3408225) (lf 1153049058022850582) (lf 1253509)) (node (lf 15637749925) (lf 15436333158) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 8412679181188222074958) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 140754334384208) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 10604290160) (lf 1153043561135718432) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 94565516967980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1022395190134030348) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 7674674273965792755724) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1105996) (lf 7674737348549831868472) (lf 12416393365)) (node (lf 16577454265) (lf 927840487606960180) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043033) (lf 1130506870629826582) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204310257855) (lf 1153029266276384782) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8191210140627843072142) (lf 117656804655190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866543) (lf 17046683724) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 1022420481317765168) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 1153029266679037972) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 8191291198819703324692) (lf 90119)) (node (lf 158336117121048) (lf 117656804786262) (lf 158336117121048) (lf 158336117121048)) (node (lf 140200551768223) (lf 136353267253326) (lf 140200551768223) (lf 140200551768223)) (node (lf 8781695141208057757862) (lf 936845487771353136) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646737) (lf 3375461) (lf 1153009475872096282) (lf 1646737)) (node (lf 1400875) (lf 113260301500492) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 113256140849230) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1044959923018727518) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 810742494416699399) (lf 8560081973902582349860) (lf 10805715085)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 1728709) (lf 1022407284762116108) (lf 1728709) (lf 1728709)) (node (lf 7986798679) (lf 1153024868095590412) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 8560145037491505184828) (lf 7969822190145161576596)) (node (lf 12819259543) (lf 963869284625989684) (lf 12819259543) (lf 12819259543)) (node (lf 12765696389844703002650) (lf 1022435872735952918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099197104318) (lf 1153035863346249742) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335431) (lf 3162431) (lf 6789122477532624715798) (lf 1335431)) (node (lf 55528894341157) (lf 125351037239301) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 917600) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642281) (lf 1022439173552586808) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3375473) (lf 1153049058291286042) (lf 13624254603)) (node (lf 33538393350181) (lf 125354929586266) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945543) (lf 1117005965608026190) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040714415) (lf 6493920523659648335884) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 11678048302) (lf 8560081975002093977638) (lf 14161191059)) (node (lf 97318323159184) (lf 8486430111093989425198) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 1022399588314824718) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956300009) (lf 7305577264003856629774) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805797005) (lf 917509) (lf 1153049060707205182) (lf 10805797005)) (node (lf 16711622837) (lf 98964368916532) (lf 16711622837) (lf 16711622837)) (node (lf 140202699514015) (lf 1044959918455324698) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178761) (lf 7674539170375017906196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3375437) (lf 6789194535126662774806) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 125353251962980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 139654620758136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 1022431477373730878) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 7969786161343779700768) (lf 9961593089371192508422)) (node (lf 130304812884133) (lf 810742496027377708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 117656066588758) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 1153003977374351372) (lf 2056437) (lf 2056437))) (node (node (lf 1482901) (lf 98964972601396) (lf 7231952435987167510576) (lf 1482901)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 8559964868217642598414) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1548437) (lf 9060433996) (lf 1153043564356943952) (lf 1548437)) (node (lf 103916399583387) (lf 927843784262795322) (lf 103916399583387) (lf 103916399583387)) (node (lf 811075) (lf 1022408385884373028) (lf 811075) (lf 811075)) (node (lf 3326223) (lf 8560027921910960783380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3211609) (lf 7674728322658879438870) (lf 335889)) (node (lf 3825541157) (lf 98966650486836) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 7516979276) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 140754334302278) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574514024582) (lf 1294469) (lf 1153029267484344352) (lf 7600842271574514024582)) (node (lf 91277957880799342247591950) (lf 927836086473424940) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027440328) (lf 126451354222688) (lf 14027440328) (lf 14027440328)) (node (lf 8389599349) (lf 8560027917512914272268) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797333) (lf 12483338298) (lf 1153035865627951152) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 98962489573428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 1022431474555158548) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 1153012773601722382) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 105014032031887) (lf 1026933973664432206) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 8486529196882861523002) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229124) (lf 1022420480646676518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 8560117993903508357140) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 1153040261795479572) (lf 155659)) (node (lf 10805829785) (lf 1144031962157006934) (lf 10805829785) (lf 10805829785)) (node (lf 5033746499) (lf 14362083414) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 1044959919931719728) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3408231) (lf 1153012774407028762) (lf 7379454317793767374980)) (node (lf 11745468587) (lf 10604216396) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 113257214640206) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 5460875833932270125068) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 963864887183458348) (lf 7674692301558441803812) (lf 14027071633)) (node (lf 62125695672337) (lf 11677679662) (lf 62125695672337) (lf 62125695672337)) (node (lf 2007257) (lf 1022420478901846028) (lf 2007257) (lf 2007257)) (node (lf 2040055) (lf 1153029266142167052) (lf 2040055) (lf 2040055))) (node (node (lf 1270064574753816586) (lf 1089626) (lf 1153030368875036732) (lf 1270064574753816586)) (node (lf 855785096216887446) (lf 98963563429940) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690034767) (lf 140754333909014) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249059064) (lf 1153049057485979662) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7969714098252183502870) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 126452763508832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687948871) (lf 126459138850916) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899561) (lf 1022424880169648188) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3482023) (lf 7674584212968361459744) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 125354929586272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 117655261102166) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510992432) (lf 7674512144379207122956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 963865986829303854) (lf 1153024869840420902) (lf 12013756563)) (node (lf 1482931) (lf 963865986091106350) (lf 1482931) (lf 1482931)) (node (lf 47834326425623) (lf 1022408384407977998) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 8559955861018387841038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684845205) (lf 16644087928) (lf 1153035866970128452) (lf 12684845205)) (node (lf 136901614280857) (lf 117660227125306) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690018385) (lf 1022408385615937568) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 6493974571253223391252) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3408207) (lf 7969786155846221561878) (lf 319495)) (node (lf 15503532199) (lf 126452897808486) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 1117005965339246668) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022425980218163268) (lf 1958125) (lf 1958125))) (node (node (lf 87420906365067) (lf 3506557) (lf 7231952427191074488352) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 7600896322462261133356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 139646433230938) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056439) (lf 6493974566855176880140) (lf 2056439) (lf 2056439))) (node (node (lf 1252047977019793414) (lf 98965106933812) (lf 7674692308155511570480) (lf 1252047977019793414)) (node (lf 33538661720085) (lf 117659824472116) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1022405086275698708) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 6493974567954688507918) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615247) (lf 126452763508812) (lf 1153049062854688862) (lf 88521357615247)) (node (lf 9224227824150619963546) (lf 963872580879171642) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 1022424878559035428) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 1153012774004375572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3359067) (lf 8191246163922941165590) (lf 598057)) (node (lf 7046897705) (lf 1144016570537721914) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 125351842578508) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 1022439175163199568) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 113260301951054) (lf 1153030366995988512) (lf 3288473615)) (node (lf 97318524477583) (lf 94565516804140) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791167120) (lf 1035953266137808996) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852564533) (lf 6789194529629104635916) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 102263641817146) (lf 1153049059767681072) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1116991671688069172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 140752723279892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544365527102) (lf 8560117990604973473806) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122606218043535) (lf 113258758275150) (lf 122606218043535) (lf 122606218043535)) (node (lf 174826577149998) (lf 14362001484) (lf 174826577149998) (lf 174826577149998)) (node (lf 1892455) (lf 1022431475763118118) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 8560136008302017871892) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 6051225692985136201750) (lf 548883)) (node (lf 2617548835) (lf 125353386082394) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 786522) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 140754334122032) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3211625) (lf 1153018271965249562) (lf 2885787659)) (node (lf 11745452195) (lf 1117005967889727566) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 1026933972255146062) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 7231763265011608305676) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 94565516541957) (lf 7674728330355460833316) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 11677859886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443449493) (lf 1022431474018287628) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 1153035863212032012) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579275) (lf 1089632) (lf 1153043563014766652) (lf 10671579275)) (node (lf 1107989974287171734) (lf 1026919677798645812) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701903) (lf 1022418280818081818) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 6936714444521079078934) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 136348368306272) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 15435956326) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150634525732254580904) (lf 1130522266342981692) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 7305658338692754096160) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 1035953269224816740) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 117655261151318) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 5903633720499123699724) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 1035923580867362862) (lf 7674728331454972461094) (lf 10182836929063844724740)) (node (lf 1532083) (lf 95665833852974) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 1022421578547707918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905641107641) (lf 6124994650483552600078) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1548443) (lf 1089660) (lf 8191291226307494019142) (lf 1548443)) (node (lf 34638710399003) (lf 12483166266) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457315920) (lf 1022424878290599968) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3178833) (lf 7674674279463350894614) (lf 1368199)) (node (lf 15503581351) (lf 11544018988) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 1117010363385823308) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675))) (node (node (lf 96217938911371) (lf 3408255) (lf 7969840204539308245024) (lf 96217938911371)) (node (lf 26941189349415) (lf 11543461932) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 1144040757645852762) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 7674566187574735667212) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 1026919677798285319) (lf 7674728336952530599984) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 126455917625396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1022418280415428628) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 8560009904213916385294) (lf 2056379) (lf 2056379))) (node (node (lf 105014166282391) (lf 8926494796) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504365) (lf 9371909862027747311674) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328208785445) (lf 1130517866685792292) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211543) (lf 7674638249566820237332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3490139) (lf 1153035863883120662) (lf 1384583)) (node (lf 15637749927) (lf 1294426) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 139646433361996) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 140751447810128) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 10604290144) (lf 8560262115688654241824) (lf 5435957261)) (node (lf 131403519221903) (lf 927836089560449068) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 1117019159747559526) (lf 1761491) (lf 1761491)) (node (lf 2007269) (lf 8560081960708442816524) (lf 2007269) (lf 2007269))) (node (node (lf 12416393367) (lf 622597) (lf 7674701319752812838968) (lf 12416393367)) (node (lf 12416606359) (lf 8486430114392524308532) (lf 12416606359) (lf 12416606359)) (node (lf 16711885015) (lf 1022407285433204758) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887647) (lf 7674701296663068655630) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191075032088930599054) (lf 117656670388310) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 917580) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 140752723427366) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260709) (lf 7674728321559367811092) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7674539171474529533974) (lf 1204357)) (node (lf 12013854883) (lf 136348368306266) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1015898) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 936849884207251512) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033385995) (lf 3391851) (lf 1153029267081691162) (lf 5033385995)) (node (lf 12550758539) (lf 1026938373388664918) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 9150621001731984375886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 5534689831825006821388) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 94566926483500) (lf 1153040262869221412) (lf 1812127763)) (node (lf 97318457409704) (lf 95663954690094) (lf 97318457409704) (lf 97318457409704)) (node (lf 1098997070428668052) (lf 1044959917515800588) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66527500640313) (lf 5534689832924518449166) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102815008776339) (lf 15301927012) (lf 8191291221909447508030) (lf 102815008776339)) (node (lf 1405154423310975000) (lf 1026919678603984948) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825364418639) (lf 1022431474957811738) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326211) (lf 7969669061156398088212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3211591) (lf 6789149499130388987926) (lf 565253)) (node (lf 8412526040113556504708) (lf 139646903238752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 16643981424) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 140752723607612) (lf 893003) (lf 893003))) (node (node (lf 11611021453) (lf 3449251) (lf 6789194540624220913696) (lf 11611021453)) (node (lf 103915728511117) (lf 10604216432) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781587041621250719886) (lf 1026938370301657174) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 7231799293808627335180) (lf 974899) (lf 974899))) (node (node (lf 1243022086067363844) (lf 12080021509) (lf 1153040263003439142) (lf 1243022086067363844)) (node (lf 12550824083) (lf 95665028595758) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022431474152505358) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 7231799294908138962958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12684894349) (lf 17046741118) (lf 1153043563685855302) (lf 12684894349)) (node (lf 94905178115550791936065562) (lf 927843783054819386) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401054597152) (lf 1022439171941974048) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 1153009475469443092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335879) (lf 3408215) (lf 8560136009401529499670) (lf 335879)) (node (lf 3288670247) (lf 95668115603502) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 136347495645260) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1022431477910601798) (lf 1958059) (lf 1958059))) (node (node (lf 6420178585566483398790) (lf 98965106622469) (lf 1153025968949411872) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 11543642156) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 139646433460314) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 1153009474932572172) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 98964972896308) (lf 1153030368069730352) (lf 1677910037)) (node (lf 103915996995749) (lf 139650057355316) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 1022424877485293588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690684) (lf 8560027918612425900046) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 122608365609119) (lf 113258623877198) (lf 122608365609119) (lf 122608365609119)) (node (lf 1423171021246464044) (lf 102262903619642) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 130307766132933) (lf 140752723410980) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 6936804515414115024916) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3440993) (lf 6493974574551758274586) (lf 1384581)) (node (lf 12416589993) (lf 1294448) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 8486466157483194499150) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 1022439175700070488) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 10604306544) (lf 1153049058693939232) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 98967723868206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1022398488668962828) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 8560117989505461846028) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 13825064965) (lf 1153030368606601272) (lf 14563877013)) (node (lf 12416508055) (lf 963869282344288308) (lf 12416508055) (lf 12416508055)) (node (lf 16711885001) (lf 1022424877619511318) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 7674737325460087685134) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140077751713934) (lf 1026938371710943318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 117661569302606) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 1022424879364341808) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227943) (lf 7969885233938512265236) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e27a859b0b0d1dae3ad92430ed5214e4578852903b166c3b447618ec22072984c6f526114c2e021804506620f8c1b753098086011419783a706d94c1e2ea8e8aa60b09746fa4cb5996a01c2981c2eb05e60f4a980c071196a02ea97fc07b00fe0c72448c891117e2142446c8af11194bf673e8e5d090e348a3dec04b11821ef4063485b87da39223d5c8b90f5601c2271c4e310b601c252dca5b07da29a297dc88b117e232a97cc0930096031c97bc7bd11824bd63f4923690d322e44348572a5e705dc04752f185da0962432c8650fab23043ea52ef912621d2964c18125914bb629589dca5d74bac56683d915894bae1ed83dd168d4ba61ed8b068f5b1eb403852e7840a4b4696887d8a5cb0b7c295892e997732ec09c92e390ce1f2e46187ca997711642b94cb5a59e1ea2654c7ed0419323608b814c990b1d546468c7b98f616342c78591190931ee63d8c930b3232ea63dc59b0b3a31ea646c755191a333c643cc870b3e32a2646c7550f6631e665a859319191ece2ca859718f1064e0c987b2a5c32eec62483ed16314b7e02a805707314b7637788b5917e22d436152dba5860b2a96cc8b910d14b5e3f492d591821ef2969c20510d24b4645c87eca59f230c3d952cd83e20e52965c1832593043404752c788e21d0250bc7b311861f5a50aca17142a023a515ca291456023a3d6c7ad027222943e7523d80e248f4435485b90b61eaa272c45d02de16d42b984e510d2216e45c885a8feb22e43fa52c5820a023a961c1c905994b060c2808ea57f06648edc3e523b549f63aa86a524f94af63aa87110d3a1e0a95dc10d0425218645f886091a746bc2ea911c913f1a34266864d113e126242ac88510a920be088808e904720bc4114893915e224a3b5c8d3103a1d3c3b586bf07794ae68ff88c4a56f1abc18382fca56b13d42c68584a567023419352b1919221f2957c8c5109b235442652558b8a4952956c7030d221da2955c10301c14aa621785f2a54f09fc1d852a588de023a3f0c8c10fc14a8e3f792a1a47a01c294fc7ed102b22e440a529d84fa18e244fc89f1192213a40cc87910314a6e27a8534a5331a2c3b448a19142193294bc7130f011e863d088c6a52b13343585293866e4972930c75108f619f49305291853219aa947c75705320ff435287890daa0f4a946c0dd09814a2e0cc9284a51313dc2ae486f91aa21ba3b7c74f0edd4a1e43e85ba910711048ea48718d2e1dba3d2c74d11a6235c3d287a1118a21c494347a38f46220a91fc071247e0e92943c5890b0e18fc35c8758a49f1d5c19b924ea50b1d5c19b83f70799201627c84fb006d0c8e9218804863f0c8c042831e8ac31c6c0ac83988ab71584369855aa507120423f8036a5031d3c38186910ed517d62e285f4a4ff172c34f84410e2e182a93ec3fd0f0549ee2018782a4f309dc13885e8a4ef172c2e78258913b1e9444e864ca4eb193446288d5113921de3d18876a4e719f4938c59d0e9e49bc3ac88c50f4a21bc46991eea4df167423e86970e9e1adc35c876909da1612936c8c910e113b62768870a4d717342e78036a4d31c142cf8768909722bc42552678d5e499646388c91151498e23d874f24c3235c3d0887111a61e9446287590d72161292fc74f0ed5486e2e486832435497638d81590725496e92188d2a4b31b842b15257917e22428ecd1d90c99495621785f4a4a7042419252518c9a21d445788a0a49f0fdc1e5524d8c82192c35882db093d1da63a78768a4971614245924990de23544235247830a0ec2922c86f248723544625241874601c491fc817247b22943d6523b86761b8c09683928bef104422242f180ae17dc178825886e30114138821904790d9e1b386cd06e104de0b38119026e081c91cc7cb0327230c3f541918326003c0c8523781e6080a031c06700c6025405b523586620f2a919c71b02b548c61978392a3ab1c648ea522f8a761504371522ba45643ac22890f0a45b48b485f826f219148b6135826d21a548ae229845d21d148a6021817d011d489e2e585ff0cd5489610c823aa447015c147829104b148862e485cd085548761398271059543b690e90e508ae43ca870d0e121da113c87250e188aa116c870521f895e1054221521d88be116c871521b8eae0a4c33552198026000420f521784be09b485d455180ae09d4047454b8aa2152c371521580b211a40475213a1fe1aac87a5211857e0c9a7ddcfbf0ef63eea907c5cb0eaa1c44371520d88e61cec31c47f391861fca905c011000208a433d822ca413060410952078026001c000807108621e9c41ec8c110791d863d288c50ec1481614982d1036a0f42901c473011d480635384c4a3ff235440e51eda3da16da276c7a111ad139e273808709d947f60ac81fea3f7132c23c848aa3f310ec01b51f783f20bcc0fb45e78b92179a8fac7d911721f028f9c71b0dc547c62d1855ca3df1d3c34b847d0ed21af42c251eda3ae21ea8f5c75f0c820ef28f4c6ed0cfe0f743ad51e78e9e1db43b786b70c7a1d6a8f2c8d7103f232440f51e386560ef28f0c4cb0b6d477e2378638a3bb1d3c43788710f4a1e8446288d70eb218f43b451db85260f3a42bc7bd1182215a8ecc8c9113d475e46a88d2a3ab172c35082570c15474e38a8788a3a3164c23c842f093118ce0418089064d18c6318808d0c65) (ReplayFast.packedGroup 6 0x1d729d9c7af11894a8e9518202a7631b9c9a153af8cd20b3a9d6c08704254eae9228588a7531bec1b553a7810613c2163c2c70cd54e963e587a6a74708dc9d0c6830bd94e7e37e86e723b94e7633b86eb0eb14e6e1499234a7330a749cbc29f10094e5622084baa7271c4434e8780a3bb47742c2863f0c8a1d6492d876881ab0354180539190fa21ec3d091d70eb218f43b4538fa3ae16143228768a71b1d043018565085a14ca9c5c60d0e814e26306842d0c054e1e92d875aa70b087411c5383820a0c029c0c41108854c6e9a184cb2636233a9bfc69d0e22119c23a8602a6fb1a74388860b0c064dee13b863aa6f343d487784931eb14dde4138420a6eb49b42c25373883e20b40385371a1f243bc2959032868b0d142ed536f8152037a9b6c6f30afe1d129b5c7a111754da61418634a6cf1ba43088722a6cb0a0c31c53638f52200412253618a662184439535f84c61eaa9aec2990795039e05480e6862b1ea44068314a6b7418c29591a4a6b349143ad53578f2e1efa9aac6f506d54d4e08b814d26a31f543cf534f8dee179a9a6c0a925554d2e05480e0a6931a949a3c7090f014d1623d88a0a52f1a9494b53438cfa1d6245ec4cb11794d06373933f8cfa4c0c99ed2450eb14cee08280e4a673214c43a53378d464a5a99ac53f0b054c6e3d185b6a60713d4980c47b0b094bc61408634a59311f42c243178f52203418b52b58202023a954c5690e4149ee1408638a4c71c24926c6a30f01214642888610a65492e08180e4a4870a2444d44bd8cba12f2908c411088d48160b6924089c7014427151ef80724c0244fc479113d47ae34d924ca3c71d4492551d18eae4812646c74d23d5235602993349193172498d44e581f61392461c707255123063389262917f16748f748bd8d26474245cc75524f522de3ab930291671d4c8f148af809a3232456c05725e1229613f92c891471d3c92148a18ea24ad2444c109242117662e185d88be717142f9422b807a08aa116c03d045908a601e8228884300fc210441f807e107a211c03f084502de01c80b6817300e405c40bb807202ea0a6c04d029905460268150829f01340a7414b809a052a09dc03b0275031602580c48193012c06440c78096031a066c04b0199032e02580ca848f013c1234249809e0922122c04f048904fe01d813e884b00fc212422f807a08ba125c04f049504f601d813c827300ec09c443380a210ca21ac051086910c602884308edb1d3c3b6484991922122442c8c911111ebe46a87ae90bb235442e479b914a1e6a41bc8a5106d1fde45287f68f6f22943db480b914a202a3e1c8a50f85210645288408f3322e43cc4835917220d23ffc8b90ffd1f6645c87d88f9b22e43e64863910a218a44dc8af1141226645788ac911722fc45e480f917e203a41dc8bf111520b6416883a90f320b444d486d905a21b2422c82d108920ce43c8898905721e4415482590f22092406c8791019200643c88008ff321e43fc479791861e5a413c8c310651f8e46187e28f2b23043ca47fb9182209a3d8c8c10ff51b0e45b86c28f5f22cc361464d91461932038c7b100e11ea63d780708f4f1ea4038479f8f4e01c200dc79f00351e6e3cd801a8f3b1e7400d47998f32006a3cbc797003521c63a78870877b1d4c1de43bf8ea60efa3acc74d0eb11d7e3a6875e8ee31d3c3b845898ea216222c2c7510b09161e3a885868bb7170c2ed45dd8b861772991c05326454aae02992aaa3b71d5c8ed52bf8eae4afa94bc755252d48ce02a923285e309cc17852798b9249e22fbc0590bed49a634b9268a46b1d5c91a521f80b2487a912c27124494836141920c84b3015c12c444780b2111a225c0590895111602c844488870164221444980b211223c2c7550f091e0e3aa87828f0f1d543c347818eaa1e023c4c7550f11474e3aa91d28477011411d43d38eae0f4a110c5cf044110662e6841881c7014c07140e780a6039a305c5cb0c15056e02a815a81cb014c07240df80a6037a070c05301c1030602080c08bd317242f445eb8b9217aa304c5cb0c11181e2e586068c0b172c30246038b96180a11cc045047109060228240847b011411e423f808a08fa215c04708550f2e3ab83ca879b1d5c1e643cf8eae0f3a1e8c75707a147a63a691e88bdb17242f6532580a64c92990c74d2641337e3a68cdea0030114800527780ae49da910c04724413ba615582a71dd11e563ca801a89c703f422884e2a66b037c0559333815a19aa998cc4116320c24571532f888e173420b86e2a65b1b8c0999326a657198c14f829d0dc613f627e84ff006d4ca686d91930b6a4652993c663264d32ee0b5803f19754c9e33080b324d54b369668390a64b04142529323815a0382990c7510ea62f7a157c67b044e0aba98fc33707ee158266fc7510e9e337a98ec0590ab54c6e2e78663047a0b3298cc5c30b8a33ca899c4790996127a7bccf7905be44ca803c3ab200d4c5e38686f30aee1d1298ac6990d222d0a3a5c4f70a3d1d263a486c50e954c4e24080d901654c4637985070dc5401e1d4808ea00301dc013823c9e5b401c796849320014ac6379857f0e811d863a687608b7f16fc463d2b1118d1dae3a6876aa61f05a4920527d8dd619dc3adc74d0eb52046384927c9007204445788028ebb1d343ae51e3851a478a986c2b30cd5)) (q (ReplayFast.packedGroup 6 0x4c5aa46c14700a23e0c2348f8f08ce3e2c1a0804f1ece002402e805f1e6204ec3e8881906fe52347b84a4b8e3e1754525486b906e21aaa9bc34d0baa255a2abc055071a0e241bf87430bfa4cba2a7c54f0aae1b8aa9ac54f0aae51d2a99c20b0fd61f2c09d55318116111c20b838d28e954be10c8238aa5b09cc1408608a87713d4a1d552b867a0a741e555298bda09f42f34b1d89ae133c58e552780aa014c0ff552587f2474aa91c27b048154862e5871727cb13dc9f253598e0a13d48ee5303a6b24c0aa8fd3870ed1547627a924491871714461551b82ea056a922c759248a4b22a8cc7010ad24dae3ac936b0e41545e2f98721085a15942ac5515919a2264356551388821c5c2ac481d8e0a2072654c7ab1951544638793e78eae4f9aa2dc291052a516aa87c259072154362d181590ab5201e07a8311016e4b3c403550b866e0f2aa84c46f0855541e964950590ee233c3af55038eaa1c54a3f55018d1619cc26b86aca9ff0a2c1de54fd8e321b8a9cbc6e129b24e5c1e84885910a22eaa7dc18329f3043c10954f78d1616444608768a4631c3c1d39230a9eb051c9aa54f38dda0f643ad53b98d064ee2a78c40502b553be27384f1020a1312a76c12b025a53ae39a872b0dc553a61728244a9cf03b410154e5869a08a2a71c73f0e5e0dfc30254e1825a04ac37147c7908a1f1aa6fd4cb0f3d53760bc854702b5536e08b813aa77b18d49de863aa9b30cf414e83d0a9af04eca6ac39f29a720643e854d1889e103409c94a7083d091e2f88246a99f1a0c2f454cd81e600e40b3813f0f9e1edc95080070171532e3ea814aa9930b5406f54c781e600e402681170f59531623984f0a98701bc035806729834b4c2b7549f88ea527a112c8270f9601bc0358139027e005c1128422a97f1be42f654bd908a1f7aa5dc40d083d130e09a851e897b12f4261480d8d3a1e22189c7a9101a0c4aa5cc5b5239552de20f94b5905a1eeaa59c639296302242c154af822213c2a56c0830b05501e0449406a9570c9413f82810e9152a62348448a94f20b43e954a58306160aa51c1bd1fb95286046808509dd527e39f8638a4cf19c4933549d88aa1eaaa4dc11109de52660468324a92f0cbca2452598e36056492c8560a92b1c6435082570c090e5e133803d009a058c950438f872e1b541c75493850611d439f863aa92305ac08b948f8a560532a46c71f0741522e10b806500ce200440c87f904920e84308822c8a27160c379870b0dc5140e28185130dc552260af81170272521406354878952038a52cc30914b150fe07f943ea90b1f343e0412f825e1b8aa41c1170271520639586370e2e160aa3fc32f0dc551f610e823ca8f7179431d47b980da01a403782290ff21f443dc94798276003c05b547180da01a4008801528e151de1c183770dc551d61c486e2a8e71ed405b5471816e502409c546f823204e2a36c4a70aa6110aa35c8af0fae51a63e58138a8cf003c05c546584921ec63d887f0a8c71fe43e854618f620922a2bc09328ad517e96787bea82704eca09814ca8bb0cec01b545b866a00daa2cc093019150bea1787c0a8af031c3df92cf0171515605080ff01c1514e36f86d10729514692f91e5a3ca0ef28fcc4fd284215640aa91f8a89f09e411e5267a4ce1d62a26c6fb028e0dac1b7944b84f608eaa24c70f0721511e0869208a88b0584a19811f0f821f640a64d7582de05946ba52a5808e4a926b0c03b007e3582a21c75728834bac5ae8ae307ae2eeaa1fc0a1018150f62cd939ea8771c042b4858d0a6550e637d88050a3d176697d85d89c771afc1de4e339c7616bc7195437823e052aa1ac0ef01da4312a19c09b018d50c607d80f11e9d50be3ec814a9f8700ec01f803d1f8550b638c860aa85711747395429842e09226f8ce611be217c474054278ff21ea2315c7a9106618aaa12ce710a523612a11c63d0eb1508627e855ca83f1b842ae521188c64842a0ec2170451506e15d823aa3e71d5c19b91f2a80b0cdca0252b5a56a0c02a0cc10101c9505e34f82550c15505609d94138f961f5a1abc80f06ad504613492a0a81f1b9c3ae53e9866e0fe49f493eaa81b0f341e786d50cbe1e0aa05c33707f20f32a04c7b70f9d501e0418324a80b0fd4a01c29907a5123623d848ca7ff4a849ff540190ca15c257ecb9919c6089c57e53ff90d615c29fed32b07954f6638793d8a7f70cdc1fa93cca7f31c143b653f784ae0e629fac12902b54fce35e86450b094f3614c93cd26b94d561d39354a7e32374467876f0eda18f49f7c6b70eb14fb66e186e297872f242658bc2a7d71c541fc8782a7d3197c1e953e7866e1b8a9ecc6f527b14f9637d86e2a7c71a7c38b84410c054f8623a863aa7bf089c37785daa7bb0f644595355865e4d5245cc7150d4a22e29edc33904b14f661d38744a7af0a3c18053c587f20cdc38a93c50f052bbe33e8aeea7ab08dc1b743e396da132c5bc433187c60cc29e9c14727514f4635c9342a79f1a7430553cd836e0f4a276c4ed0b114f2e3ac925b0ed94e5634f9394a7931be42f346498c9216129e3c67d18cd4f1632f83d3036e0f2a9e1c7090f094f060508036a77f19fc3ac53bd8e16182a9ddc6ed26854d6633e9358a77308dc2f44aef8cfe2bba198c33107991e963d2876ca4871a6c92153b78df6051c28f53b58dda) (ReplayFast.packedGroup 6 0x1b8ab00c1e52c0151e69679478a9a7534c09f5611809a4a8ab07d4e12bb55836238960b821e13a2b04c4130855581e1ad823cac0b0a0c31b56038d3e1812053c16728dd029605280a70cd558062a195ecabff00ec10687eb0fda1f2c3d58009027157f62f2842aabf7125406355f985ca0312a97c2712a5d57de3f68202abeb124c06347ad80761eb2af9c03b02d611743d655f1881a17c421955ef83ce4dbaaf6c17927e957ae27b8562abd30104083808e894b1294256c4ad0cd5579e23884f0a66f1a8c3c444b78b424cda258c4b1096e19aaaf2c2eb05ee19aaaf1c1e527e9578608c834d0275577e130839ea8f711bca3d55dd8bc60dc2aedc1790a86056aaecc7a910320e7aaebc04f08aa17c43d495d590020922ae9c03d02ca01342309410aba3058408f92e702954b8e09c92e30add15362a6812d02b54c8e2599322ab9f099c1cf55cd8892112c043802f01c5572e25a8442ab93060c9d6d3ad2949571e12e82170459571625a934aab8713dc2bb86f30a3d57060af811728d556fe1029239027156f623184b52701480e0889202ab770bbc12c802d01c556e601f8459254156de04d80c4ab6b354c2f88d62ab6714ac6c555b1a43a22b41c9553f8d5654faad7cd170b6a346aad6cc230c1e3092ad5c03f254156a6054926aab4f14aca22c0ed288956966d185b51b3d566e331959aab470e9c5e855a180aa015ca29557380a601cc18283249c4f55cc6e58e19069e355a271c6590cc212ecaae82011bf638a47108e1d1c4e1aac2d984e2ab3f03b469f559d8cc60704acdc2d1289e0b3aaccc6ab1b75565e24380f7017556560da81c11b21564e1a58169027556460af958f822e052aac6c6d10dbe0e6496f8153264d562e36886df03b607541cc55898c2e30baab7c471295d31d63078c74aad755ac72c84571ce54c16ab793051bb9561e00a8228ab0b0d3ca0e558382de059c6b4558181fe028406f557f808a0104168557d902e0e92abdc0f32af3025405b544f8b92173ca27557781fa03bc69f557583ba0c12ab9d5731ab20d246a8557386960d346e655719c6216d471a556f84d2098c6e3556d807e00f46e7556b88be116c7285565aaca1e9aab4c0f301f6345aab3c7ab0f4e1ed4a3cc7cb28f155963e5813eaaab196433084bb2aaa35aaab1c36317a1558673985b51d01557e05080e286271aac189555daaba383c12f8df4aabb09b41318de2aa6b119ca9a555baab639a42d88e6eaab716d42d98e7eaab335a42da8d66aaaf1f6c0a644e3892200ec2e58c9d1b5e378c0b384e2aaab172c6b68d671aaa354c3558d63193b12442f88c9c9977046465d4821913620841df4083810a020c1d85553811602341d84865829a21942b74c398c1e30e2aa8c0eb2541553e0798095016e064e0c98204aa9b532c3f44bd18b92173c5e8554baa96338430d8ce6aa97184430b8ce2aa9312a422255478baa36daaa2c1610299550e41b87daaa8301440268d80aa7f03e418b553d8da21b742e585cd0abe15742538444aa771b4436f85cb0b9e09642018392aa7317242e7827d047954de25594548b0f163427a8586919301ec042810b02222322a9ac5cb0b9a14fc223431385be0c4aa71d2cf016d3a0e7418e790b6a370aa3ac46b0855258e0218962a80337746b6834d1c514ee623592c6a6db17242e5807900ee18d2963c10b09e148f60c2808f04fe09ec1664c87821613a25ecc6d10d9211cc9634bd184f608f25e7c76318f6321a525cdb31b5a0d346a749b19cc639fc2958d8892c70494051926a90f317242e5808b011218d240dc473022213ba300c6a30b4e474a2ffc68b0dfa497a2a7c6f9277114762cd859117a1142e5e7859517b10e361d8871d28020532030c04d00c23d221aed23d0add0186028804f1f063d9c1c685fd0bfe180428e80610e82538c3a140619a92352c0278f6700a23e0c1c686010a3a17f41ae850b00c23e2c1c4824f0a06179c2f586832a5d018628585d1009e3d9c1bf8f7100a23e0c1c685fd1f1e17bc02e806100be1c7c314887910360e8a285c35d009e3d9c1bf8f711a92352c0288f83071a180428e85fd1f1e0dc47b0854f1f16292c38f8963069a3cc428594748a9f013c7b3835d06e23d846a48d4b00a23e0c1c686010a3a17f47c783890dc6140c282854e8a3b01447c1804f1ece0e342fe8f8f0c020d746a58d490d9a1bdc1bf83711ee23d8428e8f8b0a06145c2a7cf7d2a6e3cc21c6c35d009e3d9c0288f8300aa352c6a4838d07120dfc7b8936d0a8e153c98b8f8b0dee0dc44d88f610a3a3e3a9b6cf71009e3d9c0288f8324223df49b686f30dee0dc47b089b11f1e14742ea8f8b12ae145c2ab49b184ee26c29b6c0511f0648447b8804f1ece352c997808d08ce11a49b68f8b149654c61b8952f291b1a0c2f34a4b9f1e3df47b085eb149526c623486368a3b1bdc3798a4b0e3e3df44b1851d0aaf0d34798435d809e3d9c0288f831a96352437d95350df6013c7b380511f06352c6a4855706ba05dc0bc95311ee23e2c2fe871f1f1d0d762ab835d291a1bec0278f6700a23e0c02a8d4b071a0e241bf932f1ee217f47c7871f0b063e2a2abc9b106bb523437d8341009e3d9c0288f83001201746a58d490e3a0d74798813b0fa621b42ab80511f06017403085210a8e15c47c5435d8df6155c37d854f06ba))) (q (q (ReplayFast.packedGroup 6 0x48e410256f78b8a5bda3cec8010f395c0e266968aae0310049fb56ff8d262272b7ec15903f15bee38c8608adf31a9c25d482b90561f72b7bc70711690a461998290ad971a74388860485230a44b654253852e094c11056f5808a01041644c738d4a100c8e9466f8ce619bc63956f38066068a9eac12f03451be637c93d4ade3042406054038d02226a9cdc41309050f861f0939aa52b1a3494a4cf78c3633da8e1c3fd28050fd61fa91c2addf016421f8036addb0cdc92e931f2dd709d412c56e985020c9a9fbc71927ed5b9e0888326aa5354a431c85e6a4f349e412c56e583320f3ab71c17707615b862f491df0bd95b7e0818326adbb0664b6d540583325012b6dc33707ee0f4a946c6a725195b6614c83fb07a54dd640e84f50b364dd446b56d7913a229ab6ac88d1132176c15386aeada705dc0ad472384ae1c64a4a83910c1a0e6c39156d18c1a1abab67c12302b55b3633b86eb0bb54eae23d93ab27395b2e118822090431d4c41056c9850618eab49d3eb0cbe5a4a95bc6a1292a095c30692b6ad8f0a4ca855387a70e497ab62d4f325724f72a7fc32b07ae53faacec6512b3957fe0b395fe8a27172c28951f98b4647e29fec75727f95aee33296baad870584b154025aa6a0092b2cc16b2cb1575e13195d6aae701dcab955bf82ce56faa83c58f2a0d535e0b494d6a90311b4a40532b8eae4caa997c059265d227e339889ea3c711ec8f1486b88a621aaa5ac45729695aae0b896aaad471184b51566184c65982a7ed27729f9524622994908a3b0584102450b8a3a142aa63c161298d5b060b694e6a93f0a0ca4f54b388ea52ca09bc03b026d5ab60b296acad4305a4b50569d88d65a72af0c1692bc159b6078966cabeb03c4afa55fb81e257eaaf8c45b2be1523e0b2948eab0b0974ac255bb820656eab5fc1670271515e0759456a977114ca5d56b782ca536a123c263048d539613394e4a6cf1bfc9b356a582125ada99dc4ab2675051613e96a4803f051400f560784f6581ab12c1732c4951ee13e947aabfb11bcafe541d84ba5072464c6511191566e328959aab8b07a4ae25497874e525a461c693118551b6232946ca82f1c64a0b545981d65162a0dc279283550d60789434a86303f4a184aef8ce22bba457c15f115d22b613988ac911309fc444406180960182aafc0ff2abd18062028600901b1c4440653a38df24e8a9c0c463270117de23185f6a44b011491256bd8d4e037418256bb825e02c40d1569387f2542a19ac3352d254b8e0b592e2ad73208c468875c841f0844107808ea58309fc96046078d42181ab5bc27905760c9ab5ac27904715ace23982810c7521ae0b2840d0a56108c4358570ad631bdc2f556af88ca129c22454b581ee121c21294b501755ab6295811f02995aae38f83a2a67707bc99d53c984724f2411d56a984c6175410b822a8843023404386a7064901be0378067017652d421040c98026032217cc29b05f24cca9a5c105095607a49a556a78d4e12fab52c5e504795a8e13781710f55107e01f88350f56003420f485782064dba26fc0eb012612542d995fb10ae137aa38c65f0cd213123dcd4710f715a861a6813e8f7b1fa400787bcad3f4df4318569d808e042c047802908555a6e08280e2ad33042c06052038502480ab4bc0b1015e19aab4ac10f09e15a4e1998036ad2300d411d44898cfa11ec244568f8d4a101c3c1568d86660cd4941419d833a066c93548d582062352b45c47909115a2693286b0ad0f1b2c3698744ad0b11942225683a866047ca1754ada5aa1f54063800f02950c0e04394ac85f70c0c32f82faad030fdc198567f8b8a1a2444e535d8c5a52522eec8cd111a17728e1c33726b946ee33894f29f133e248e184932375563e08b958eac4f115c20684912c4d520e0af9482a46748cc2a686e2acfb154c0ad567b908620041255679854208fab3bc7db0295580e2ea8b548263110cb018446825f04c40975675812659d2b30c2e52cc159d607580b8ace71034b215671842e09120c9c193017159be233808eacdb026cafa566b807203ecb34c1612c21599e1c086e2accb0764109553783de54dab31c4650952110a992c45b254512b6a2a9325095959862f8824a8e631cc439494e0ab9f0254b24402588ce060c29f8024a873025407b8cb52c910b4e1a695ce85930b2432b82d2804b144c223401f8056009400f80312871597e0a6965da97a10d2b2dc5b50415550ea1795b6a9231034a489543084557a60c195e8a9fb00c412c833b29f959662b8946910cd595e10694790fd559560c2961aaca711a4223565188ea160ab27c239291a08f2aa6d54d04055936b18813aac971b141c1836aac9303dc24380b8ac8f025405c56458e26168499b564388a210c2b20c283011d58fe0c1963d8202084ab1dc183042558e60b1826f02960e8cb1bc8190fb9563e0af81390f921f54ac753f5839a4fd2b1ac09301d6031ab19d4e102b54a7e101929f074558c63e5838b8fd6080a1c3c38707161b8ab17c467088558b63f5820cac57045cadf56298526493ab13c5310861589609181ed02b5588e1be83730dc5588613e9214ac3f141428b9476920b1c543c24903920a240c047561d8d461e1ab0dc283076158663e6813eac2f11c42c1549d80a25272b0ac01f004a023ab09c01d0046023a1b2c36506b6) (ReplayFast.packedGroup 6 0x604e07181f4b02315dc3a0543d89ea50f2c07cf87092e46e29b5c6e726d560368e391bf09263e32c05c58f09966026bc693d1a4da1e849e8930083fb1a5c0fe58078d3a1c44b87580588ce11c425d5621808a5882c01c03308853bb67768f0906f23bf2b76c1590b460fdcb6d97eb053e5bb427e9774b00360042ca859b1995600665b8591195d5ffe02a80590ac55ff637991f2aff7168c0fc566f80b259ba977c47d11424bbc92a57f982ee578a064c0710f5621143e080c9086518161188604afef1a643b544a188fa5b3499c84a0afeb1194223476186561bb43b057f38d761d6a92ac70724a91dc63818770a4eb040c192525f8b8619dc93a927ca3cb042ca6246378b96172431b476b8ed6497c35d91e4a4bf497c35b876aafe34af412c57ef8ce21d6abf6c27d04755fae19e829d07a549563499254afd31c14a8f57e78b361c148ee57e5814600dabf1c6fb008a010c1b64c7998f631e2302c233244a182cbe68604afc314cc94d8433297a052a3ccc7cd0f32017409d57df8b1a164c64557dd8c36184461b5465842e5194a0e57dba4ca5e2abecd2b924f94aa638092a8afaf11a4222576b8ea65daa2ecc6770bb24e72a8bc6ff2a2d231e46385baae77456c2ea9108a82f040c177973a918f231c9ce47238dca1b34391538f90de4e3a71dd77508824e54a0b81572505191e3b7876d0c8e38eabeac7f7102d2aee3078abaafa71a2c3b757d18cee4912be7c5a72499593608c81672c995f36234827d0c755f2e34e9732a6d71bfc338861726d517d612185f4af931a5c2ce8768af6711f4bd94cf58c2e183c67a57c78de61d128f6d76909ae47b2be2c6a309755f0e25d97c188ce111abdfc1bd0a3d4cf633e86bd0d6e4cf498053f1a4c24fc43b688770d7a5dda9ead69727a95ef60868326af775024a4157b982525ede05481a2af6b124c83b564188e65902bd9c69726e95ec63459374af5f169c93157ab8b2a5d763829298ae83133c33885b7118e1d62a86c4052e815086202890483fb1bf43b440af82b21c6c2d186a701ba10048fe81fd2eba5eac128824d2f5a5084a86855d015e10dc3708301114a0e4abd6c183011e119c23884bcaf5710042d192590ac25af421d829b28b95d7606e86a7021e0434bae57a989ee15dc2ae57a78d721d62bd2c7090f115e8e04980c4af4311b4023805302064b0214cc3e505314e960b5811927490f3e084832685330a640cc83ceaf3f1bec1b756cd89ea166496452fbad9a4bec9ce579d88b211742444881910216dabcdccb52af54c0e2cc9302af2f48e409f545b87ce051c9d197970df210a4a2d5799822e1eb2bb2c3d916bd5cde2e49764ad5709bcb5553598b224d622fac7030be95c6e3899736a7bf198cb8d466f8ce219ba33dc67b27bd581e10e9606a9bf013ca6f438d82ca0e32bcbc68307ce051c9d1823705a21be421480bd0669176e30885db26cd5e560b387aca73702b49cd579388e213a2b94c7112e515e4693688a08a6f01440268536af1f0374900568b89965a2abc6c87d0b6d5e2e34684cf0d595e2634486ac957f2af430b8abeaf0f30d430d8c42a827045ca0952958ce64a52bbac7172ee9221660085911805176e44285daaf0b104421557838dee5232abac1df2ae95e0626786b0aeff135c33986b0aefb1a2c356486582ca2192b89c67d2e25544e2d195128ceb1d4c14586751135313626784d718992d8626b8b60aef703e495145db8dd219e42ed57798ad216da9d2d3a502755dde2c89300a3c3165c8f057758882158a158c2b1057a19aabb9d25b27392ac630b8ab08ec31d841de57718ce21d629d9c5c327664e72bb7c05500a607d21abc3571195192623c86ad27121262104c8cb118a22d44378648840f081c0328208aedb11cc274576b851a2272a01c47928055da637e9298aecf1a2c40e57658b965d8e3188e8aa8a31bf41f68699051a5142bb0c3090d5d5d7e08295e6aebb4a34badc6690601221e8ff8886aeb30a6c182489d8d3611e444e571188fa5c42babc7150f0b1e0c3c286a30b554b46968814eaeab03ec13792a2aea7197c16756ff8b8a5bfa2fac6910be95d462cd8a9cae9f0fd4a95825899c3186c67048b387b222caba6c32b276653caba0c7152e815d2e3c992bcab7709ccadd5749ad2e072a5b9cb7316cd5d1e10e86e2a8bb0ce4a2e5745a32a466438f917496e72e642668b72ae870d7c37157418f261e12b9fc04500860dbab67c1732d9d5ae60d581fca3fb10048fe472388021c8a9c3c68b0ce24e1a459d6b911655cf655a8aa50b3a2a4ab40c1992d015cee139831cae73070c72052918eaa1a949485499810e5262b9bc5a50f095cd63bd83d2ae6710148e95731880a16948e9572f83ea1dec0fb5415822e057ca0a572d880e5cae2d39336ae531a74301571d8e261a94b8e572791322202b8ec5a52e395c9602380450bd95c8e10081caae430ffc95f571f8d4a5c76203878889ff055c27f8132ae371b4419b83f72db6068496f819f24d54cae38d932aae3306641984cd788024ada59ccb3904ae335ab8bc16f2a9d1bd638786f5074e1d1ab8ac8330c510f3e1fd83ceae2711e444d57118d36226ab87c05700b2182ab86c47b09155c2e90884baae13086412c52d7a5ae08120c9c09501e6064aa0ad41502955c1e08c813aaa6704640b39532ae0b)) (q (ReplayFast.packedGroup 6 0x9249b487cb00a659846e796051b6e059ca648041014249ac08a81c91c5e62061a7813aa99300ec61e8de904921fcc9b496611b9e097493a804f2c0a36dc0b38d13299238bcc4082a1036e5e6ac40cdcf04ba040c13f831d05aa4d8ab30c05304fe092496785c90b9e01145e8823b28360d041508d1328f255e40af8d9b2b5235fab02c2490fe630f46f48dcf0382344cab6c1c31c5e53261569584a6d3394407b80fb1a2607046db4c3da4ea394413a9277187a03f40788dff05de34e293ac44d24e930f661e837f1afe057cc429798987b09d493b82d50b92173cc4587db0f864da46ff82ef1a725e8c0658d13091e124ca0d8e4f1b9e30f41348e58a6d317242e5826504da373c72c95a30c6109263eb988b04914c7e0d58d9aa4eb17242e58e5108ba55ac72a873f2c091ff62e485cb0d56620472c43e183aa084a124cde90ffa1b4432c988906f609243c48e5b3106396413183e1048a085c6e795a30f1d0f8672182d505ca0b7469c8dff04fe49d2124c37b1c861ff436e86df0dae17242e585cd049201ac0b3816b1b6e395401281d92bb6393c01583e11cb21cfc23a960487c359842f88d3904960404a64424986f6390c3fe803b0b92173c9b4988f263e3964c2898870492085c6e7804517a209ec11d836107c238bcab68d3901de03acc48556d80aa172c2e695a91b360edc5da85f11c9e12d42a9844a849353a412482451a7217c416a81ef01ca12d4727531fa6d20dec721817700aa013c3fe8283263e373c10b94e9048a34e416a82dd03de037c6ff801d0142584c689844d2ada1e9a98fc2830b92173c02295a3011e4c7c2268e510f4e03dc07e98919a26506c6ff588f84c6620c72c53698b92172c043988f04c64da472c588f81d2021c1bd8e43009e1ff42e485cb0f4e614472c96052b461cfc6e78e55042e1174a748e51020a34e2c44c7d73111623629085cb0b9a14a42988e552f82393ac45c37f311356446bf5887809e098c3d35885809e01346f4837f1afd620e2e485cb1cb6620639d8630b053090cc40810d07361b4436f9828b1030e6c0ba9452aadb03dc0758e511a72014c9015363809e373cab6821726c56146226985108aa61fec188e4eb0fb1b7c364880306d6513ac3dc169073d61e60de8db6b0ef0704689587582ce04eac39c6ef054202dac38c2ad283961be0cb926a8c272b6c3078613062d61b607680f91a6161ae308860f187d61a66bc81231aa9619e029805706095d3e36885c90b961b24ba78742b0cb526497858638086173c2e680a9024a00dac30c1ed02655ba6beb96e8b0bf03b4c2ed5b501895e1e36f85c90b9e1b24bf1836906d6506cbc3585b8126201aadad2d51be31fa410148679be215cc43387cb027656d46b65817b02e310ac2cd8551cbd614ec298db8b0af118c215542ba856118422f8e68a85750ac74058559ce617c46f758539b5e17c46e045dd8cee1bac2ee939cb0a3116c2308e54b09f393c2ea8dd0b09b09fcb73584b9d16396c2ea8ddeb093551c6e0582d8cc61b7cc1658478b92172c2399368a9ff076c90448878cf6221ca7f46ef8b92173c37758459baa341c2438dceb08736c41538db4b083343c71784871c6160fe6828db1055236b2c1ec23b06c20b3ac1dc27704b120ee33d883b119647a2c1ccdad1b660d246da583784e649da95ac08500f64ad2c1acdfb1b960aa4686583384ce09ac6e45829b0520e42126c24d050960c62e585cd0a8e111ac17cdc70baa37a2a3ac5c90b9a51d2c16c19d07a160ae36886df0b96173c1c988ad28a5551eaa38dacaae355c46da5829ab320e52c13c03d04ce32a2c12c27d2c4211d49de582383de576ac10cd011b06121c6bf581d82de32a2157c791055d30d604080790da21b7436f86d70d9206f40d5932c855f0abc6218c351d1630b42e486dd0b961b2431893690e7e11cc23797bf1d050abe36885c90b961b2415786310f221d1423a863504fa6072c0fcddf1c260aa4690581d8dbe1b24288836d16be606e6ef8e2b069a35bac0cc6d10dba1b7c36b86c903ae074499657d78b92172c995c08726555f561d097d5283930f62e585cd2fad30d62e485cb187a30d2c0bcb1b06122b9261ec60f187960563558e12b0271e443a142af8f220ababfec6d10dbe0bcc1778390af0f048c993559983ae084a401c5c90b9e0ae4377c27904750d566e095991b610abe36886c90e8617247459787188d089e19586ef0516089c157880306a95e6e6db8d131b3603cc0b3979aaff7003cb5f574f8e8a11d497855a9825256a295ac6590cc64ad493b53fd88ea18d2995c0850c6947ce2e491f2a63f11cc31b429f81e6067e0b382028107067cb40808283430a7c0d096daa58b3fd47ee82e11e614a4e23d847d17d947ce27b86f723e5493e23892c489ff42cc76f82a921950f1e587830915ad067e0cf968107ee4a4c0ac8337263e09d438d92df03325fac1e983c726560a7c36587370abe5bbc0e384fe833f5a0438d833707ee4b7c9498159250a493c9fe819f0d961cdc2af56d9a2ce44741548f16878f5b64bf58258853b00d412a8444833f067c0d09681263e0fdc9498275078e0a74b77974eaddb13dcbfe568183320fdc19b81592db20f340e1807b003a5fecc094083a63e0fdc94982750e360cdc96f81592d020664aa980832db20f4cb76820f053e) (q (ReplayFast.packedGroup 6 0x484499384c10a32154c0994d818a5621926bfc2af0da21b742e585f70ac631ec3d9c7b3179d357e73784931cc5176637585d8936326c46af85270a5236026afce610a62361a689c17527e915be02a81291bd10c4e39c863085a7125424b8e5e8493517c05b413588ce60c2051c0a31abe172c1248e590a420c4c72a8d7f0aa6393c02884530362071c0de81c51b3638bc6db8d1302de00e407981352af61ed496c87ab0ade16d47288e5b05a6386cab1837f241a4c1272bce57185139660518d5f26d25b3c6bfcd7f0146357c0d881bd1cb2366a9b4c2490146357c02186610cc64da402a81730246578c0f7926b038a02ca9b4cd7f27824da46cd53c18492028c6af80430da21b7c092819703d64b7c93553698146357c0de8e599cb236da97fc053278137c63ea8df09cb305840518d5f038e07147178d1301e604d4abd838ba59e0e2a72bc5c90b96552a6ffc12324d5373e1708b069a73048cc1142498146357c28882491cae028c6af8e550b6261e2124c0a31abe0c4c72a81b1038e06f40e28d9b1c5e36dc689816f0491202e02998628c27172c2e697f48627028c2888d5e8493553c09ac2a1055a0aac6e786ef1bfd028e12480a31c3604d413582671bfe61f46e742498492028c70d8169062635fc08b880b1a2634e409d93690c2534e60518e1b0b92173c1a0834d0696373c71782c5047d202e1898d7f022e092472880a31c3605a42e480f70c2604ec1a0834d1b9e0dc4a294613822e013472880a31c3605a401d85cb0b9a1f243e787d5254211342288e4f088e14840a64313849239440518e1b02d200ec02a880b0c261f3ca0b944b1a72012c3d387f30626373c1a695e10276366c08a8015045237a468982ad25fd37a62e785cd00825f92189c2491ca2505c40580a31c3605a4a258d390c261f3c09a86df0d920c4c1a0836b027604640db8d9a8627028c09a987d1bfe012c70d8169007617242e783712a7208fc6f48e5905420c4aa25c2491ca2505c30987cf101601540518e1b02d200ec2e485cf289637fca648dcf008a56a46cd811902760d041a583712a7208fc7178de91cb20a8416298871a264b3c3fe54c98c261f3ca258dff04923944a0b880b00aa028c70d816900760d34af0813b1b36002400a95a90f4e01043f98d13055208a2a25c0a31c3604d4c3e8dcf2bc2366c0f097fd10ad505e0518e1b01d203f407880f701f637fc69c8d131b6e60a405081d51bd20bbc06f461384924da4309536384e630f617792768c2700ec1248e511016028c70d81692542013c6f480090146386c2e4861306e2373c1a689429017113422e845130fe3952309c34129ad09261248d9b0232028c70d86130682202a309c0a30492366c08c8e1b0c26202e16994d68ffb025407a80b68c2709246cd80a31c360b4c0b4813500761b4436e86df0dae17242e585cf0b9a1b241a6834b1b9e38bc022987d047a54e4800823f06e20b146ff808d1cb20a846f48d1301ea013cabc87b50f565274c288e4f2a924cb2124c249035636da124c0a31c3605a409a824901f203cc0768dff1a2634e4c3e80410366014c9a595a91c4e395c6bf988d28250b4e2e485cb04b609bc72c84730c6909260518e1b02d2080c0518e1b0fda1fbc40582491b9e184c1a082d28c27028c70d813530fa37fc1358169007617242e585cf0b9a54e411f8371047a39641508de9011a52741888e4f05be11142548d3885a7028c70d81350492373cc3e8dff04d61fb440a987a84931fb440a816905a5028e72d80a3049236dc0b38c3d0ffa00ec2e5920d1cb237fc13680f9310a198c2e486510b9606d40db8d13059e512c3098adca5ff06dc717527584da5272721c093016d09260d58c3c814730f412487cb0b92173c7218d130082028ca0d81b31b9e38bc1a781a71b6e059c09d8115022e49ac02a8d7e9c871ff412492cf2ada49d469c80931c8602da93ad56d24ea1ff4c238e59187a09243e580532cc202a46e78269299236dc0b3947902760a8408a811724d635fc97f9851282e0b549b18de8aadb30f407980eb1b6e34e4a64c181039e4aea98fc2f32bdd49d61a08bd11b9e0d3c71781b71879390e150984c987b30f41248d9b02321f2c09e4c3d987a36dc1a08bd11b9e0d3c0e18e2e987b366c12487cb014d1ff609a803b0dba1b7c2e785cd1ca249d461e8de9009e4da4a648dff04be4c7c6db81672ada390c3fe82d505be34e402998732f36010407f80a1006e618406f579bb0e64c7c61e8de9299237fc12f804f24ea00ec689944b2f3561cea648dff187a37a401d804f04924da412f931f1b6e059c72892752ada390c3fe82df1a72014c16a87cb0b9e1734af780a900f600dc08a96be8ffb39443fe9275062955b612f804f05ba0c543fec7fd1cb54c7ea648dff04924da49679877289655e498f544b8b92173c15082a92896373aa64c2490fe630f46f49369259e532469c98751a26024cc398db7016e0a84377956d1b9d61cea648d3930ea344c0498249187a37a49b4804f24ea3944967803b02ce61cc6e7967504ba1eac3f687c1018e132c1025875a99234e413f8c3d1bd24da40279275007617242e7941b0212373c12e9875057e06cc18e8d9b05aa026c0df8db702ce1eac3e080c4b0eb173c2e4941b1b9e09243e58e2f069e06d40e08d9b1b6e581608c9874a993) (ReplayFast.packedGroup 6 0xe44d8942b062a38740288ca8993f17dc36886c90e8e028c64f8ca70a3235a264fc5f701921b4436487471362028ca3a942b062a327c653c71f1851327e64f8e608bef03244d880a328ea50ac2e5955b2ac23254aac85f71c4a09bc64f8e612422154ca638d86993f09bc06480f3007217242e78051293a1e9c3da87cb2d7e04fcb50800f06823764b3c80b68bef032405194752ac23254aac955b01e600e44d8942b008e16d4710871f04de17dc64f8e5f00a21e9c03887cb10da196433094830ae2360c290805503ca56a425f85aa993f032405185cb2422154ca638d828bef032405194752ab603cc05a85cb2b4a327c72f85f7096a366a64fc11900a21eb264ac519014531fe2e485cb0c6931f632c86630b96173c13a82590aa20de40889382987b341cab18d0c986b01546ff4bcf81f203cc6854bc582de05846c34b7b80a2013c6f54b75a5d630aa4d8c16f123705b4712422984b649dc98241b3a5ae56da0aac0fb2b3d046e74095b31cc903260d980a328ea14340648229035607040de922101160234231942b0202014c02386d10cb21b7433185cf0b9a046c109803703b607540ee80d7262655042af8789136249dc1578d7f1be636dc7378e7f1b123a1c6b58263007203dc0b59352819306cc06480a3008e1b4432c86610cc61b7ca3a8d3f035607040e19221062a34a40598d3507a201e4043808b186a34ec25f926b0426075c0ec81551a6e35143c483b718f612445e24865823e2192114caf7014506ce05180c91a5617242e6950928ea14646e08dbb08be353c0d98d0501ee08a448d816902d636ccbd08dbc92372dd46d693631b5e013c6e08269007a011c3d387cb123651bc6c8491ba6c636bc02985cf0b9a02a4ad480371ae60454a6f42299b7606cc68280f71a9e370422f8b751b5a09a401e8053008e198c3288355307e0b3448d82292b522b3c6b94229923634146a78d912af21ed411487aa8367353c0d9822982d614346de41b380a617342e78047014200dc08a8d4f1b7637045ba8dad04d21b7c5bd80fd1b624d8c6d78217179e06ccad488b7187a04ec3e787f704520a84a1f4c3d9a9e36b41a0834f1b6a0afc1f441b39b5a04546a786dd0dbe35cc09981b3299636d43e49880979f014c2e685cf008e028401b80ff0dba1b7caaf80df179e06540994bcf8cb219842e581ef02aa5c2a5bdcb7b00a617342e78047014200dc08a8d4f1b8236ec22f8b751c3636b25bdc5c90b9a0144c2b8db896eb37045ba8db328ea1b44364850d1b7a1d1c38f8b7b0a3261f25bdc355187d2dd66e094751b76117c2e485cf0b9a09ec5e8956304760d041b08d4f007614346de816b16ea506c2158db108c6565407e826d1b7201449d24b7580760a8422f86630ca2341416780f728f2621c61e8dae85a71b7436f81d5039e04ca08dc0530dba1b7c1098b7503aa04ca064c0a30192046c0518b7b0b96123c2fb82d31abe030c2e485cd038210ac61a8087011659925bdd47501452dde0af941296eb06541094b49891e165cb9e4ac9891e165c5e7411d9a2a125c68e411b8b96123c2fb8db909260472064c0a30192046c18a8db88237028ca3a811a832b0654c37411b81462bdc0de81c101860c546b186610cb212fc08d80f10096011c2e485cd1a2a024c2158079011a11b4730816b186a06ac0e193271b3a60b408a946f15921f3c15087b7016d0c562e485cd30ad046e2e485cd30ae397a064c0a3023604740de8af728ea39cc22a8661085a196406184bf0cc6172c6b38b491c8e032418a98591bde0c141728b26862b0dfcac78d828193391c6b3803b1ce61154330842d0cb2030c25f804b0cc61724710826f02d22dd470283012aee0b8406483150c1e2c925bace211ace39cc02386d10dbe17242e586c930fa37541b6834d16ee2dd44a598550c2209cc5bd874708da4b2a5a4cd670cc2196406184bf0dbe172c2e786c9169222b4c2c8c7d1c4261f46ea836d069a2dda63ec5cb13d6043402381c1303248225a4ce730096030c702957704da2d24567837b1b052d262868e211ce61b442e485cb0d9239a43a3871f193e61ac64c4acf82be5e623e2c8010f8918560ba95988bbb17242e592f0823b51d46dd411b885a012c06180a30da2196433086dd0b92172c26380f108a212fc567850d1b7a2bdc6e085190236353c6b9855f02d614acbcc8c7d0c2a31fa08dcacf0146131c330842d0cb2030c25f8af71b8214346de86d10b92172c364811b192a614c1bf8db30e8e1c7c64c411b8146131c330842d0cb2030c25f8acf0a32353c2868af71b8236f467c80f100961b442e586c902363284c298611194e0dfc3a3411b82d600ec22886eb273a177446582692be601c400b811d0236211421996f72c852bde2e485cd2a112b3e0518661085a196406184c7097e03c402580470da2198c36f85c90ca2173c2e681c10a1a06ac0e181bd01660f442158079010e022c046846f186a00dc08a8ac905420b3c95d959902aa07643c482af1b6e024c05b945f2be92b2636f85c90b9e08eca268acf15ee37346ec8ac92be6389c1bf930495ef2d2471a8e3d04d257ca567ccff1ab235441568ac915ee0f645674b49869e2b265a48b7d07b62b2270dc2690f5937a674598151cf136de68d8d171a3a16bc5e74d9ba8ea011c32c86610dba1b7c2e580590bee))))) (q (q (q (ReplayFast.packedGroup 6 0x350c2958431107e209c21146c381da000c189806701d2175c69795f10be2210c40094288baf015c2e0d2c130550ee603280691361064623292c683170714692409f8952027a04ec1b501390526001841b309e17c4c17409d80a60104050926b0626027495581530add027e2e585cd2d0902760a4805300820284935811506264d8c2ee85cf0b92506c02d806500d2019c0748003007e1b4432c85c1091e12ac254818b0f2e39946c58df51b4e377467d840d186a28b410b8d6d0f12392c15787650ece222409d87c90f9e20f43f087950fee10c404f809d2416571c296859b1136175c0c883b90d8522266b685cf0b92506c6ee834f2802222471e47978b9e0c4c2e4941b0bba0284029804124d604540a4848f095612a40c586d126c6019c0748003083619642b78a2d0f121e5c15780df05aa28e4c17984f2be217c4b3d4a398b922a9c2c88aae945b07b417980de8adf1b7436f856e8f2f0284029804124d612ac100815303f1062e36f831326c6016c001803f0cc617242e58df31bb636946c48e631d0e085c20685d50be257c455b8cd1107e07b43cb83d303162f9a2eec4730bb905260508053008249ac36e86df029215ba4d8c9b10299289e206843093631f6c4208430862703e407d80e90dba1b7cc368bcf1c0a014c050804124d60c4c0a481b50adf0714099431380a60104050926b30d235e42b78d950626029c3e587eb040d0c4e6bc95371c1a15bc6ca80530082028493598690006198c32885b11c16384c238817930620c4cb0a8e0109d250fc707848f039248746f180a72be221043e743138b92172c1894971a59e1f2cbfd80b8814703e4106400381461434001486781e617de053836ba812591a18ac1192b7d046e22892a0819311549504017ae0a04fa001c0a315ee028ca3a80c904020dac001811b1d02005c2fb95a30f263a0a08dcc9500060dac0519475285603242e485cf0b9a046c1368269062a10ac231886706fe25c4a0d8e051af238042da852b298525c66a88dd51aee37442da81171b01219e2e485cf2aba506c98243158006046c1318c9506d6028ca3a80c910ce37bc2da831490cf032464a8003023609a41b5825b04da25c403380a328ea08041bf88671d0616d46ea95a30f2525c633185c90ca2173c6e4983d17a1219e2e585cf04b20b549b185f71aa2341c6bb8d2d2f4647d4ac845f7ab46395a18ac06b00ce096c2e485cf1aa634249828bd104760d04150965682373254001806b00ce096c1b580a328ea03242e485cf2ac235b418a8bd104760d04150811b2cae347a1aec103263d046e64a8d6d01920dac00180a328ea558418a85c90b9e1734a0d842b2aba118ca61837f02350c56035806701924c141bf962b1b15005e74082691bb1000e051851900060c5473080170192028ca3a8e6901f63a04ac18d69007652745d040178006028ca3a942b0192172caad835d1a36005c90885530a32361ca639558802f0dac1cd835d1362000c68d80a328ea50ac33c8e610192028ca3a955b1cd203ec2e485cd0856146404595832ab21e9c03894c719f24b3c42287ad1b0e569400780172bc602e429084cb2c850d7606480a328ea000c73480fb06d650ac2e485cd0a32560caac842b08c619e467c81b52b49000e05194750192011c36e86df0b960c5400185b506ba03e40aa95691c0a014c050851926c649acc2c81b50266054c53e435d8192000c2da836b014651d4a1583150cf205bc1ae803b0f4e01c43e588450bee33e4ad28867036a345a433ce5f2d7e531c00b8d83086a0dfcc2c435d8192000c05194750a325562001c36b014651d4a1583150cf203240b7839b187a000c4d88ca88007028ca3a942b062a30f42e485cd085601e428c836b06ba03240b780470b9606d40e4982d2bfe35346ac8c9f000628e44b88a27145a0f641db861110ce0de46ae4c9f8cf2607261ec0a328ea03242e580fb01f20554702936330b230925d0c7ed041a03224d8c03b007a00e461e8cfe8cf32dec1bf95408bef1484064816f014651d472f80510a4e14ac7378d8302ee578c6cf8cf90a32359a18ac31501450d7605185c90b9a615c064816f014651d4ab0835d1a3e39cc07d942b1cca014401c8ca886bb399402880c9014651d473980fb2ac205bca1585191ada00ec1ae436b814651d4a1580c90b9217344d88c9f0bee0dac7408e731a3e558407d85191ada10ac01d84631cca01441aec35d0f4e046c3e5856f014e369a1b5c0a3193e17dc06489b128ea50ac2e485cd0a320dac7128e211a1a355c2da80fb007610ac2318e1d00a20d743d3852b0f9635ec053856f1b2d0dae0518519193e17dc36886c90e8e03244d89475285617242e6842b08c6329c1b58e691ad2346c07d81b50f5a04646d1436b8dbe1724364871f185216c42da95591a2e397c0da81c92b4a38c41b5811906962dbc5d08b912cb219e429191e2994f028c2e485cd0d9210ac23194750da21d1c06480511cc2329c72f4cf982321eb2653c71f0b6a30a264fc6d10cc61b7c2e486510b96173c12d8ca704da09bc13482631bf6372c6f2823d0476200cc3e805726c6327cad84ca784b617242e78e2904d609841338e0f1bea377402b9363047a200cc3e982b193f06c4bc345f78bee032407980a328ea50ac64f85192bfe35b264fc0a328ea327c2fb80c901e6) (ReplayFast.packedGroup 6 0x56c15809f0bba02740aa861300b603ac00d806500d2019c0748003023a062c6de8daf30a636e4206852b086a597c42180152ba9062e904818b2b1635220c5d20904fe1b4432c8663064a55d4b8f8790823b60ac02d80eb003603a436886df1ae6047469341558da21b740aa855e813b027404fc05b01ee03d470280eb1a7e4d8c00d8dbb01d21b4436f809f023b53fc1cc409f80b603dc07a982b1c09027604e960d0006047402d80f501d634c404f8e01081a35e4034848f095638342988431107e1f2ca4185111aa9047602d80eb01d2027408e809f0bba351c23880590c2654d46a2982b030603a400186590b9209fc9608213008a34b42ea8a2b142a1644b9882ae823b11c40c5982b04fe047402b93630bae48a469380451a4a34b4a0a834f038634d208ec5dd023a351c69d85f11a5d062e2ee847103160644c15418b800617242e593630bae351c022818a8323060c109827f08e21964330866309de0c94aba978e8317290c2ea8d2c823b060cac58212813b11c402d80f501d6006c0748d2b1b62027425584ee813b027c00d85dd26c6614c6e08db900a635cc23880e90006106c36886dd0b92172c6df85630a6232f45009547258209e4c3e817f249d016e04e8d150036341408e805b2a6a077467e80f11a2e184c0aac4652a79016e08e809d1a2a0164680801b1a0a03a400186d10cb2198436e85cb0b9e17340c585210aba016c2338cff088a22bc24787dd0fb61fe43e1815519fa13040778d0b0bba347c0c8981903a222b403f80451a063424683809b2d52033415082d5063906460d581fe82ab016400d8d050b9e173416980d901ba00dc03f815483171b4432c86610dbe1b5c2e585cd0d92184c225932f09824a340468155a4ee562a08ec01b1a0a06f404e8d150b96173408e8d1d02aa184c0c5844a82ab33fc0aa8d00831712d468b80f119f90556290811700ca51aa08ec09d1a2a006c68280e90da21b742c5811d026f58ec2ae411d8006106c36886dd0dbe1b5c2e586c9265e119c28f409d9a021b4436e842d00b633fc08b809d0b16158c08e8531000610341dc8a9d0b1e2a6a08ec5310b16000c206842d0036341436886590772047467e81db0f122b24157409d8036341468e809d19fa077409b8d1701fa342c0aa81813055055600d8d0501d2084a09bcd1d0036341404e8cfd00b612ac001841b0dba1b24b06851e813b016c680809d003634140778d0b19fe01940e18d0f28260d041a7944f1a0d02760788d1701de342c2ee8d1f0036341467f81170006103403280690a5e06ac681809b290653443e487cf0fc220dc0c784230ba6478a02dc01b037a341200dc069000603cc0768313013a55a467e85dd26c6347c684809f1a2a10342f8801b1a020554681811f00b604dc21a94bd2a8904de04f8d150a56144468d405b813a03cc00d8d0100d255a40768cfd06264d8c68485dd1a3e027c68a85f100b6000c206805301d233fc09b852b1a3611c42e041558006027c68a840d10164d2c67f8d1d0a6204deb2e88ae803703cc04e83132ad2177468f80ed19fa4d8c684809f1a2a17c402d80532b52006a02dc0030b92172c02281371485006e04e80f3062603b467e93631a1255a42ee8d1f013e34542f8805300061b4436e86630dbe17242e58d030036010c0b9805b1a1e0f445da83b71a220bcc0f69625267615649278279156e04de2ea8d0680b70274079831301da33f49b18d092ad2177468f809f1a2a17c400185c90b96200c68385d5185d006e079809d1a060c4c0768cfd26c63424ab485dd1a3e027c68a85f100a6000c2e485cb2e46200c68385d50036290c9358153156d006e04e80f3062603b467e93631a12341c10b80032ad2177468f85d519fe046404f8d150be2103402d8069007e17242e5809100361e6c55b88450fce07bcaf88435031e166468e409d862603ec03280e90006198c36f85c90b96173c3648041283602740aa81c91baa014c05093631c6249ac6f781150316175473981b51b3e0f440ca8c35145a06441b78d671c8e1f441a783b7103204dc53095df03de3884a4f955a832b02740aa8053008202842b7926a832338c40208194831703ec2e783130b92506c04e8dd502aa4d8c6f78053008202849358115039238c4032818b0fe21fdc3e781911b06065661a98811acd064603294ca8317085c03380e904560a84060409d8b9e0c4c2e4941b01da000c36885cb0d92177404e8d471a5a17540c88d3b031606546a186c300ae22b43b2837f0e8e34cc261871f19322ae4217815919811d966a18d3b0402000c36886dd0b92349c2af852b2922349454f896303e91b0e076809d032a064469d8003062617746a385cf0b92506c69685d500d2019c0748d2f0be2130c3618629112e1fccc2682a12d511b0e13f86590cc61c746a48325060a100c3c644c39a86351c36885c90b961b243a38d330e3e33c20cac471190e062e00180ed013a064469d840d062617746a385cf0b92506c69685d5008201a4074848f032a01540c5847102f2023c2118273106234bc41e95f0831703b404e800308361b7436484c30315065624780ed1a76000c18985dd1a8e175410086d10dba17242e585cf1a4e1b0c03c84711a86157c2958cbd0be234bc54f88ad032a07d2361c0ed1a4e000c20683130bba351c2ea80690d86)) (q (ReplayFast.packedGroup 6 0x23f2361c8fb187e1b9c37e86fb00fa24e434c8979008a011c519934311ce231430691d72d621da40fe8a470b2a1b0c4f648fb80fa24e434c89790086011cae18a050e42286a47cc7050b2a547a47bc28d2fed1dae1ed876a91eb1b9c376896091e716543b448ef87da4f7241dc07d12491e5e37d930a881f4a64152d25b2ee101f64db840f008e0a9402195c30f2e1bcc477867100fa4c243af83d507ea4bac147957f0d062672207c797054a011c02195c30cee4e7403ec07f00fa01ec04082af081e2334462889923ae4ab441d89a90d165d74be9890f07d60a3c95b483b881e2804bae8a4c8f2f0a9402380432b864c2403f807d00f60204157840f10761e5c9568a0112b21c143768769139e4cfc4794797854a4c2446b87a10f2d20ee33f82a5261201fc03e807b01020abc207935d292a183441d88db11ae1e848f4895f12aa1a2c37596d524f920ee47a883b12be5d744a648f5948e5d744ff48f3881e1a2c50d48ef808a011c52385ed0d062462469c04d159d225e37593428f2f47a44a0472188f64dd2152c07f01020a942e8863b0e420a94207807d00f601fc04082af292a273c956977313ad1c8e19797e28e43263c15287210e461ba4207807d00f601fc040879713c628ec9a1943d118a27ec8eb8883145e0abc9564797a4e628ea391c9b7081e16449e888bb0e421bf493092ad24e61e5c4f488ef292a1c8c30688e68f2f0a94207859127a222ec39086e924c24ab49cf933f0f2e261c44188fa8f2f0a949d5818909e6103c93092ad0e421ba499f86fd00fa010c02380810f2e160c50087230a3d1e5e06e85a323f91c862078763054a30a44ea85d100f60114023807f010230fc31d84f10f16135c46991c8854b1e5c20787630e9e01ec0208045008e02043908c291492275437b85ed0f1619b43418c3f09e20a9448e47218f2e103c3b1807b0082011402380810e4228a44e486f70bda1e2c51d86550d0628cc27886e712221a2c93393bf060e2314b6c91d7099a5da44f1858b251a23da390c40f0dfa1e5c3b1807b008201140238081133a1bdc2f6878b0cda1a0c278889713ae24344e886e7277e1a2c93388cb118a0c1c44591d72db21c842d79768912f1d3c0208045008e225c4738a53054b1a2c26b8f17223a46bc73b86ad090a0a94b6b48e78dfa010c02386e72762232c462888b10de1c8495485650a3e13cc27b977713ed225e48f891927621a2c421c4d72a2920c62c897688f2f0114023860d2d6226720fec59703f91b0e306861b0c2228149f18c368c43170c96e440f937e103c41886212e5a239a310c07d0086011c04086c50f2d103e4188045008e26dc310884309ee103c51b8a0913e2287cb66887510ee2264467939d14925ac42f6860d0cda5e2c61f440f936e210c27b840f13c6276c4ef858d2682270a207c8430da6103c2c5971f0d8623da207c9b7108613dc20789fb14224d044e4440f936e188442184f3008e1b9c3698045081e5ac42f6860d0cda1d6492297db143522262b487010e49210e31089b7106201f402180470102147c2b285832e3a240447788f70dce1b0c98d88ec8c4326dc41886c50dca1bdc473971d2e3e162c421840f141227c45248621143d210e4fd8a1113c628a4310c4f52fa1103e473971f0b165c7420789e713fe15a4ba08a46881f1d342e1939d119623144678861111621bc3d1884313b6277c2b4870109ea4aa4a1d88a10a6a16e445a86210c22103c0b081212fc1210e33b89872a3a263a418c043008e570c38488e72e5a5c7c2c58045008e261c4c78981132e26a44db84f50ce25b3492288750dd622644ce978b0c1a5ac2405c4f52a0d1f9e338875e8f2f1b4c38985830a3d1e5624396748f1b42a41a790cc8ecf09a43b2c45b298d1b0e2c788f28cd305b47f245d78cd20c122e9c3e90395170633b867f1229130e37395188773024c07582492f450abe2c582af011e0ee420085c101ba175c2e9858b18e6130c50645d7855e023c2b783b90bae17022e9c1590ba51706157808f0b820abc047858b18e627cc51f858f144517062e08a110b2e277a2ebc58b01ba47f420081592d71174eb5c91fc8b8316442ce89e28b3f0a3c19344c38986288a2b7c56f0b2a166c508456f93ee16444fd44c38b1a28fa21cc6fb065e5cfa1dcc2af11ce023a157c58b18e6014c02c82af077227d490083130802240a1dcc0590b1631cc15780571206100492c8a0f0b2629021b7c05700aa1b8436983988627015c02986690cba0c12157c2af06260dbc4ee859b13c10dbe2cb859f13f90c4e02c805700aa162c38d85630dc20e6420088f10b3a23d2157c05900ae014c2c586a728e20c1420088f50b2223e20c5c105031508ae2319784832b023421c825883230bbc192418b88ca12a427541558072012caa8413ba9ca518caf0411d82c2553204fc5050a2e1b8a02dc34d1fdd005600d801500b607046b94069aaee34c40788e0480b700540e28015036a027400a804100360194074800308361b7436f85c90b9e04cc02d80691a9e34ac08b80f101de36ec6d88471283617742eb8dad309236bc0e48db5069e04eca3195c6813b1b74001841b0d92147a034c1c10029016e02085cf0b9a4bfa00ac01b0006106c36e86c900b603d404e80152f7e36c200ac05b01d6006c00a93631a56349cac781bd1a49) (ReplayFast.packedGroup 6 0x272615582a71dc9120e78382a9222502c60588482815f007405747a5803a4e643709397079606241f587a4938b1a9434e8258938722e4bf8482f803a11c441749bf82c6052a4dbc58d2a391e6601d87988237014408d497181e625c208ec11f023912862cc84a08ec30f643b049b18e9a497a4d7c59127e1258e37589628873133421c49a988e631fa113c3d7044d268e3b18b48933b0404a7f499784ba51924c7c15f29b5261e08c95928f2f04143cb4981889e289a040c481010125e612e967092eb03b4adb496b81d65e8a4b3c6fb2a050da637d8368923b13dc48e49638e9a4eca104c751041125863a6971291671bb4459495f8ea25c424acc6612d75255602b9572929b16448ee441f8ce65c0a05cc01d08ea0a049654043abf616cc96b4013890e107c3da80b9000e004c0214947928217f499749418df6577208dc0fb023524e62438648926b057c08b8531113a555a494ca8314d20f6c52b46418f42207c19594f30c820ef2492c71502b215dc2d292888343007437993df03420664a8897eb100904b61cc8391025a5b4a48fc64f0caa12fa48ec05900aa15dc386855e923314ac7c44915a0de124c839491180ea01cc10948bda68a4ce445e490f87b62a0a09dc2170275243625c84b30cd5242e0f8815a86db1bec1b647e1813603b43e487cb25aa1f843f59433031e163c102400582da48141d1800528c2204a481c1770a9a51da46ad24b0972235247bc32f11ed240615587fc91fb123c5a4973d0b1e2ab247dc01d2c8123de38d93e491df03b418a41b381da06ca44ec7c31082031c0098430912f103422784229123115c01f80fb02da1e9a41dc1d9246520ae01c80eb0f3d1e5e25480e08e9f03cc07d8f168e475d5c2d643ef829620ac1f746ff885e50ea35fc087010a18e22f9c5f31122126234dc38f27b60e4a324c0f32c8d170622b845f235515be01d80391d45152e346889910a61334324443988f21a3424c43518e1a1bccc08432189ae4d142c6886f10f65de2171c105290d0b6601e9410851305940a640818536036c059407f89ae13345e3407d803a023c96082810e8501ee00e811124064b043a14047803a01549794045807203ccb344043807e121c22b93728083193c32f82d0803b0074391856f137e1d5402289af003a10e402185d10df602041ac80470d7e1bfc38080411346261c1f585cb26fa1a742a591d2808f007421c83d5136e010c37586770eb6232c4458045003a10e41ac839b135e15bc4df89b700861bac37d899726ce1c944d18569241e13dc4c34041803a10e41ea804112ce01f4492828d136e010cbec83bc808701044b3801d008e010c9d1899c8087242c0218045136e0f6c41d89b7003a1bec4ce89af0dce26a43ad868f06121d3c4664045a6120072021c9b7003a0114023866d297e1702020c797003b00744bc40219f1e469c1729142803b23bc4c0883b0042007426689a8803b01ec03e807f05b20c8404088ef09d6007407189410082010c18488fb05520b8c74c40438d020a2403d807d00fe0b64190869b08f2020447784eb1282010c0228e071fae44147018351069e4764a0188a9119a1ac43ad8a5280430b6448c8021123d0b8e0218041008a3abc7728ef3069a0b8416f8eec85b323dc16c84cb14650b6647b8a530cfa2504376874d0d3601ec04088ef09d6225c00e807d01c601fc1718d3d2686233446297132ed60c944ba8f6907f20b647bb42e391ee294c33e89410dda1d3403d808111de13ac47e890105c20b8c481889d118a1d62481c07d00f601fc1928e029203294c33e889712825b14b90897491f7294c33e89410dda1d3434d807b010223bc2758897003a01f407180451ba63d7447e9343119a2314b89976b05c625d41ff911491ef00844db42d78ce60b841719295113a229a010c67312821d343768759099a19cc34d847900f6020447784eb112e007403e80e31282008403f88cd118a214c44c86b10d5a183447b849d1a7a10b444e972905ae09647b248f7899a19cc021804505c20b6c16f889d1bda39146b28dd306f20d3470f48f58dda5dc2479cfdd069e454a477c56f137e26a44db88ef128201f4492867107d65b141fc896691df59144db86a323a6162c4a086ed130e263c99f897891db454c77c82ad2211239e1c2920e80b7016c8b9834f1fcd225e2b789be8e9f226402280472e4a17ac33696d08adf15bc4db46c3869a3f7202dc34900b517fe1ec83ed11ed15be361807d0086011c3a7856f118a475c49489c92f562714ae189d50bfe0fb4476968112d515be3a786c30ce21a2cbb8939d0dda15bc46d889900fa01140238929139a251cb5893a30c1a5d84486456f808e010c3a786c32ee21b9c4ea95c30d6e15bc94c474f8d8619c43b1807b00820114023808109e2265c26b88ef0f16447478b874f119a4ec49a188970ebe23d452482ad274624723a7c07b01021b0c2788041132e135c3b188ef0f163c5c02391af090a011488e8e770d16239c338874f00fa226444d86ad0d6218342ea96b1149224d416c85fe91df265c361868b11ce5eac02180472b86261a473c4d70ce201f4022804711b6235c44c87a10d5a1ac444b875f0c1a0c1c1ea96b12dea24d418489148d871b0c4af86ed00fa24e434c897914664d0c46291d723fe23bc4ba88e7140a1c1447948e78106))) (q (q (ReplayFast.packedGroup 6 0x4b4624414b87ee0682096c12d268a21dc46781210cfa4ec49dd8c47024214243af83d526aa2d7a096c4f7182a048627b812d087a18840a581210e0a2d8c35b8b7e8243052c21e8b5109ee04b421e86210296164415294f702422e12152c4f3271e23144a48b6d0ce21d7c1ea87a514550486279812d0c4225343758121087a052c152872129ee1a4434c8b9f160a4d7461b42a597222dbca7b8c3e829704b4310812119be13dc37084f30dda0a94322814b1962317c2ca867d26864f2c46588c507d6475c3b486430d3222d459a832b279a2f72152c12d0c42337c28084f70da613cc365832d054a1c0c38283430b224cf462a853518a50d0e656853519550a96376894d068616541528c5d2686232c46291d7255a1da43218699116a0cac1a28cd326ba2cca152c2a52f550d0e3768346865b04b4376862109ee13cc9ce88c523ae0cb4bd58343068f2534606434389ee18843b8812c865b04b43108cdf09ee142436984f30ee24e7446291d71196218433b86ed129a258c195832d068630342ca93cb255a1da43438699068a180c21685390a6605941f7434596624fec5da434392c60cac9ce88cd111a232c33b86ed0c1a4bec33d8345068e0d0c3d78bdb07ca2bea3d7cff10e763f7a310c43d025a13dc27987ae868b0d1431047af981e1ebc5c58b670e421a2c5cc47af8dda5f9c60b45358c5a14d221ec1210a0210f43d78c28887b04b40908501087a1ebe3c893d88ee31c146068bef0d6f164499e443d89ee13cc61f843d0c8b1adc382814b196110f660e94f717f1052e2c891dd26b24cf462b412d89ee10f40a5812d17f5052e2ca8591196504b636584f30da613dc2808121087a1914980887711ba1dc495683eb18260dbc36986e1103a5eac9348699186e328c5a28257029604b2322ccb319ba3364382867309ae4a6446d88992efa183429ac7910e8110f665c8ccd18d211ec9ba868b19d5048609084f309ee10f442e86fd0a02141c284864511b2235c46e886124da1e8c3d785690b7216dc29a80fb1012047445148098ad2202242ec5950b363332404cc6123da33623d7cccd260231a2322d2690c8a324451e8ccd103a28cc34c8ce91682052c5594645a4d21bf42ca92ad0ed21a643228a211916335459b814b1555191637e85950ed21914956856924d24e3c2c2887b10e616e42db886101f650ec29a845102c2080c3f487eb107a1f2c2199483081a3fe221ec6fd141632cc62c8cb90b225ddc43b88dd2f9228e49568c830d323314597814b1541048666f84f71012303409086e711ae1e849a1977118b9048637386fd0a02141c28484f3182e16540908769118a508a0a5c2570879048642e86e70dfa15a42ca85370a6a4e4429987690b7216dc31e864302c2114407d87590f5e232c090888b2b1e052c95487251ff21f6c13795aa90131b9ca1e84f70dfa13cc4a68c0e8f334184a0a8ff086230a9c1a48ac4848b1c6c38c9210831b0b744034011855255ea006c0950319002e079811c80130b74079825f100e0c4400888090ffe0912003c00d00160024003879928e529160759578948700e407a92a0947f0134b56845326a128ee07b964694731bf42c88768913f1714217889e8c830f643204a37ac8a5cac0ad4a0980160064038882d084527d6b248487296d26d65fb83091611269e2e486f10dc51dbe2c887710eda1dbc43b93f29343150c4cac1d92d9d26360ef92ba90e303ac96b896a887b1a7ca16843d01ba1004182829b052e27fc01b81532e011dc62c888dd2fa6233c3b8898d10e21db43b786b70c7a1a643ac8b451946220c663498d8b2223749fc470b8e164e323b8c59111ba4fe42c888dd0ede237446785910c7a1dc49f7876c8ee3164446e8771198a164446e8771262a294434b8ca1015e2af23b8c6910ee12616138970892ff02940604965897611cca7744fd8e321a7cb87927f08824f8c12a815709fa12049ca84c5020a53120abd3e324fe09dc12a84410e321a7cb878a090ab25dd40ab817913a2287c26249238b1e164463d8a9913ea2cac200815923aa095c35093f7087e27fc06b97588f3b013c3ce8978908f16dcb9386ac8f8b25d43e28244891b26844da8a37130a26544c689a712ee19c401c847b091a135c423884b10de2334bb886b92eee478c4de87510b1e25fc47289a72c8a0ffcb8e967f12ca0a344914a37936a26344ca8977091a49249a24a338d2220724aec7090e89245e4708a4512ba280448b4a2f9d8e3c642958f1289d711ac27546bb8eba1aec6464a2d807200f401f91192d4a3c3a246c039007e19f42464a2b97560f645a54a29823e06323fec0f504be32d43fe4a27ab0a0d3c3fb87cf131d288e08f92d50faa56dc032814a90a31c1c21786930b3211f427a88510931007600e8c7c943f00749274a1b803a56a20cec01d0339285600e981894230074c16420f803a083a506c01d2cdd282600e8e3a940b0074bd64a01803a516a4ffc01d28b927f600e93de93f70074b7749f7803a5a3219ac01d066927ce00e92c093e3007490149ed803a56324f4c01d2479279e00e939893c700748fc44fd803a13f24efc01d2659276e00e932693af007480349d5803a4b2a452c01d1149274600e9282900b007440249cf803a49aa2a8c01d0aa1273600e9214806f007401b408f803a023a4cbc2a9132d) (ReplayFast.packedGroup 6 0x2cb642d8b2d21a603e40a38fe718f3059c1a08bcdac6204fa59cc2e130b92cb613583410aba051c42d8fbd02da03e4135834114df0e7c40a95f691231f2c44849d5a58e4ee44d1c4710a3d258e7a396c1206124a619793d292470aacc2d485b865e070c9e947a5812a2efa1f0c17502020f822b1c7b50f9a04f22aec16929aa04fa25dcfbd11a640c2231c6830de2179a21bc7cd02710e4e4d18962853b160c29095c084eb119c2a3819582f2160a09bc137053a31e209bc29d026e06543aa86650cb63a242d7894d0c8a3a1425d84c1300a060c288850d00b204040e781d51ae239746b0808f1b56363c12d804d02be31840e08d22832b0654b9c87550f1e06540e18e330aee38da0cac1bd04ea0e4c13a81c1032a4aec21b439383820f543338653288e0b3c3ab892884eb056413a83d50d9e1b642b1855d08ce5ffc36d86670ca61d5c0de81c107260b3c21b94432f3e09ec1078928886f0f543338653059e1b6c9d49442872707040de827507aa1b3c36c85630aba119cbff86db0cce194c45289d504f24ea41689442853b1d543c842758a4206f40e18d5b2b8235f20cac6d90d9e05d40c1855c826f199432d8e71026e16542c88275032a05d40ac86772c7a130213ace710eaa199432d8757129a1914285928d09822cb40ed885a832b39c409b85970db21b3c332865b0ac615740ca84c11109065623381830db6040410981db020249742a88560826f39c43aa86db0d9e199432d8757032a29445f0858f14de2f340ac84bb098204dc21b83930732040463e41959ce206547248137190a148449181d703a2076c6c28da11a82047c0a887db0f8609d42c796350382346213ac1951c9239c409b892303ae3614642852103a2368408f81510fae1f8c0ed8d410136063a09bce710eaa199432d84c103b604043d286150db21b3c09b41958eaa1b6c36786650cb6194c36383eb053a12ec260810116724a340ea83930732060413a8551141a27340ca8463086e39ac73a82191ca6179ca128dd70baa330a59cce710cca196c14e84c1020212ec1f587550db61b3c3d2843716720e4c1cc8c7d8302154259cce710eaa1e942a38e6b0356070c6d083b71c650a76738829d12471d5447e429d9ce2321436786db07d64b7c3aa86d90cce196c92e81590ac206042b1855d04ea119c50689d5053a0404704830104b2350417085ef12462ce263dc58f0b2e308247ec8fd153131e673e8dc50b663a22630c4572871317e78c90a5236246f404a8c5d88ae27d262cc09513eb10344fa4c57892659b43e3898098ab0aac1dc4c5385765bc2627c051009e42da623cc47189e09b412f912c989f311c89182632295311e130826f04d6449a61ec26304de42d261ad0bb04c2434a617c457012627d25f3d4a7112d2f760b69826904b0d041a68f5d05765ad21efd707076e1f4441283de97af057cac89637073d2f4661f84d7099e313a276c59109da28e25e7c16102be3eba5e3c45315f524d6228849112692f0e904821303061d125e0c4d715a12efebdd80b6974305a43d64b9d9fc63fb47e283111fad2e5638497af1712169434e844895f7125c57d4b91a35e47148059077292246e25c4c78103be1e0a5bfcf6b0926457a5b1d80d092a12447c1467ba2ce3c5c7c3867b234523b622b8012890723b477484829693133c346847d09324abcbb84b4591565e2a392c46b09e1189638085690dce5dc446588cf11161e8c95497790e4a16e4312826f09ba05b4aec4b35883200da1dec4f526c25b32145c3db051619fcbf983bc9667185ca8b47198df6172c38c947e8ed70a2c3b54b2b8df65d0a582c4f70aea147a50fc053143d2bee075893495eb11aca57486588ba2192567c26f007605a4a4e4ac982d605bc0b88fb0957b196c33284be955f198432c84be955b00ac0a980de8867124cb3687c708652aae01d9566954f1794b4895fc954b16d4b8b47bb908a1eea178c21905e211bc2f292252c120ac2551c1292da52a8608b9544953f14ac08b9658953b1d34ba64a9b85520ee2548cf5321720b7c8624a6182d205b47c84a57ad0e147a529c5b51dbd228e26b88a294a32f5c2c68be081a707e40fa80d30b51293622e85729493040c0474a479f7e3eac08e8fa2929b1e944a68ab4947b28f475780fb1d4528f607b80f31f6d28ce02a8057071d07e6a9381ff03f204040474a218c1e319213bc05704ee023a4e4c21d047d1ebe4e487ae8d131a3c3468689164d268e4d185910b2a2dfa4d1cb8b0b362e024b1cb9d172a16345c4494daea22a924a4d4b9238d22d659f84cd1645228e2668af4911b0ab42ea8ada90bb1c34bd4480980fe2f0c5f1407f80fe2f042678bbe8f67425c85186ab214d1ebe88782a91e051e963d28aad0b1a2a8a3d2c5950b222a6a3b8cf8712d63c5a365c5b30b62471235cc6570c9e619a35bc03f007a00e4771467b85c20ee2322cc7b0c8919de4d18591152119163d98c79199d190e2ea845b0c55188631f86b90b09155ea4b9225087914e637d83a70e8514d62ab8f608a67106c001443d865e0e9c1b643ef884e15fc28f408b81164e9a1a3c5290a563b6c2538ed4868b07240e18edf21ce121c87a434384fa0a0c1b6432d87ce4f4a152c6eb267d068633984d72f1104b633e9505268904860908c2d024206840968bfc83430484610412d8242)) (q (ReplayFast.packedGroup 6 0x53c43ba94e0998b00440048a6e997b23dc1814cb58b6a2932491c2ab01750046491800114de0c1c0a383410c3a484c07c8cb503961ecc1b080110d5609b48058f17238a5b640b38cbc80233c7480996050f9e1edc0089120996b000453789230c3a484c07c8147068206dc65a86ab04da402c78b9193238a059c1558cbd88c2001c5554cb594de0004491861d2426051c1a08f1d1932404a642c6fb003e14cca70492380020c1c0a38341036a1ee490987b301f2248c522c0f90d5659348054923ac9a404a3dcca6f0c3b0e9c3c9456383d25eda124c057199d000600081c3049113fe09f898f02d641e21a3c61d155509263dc814714de00041a3800904923efc1b0830706825d7c87f826d1eb242cc76f84ff01de024c05b87b50f9a1fd4ac3813c849309241a0892284931ee4537800109ce0d1c2388009091e0d840a3856301f23f247988eb5012609223dcc1c90001158e08284f0868f0d1c08280e900020724537836106821ee401d8c85036e1bd42b1826d00c2421c87c84612749158e84290b11dba3d5c08c82a90ac62912642c7b9068e03a463c4c558df63a34a3b47b9828e1ee437a8fbe8f730d1c08280e9028e00040e484e7091e29bc1b081b70f721bd41368fab1d6a403c7e48061007200440b7846119691ee67d48eb31f8e3cbc008945f28650d1e0a380010392139c537836107ce1bec1a08cbd09e211942358b05190a331466187b9027e1f3c62a80f5061e2b5475b83471db1331664284e7028e13c423586fb0a3e0004537836103921adc65e8cc50682059c09f87cf01f211942268cc704da032446992a100963d02663c6f52b1e41f2642ca6f00020d84278846b2d62051c0e483e7190a3eb47518fbd19463ed2642c4f108ca051c23586fb0a3e139c0008a6f06c206dc0e4844d197a123c6428cc589561bd459c4c8598fa09b437a8c848f733b7407a87b8997b051c37d817709e211ac28f801f160a0484300815a995b03bc07a8e9298fb03e47598fc71e5e31f4124c2a9049258d23dcd0b120623b7413282a90f72234a62accc3007609b406490eb19b240aa589c45511a52756b8f80e28003051c37d84e70002043c4d1812114de1804904455595b60c24589400194de051c1a089d5000211c428684f101d20414004855518aa2f34656826d206631fc8734c559f7e404c13680611f463ff42b7c161007e4c922aac37b0aaa2f3486f8f5921b63b7c1708c548aab0c1c9628f311d6a31547f840098e7a1e4a000c9d509ce123c0a383410dea00242aa8b39276e1c940748105000215bc7df8cc519a12ce6369924d02410006000892382ce04fc3e587eb01f2080a000c0f9202609b40008f308aab002437a814713aa139c537834106f6331c09093b70e4a03a408285551f7e43fc136806121b643e476f816b08c20aac5554555979a0c1c2aa826d1d6a3fc479892c51245155663e8b3880131bd40a389d509ce29bc1a084ab094e00242aa856f1f7e32b465e8cc4995b40c486c8f571dba03bc66a455581f2155401d8167027e1f3c3db8cad1e3a46647c782ab1c8532b6136806101924a8423091bc8aab03e465880611d6a404c01c826d195a4a8a004c1470396022c37d837b2bc613dc2aa837f276e0cbca3a86e31c9a39046918dc51bf20aac0044cc584da33147aa8f3519b311844694cc584da012c66284611db2435c8178cd58556024c5df4cd1a1f643dc818852916ed000665880011981333e19a803704325e7a000ccb10002024c66684611d61333602592a2998f1a8c1bd91d2967303e48068f2f1fe605bc59c4cc5998604fc3e792a1148603bc7494cc382d6057c8174cc1ab6a031a658c16102de3e7a656c46108aa3ffa63ecf2f01263aca4eac4e7091e022c53781470df60d040da92c70216275403c844d08ca11c436c86e10da61b7427d81210d4632c4be7924d0f0648cc2c584ab195a0de46488c7d01220302656c26d00c232147dd8cad197b03bc7ac4c8580c203e4642816711a633e48104c859f563e8c80790032b4e3cc263ecc8501f231f45e6c167179931f607c900d1f9a3cbc0b78c7c99634b1c23886f58dea1e4a656c03b11a640549d2902e99230a4405e8804990b485c7ab80ef09752f1e809829d20f926ce4d2861713652cb680991c1239e41f48e68f1d178e3e3a595d6132d3129be0a386fb06822cb43558a6f165606ac0e081c327a61b844d18fe321323bf48b881190ac62402595ca6f165a1aac0a386fb068232148c18e211c463f8c8688167027e1f3c3db8929036e07243c8879321323bf4384874700221404595910a990b29bc596826d028e0d0464284e71922123c49483e7036e32b486a8fe91e02426c0b3803b2c0a1f243e792d50f6e0324abd917f0612062ca2c8f70995b1bec3c887930e121d1c28685012bce0214655c967194f173c32886df27920db2651c5d505522b6a64fc58d301132660b39797053d032602880c8992b2b641848b108147059c09f92390145005e0b38016992303e407a8ed0991b1aac1838f17232624043d94a6f94de0d04596826d0ab932160a386fb0392275437093d299073adc7698c7f88b6234a537ca6f028e216c63f49a3821e268a63fc6fb1f7e353c3c987910e121d1c2808966934713c439289a294df0d04596826d01f205b453747318e62056a63ec2df30b9) (q (ReplayFast.packedGroup 6 0x3c435444d389ba13642698c4a9213242407980fb1de5242676780f721890bfe17f8f4f01d63b3a451c8a312fa24224cbc4d7099e2a1a4bec0f701e23a4a484ced701d63d4a451c0f301f603b474c489fa04241dc7a4966d20e11cae8b280c922b914e638785388d6b11c47ee905301160a72359d0c521924094354c45f11a518de757809330b9189608b845f1c3518160b681611f2d17ee02980ff011d17e63aa815b198e1c5491d45df81da3e1a222d43528623da2214c61719c10d0e5e8861b18990c3613c827f06d9028e23580a285ff03cc0768e94852b1bac98142538d6a18f4359421b9ed6432c7ee88ef212d000617f83a7000102ae4c589a51306227c4be40a59dbe3efc5df90328147042c595408188de1044115862d088900061a18501068613ec36e86d30dc21b6417f80ab0002051c37d8121010206040e181c103565e7cb4988b9014618c435f85e10466482493c84052a1a20ec1cc40a389ee13ec3698341300e1a749c992bd0c0a2e24646858b0b5626744e880b3052a32549988061014a028c10d40a592122b843128ad481470c2497440818686141c09084f709f21b4c00082ff050602ac0a386fb01024d94318965308e617449d180a307aa0d840e481b72dc222e43278c9526621e0c1bd8b1d04362e44a5a8a5318bd028e1a185070002020431893a305fe4d94239807909f213dcb2981210dc202ac0a383412f3e17841198805014a1a9435182530396065c05485ab0145094e1a185070002020431893a305fe4d9423986bf024213dc36e86e10156051c1a081b50d5243d480580f91985028e05188b516c60c2418640a3a1ea471c80586cb014502061a1812109ee0bfc055800108520f541f38361039206dc17e9393300e13dc36986e104a65a3c40280810b5510a609092bd0d3a1b4c37081472f3e323405285e12f9a0de430540a58dba1b64052974886870cbc1a182ff015600040a386fb038607044d1979f28f6147c23a9493293e52942e895211cba348c7208e7d055652d21a1c32f06860bfc0558001028e14342144343868600040a393b7083651ec197979f07aa0f9c58e434380020bfc0558147068614341978429830a11d42c194930ba2527c1a095211cba35c46e28167027e1f3c41b80a3112e399c29f844109ce04da1a1c00105fe0a0c0a393b715ee11bc8ef96c90d42177c1a186db06b226d4214974886874edc00082ff0506477c2f7947b0156051c1a0979f03921c6412b8d231bc2265c6fc42ff94ae140449481c305fd0c364518ae685ff295c0558001028e0d0417f871d0b024c5c578830c85ff24a405583e705fe4cc433883d5000218340a397370ebe2334462889923ae259c64a834106865cdcc0b95012f5623dc5f743439ae238b4135855c85ff24a41f3800114ae02ac0a383410a1a07240db82ff0b024c5c579830d865e1cac23a83430a26269c31a42ff865e11d418386fb06820db41a186370c7618e42f08233241e1a8457995210dc6160c2fd85f900ea05e404582ff026600dc20c847f06192bce6b88dc51932348a578cd71198a38b24dac9b50c622bcc8ef49b58d4226d2214c6d50db618ec31c84290d422bc40528334999f58643da430d8b5219148e3907b061a4042662c26b15d1330e851964d21e930be8d991bf1f1a471c78d840d185d2bc6350970e94af02ac00081470df62bc43a28a570daa0db49e9834307ce2a9a578c0ab15e21b8427b93d307aa0f9c09088b905f9323636998070c0a2012578c14700024edca3d8af095e701dc2148334936b1b54237970f066a1044214937b0c1502ae00080ab0e761e4a055c001002202aa393d697100902ae49483e707aa00043c8875515e60d7c3c987270a6613dc05582fd992a4cc410d8ad115ae04b456a421b861226d4587812d161902ae4948af306be1e443aa80010f261c9c29983e7060e1b7427c84fb05f21a9464680ab08060bf2055c0530156086c4024c8d88060bea17cc6a50eaa015c10c9225006e178414d82f908060c025e0c16719852c7664a93310ce21d7c466884b17822b4458e8ad697830c244da8b0f163b135c2444af3828e2bc6197836c95d305a4a6983a494df29e45388a8314ea04b453b42ff85364ccc17f4a45948a25fe26b84cd18051aa635481472f3e1d54000860d018200b4a2685e112fe1a8c35288b50612228c5798ae915da130c57848b5963a22d458f492381de3d4a3dcc7b91203228c56847b9861226d42668b0a80231ce43c94001860e051c1a08a6f0002248c3dc87b300222404355900b1e2e046407a813d0f9e1edc646957906c25b62480c3411e3a404c07a8119027a1f3c3db957912020aa4890836123312aae342897e948b2fec97d8bf48a671bec9db85330dc500460e08010924706ac008430d81fa0d1c469830d17822b621a3c4d509b62fca008c001198a484c18380110f660d040a38a452026484c18387b3068258143e587eb01f2067a008c001198a484c07c801114de0c1c0a38341036a248c355826d20163c5c0b3813f0f9e1fdc5558361223a5b641178007068d2aae0a3900b02ce3c5c13680f90682464c28682ab235e001c22d8aaa92470d0478e81b72026484c0b3813f0f9e1edc07c8ccf2392135c4919198999f484c66786ab0146402a667d2130146404a2b7cf9d1fee01342b74cc78eaa) (ReplayFast.packedGroup 6 0x3b7a1a1c343085310a461445df979a3ad47988ff51f9e0b941dc453981f6177a1ccc16902ce057c813421b987a30d205dc5010002051c05d8471295e086c29c873f073114e600486fb0d6a0cbc1c183648733086c004853886cb385c70986e2843702ec23884f1020a03a40398085295e139c37d81470a02268c045850d00020d041b283992fae086c35a86392ca209d42a18e170e2e1a7c9f289f712c9086e05d847109e20d0437d81470002143428089a3295e03a408283650732086c30fc1b726a9086e306847109e20414a5784c70aca0d048658f6b04a6086c84b88b10f4616dc7ee816709bf04643f09604873345bc865914d22b63f74030826f02ce00fc22d956486cb11c42788085028e140428687930f2200449aa83e719550cce7778ea71dee3bc44da8eba81771404000861f00120ccc63c83330c3e002405d81ab03821434000814706823f7477c87b3023204f43e787b7106e137c8b343338c3e002405d81ab0382070c0c1850d0a02051c08692bb14ae0c9c1928a0d05324e8ca498ae706ca563c7d58eb50666402a1b2c32f2f3e295c086832508020c9c14782a106820d941c183810f3241dc81090632d7a0edc404436588020cbc16a8cfb07720e640ea837f13da0d921ccc39905de3d221b2cd4b06c933468a99167229a456c7ee8ef9212e261c07b848706d531667eb916522ae45244da904c8c3f216c05d43339ffa316480140bb828e0004286833327463344a49800901763f741a090cb02ce04fc3e5803b0a021bec30f8e171c263364197966699b345bc8b38cd92251187e86580fb22cd02ee286833327463344a49800907ce0a8428081470df6295c66e81cb065e4d54bcf8d010e9e02ec75a8d711ade404c8058ffd0e3251dc22f86191f46058400940bb80121d3c37d834102ce04fc3e787b70c3e0154094838319f602dc05d809125fa273ca3b461f82ce00243a794930c3e39f48d791c91e2e41dc38c845b0c32531a30fc341027e1f3c3db8009145a524c66f845f19fa119ca4c91d50c32032446990708c33189c30f861919e133f60048185084a160c38d8cfc9a0343b476f8fbf1b8a439c6e190f521fe03dca3b94b52066187c4694cff8baa52d267eccbd19f7348c690836499c33c5c7218f8699bf3c74acb91b499bb051c19983e705763356197979e99a30ccc667c3e7125132f6acb80b701263df2052cf591dbe024c0524c9982da04fc3e787b7193202dc0498f851ef63d0c137876499333c5478589b51d8129267fd8f9b08be09bcb08442580a629221a2c0e91146014c04743338a0200041a283330012109463cd49f1c2e1c62212c33300120d142868001028e0d0421291671fba432c0b3813f0f9e20dc3db8ef909bf45bc8ad845f090e4864b2444259fba06d4a1f87b3023204f43e492d522ce11143d9821b1ed6133ca194333868a00040a384df00223f741a280010a1a137c0088c79028e0d0464c8167027e1f3c3db8cbd27a60d9c199827d0476459c2e88167027e1f3c41b80111df2456c22b8487084932f600881b722ce24e684b8ef91272456a64cc011219531e60008147068250fc7ee90cb02ce04fc3e587eb229a5b047b540c1ac26030226fc3450a1a00040a384df1212179c63c8c8d9fae3f6c7538fd1191a3f5258ec057011d1bbe8b2845b22ad179e48490c5218643b485f8faf245a326476744df839224a21a2c50d063e18cc58e83cf2dbe333c00483452dd21cfca4f965111ee475473e8d4b1cba4bf46e28d230a7e115c26f8e88868b333c0048b1d079e051c1a2832719a2179c75a8d71197a051c0048d710a1a140437d86ef06b65ac47f890131ffa22347e445e7801203a42868147068200ec0b3813f0f96179c65e8501028e33522f3c6fb0ca61b6c2f3979f244a3a3473e8df919b3117cc434cd58df60cbc377d79f0dde1b8a668cccf00122c741e78345064e3b7c6e28cd1197b1b443978cbc99a300246e2850d0a021bec9f6835b2d6243fc86d90e7111a42ca667c3451251330e86a8edf21ea3d640b48ca78ee204fa64cc1690025317e43884cf09ae515a4dac26f18fd1e5626b80168ee31f243e792d50f6e26d4a2c4345963a5b7c1e7831f028e06dc3b88009036e0b542868147194e00240db850d06821e5408c813d0f921f3c96a87b719320d123cad0870f2a059c6674771adbe0f3c18f82d50a1a1dc40088c5f194f3eac7df900b1d6a3cc47fe897528be24e262fc01105aa0d0462f8167027e1f243e792d50f6e32663ca89751f0e3df449c8e9c8f2b428c7658f4d0f2a427a62fc01106823b7c86a90e721ea421c04a8169199e59223b8c32701d20f3c2868501194e1dc462f8fbf1fd2404c7fe900b1d6a32360b6826f08b6004a62fc50117212a1e7db90ed1f623e447518fbd1f6a058c5434771864e03a4b6f83cf063e0b541a08c5f0ee10d1676f8345147643d23b8c771210e046409e87c925aa56dc7ac477182ce005c09f87c90f9e4b543db8771099e032c7be8e9d12723d3262fcca71723259c3c84b2bae5e29ba58ec147061b0cbc1864af382d6057c7614af1a112425480c95d321252b9e57391c908aa46e2573c45f08a24702570c0eb01ee3da256ad483027e05ac8274a8784de004a52bc27904fe0d9a529c7c90f9e4b543db9635136b1334b3a497d9d4e3a5477b8ef31d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9246484231828e1bec29983ef0669061e0a386fb27a60d9c0c387470dc208d495293b6803f051c37d801f046e0bdc0ba82311346139c36c86e10da61b7427d812110764932118c237003e070400380bb0002051c1a0916b22ce3f747b58ef902d608c217bc237003e051c37d82f70116268c273810f0da60484be7821285ef08dc00f81c1000e02ec00081470682459c7ee8f6b1df2294c56a42bd89ae28ea122d04b090e413211bc01f0f26070ca7a415d80ce2b844be401f803e001c00081470682432c7ee8f6b01da2f3200fc15d09ce022c05d81470df6091428f801f0da613dc090823729e228da11bc61d046d0ac697b9634846f1bec05d8147048a147c09084f70dc208dc9e9424582ba141ca3a8b9082bb02ec0a38001000e0d04158861d02b908de1ea81b7165508ae18684d71fb2424c4338ef482bb1e4c37d80bb028e08ac28f812109f21b7436986e1003e001c00093d30e8e0db41f381c9036e057410c82f9244a18b4c1d415d8df6147c37086d30f261c7427b801f06820e541c8877b29e2057411b8fd7218a42447b484df22c508de2228237048a0c3400b8fd8846f08dc767422b8002001c05d8147068208ac158c445052345ac86591671fba09462da8016848b16cc2da9168846f3ebc7a790c50463294c09f422b8836000c2838b9081a7265c53c40cb8d962522058c8090686429c8d383b72331001e065827f0176051c00381ab021a0604a2397bd064a02c4029842503aa035c1778291100a4edc2138037066a04ca058c0cb04fe001c0868325288e02ec0a386fb0162147c36981210c3a5a3a058c0cb04fe001cbde810d064a0b5415081ab0382106c28380030c3a034c37d832f0161034e13f97bd021a0c9414794470df61b3c4b394772c4623dc1c096bd0b5207fa058c6e31a460ee46a54007819609fc05d8147065a034c02981032dbe0c941f38a0105de0a4411881cb015220149db8af504fe040c19282f705de1c9c11586070836000cb6f829100a602a440282f305d60a8437d834119aa0d6c15e80070d9e0ac420980b12c12274448680dd089a04a43c3855b129a40448e3907b2282473c35a8798800f1d043718dc51a4635c47468ae70e9e001c0b385d684630bbc0298147087a0b0c6488251276d034e06580bb028e1bec36d80d315ea139cc2694af0a3e0f9c03c84210db21b84bcf86370395034e19680cb04fe02ec0a3832f01a608c418f949907ce1be49ec863a8463034c19786db065a032c05d81470df60d0416a82310e4609fc37d850715ee11bc371872d0e3218e2118cdc51a4635c40b38d4b194e39f2069c6db11460cb4065827f0176051c37d80d306c2072c122851f0db21b4c27c84f702421d0445c831f064a52641508237046201cc4028637032e271434e86a3154604c42d580a5185e2cb43658428848b032c0698361065e1b6c19681470df6106c2838003048a0c7c11b822b26aa0df41c1947706fe315473e8abd0c120d0a1becae700c2051c9aa82a111460d04052860306fa0e042ef46038176051c1a085330cb63a146b88e8d0c0635d42ebc619027913fe658830c848b106c001850701961bec33382d50836000c28386db028e032c197832d01761bec1a084ff0dc6259cb1188f7048a0e0442d96a70d4e175a42dc6450b52472c8e38f8d1e36404487e816b18bd034e19786db065a032c05d81470df65e7c1f381b7063e034c391c51f11720482069c27f064e021c18f86fb0a0e4884069866786f651dc1bf865b0cce0c12069c27f064e021c910831f05aa18cc37d834112ce13fcb1188f701a61c8c4a690112b1e41ea27fcd711a46352c73e877109fd1c9e237822b27791b6e0a3832f087918de36e82bd04621c9a2abc04b1e6910f60e496a52f3d0cb630e80ca861b16d49698cb484a7234c09e804b1e85032e42d80ca84a31b7c36d80532bca27dc9cd423381ee03ac7c3413d80765592065c0bb028e1bec0658af5295e147c04686e1065a5b9a065c929017604f40a3896507ce06dc065830d2dbd032e18f82d50682032c85190f51f0e402cb02948512e9032e18f82d50196403c7df8f3115920942065c8a3063e0b541a08cc302ce04fc3e492d5002e133c2da80cb1f1504f605d81470df61e4c3c887550e121d1c09e93d306ce1b7c37093b708de179417892f104564f3a09ec0bb0df61e4c3c887090e8e0a040a3896507ce0c7c19396df05aa03a409e8233200a3edc7948ac90c6d08ce05d86fb0f261e4438487470c1a000409e825311621e8c14083e7064e03a418f86a52dd206dc3aa871d0682100cbd2858b065e4c445e690f1210216ec65d90e2827b02ec37d87930f221c243a3828107ce0c9c0748073010e0c7c16a96e92dbe06dc3aa814712ca04f4201832f0aae525c21e896711ee4c441198947100a27b4048866904a23cac7478f251e4e11744fa4669959219a2128c9b504a127b67918fa51d46026cadb87bf259e59247da49b598be06cc2da8eb084a33c8462f8ea0827b02ec37d87930f221c243a3828107ce0c9c0748073063e0b54b7496df036e1d540a38965068226d4197949712ce4c44128880501222f344f6813f027a2b2408c908293db1f243e792d50f6e03147498f4b2b9e3d424dac79107ce100c18f496583925a941b347e18152079c0d1479984c6234a35ac0f701f6) (ReplayFast.packedGroup 6 0x91671082a1056a0b0c18c96a92abe1fc424784b1107a57c48be422fad6207249638fe322e246048bc910b069e580a115c7550a1a140415e421f80ca001c2c087290e7a15fc2bb87390de61c743aa80010a221404286956f2d623f0c196822f048a09cc128953b084a0d14371821f05d240248c88f15055a08aa174c26702da0d9cb9482e9054208ac7fb8f2908b63332174c755063e1a1417682e9244e487c406421f84e6087c4e280570eaa06dcb9782f705660b0418d866b29fa09644e89729082a110a17bc3e9067e0be2122c16d00025b2c17b824506cf099c1188fed20ba3c0c3b2918a85ef06dc17b422f82da08ba17bc16d05ee0a841b39009214204ec89d436784ce061c7ce8a3d1fee3f2c026845b284e5aa2196c0010392042412896cb065a40ec7e2910f06b30d2ca0a432d84ce0cb41a4823115d24022196cfed00e24172186c403071d0be618f83e90d0a4a3c94889d10b5509168c88f15055a091217bc763063e0fa434282d507664a3c8e183fd0dbe4a4490f826705f20bdc8d042f982da0fcc1d1881510510bde0b691311e12466c10b80f32bad0916133919122760d24bea423186922d5c3078b54845f40ec7e28ee5222e446c026811701e6116c13787ac84570d3464c418784ce0d34b5087cf0fee08bca0e85d5226d04861a68ae880e30d34a0a4065800e1ca439e85770e721bcc3aa856500021444280850d2ade0af4b588fb721a243cc85790e3069a17545b48b83172e2e8c64f8b8c803f20ac96a9458800f1604394873d0afe15dc39c86f30e3a1d5400085110a02143415e8007003e019412d8231084a04840c3948300e209a47ad8a531dc101c67b78a531dfd019607d8fc30456019422b80711f2e3af41cc801280e3115c07d8161002601c2115c0fb1f865ac4000816d0456115c00980711d3e3ae4762834d0baa255c09e4071809a234c3d480711d663a94419882d0baa18a421188970bde102c2238eac84575ac411584d509b6117c63485d918c508ae0b680fb000208ac7cd8ebf20720d3409e94cd09ae2542115c0fb11a659ac755401f80021d54280850d057a14440e481b50212007c12d83cf06ce494a00fc10904a203ec7e1801f00ca115cb348f97207e406c1cc804f19f101967f0917b0d52415200fc10904a23f0c00f8065084a0284a1f831901be1804aaf421b80a2013c821406588ae05b407d806504564a843f7896304363e4c67c901684371754504821a8457013c0258f3684374a843d487cf0ff25a84115822c80cb05b407d9610803f042412880fb068e007ca1f82a100ca3e6c820903902764072032c16d11a60d647f583490435007e0b680fb1f862924469801f1e7e012c09e4007ad62131c876800700ca0bdc86982692151019626390ed048a019417c830c848b131c87684bb150e0e6464188d30659001e0e481b50212001c12882451f223eb47d98fa51f62058c08f83490742532c4094245873209121beca2118c50d9e04782b50d4a100c4aa4359823a422a196c01320510c3676690ad01ee004a17cc0f709ba136476e8ed30baa318a17bc26704de42c215ed44f04f25d1cb274291809a155a128c05704e6023a122c24504931e341a5834d2155091601d813f0f96091446984bb310e408a122c001046f13745a9423184623f9c1348fc08463099c1378fc684570d247cc421b872e55f20c3d05904d240d2090c26704de563c81e401f86960d3481b400784b62c7410d40018242007c1f080bb003e061c37d8147046e001c000834122d63f748b390cb01f609420c3c121003e0f843c887930eaa048400f80bb0df61c2464281870116139c08294c5146e0dec3a34187800e00040a3834104563f5c862818712122f32115c71d000e02ec00081470682061c484861d046208ac7ec8faf0cd20c32118c1b729e908ae118845d02d604fc3e787d30f6e21b41158cb50ae60af47674231a18e424c77a879510cd061e0a381c926a9048600f8007017600040a386fb0682061c11b8231038607040d5824502424edc124916b1fba414c8b38ef9212e117456a80f7012a234c3e78bbf04b61edc150848314762a9c26b916f0c4e30a2124c71d22d63f74829916708ba045c54f965922be148429495bd22d909161a08001000e02ec37d8147003e061c11b82310356070c0e0824522d63f7482991671df2425c22e803b15aa013407b8095274a1f3c5df825b0f6e0a8424196472c92135c8ad8c29154e189c8b7424582021c244ae8bc3133a07749e1423789ce041439284ab1672147a118c187000e02ec0008147068208c44848290846b530c6544231830e001c05d8001028e0d040da916b21963f748b390970b6a03eca9941878176007c3c88187020a531437a41878f26051c0c381c326a9061e0c387928457424c65a907e830f1d5438481470c3e0d0400080070176051c38e801f030e242411a8ad50fa621b43e787b7039608c439d836106b22bc42998507049208acb238245179e08da115c909046a2bcc1154249a2c241348b2910502d6013423082d884631c74484823515aa1f2c3f587d310da1f3c3db8399045608c4b238237033e431211bc4d7002e293486342359fb23f5c27f8fae8463424c83f830d212108ae4848ecf1de608ac00b418780a6051c0e480ff014250fc0c383af075a023c11884f909f6)) (q (ReplayFast.packedGroup 6 0x4e1437145d985720c7a2ebc4752539155e01d803f00723aaa1cbd64f28fa0e5a299c5570a6517060548563096654ac59a433d81d2005445186e3025e014c0f480a92b8a158c19e9323166915ce13582651f810e661cc8f9102c63ec2282cb73099e2d8226ac4750c765a7c04484d4861f0c3cac48c3281cb18cc28240ad8206109418c80df01ca00bc05684472f8908de1a282368adf433c86990a919fe3b422abc0f9121114ce48480fd01ea3b5a28fc03b007a00e47524507805e5bca282c3032566160a27fc8e72d95137e25e846708151376c24983f15b5136600182c91a1637f4707888d1b9111be2378ab90c2e2ada26ac467266912ee22885c0896356042d3955e88df186c55d4445807600fc7fb444388862a245338a6d14be2acc33996c48887135c52e8a6b14ca22cc547443d8e2a1a6a213c09b198104ce09989ce884322d44cb8a58861f186c61c430b861e0c2c561441581fe02844ea9454882754bcbc1837088171a8c26084bd08fe111a10dc04d0435001e003879287fb03e422243f381f603b479488251ed90cb61968fb687df01dc4ff421f843e1112199cdf12a890b660b38604852305849688202845f0d342ae421f81fa248a003c0010de61ce439e80070a1a0b641a2821f066608bc148434584da09941358367221908be394873d0afe15dc39c86f30e3a08bc03683ef08ae116c22783452bce139c042810507e63bfc1d18f6e87e7123c00083fd07463e041f98f5f00ca144463e43fd9e223a6c10183f30fd21fb477392d5102a0194a1983a518fa3b241a481af1e090d161a2918087e7593c01a821902610d1638e851120ea0d1480443ef80da0fbc75f90690d561154833906509ce062c24792f91e7d0fbe1f795e709ce0414247806d07e60e8c91b87eb0f96520c2888f2487e701b474b8203295a1fa21f7c3f300da0d141f743a3812648dcc2e87eb0612538a1a2d4830fa220641d1422f800208bc01f834507fa579c2738105091e102c2098f3b0096007c0b385110c09104e000841302da00fc950801f102e0e942888f1f19f20d2c79981b71e79102e75e8e9102da33321fec00107fa102c82c86ab20ad102e205841392f626644dc898912861bb49a188c510de4d144c8440b82da004c01f92a1102e0e942888f9d19f20d2c80f81b720b90ff676086ab1d8908be3aa822f07fa4154834816d0d56419caf384e7020a123c79f804b003d0ff601c966887df14441f743f3a2f21aac8bd43ef9fee1aac7fd422f80063bec75f8f0d02c6013446986ab1d563c2c28295e70dc60214951822f0d6d0a4610f850d05b20ccc003873d0e721c7491683ef052243b4870845b09ce062c8188edd1eae123c04994890a223ef2148c71d0e721cf410f850d05b20ccc003922d07de0fcc1fe902720621aac81695e709ce041424782911e6a007c2888a6087fb48b446983fd02c614447d843fd91a6013400983fd2bce139c082848f003e144479143fd8a223eda1f9c3ef007e3b4475b804d02c649021f7ced32052439486781630d56438caf384e7020a123c7a88093018e1f0440a83a2803f024c01c87ab003e1ed418480b6866703a407c80fd01ea579c76b42d98a220b6217bc2f70ddd0b66286821f000e1cf42bf87390de600041f983331fa2451c823914b0732520c22d804d0f9e234c16c836722010cce2bf8007043e0fcc286873d0e721bcc000823706660ff40b683ef18b2579c08281b707fa05b42058fdb1f2a3a9c7ea804d00724c92205c16d081641448258f392092116c025834b0279102e0b68403ac62520a1f7c4c705ee323446983ef1d750ff67d790c3204a31fc86443338de61ce439e82370afe0fcc2bb81cb06660f5462c95e7020a2caa1f9c0e909e22422199c4c705ee24242f38333191a05b41f7423786ce08da1f7c8d30026412a10fc1c5043d0c4688b831123150f3e4e4823f072f173c371436784b654c462342f788ae117c8ac424591d24a8a11bc26704de441a10fc0070e7a15fc39c871d0a1a087c11b824505ee4b1c7f142f785ee09ac07c92c70ade402217bd2c71fad091612282f701f24b1c17cd17920ae460422d826d11a50bde9639148848b091413580f915d20d2c0e492c72322417463f918a85d340ec88d8c7f222d09160e492c7048908de10f857f258e08da10fc50d000e1ca439e87390de61c74000821f05d20bdc07d839905f21aac82c917b009a045c22b87ad04b60994623953122190be607d8755208e451c17c8dfb009a045c22b85010f5a1b8c12d822f843a593a10fc21f01f608bc1b3826b0d563fec7d0803f08ae59a21b3c0fb1fb63e547ea845f04de0d1601f9668845f03ec0e4822f068e0d141358ae911a60d2c82f4345a2a20c361a58bcc843f131c000922d21da0cb418680fd0392087a196cfaf0d563ef2186c4c709761aac35942f9a08e44048a5804d0c490bde7e886ab1fcd0ba685f86ab21a509168b2914f04de048211bd02d2b1e3eda117c0fb0d56117c13788d30242412210fd0c10d660d2c11b412186962ba2032c2670241001e39487390de6000400380650456087c288822f0de61ce4394822b0e7a1434ab790571fc646048bc910b0ece3bf2117c6f30e7215fc394858104561cf43aa810904a21434b58822f035a55bc8c0912b22f2442c2ea8a7b2e5e1094122830d063d) (ReplayFast.packedGroup 6 0x234c81e4011800a060c3aa805501aa00443bd87730a86576c0958391043e15fc398821325764ad210fc005030600442a180d527590736355862882872f44614401181aa00140c187550002084c95d808501d2043c08081070a22143c280850d03861e4c00885770e62546c2e785c92b3a04d4557956b18e60454a7e81430452179caaa84d91742108471040d5800a07640eb880d03aa073402a87550f261bcc2bb857f0e525e9499b865f0cba196422480c58a0214340e086e3083202ce05989fe80d30b2c3018b9d0c4e4bac2ae91708027554c2c1400580120012003c037100a1062002c00702f20004009877b0ee6150c286818701aa104c00295db02560e42002c001000e004c2a180d5031a1bcc0bc81872c021dcc286877b082601a4b27825b0afe08ac38e96cb0b1615940f785a705f61124a5086890bce0314a46934f0cae19b4b6d822f043e0ff40028c950446211a117c3e9097650c4246805d0f724bac8a292052181031628880c4844712342f38249240a3db48be912b0be20b7c58a421fa17243cc54890e90be22c52062c001047e476c0bc8187082615fc22482fb0d121bccb2794a104b61c7411185650cde08bc22285e7043e0ff411882492012211c062424988b611548d44231a40a4a8c0b38fe2843f111419690ed043e4c3c868422f8d121414404805d07b2199a06ac00702f2004c2a180d5030f1ce4b2840d58a22001c00987730eee150c286877b02f201543aa87930de615fc0c395db2c1e1534015812b0cc604d4a2485ab045e08c404780d529f908c6042824d2bce037c557422f8cc24d8cab784be830f169c2bf86f30e3a150c0bc80550eaa052c0c384490a025b2c1c48512830f054c2d381ef2d62150cb00817900aa1d542b280012e52061c124808f0a02139c08981c9017e08c4371838905f60af431b822f25d6189a15ec7b905790926b58805500020a14a5083890a021b8c4ed81c90461061e0f796b10a8658042c5817900aa15940008307030e023c417810903960f541f4866f06361a2415e86b1115222c43d087a30c321d7c2db863b19ca183c6744187860e5ac42c58001010a09cca5092cd0bce1b7c19c866f04920bdc15083190d120af4358818711621e8c2db83551f8a3fdc79490091fc603b422d8bdc86ab059c08c80a711de553cadf87d11eba3e147b28f6d1d320fcca4542f79556174a15ec8090a0a1a2430383d900b90926a5082731f8609248578f531f6e4374871908121d242e404d8119081a085c172879c849309cc12d800109a6141412481c907d20a842b7421d82ce05b47f1418d82f259442c1808d08da104c0a1803129e201a20a1d64f0dee08f2034c21d0e2a0e42009c00702f2063400880130286065ca784013832e00040098007031a143420996cb0eea1de40bc875529e200c408a84fb02560bdc63987930de615fc398964f057a4cbc3308b7b2aba021455694ef00d10bde202818c80d355ac1aa80692aaa2e8427141978aee1e4a0c6c013101a065c288818c800b0bdc8b2914922ba449402885f10009065e39c85d6831b20340098223000e05e402a87550002143420987930de615dc2bf87292f4a4cdc115864f0cbe197432c844906ce4d3c1c886e11392106415089ff017a0b3c1ea8731266e139c29983912f4a1974370841913fe0244327934f0d0e1c7440680012e3e052c0cb86670cd21894302912b22ee063477e462585ee3f5c8ae8625212119a62ab832d21da313c8689081218a42e476b81690ff9199e30386ab148903160b3803b2b7e081400787e90fda1fbc96a872b018a3e147b68acf1efd031606282df05c244c216dc30f20110a8e15182db0771004e0098792849309247d68fb106923eca32dc19f0c6748e405346038c66180c7f6834d221d18ee8c0911b069a402231bc22f0c67180c1a583491f8908be8b88fed221e4644137822e8c53016c88845f98ce2545430e444399ea33dc6794013800e05e437987390aee1ca428684432f4a19642fc851100251866313927d16a9181e3378505116a01fc146805d0c3a233444c86af077e26c4307929318310efe6268c2280bb2fec26b8c2a80270154009814b0afe15dc406933708925e9435286590d0e197432f864f2d621bcc3aa8565000219bc02e850126421b8c20c89ff032e072c1ea83e9059a0c1c35888a90f421d7c98c83bf0c320a3430391d8830f42647d3908d030e4282313cb7d174a2e4c4288b86877f2ca45978b4310a22cda02ed337082a06d40fd40138afe15dc4069337089212ec02a81790de61d54bd2865902961a9432e96b10e3a000426985010dc610641c489ff032e07ec05080cf0396023c1ea83e904b60a842b783bf00a2013c02e8eeb002644d21dfc50500fe0cac2698fc3077e187c9028fe11d523f0467f8fe68adf12ec7e1856f189e4c3c7d68fb51d4633fc7de44438e7214342bf85770de6001c0bc80010ef2331ca788661026a050c09494ef2ad6110c6ea8dbb1b3e359c7398e5f04d2006c312c0510c3d110e1f58c732a4a5ccc221461f82ce33e2118c5cb1c4e14146ea8e311c4208c4739461d8dda5fba30ccbb517aa2f2c4288bde877f19bc3448505116a01fc14683bf104623448dd93191042181e9498c1e8c0b05b494f4603a2163f8c1a791708bcf0144027804b1ec5177ea2782790572))) (q (q (ReplayFast.packedGroup 6 0x394bc1844581620c3c8e4444380fe22d428288b300b91086084925300ee01f2209cf872146464c8d19167076e373a1c8c39115010ff61fe89a68817042403e43fd88c65ac41ad827b27090fce54686171515029628880a487af3be478e86ab1e2d0e1645c843c85b701e403a8582814b0b6c05280051172002216dc005014a022c280850f0386072416d83f30b561a8c25a83d7257a1c4490783850c150fce00281f3257a0f5ea5983478a660f3a16dc2db068d0f3e3d983110cb60e661cc8fdc868f0f5453742db8386029404581c90a6602ec002850d0a1e0f3c0bc81f12ca21ecc18881790b06113400292bd2ca209d415e924700c2063411b96b1068e187c16d43cf838610140fa408b88e2022c2c14399a0261aac805439194ea29dc541934114e102960e380a487172d2c5fa8bab110e2b4202dc05b27090e2613592a286bf308c5a98ad9110e2eca1aad73b22dd0d162e585c927fa37a2113c07f0a0a0efc3dc822712010ce67a683a31d950ace10187e925aa196ca1985731e4e3c9405fc44f2545029605d8005014a02fa068c10300f902ce19c90f4814b02cc2bf86f30e1200143aa83450d461e1405282c1295e140428682b3049a5d3c029810313e5029600283450176072405284ab043603421a3c4bb0c3e3f743559012867341dc08e90a2843719443318de92a720b32068c0b30e1200141a28785014a12cc2868501096a10640e481c3095614cc02982a10b0215fc379871d0eaa088c3719623070a27fc04880d12c26096c10d8323a0ee402c5df8f168437086c2ab8347148e0c8c469905a814b0d1405d857f014a093446484f0814b02cc3848005068a1e140e4850d0a02070c35182a10afe1bcc3aa82230dc6588c1c28743066a0ce429980a52016196c8514345816616aa19cc4f10946129c042805b27424ef2159c2b3057219ac9d0847f090212bc3719623070a27fc3a1807727790cd653884d714f10c8e1a3930e83ff0cdc1f440b3800a02cc05d80bfa7d20fa2059c0b3080a02fa067c61f1fb902fe38480052d1e5ebc2c0857f0de61e0c327865f017e014caaf8322817f0014bd787090f06197c327968f0b0215fc37980bf2ede023c03e83a90e8609f496140bf854216042bf86f3037e0c8c2738077064a07fc33d40b3800a5ebc3798709042202fc280850d080a01cc00287550f064af432f865d0cb2019420c86e30166033c4ff432d92fe2fb42678bf281675dbc0594323811e01f44f482cd04fa1d0a188d21321950c2e1af93848613256425f42f983c657b217bc9712c5904ce36f86dd02650ba619a93a885cf08644e242d9871602da163c2c1261908de11b8345220209a48a5422382f2088a15ec08d29610ade22184290ce216fc3af4285a1c236cc5d08d4e84a71a0ca94424f85021092009c18500250936a9a8aae849305b491f4231805a08f2117c6510cc60b42115c2b5058619aa114c6510cc60b3a111c75502b61c54a7041cd8caa4eba0c3c64f2ea5057630d861718d9052e16c839881ab1bb45ad406588ce112202dc2b7058d0026a0394990b05001600481970009004637b94ce800b088c02d8011000a060c000818701aa052c3798213257603a40878101020e0194b65952f0a22140428681ab2d62502c0e68b9d02ba180c17c83450f5e0c440b48adb158e107412941cdad9654bc0d384ff04561aac7b99111230e3c141708a9a80cb00140c1805b0296084c0838101021e03a4039808525761ca42bf86f30e3a03540c38223002208043aa80010a22140428681ab13be4e14b5880650816162c3bd81cd02ba180c3d78b5d15b6231c56541cda70a0cdc0d3843d05aa08ac3558f731fde44448b98f050ee25a82032c1cd173a057417c834500ca0ba20e6c337039907e61ee8ad0839b141403f8229039a07e2114d2eb07ae2b8a0fcd103228a0d347e9414b800a060c02d93ac80d301a461484d716dd01a60348b7109ae2e6a034c06926d62daa06ac0050306061c111805b0eaa000428785010a1a0704bc1959b0f261ca410992bb0dc60214a3e82c880d3135c6148b8b26822e0202dc005030601a42d2818700b64dfcc0396cb049e083a02dc005030601a42d281870b4e1dec0e9801103f21e4c2bf814b04520844277856500020e3c51992852a5e083c12d824d00b606f45ce86032b1e189c975905c80b7000406a96b10a0a145402d81a70455035600081bd0a0a016c06a822b2b5a4bac2678c9b0c1e328202dcc9506161aac26d805a84574124ac78fd28453001400880690ef6060c3c9857f042209441c7414b8002052c1f441ff9306133c4cd414b9466052a0fcc005030601a43bb877b042200443c9857f03fe070c0e081f883ff07749eb828f04a255d20fcc43d071e09cc13882c880d3180403441a7a5d60172034d7cb000a1e4c2bf82290e5215dc39c86f30022088c0d3840500d105760ae8c5880d31e2432f96e50f12197c327971f0d12084427781830eaa159400085110a0214340d5934f03f207fc1e7825b01860a1412180690a0a202445a828d0f72017417392eb064618720d3c2230f2600141148729002210143c4864f0cbe069c16742298f261ca4b8f80050422004418f832504f2088c30084050f1201040d3c1a7082a07fa111c1c30009087e585830915a5035688391510692452a02dc05b1f8e) (ReplayFast.packedGroup 6 0x2b402e800528aa022c0698444833b0014004926309ce0014004926300d21c2420a939300ca01749318a73031b2d8cc07980c81e303c407e8f6a81cb03e432d40ad838201a60c6805d00d20014004939301ca587404584df05e60c7ca4c940701590396002800900ba0634034939301161434a5980e52f0601020c6c069011601740ce818d00d200140049393060652cc1a388b926dd068e18885330cb61eca0c6c05d000a00240c687150f0219642878222831b0014004939300d252cc00280092726137c032805d01a606320cec05d00d257220c6cae720ee3c5c80591b9238e2bec7c3412fa36a121c78e4113831a0bfa073c4e701a6459a062c34b05f902ee0b381611f4502ce22d8455235901a60598009000a4d1c03493c305f201749a4926301ce1c2437986590eaa04bc9c980650a02143437183c90346024427388a3185e034c7c3900b20ee46e424b9488816706ac034c0bb0eaa002400293470cb21c2437985010dc614342bf805d044603140e593c307824d1c32792630e124e4c1f483730e8601a4273853301a602ca062c009000a4d1c32c805d0cbe193c9c993c30e121d540e186f30a021b8c286857f0b0258ec95d8085059e03149c285ed0c6901a615c85ed25e1017600480052841002602e81b100ba06d4004404188de034c8e4401391720962004c0130efa010415e819d01160174002875500120d743f083450a1e04ba004c069008202ec009877f0efa0fac113819d011601740028755049a14040db850f06f24f5427f866d1172135400486830bc2044a034c2270b55004e0208005257a52cc11380bb05b60af40ce808b00ba162c2b280130a0214340db850f0b56141c03497c105021704018964f0bd60c3a140c91f04634d3c237422780ba010400281eb257a02ec15e960100260e120cec2810b561a8c00293ea8083010423892c70339086e07680f31d39067610d833d000a01743848041044e1e143bf82310de61d540ce94c50d0a5f5c9ea419d800a0174384822704361e143aa819c867b010411882270e120174002821b0f0a22e431796e70e121bcc3aa85c90efe0fac0ce93d5017619b42f083e90227120c0894227800a08c40208227079e1c243798743309a1d54af380850176140428688b906e603144d3839709b2612c2aa4309ab1e3f72113c2270437086c0204231808211c4a57800500ba0104184821b0de61c243aa85ab0f0a1a8c1e782c9045209f41fc812f27aa068c05d868304610c2600287090de61d0c2c0804108e2017410d8309022209fc19296132c2a20440d1430980ba0c240db82288613001438480410de6086c3c287550a02031210dc5a709cd010602e81b50081044e5618ae3159a5b1456240418eaa0174020830907fa067405d877f07d6044c39a873f0c1a1c24b008005036e1404286833d07ae104c1ae87e1025e000c10d83452a72389c1c5835f173a096c5aa9821083a234a209c75500ba1c24020811306121dfc1fe819d07ae580428087350a1a0cf42d58005049a04bc9ea81a30d0a0244150833506450f5e39a85c90c5a04bc3f083d686bf0e2c26b835e833b0f2428094eb26da06721fec1ab00b90f5e2d583798a0e4f54be0891e8613044c113428183320172089c7090082017400281eb257a5a3c39f960102260a0421e411380ba01040f5858103d2074c39f84752c02044c13b838e80830014184804100ba16ac2808379049a0d746f443798de61c243aa812f0dc60f241bc43cf836e01721bcc7090de61d0c958877f0b561f844ac8507097e0de409843098082089e38480050f09010602e81b500ba07a41848709000a07ac3c186590b4e5a3cb0087550de61d0c280850d07fa1b8cb038199036e02ec020839b1146089c18f848307233e1c78b809306450c261c8805d000a1c240e981a9030626346f4877f0eaa4ac437987432c7e031427c969306f204c418485aa8723001402e81d30e121e1217ed41520a502ae055916e834f1b2436f86dd13bd063607c8cac81633c7480990ff10ce429a055d1290be2457a052cab1185101a68e49199202646141a5806880bb029402e858b0721029602e80a5000a022c28685110176169c05581cb031a07cc0588444831b001495e94b3031902c61f583ff080e110a055c5a700ba02ec00980a5000a022c286851103060704a5281d903ba077cb28937f281a118c66883d70466104c05886ab2f06069c8cc405d80ba001428880a50156072c17e88b92b010bf602e857f0a22029405581cb258e001419a844480bb15fc28880a50156072c96385810e121434280850f01760014bd7968f084212c4002968f088a141402e83eb07fe110a02ec0052d1e111445a868f09a6072c3aa92bd281a5dbc3c1806500fe197432c84190dc60f3c02e89ff0c1a1bb41ec80bd05fa499a222d0f52146402c29c865a8157143428881c10a1e14044d185810e1202940028755015658ec2d587852c7e4aec074824d0446031439f8cd1066a104e8c990771e2e428c80582ab0f490316b1187428157143c2888501134607042bf87090a1a0294002858b0eaa5ebc10881d903ba077c5ca968f17124af4a06865f0cba19640559077235e46e478b900b0826113c11988d304b60c92055d3210a1e01fc45a828d015603120c6c013000a503422297832d6250fc0c681f488c7)) (q (ReplayFast.packedGroup 6 0x96c12793e3020615dc00092a709ee0c7cac080df002200bc21581c7145a089c57380a5016207fa02ec0010af213dc2bb8575091e007c29084bd0a8e1514220805d014a2f1c0d78156814b017423780a50dee04dc2ef850d0bd5024600f8071044e0104247830707aa159429080910b16150c2a0853f0b421e4412982f3025e15dc02e81b702ae0fcc24680a509ae04d2048c01f00e2089c020848f032e14842ba85770af200043c984b704a61a9c17982ed097a130493f80590a8e151432a866500ba04ec07383c102ae140c1184071836e01042d18071043901fe21484d7015901c600f804100e20374081832504fe09cc06c80530b4607b438d83952bd610ec4ff4071836e01040cb81c306b901060cb804100e2150c2bb85790aea1e4c0699077053a071c80540718a7e15042a185770af2007c3c9857500e2040c127842504a2182413c81c70a1a0be45e396b1068501c60db85430aee1e4c03881bb06bd01c62bb8793003e00040fa807f05420afc45181c7065a0e42020c0010aee1e4c2bc8575032e007c038814b01224a5c9c985d9063e017400880408297014c9a6924b0287088c1f48337116d024603885770f260242073c3c3027502462bc85770aea065c2b281c7039210642a3818d03460d9c54c8a9323da2a5a038c5772a1a065c0db81c300e101fe13b831e80e315dc3c9814b003e1c6c2bc8575084a09e412d810304a2093c2bb8001254e071c0e4851f003e040c1ea82b323ee01c418f80e30e9e0a841f28091072a0c8c19480e7028622d4a28807e8567151c573832d03fd09de1fd83e884a70c7c1f28408844f060c95d40e781ce0dac2678c50843b070cb7e414b82b207da097c2f505da182a058c12f016102ee0db81c70392052c11388a3040602ec3f441ffa37243d410e80510e9e4a8a0d1c18d06ce0bf20cbd56f003d064638b927f2a5a06420abd07d21fe0ff4853414d8ce25a243f3407d8d8e3a3403e85e9061d04ee1f48223081104d6338875f119a233c44c87a30d6216dc3458ab4803f065c00f81c3026a06dc00a85211b52370c2228d8c826b007c09d8de908e219643308543026a53ba09dc1b7003e172c43c84752fae09dc2e48659304a527c0e381c91c5637dc6ef8da91ade607c09d401f8386007a089c34d2211039e26b836a81cb3de416e82e11ecd01a68a6905317ae3f7202dc4510865007e0db81970392007c0a6805b0a420cd200fc01f0aee053402d84750a22143427b850f0a920394318806904a6194c371800103fd03962a184f702ae034c07280e680b7007c00083a3003e11d42bb8511034615e427384f10d7e13dcbba84a30d3e110424780e9010a5d7c286850f0a420004089922f00b6052c0308557044e0d141598338834715dc00f84f708ea150c27884e702ae1afa0a6c1c9034502ee05d92d50faa227c0a688af023e3eaa0d1c01f08ea15dc28881590af2068c113cfbf053a40ca0d1c50d0af213dc0ac8577003e11d40d182832c360d8411341a38a1a15e423a851108c614cc0a585210346080c15b87e90faa0e64243906b053a3ff221ec5b304090c2e13e82c50615068e0a58521087a432c76f80f5034510f621e90531df2425c0798444887b03e423f843d040511fe07c8fa3204217dc763443d8fd21f54457814d08fe047c75043999d6a22bc763437193a25be219ac335056f14cc83b90f5088a428a0d1cfbf1dbe421c21e9032816748941f3837080e33efc86a903300e242ca00fc1c30346139c9f1848f2bce041407484af0a1a143c0cb857708e2144496384c707aa159429081b70002118c1cc8275003e0adc05944af8346139c9f18197091e579c08280e90a1a15e4287857708e21444963852100020e64257827508de02ca257c47108250e6627393e32bce021427b8471269e5ac4129864f0ca619549c2922f0dc61514a7741a38392065c2888399036e070c0d1448d957e2b02240c8af113a1f6a00fc0b3003e3be48af915b091a3daa059cf1d238246d42468f8e803f155c059826d003e12040b38eb51ffa3cc4246c98101261f1c063448180c21eac903879f0f8220f406389811ef9007e03090031e263e0c0b3801e88ff1fa43f587d5259e519c0a64463abce139c08285a303ed11160b08443823e0cca21ec8af142e591a210c11f2a8910761a08b7688330d9c808829d20f51056255833c882711bc5e343fda88a3e3a1f7c0ed04090f5e07b88ec808703ec02143cf83b628520aec32f02b90f26338978a86370784bdc424d849a0c6a1d1c73f2ca90e2e0b38cb0870b09f455342e784e20b9a1bcc053143501ee238807a86e71a4c2f9436b99261334635436794f219dc47e4345a2120d14361914c868f30b4601859d182d044e0898d8f1c5a385c0b1834686bf0cb417c435d8b4612f42a381f6868f348c6e283a31a950d168298b771fb90cf608297928637198432c84c0846f0d9c11b431998f62214605431184d61812181c6f30e85039687a900b01ca428a17fc0f706d50bf67c694571e350be6805958f20ed0a9e353975b2d4d05761f79384815b057405642818b9a172c33086592f85089e9f08639297e194c38c422386360c64047419d854e0aac76640ad98ea31c2045d4212d9d01a623a95290c610026288800880bb11d493d4009800a002402e8715249901760ce8069036a) (q (ReplayFast.packedGroup 6 0x39e46b78da91a42059c6304103813a1cfc39e80030b9237a46ef8e8b0baa30c204ec09d0362050410e85c90b96040c0a5426580964d8c5bd414b8296050410e96e9013a13140e281472b35052e23f86630dbe13140a08463043a172432885cf01fa0994ab88397059e12e4bf6836905b236ec6d998391b5a610c6d8890702950b66ad284c3012a0ab416c42658282131407e847f013a118c10e80030836198c36f85c90ca2173c0e282cf2fda0da413284af1226272c4a89835308a0d24c20419d8cc61b7c1f497350f2105f66dd8a4b075d050604e81b1074e02741be81c52ac6071c11781410e761724c2684d90982198c36f83d12881050604e837d038a558c0e3822f0cc61b7c1e8817d0da21b243a08bd90bba007425f8e13094637dc219819d09a60504a20419d809e000c01f805500b210ec20992a31b2234140ce87fc89a723ec08289da8947000c01f8e351b32128c6878dcd1bfa379c22c82a9009e1ff21bec09d03620e5c04e956300061724269873b06fa12e40e39571045e11bcab0888d09850df604e9563072e134c39d81c706fa11be11780030b9211ba1bec397013a134c0e39563045e1cec38e81470cc61b7c1e88003083617242e58b751c6a61047188e3d06fa1392269c3971d06131433186df07a20274ab1822f028e2dd471f44c5838e0272261cdd90b6a37521cbc1c501390d86001841b0da21b7436b85c90d9209ec1b083968983000c2e48d0f1b9a328c71e44bf803636c407a8d048977000cabc95971b3d12e6ad78d048967000c20d86510b9e09ec9e440fd803636ec07e8db08827104c00144af800600fc3d38ca9259e36ec6c895cf1a09128e6da816f1c6911064b4894507b226ea132c441306609946e5443b978a10ea231c463123636f2025c051009634ea246c5c90b9e54e41f397ec88ff000c22b84591cd10e9636886d700ae4d8c1bf81a6862f000c01f87a910320e946fd9835062d11be6d68db51a0a22346e0446382e205bc6d94441b06637ea21dcdbd02ca35ca219c26504be371a214c07900e613c2213d84b303e2b6a20cc1f12d9d0e66b5b94a729750b268d185b5234907363738398830f061c16481cd243608f21fed37107f9104e22784591cc110260ad80310256543a1fed22b1f7e3d648199379090243ba1fdc26301910fce01d803f1ff90f9627b846508d615643628b04878f0f1c8b343e381ca455489482e51ed5066e0cd8f18878f457c7b5915b18ae425a089c06902263f721e2c5fd30750f0e38f9638871713dc2af428b87162f0414581651f210d1e38d83c286330c641a343c382b2507c92e43c18b6a2192196c58f1691094e129832d184d0ebe1d78b72877f2e3c2c68b84875f14141f142c18b520b021d6d2ad186d0e8e92b863f16890e6630b977124ca0f221c8d2a9098622ec31f979086e71bcc9c543718c1a10b4b948bb486d711f427643678c1a0f22104c4f50b1a08221afc3c718350d76460933d2531044e089914c868b30042668bf0868718b4385433f806a111a143c6e72ee1090e2cc87510d2610bc2e284f525921284187887501860a1c449824306090ce63788740866b0bf443a43238daa1d12187c47d24a25b3217ec6730a950be621783728487090c92a42ed8dda2a72175cc95184d0b1e2cc8c8e858319148cb42bf8cb2184c26242b7976630b41f68b10856703acb41428b87162f047dc4277843603ac7ac414b807209ac155814a84a70cb460284cb17ed093e3799511066e279c1e94231861e30c4bee8c3e844f09ec11c422195060f7453140cb819608820cdcedf0b6a3c5a0a5c0fd0336135c18b40cb8196052a110c0cb21f1087636486d10e8d07fe1b789d68347025404d8e9c833703f413591ee832f0cbc9d4402f8f2e00bcb3141918ce24f1a0abc1112989052e87e85af21e9050e62982bb005a5ad209dca6315060f64534413781f6047204cc50b14a1025e04c8097113504d637d947e825f03b46604103a6565312073c81f0f420a2a020c3af0081036e134864281b303b421340d3a4de4d62068cb5107ba2b5a05dcc2b17660f645a940b198ee132c65240ad869a0aa456340a58006116c2278e648123000c68e8dbf1ad63694737848710cd01fe0298059097901f6554858f152901c63af86210eb9017693092ac80830eb4047401fa4de1d74462886f23ae22fa003c007032e007c40185c90b9601042bb87932e6e12dc1a18e78808317242e587911cf2010403f9736808339e4001841b0da217242e586c90af615f400892f1049a612c1df401180a60342003c01f00820244b2287910022150429f85750af200040388053020612e425984250322094413c805d05d6036c11183e90eae01f40cd83c50442140c003407d80a622dcbf5833f0a1a001a038c5790aee15d402080110a7e150c04896450f22007c03881970a4200049538227017501760818053280e1764a4c831f049e0b0403e82c68023010404896450f22007c0388227032e15d42bc800100ba014c081842504a209e400880a910ae0bac11183e903360f1411080ad06e1004600f85790aea089cb22879100ba109413c824f27c6014c2bb8001014a050c00840ad887600da008c31f0022071c20940a5803e089cb22879100ba014c00085790aea050c2a38549003e15e42ba82272c8a1e4402e842504f2) (ReplayFast.packedGroup 6 0x9de1ec8b50814b02949d4427182ce32a2132c6f130c909462e286950c99093e38382f88007000c127422b800608aa09ac0030269093600196328493000c178423f8006240a11bc00311a908c60019476813f000c04f422f8006587a114c0032521088e00184a4843b000c25641a7800653820cec00327cd05f600195108297000ca7641498006140a0a0c003262104ce001866a8207000c37140fd80065bb206dc40d086902f64618b3081671a443089516815b000c1c340a58d9a0c8a04ec47107c9024605a82768037058c00d407d82de5302025c165147d010607c8310806f16641de401d8cfe1daa00dc2610741000e00e80030b92172c00d401d80061e4a00dc2312ec5000e048801d00061cf4ad040038006024400e801580e6579a001c01b0122198c36f801503560f4400181c1003a01cc0298077064a0c9c6908d4905aa0a841dc401d802a0074087801b0cc61b7c020804b030611c40de81c12752566c01b825129f65e4c18f83cf2d7900de0208015037a006c2e786df275217240e0959b047e284402580370e7201f201bc041002a06f400d86df27520704acd8a11006d012e0208015003a043c10e89a923ca5db404481ab037a012ca7c4041802a0074087801b0cc619440c0809108e21cf40478041114a09ec50882cb006d007600d8a11002a02440c186d10cb21b7c0d581bd0382000c04e93a930fa566c71392bb079e00743c494411c7215dc1c9409d802a15fc4524003802a07040de86630dbe172432885cf059e02749d4823f2882000a04ec6630ca20b3c39e873f09660292001c6df2752566c001841b1bfa35646e68d0f308202b470c4091802a000c20d86dd0d925efa00ec6d10dae0072025c6d10cc2198c2e79313139e04cc4f182d303b20afa00ec1dd03b2069a00dc1c3002b0274288809d0096000c20d801d00360054ae1987d1c4e1b7c1b685c90f2200245c78ba717322e7c5c283bf054a2db2025c01b2e9e00761d3801b04fe02740c2873d0da21b24025857f00220244ab7801c814b000c2e48e3f1d1634844468dde803b006ca27809d0e7e005439e824d04a60074718409182120302025c09d003609fc0c28015289e08bc0848a0d0dbe19448e886c90e7a1cfc36885c90b9615fc2058251133e269422081491c7900dea208e3e8037027400d85110e7a005436f93a9006e11c42e485cf009608fc96382288097000c20d809d00361ce4364873d002a1b7c28893a9046e172c2e695c32f8200dc04e873d002a389c39c80a508e21c74001803f2bce5d7c96380e9009611bc1248369027a355a01bc09d0a2200da03ec4d92882130201bc09d00361ce4001841b2ad603f400a873d007e1b7c2e485cb0b9e173436493a9046e570cbe0807d047e08f48008271054208a45bd80bd006e0454142979506d235546b6953f1acd01f6001841b013a006c39c86c90e7a005436f93a9046e55ac32880fd0e3a198c2e48e27059601f4a1f81cb08de13641bc83692a8204f418b8d6d0d56359a03ec24d009605f41d78369027a359a00ec0030b92345c6ef888d1d15006e00d85110139006e00d809d0da21b243a1801d08e2194400a8663258e01f200ec01b0da21b243a18651002a198c00e807d859e12cc081401d813a15dc36886c900361d0cad185cb013a006c6f48651002a198c36f85c905965e7c0da943f07a2093403e801d192e32fc6778c6f117a334a03ecc6719c632dc6758ccb16ea0a54647401b813a1cfc1b28140802b071c04e801b2ade172c2e6809d003615dcbe084710cb21984a7781c9036e01f404e801b0aee005436886590cc61b5c2e580910ef61054180858109ce579c21485a7010a10240d34091839216b436886df0b92024405992cc8123198c36f865106da0b344fe83e880fb1b4436480150e8612340a0401b802a027436886590b96173c2e683610aee5f0416c987d04ca0df400481b703920674140878902fa22b400d8369260a052c04880db00fa0a84b8f831e833b0d8404e86d10d9200543a182d930fa1b7c1b6837d036e1964331877b033a25542bf8581044660dca24417d8dbe0db40be40db8006106cab5871d007e1e9c96784bb1a0e036c68f42d98b96173404e86d10d9200541b087430aee5f04001841b2ad6172407e81b703920df400482d9016655745bd83970502555404883a51b3e364c6ce8c9d1b4d0e96001841b0232187c14243978dbe1deca2442d98da21b2400a83610e860df404e8577001219440e481b70cc61b7c1b682cd07d2067416c83d307fe0a0403e809086fb0d8436886c9002a604a1b4c16702da355a1b0c09d06ca06dc1b043658b92172c13e93fc86c3005404e873906c2172c2e685772f8209940018dc31cf2377c6b78da91c56099c44895e086c3005404e873902810b66001841b0b92319c57e984482831c7436886dd0dbe1b241b28d6f1c56606c6624015836e0052081c6630ca20b34001841b0b92109a00ec003260e377a00ac09d0e7e0d840c2873d0da2172c2e686c9020611c400e8577260a5f0433c80a503920b6403d8055002a05046e142d9a60a000c20d86630b92194425f82cd09ba05066b7861f1b51040e04e873f06c21cf42e585cd0aee5f0433c81c902060e9498281408297000c20d85c90b96319c6738ce3308a61642ea84871a3d0506001803f1b86))))) (q (q (q (ReplayFast.packedGroup 6 0x26640dc81e11ed603b410587ed0fde1eacadc845d22b61c948b341b9811245ac86585b10b1606e4067839b20a614a41a38c0e837305547ee80cf011245ac0b88069212e07440f181eb03ce432c829916d1ed614a42d880ed25ce2a820aac069082902260349097074202240aa8547037206a68298069212e033c0d281a91fba0d648a941b9811205542a38521219603cc13d4155816a01a484b82bd0e3a055482981ab0362432c7ee83bd053d05560349097019e096c04c81e12196086c3024121a59e1f8c0e08ef92cea3dac0ed827480d302240678085011a0554865816d00d23be4079812122da06e40c591670b66064c10284870fd6456c3e58519014e3f720dcd0cb012a3dac021916709d2123c0974121824201a477c81552196022412d818b03de459c82983a52cd504860aa90cb00d23be40798039019e05b412d806125463dac8658085011a48dc06c87eb091e4b3c27481ed0c9101a60aa90cb019e0e6c12d81c5024207247ee9153069601a20aac0cf0132075c82981551ed6076c4df87d70f961f8c13a8ef9037e06e48a989871fb909d68aa809920a602541aa4155819e0264829816303ae096c042808d03823be44df82b30fae1f6c24792cf02aa13a4b3a81ed8992459a044c08921960f9413a9097012a00e4067915f0112432c04c9053023e07b43ed87d70fc6058c15880eb1ed6076c8aa835586ae0f4a158c05104b60d5495041ed813226fc829408984b6033c8af80891df201441aa80f3007205b495140898112414c0678275212e04860b681c9038a454c7ee834b2c9a03b42138f6b054207b41ef91548113457c067825b011202340e481c522a63f741a5812116ee1c74295829d22d509d613a82b086ab114c227846322d50ac682981b106110a460d88fdc84f70a448294275a2be033c04c81e103ca432c7b5916d02da125c0da82b11df106be8af8b7f092207748b640cfa29a0f3486581af086a033c8af916705060f3c13d9109010a023404485512252096c0da909704ea059c1c3427581f600f402787a70f3e1fcc96a966d1ed650fc0e281c905423f74ac29152819f45341e690cb086a459c07d8283035e0f3c13d9109007a021404680890aa244a4027825b04ea1e9c3f981b5212e0d5428c80ce86ab44241aa95c7039207144794275810a01dc046816102de414c8b589d704e910d60d7808d258d06b60d69096879f45bc22f845b03e7459c9dc915a835f45341e690cb04f6442401e8085011a02242a89129009e0a0c8b78ef9035e10d421d916d03e207cc8298f6b08de117c230845b08aa459c8b5915b22be14fc1e7446f81e6096c042808d0f3e59ac96a91672c6a123c274443ba29a0f348658ef901e609ec884803d010a023404485512252013c141916f04b611bc8b5843b08b6118e286915a8877096c8a68085011a02242a89129009e09ec884803d079a432c77c80f3035e4a8c21ad0cb02c20dec82941af879a432c77c80f304f6442401e8085011a02242a89129042e013c141916f04b6455421a8f6b035e414c0f781e122da425c237916b091a11fc0b38fdd0a2a456c23187b50fea10ecb54448d88be116c22a916722b6457c25484110a8e58ba23fc0f32252013c951446f82de11842d88ca8835f096c042808d01121544141827b221244a410b83cd21963be48aa84351ed603cc8b78161035e45acae987db029e50dc201c529212e07a48b641af82c23be4079828322de021404680890aa244a413d825b035e100c7ee41afa21200f4027851522b6116c95087a70fb61fcca1b96a9212e06bc24144639df255ec21dc1c7090510d60799129012657e43e087ff29d10f360e1809920a609ec8848085011a02242a8912922a606f47ee8a270382120a0ebc09920a6047c08b83d1212d061e7ee844d08e211ac232916b22b6457c0b5840d092e149c2189469107d026604c81ab212d02660ba83e10132075c30a808729f2459c1e681bd1fba03a47b594330f821f340c383d2879b3dac247849516fe45b4b3e8553300502660d5843501320cdc0e183cc886b425c8aa83b707a502665348bb303b205648b68905013110ce3f6839d10d1061e4c3837b2299003684b811922a63be400687cd2e0e261c1a0834f229a04ec884827b29b2061a006c7b50fca55e4487800c884f03cc0768ef9287e3daa20ac1b1212d104e7ee8409822e03ecadf43e583823be21e9c1c322a50f460d28fdc879f129c9c043bf833e0ef63f587cb29050ebe07d80ed22ce287c7b54187a2a60d041a78187044e44221d2c45d08a2115c8b5915f22b612d429f9380874306d477c439782324b8a070c0e901f6038425591668727385c0b7816d02c2059c8b5914d20a63f74b67838387060ddc28b853d02050e1e0e28fdc86fb06d484b4379850627321b6c23319c208cc65e4369922a3d121b2cb4b16b21334346867d08f624fc4a18b530b1e4f44c04884f10fa22a421c849f0b765e2cbbf845501da05bc13692a286c31a943c14357876e28a2191c2e130bd0c5e02a931c862314bc2919078860346f4292907085f3363c5bb81471ae10bc607680fb093d0b6637386fd270d04de43b87a310c6161c2dc85b7026e4a6a169c671136d0b3e19586ed07b20d5c8dd42bfa57a07c49c942a597622ebc9a08baa852b58bc8c74285ad9e072a140c42f006d) (ReplayFast.packedGroup 6 0x1f543e587e92b260a7c066915280db019c82980191ed601a40369167143e05fc0c28fdd2b22019c8298fdd022e453402690cb0fae1f543e587e92b26454c04780f3019b072477c408f80ce414c026851d219501b6033905300da3f740268409219501b602690cb01f6019c82980191ed601b48b681e92ba2425a036c41502fe0134865806720a605840368ef90326121c28a915a80db019c82980191ed60134865806901fe17ec506846d22be456c2989627297a1082033c0671fba14440338fdd00323dac0f7916d03c2425c02690cb22d605bc2d8806d22ce023c77c8193090e14648ad408f80ce0e1a036c06d00323dac0f7916d009a432c2d880671fba05cc0298069020a023c226846522be0226293807c80db013486580671fba03cc0e28ef880cf00647b581ef22da0134865806700da02248b585b1040d022602690cb00d205e41d7406d80ce01340cf90ca80cf013486580191ed607843199096803301348658019212e019c0f1905301da06c41df8fdc80cf006484b81b10032425c033905303ca45b48aa804d219603b47ee806d0fd21fac96a92cf036e06d477c809312d658d405b95f905aa123c241912906320afc4c24067809a432c0b080ed04061fa43ea8019212e06c4ac88fdc80330134865801900ce414c0c480c303ee02240b080ed080a5a0c24785a88113013403390532196058407680858a42110a033c019010a385c28d85090159006602690cb01da026c0c480c303f607d400c915505ca44a403387e925aa031c24787fb011205642d4876307e102260429155076e071c8a94067809a019c8654085809a432c0768fdd010a1f2c3f5819e810b3f7402680a7219501b602690cb01da067a00cc04d219625d400c905302c24b543f494e68033006402690cb12ea4b543f480ed00cf0dfc033406b88a601f2033d14d02da080a00cd129009a432c4ba92d50fd203b4101804d219625d43e087ff12f2442441a806900d601b40b7816702da1f148b58fdd229a085400c851506c608f48ad85d10845016e0b09436809b0264829808522da074c0ee81df212e3dac8aa809b009a1f043df87d90fc656447ee83570376454a026c09920a602148b681dd03a6425c0ef915501120134894805b22d63dac172809b2b6e033407480f1091e5e4c8b3405b9ed60b9429081650a5650dc8af87dd0fb620043e195b700ce03c412591670bde5aba026c05700d2083c02682d501120264829808522da074c84b811f03ba3dac02d916b02ca14ac8af846522ce03c4aa1405b810a45b40ef81dd009a22e4044852108e2119c15385a8809b015c042916d03ba3dac0e9909700d2033c8b5804d04b217bc0a8847108da119c02d404d819e45ac02b80890a420264829808522da074c84b811f03ba3dac0268069006a085410c9109007a0954be0915f041e026c238846d22ce456cb36840d26ad016e8af916722b6103402d40cf810a45b40e990970132414c08f81652cee0224290809920a614ac8af80ab22de02148b681d3212e077c0ee80690f86043c067846522ce03c4ae9910904320482067c1df019e04864e185a8821f3dac24784a7286603c48b340cf806a095422340ab88d20f142fe833e811302148b681d3212e0264829811f019e45ac14487d70112459c43281dd1ed61f6c3e1809b01e2031c2658120811302148b681df22aa07747b5810f0156015c04440ab81560546034820e8157043c04c9053010a45b40e99097023e033c8b582890fb621040ee8f6b01360134034844d08e611ac232915b22be00fc206898101b61e6c24785ef0156085400985a8821f0264829808522da074c84b811f019e45ac14487db10821f0c0ee8f6b01360134034810f089a11cc235846522b6457c01f840d01b61e6c2f780ab042a096416a896b07c9043e042916d0b46582a067c09920a602148b681d3212e047c0ef915503ba3dac10080691c2e15940c181a5019e131c087808f163a44a417d82e5126624bc51181510b7a150429d87c91466158404181350fba21fc1cd832912d22484400880f076e520c4bc8352819f02148b681d303ba069403480cf00b2083a067c08522da07748b380f10132414c0e98f6b22be0f1c0d78451090214547ee40858132414c034808522d6060c0678f6b00a6040450f8a0d011e459c8af846d0a62456cb1388450fbe061a067c08522d602648298069019e14c48af805908ce083a067c0c3019e02148b58155034b11c42368467078d0556034820f019e0264829909700b2457c24b81550fb6061e45794a282ab1f0c42096352cda26040f98ef8819f0f440e78f6b019e459c24a80f1010a45ac04c905300d2057c08b893522be016423395e91df250bcb1a40cf83a245540e78f6b010a45ac0c1858b0132414c034810f08e2283458e808f22be44a417d853105ca49644974085819e02648298085212e044c8b3810f0a52047c14487db0f861f5c3f181c11df209d44ce8f6b2c6a06f4247818709d1033e0de80ce822714a42d78864819f453404c90530a52021484b811f05121f5c3e58fdd130e0f4a044d12905f60b9449740858132414c0d2830880d301a404c81a880d305547ee808922d601a484b80cf0736096c042916d03ca414c089811704fa0f0c8b7408580d2425c04490cb019e05547ee803b22d605c412d80850b62)) (q (ReplayFast.packedGroup 6 0x3d2403a807300ee01e40a38f31001e086c07c800d00363d84011ca270542030200dc02318a5003e1a080551e92051c798898f0f9e20dc3db87cb0076058410080151ee201647c180571ece00a403083fb1f1e006c7b0835b00961e9cafe8f7d0132015c7b3825f001a00547b880591f06009c03b823b28360a8474e836d001e5acc39f8f8a809701647c1807500ee352c22784531efa3e2c2f294810291006e1a080551e92051c798898f0f9e1fdc01d816100b23e0c02b8f6700ea01dc030825d042e61c4116811b25423a742e88f87089e5a747be401580aa3d2400a801b00962ddc7984091889e114c7be85151f15012e0a389450037005401380770682006c7b090010472012c16280a51ee9012e03b8341004e006c7b08239002a015c02a8f6704c23d240b180591f06018474e803900963cc4457834b0fb63dd415c800d01ea290c064844f1f1e05147be404b9d3a00e402b80551ece098402c8f831e9214440de81b11f1602440258f4c814b11048f9898a80370d341a48f31038e3dd200ac01500360d0402a8f4900b23e0c2958f8b0a420e6c01382db0e3a1c3c18180a51efa14540a285348037005402a8f4900b23e0c2958f8b0a4201d403c8f870b0601647c1805500ae0e6c1c78f490a623e347b3826102c61c74387801b072a205c19788df018902967c3805500ae0e6c1c78f4900b23e0c2988f8d1ece09840b1803f014a006c40b80c582363d64054c1df1221029601f80591f063e1c22880551e920e6c02b8395065e3d9c1308163004600a403080a506923d84920815d046603c415d8e9c814b01647c1840d007e114437086cd00ae3d9c13080551e92058c03b8d4b00c23dd40528f6128fa177c18585d101e23a743d3848726ed029602a8f4900b23e0c2958f8b069a1444798401580aa3d2402c8f830a5600547c5406b8a4214ac7c5873f2c2d003e239825b08a6003c12f8f71001a04440238f490a5611cc08880471e92045c7ac806b25c5003e229826100c202447ac816700721e9c41392cf25421f3cb5087ad027a3d84007834104fa02dc150838504823df404cc5d1112d01b61a7898e80d716d4034c1571f0d0136027935e8033146c0e5400d809a432c0de8fdd0386454c006914d01320312006c04d219607040e181ab0132414c00c81bd1fba057c90480e90019016e083963a809b01348b58067212e06c47ee806b22ce01a477c80f300320e4c286915b08ae121c17b89710b6621648b6805b0b5616b4247800909c101ae033909700d606c47ee80691df203cc0cf89710fd501ae033909703623f740348ef901e600641c9806b1ed602a49a5879722da457c0369053022e14c4199406d8032019c84b806b1ed602a43cb915f269645b4026916b020a037c23880691df203cc01c839302f20abc15887ef040501ae0348ef900ce425c026916b00320e4c049806b20a6580409494dd22da457c24b812e80d701a477c8093009a45ac033909703623f7426380f31c2a384428696c3290657045df915b0f921a0424292d5018e25ac2c99243110101a61be8067809a45ac03380fb01e6459c77c8471258d019e026916b0a22196c7ee405b809a45ac2908543021d01360368fdd014a425c08c804d00ce56fc052806d00d208042da916700b64ee40e5405b814a425c0368fdd023201ac026806722b61164b2c852100b502960da80cd00da3f74035806922a6159400c914d06962a040528a62819b3be406780cd22cd033e00c85b514f10336026806d1fba4d2c7b58093019a033c087d5c120a5033e00c839306f60dfc8aa912905ca617a066c0190a422a8c2d59053094e14ac8af406d882a051c0e28ef9009a019c034915300320e4c10187eb259e0884abd406b809a006470b806b1fba0334067909714f201b482980e18a3608fa067c06b052103360358fdd009a019c00c8393229a080c47488e514f21fb40a3856d0f560e74531406d823e01ac7ee8019072615a414481c50faa4bd477c406b809a019c035803b0e3a00641c98a790ad215b45e682452b820d0412d96e320a5019e07980671df101ae0349153061a4532034c1c71fba06dc84b80a703923be40798019072658c2033c01901da3dac05080e080b7013400c80a70f924b542d5848f095650cc7b5404da2da16c453c801980323dac02d9167031601a48b5806720a600647b580cd212e07a48b68529009a432c2d8806d1df203cc035915e819b00647b5805b22ce0134865806d1df203cc034916b00ce414c0b0811f0316457c047cdf1291d016e036805b259e01a48b5806720a600647b5804d2196023c84b89390782044c290852b22da56f48af408f80d245ac22e804d219616d40368ef901e6019c82980191ed607a48b6852900f901b6034916b009a432c03691670b6a023a036c0191ed601b4034916b00ce414c295818b22bd023e0339053009a432c0e2841280db01a48b5804d2196019c8298161011e1f543f4806d00323dac04787db10824ee40c5915b22be260424784e6811f019c829804d219622bc21081ad1fb9016e3eb805a80db459c07d965a80b701a48b5804d2196019c829816100323dac02d8403029d01a602690cb00323dac036806922ce16cc8b681e9212e03ec033811d20a501a602690cb00ce414c00c8f6b00d2287c0bf81851fba453408b95910fae) (q (ReplayFast.packedGroup 6 0x2660ac970081231b9c1c8400582de4ffa001c005000501fe00282e880f700142054079800a20ba03bc005017101d6002807a80e7001447d406f800a02ba036c005140901ae00289fe80cf00145004059800a27c202bc00513cd015600289d680a741e4024d0330b6a41da01bc5870b1211ec5f740218b2a5eac1d6400b86220c02002c4291376266c00289c1135619c400586ed00022512005c99300ae16449389359081e260c4c5870324fe2692002c0050016008401b89ef018223fa01bc06b00a6012401b40538b421694478404980ea01cc10985a5001201d4039821300b2015405485a720c6467497691a4806f002406280cb11d6169c4c1400b800a008402c8053001602444d5805300b206340549379013201bc4cd84cf11d601648dc8053001601cc03b81eb0b4a101c8518009064a019c97291c4804326ac01b83eb00da601c024807700f218e402b805313660082024c3eb0e12012201bc3eb00da029403f88e3257e028c01b802280ff0fac03680a5127601fc4969807126e01dc03c871d0c2e18e405f893280ff01fc35185a10f0624c449789330e1224ac190893c814b0c4c35c822880db26ac052806d124d00de49e87090f061a8c49693c30b16601c49b971b125e24cc01b893080db23ac4dd8969051a1a3c338860107d65c6c4c5899300da17144c1874d061d03164f28a790183169c03f40bf899e4722052c3eb0eaa01cc02b805300ee0bec18986b90d4a167c09940a380e601dc95f831c8133014c005805900aa5ed48384091a346124c8ce406f80a6002c02c80572272124c89e4005800a1e42024c33725bd0016475806f000a26ec3bd85a514661ccc3008773300e01cc02a8079009227bc4f089eb13ba19c491881ff033a171438384f512960bb44b6404980de00142c589bb0ef61694519873307361dccc03807300b2015403c8049143a28644fc8091246207fc0ce842f129e25bc836958f059d0126c0380550092293c5018a3105a648c4376895a8093262c2e2871d00e6015403c870709ea00dc51a8671246207fc0ce895305da25ca01bc42f0e0e1a4c23e804925de5b3401b887510ee15ac2b388531126233c24c88c3273a133c268826311c218aa048ca13099e2872037c0050ee61dec3aa8a3300ea01dc1d8836f026901b6c0389a4800b014c02c84bd1306264c002858f13350016036805900a601bc0488f89000a016402a8a070e2657aa048c06d00de016402a85650ab6262a037c99b00a6016402a83690a4201bc2678009123246da037c99b300e293c45e89d280db01ac036806f01220264069899a8133014c02c80550b320da427a8a41009621d443b884b119e4e744ec867d2682132cb45980b10d646da048c06d00de01ac0488a41141e0c5c2b2980b13b10246036806f00d602449398bee812301b4035831700a6016402a859d06d201d403c891d0a220a74796406f80d602440378a0a81235ecc52a406d80da01be48e878e80db284c035805300b212f402a8a250c8a27e44e3836924d2132c46e91b70f4614ac8f0406b80a6016425e898280d31a5c1b540638d1a5e02025c58f259100f65d98bb1054a16345d740298d1a11e4266849e804f009c0148b4c804f009c09d402986ca2d72013c0bb168e009c5a7860116ba5d945ae8945015e2bfc1f689af1695009e5ae8b5928822d4451580bb06422d6c26b93450b1a21d499f884b11321bac2448b5508361a0c9a7862d0c1a06845ab401580ca52a43a0400f8592437a005c00f1eea06dc0078f7503863d3400a8e9d00aa3d240058f58802b003c0e48f74801f003c7ac81c10029008e998800c802b003c7ac81bd1d3a01647c180571ece01547a480271e6200f47b08023002a05147c785f12df6269200ac02900f210ac79880551e920d044c787cf00ae3d9c01e8f61002a3dc41ad815f001e3d641ea80591f0601dc03086f90bca3e3c131845514865ef4006402380aa3d2402b8f671d3a00f40078f5900e601dc011834100960a8415583270019008e02a8f4900ae3d9c01e8f6100464002025c0591f063df422780551e92057c74e8015131e1f243e787d3107a1edc41b886d06da012c7c5852b073215c406d85db112d012e02c8f83081a113c02a8f49002a3dc402b8f6700ea583424784312be201ac7c7403d855a289a011cf7d00aa3d240af811700b23e0c2e8801b97ce04e2007c0591f06015c7b3802700ee003c00d8f610472400415085d100463a7410d804b1e6200f47be840d00c6098c12f806f1f1e0034243806880c701647c18f7d089e0154a638f48807b015c7b385e51f1e098c01e404ba002174403b802704720a8402a8f4902c2012c28c8f7c809701647c180910072018444b8827106a1e9c3da80630095008e007801b1ec2400403b80270472015c7b382bb001a097c07c802300aa3d240b080591f06018401d803d017e3df201ec0591f0601547a485e516263e3a00dc0551e92058402c8f8300ae3d9c03a8077007a097400d8f7d013207147988a2700da0a843e780a302363e1a04cc01b1efa015c7b380551e923a741568a270a323cc200dc0571ece097401e80551e92058402c8f8300c2113c00d8e9d04360ab43d38a27259e3cc4abd804b83623d3200dc01b00470714798401b80ae3d9c02a8f4900ea01cc03b80790045003e02b8f6700aa) (ReplayFast.packedGroup 6 0x427410287e925aa01e47ba81b328660b5424780652c5e00cca6e890b250a0afc15b918880f3119c0f795cb0066576a039c0732c02427403c8ff10232436c07195be80f3580484e81790032390420c8d3923123dd4117809b21b645d40b680d930be0c8c24982e522a6464c03c912e80e7006486d80e3232a05bc03981732d9e1064af181ef231242741028f750fd21fb40d992d5102a0b84172966d22a644bc8c9837f00b245d4b55919880e7465422990db00a200640718ff1002e5fe418a909c802f3fc400b9194803745d4133807c802f436c01d816f195245d486d816f041a10cc00b4019a1b6038c29085430aa646548c7816f00a2114c05b8ff10076006400d8f0700e608d203ec107222501ce8ca845300a2436c0b7932900e6436c8ca932922ea3fc40b7800d016a09ac521934b0f9e51bc84e4073a2ea3fc401d919502ae4664ba2826f27fd006e00c9175016e3fc401d8543232a154c8c7845300a2436c0b7852101c6006c99481b5213a04641c4915302ae5d14b2c401b9fe24654229852125c6046408b40198032045c00d80b71fe2150c8ca8553231e114c2908396803739040ac823f0df6006405b8543232a154c8c7845300a2436c0b780e3265254dc7ba81b5213a026c00d800d06460dec8c4401b82ee042c03991991fe2050c0649112803305dc05b8ff10a8646542a9918f08a6014486d816f0a42038c00c81e503e207bc84e91891eea068c03e811906464ca48a9804700b246348cc801b0c3e188cb2c40199e0e150c720823f01864ca400c8177016e3fc401d8543232a154c8c7845321b605bc071837b269646241bf8f75225e024cafc83230f82454c02680592331030e86d8543232a02dc720823f0d9a3c1c0b781cb06f604a4070918906fe3dd4061912e81c3158cb6383cb07ea195c11b82eb001902de86d80e31c8203e405b815901c103e601f85192319038e07d80f301da464c78395371ee902de0b991750a8646542a9918f08a6014486d816f0a4201f41c4932922a60164951826f233101de22e807728da464a05acf7521b645d404980b5001a09ac0b680f90406617c3f587ed05be4b3c40a912f016e0a84241952f06820e7a050c4530b62463c8cb84a709cd02260e0810f001a03fc050811301c60b8c8c784ab232e436c07c975f232a16c422980888227044c0e090da8227044c2734117836a4272089c4ab232e037453c975f0b624652087d43f0542028407f8e4118a60ad416191130446557c40d82d505de4664275818b225e46348c782172d521ec412340379c8203ec07c80ed2326454c7ba943f056a0b0c10e8223006e557a083d1751c820984135826f225e454c1249198820b014403095bd231d03d60de8ff081e306ac84e407f86fe44ba03bc45308b2463c208918c805704544a082791c82043403b919508b201fc7f8802b22ea06041bc918f0702069c830852b083a0e3203fc077232a04344a082791c8205ec0918125024e588402c9061213a53f48c7919305de14ac62b8f7480570e6c015803304f201fca9782bb01e2055c8c940f19e0e086411e85d12a5e0a84a5a40db85fe51ba023c27f008d030e1728870808f11ac0888046815303ec21e407984e601e201bc4e7053203c401b879101522fdc0618beb17922fa49398bda8187310460280c3119a214c425867d05aa0a84265847923f60ee462186970b2e127a061c67d01e902a618380a90186233444c8bfb0ce2018c5f640c381520a645d58bfb237600045a540a98532036c45488a7109a02a45d6884909ae19cc16a82a101863e1c1dc91fa81870a6406180290b1e165c5f040a981b622a43d080df114e475c26b8e771cf619cc05491a3020a11e48ec83b50776464c0db90a2820b302cbd58c0917fe4ec48dd8159180e48c45a640df8d161a3460540db860e036a054c4d71cfa0b54150830705e60bd47c380df077208ac23b80a91152036e94a977f0d16302a054c4d70ce62124245403781e20a84183971d006e2fec60482d5060e310426586730d1a018c45488a71092213406d858f01525c3206dc68d0ce611e42658cb32fbe44cc1dc848a806f5c7414c82d50542036c3388105007a041c03188a9114e22c49368849109a1e8c8fd83b9005200dc2c98c0c820f2ffc600812d07b200045a64105ae3a0a645f78bed0ce2018c45487a1000228ac405861d16c9036e5fb803d180a19f415080db01eb4d0ca7980f481b719f416a88cd118a233c425885310de1e8c8fd83b9183600de33e968b23f611e4265980b1142163c01b979d093e16ec24d957b0d261eec06d40f581ea019c5ac40f58dd630c2078cc2717e60a6461580f118060c1c34684cd029903c605d8001184d037e78b83b91f0d015e1fc80572a15035e146880681a711e434686731096214c44c889b091644cc151806280d71a8412b91d501320c1421f80d700d5033e2a4870f2c2d03362c88a7881971d542d080cb2c8900f65dd803d175e5c74534403d807a2ee438488b9176e19f435280cd0b161dec534860117622eb412196cd066a2ed2066c03d17721c24b8f8a68807b148401e40cb89ee1bcc056885c819309a430f40c78d7a1612062c5910b3a312a060ca5b150902fe911898505a102e619786fb2d9e592c12640af8e3604d2054c3b922650296c008cdb0b1a3322051c17529f1)))) (q (q (ReplayFast.packedGroup 6 0x961f494410021006e4c280bf02120b2a00cc40100d5004600890610032563c7f84019837a071400bc0170022418486d81611e0e03cc2888519232a463422c801b265206c484e811f004a0064015808f231d00ae00696af005609b412f91990bfa44ba015c011008a418200cc51100364ca48ca80170022418408880190a56463c253846509d1006678381b1213a006486d40259e0e06c484e90db0022418407981610109006e0d88f0721b603cc00890612ba2427200cc0f3002211148304017a1b6465c00d90db002241840d8909d038a3c1c07995d08023390400b8019004a00cc00896cf011600e4945851b0a1206c4056918903f6037415b4011805e3fc400c90db002246540b78033005600c47ba83ef0f7a56fa018c017232e006486d80331fe200bc18a909d004a0c6c0f09693129900be00c803721b500460128011032a00cc00c90db1c821134236846708e211d48c6918f2326466401f805101f600c4654816d02ce01f48ba40118afe1c3c01980250032436c720801106fe0ddc39f80550e6e44bc8cc80e9005e027c0278263231e3fc422a803b04e10046387871d0032436c8ba816d0082454c37981790032436c00b919700ea004403d91931eea3c1c04980428067009400c90db002e465c72085b30b62464c8ca847102f206543798501019e08c40239174806309bc131807f22e9009600b91970032436c01291950b62056453c40258032436c012816700c9009600c90db002e465c01891930b6603ec0128547231e14840198a790056006486d8017232e0784054909d0fd21fac41e87cb2ce6029c8c685151fe100ce015801921b63dd444e87ef07dd00c600c90db006600c40128547231e014429e85490a4200ac72085110a1a143c7f8918d07e6040c4c0883f107a1f2c413879f027e225c12d822506821744a3e9112804b151c8c7844f004900de07980371e0d011e38e81790032436c03a8041001900ce00c90db1c8205b40b3917507063fc2015c033008e00ac247801921b6005c8cb8a790b6616c48c9919508e2321caf681ca808f006486d8017232e056402391950b6229e2023c48f002e465c2a3918f0922125c8c9833d1ee900e600b808b058100ae0158033891e005c0ac9421058100c607980ed1e0e02247ba402b8032436c00b919714f2006e2d88511232900660de80190056005c00d80f1232a3fc4290919308ba465c2d78396805706f400b801b013a5a5200dc01b0032465400b91970056464c2d78a788057028c00dcd13213a006400b919703aa3dd40de8ff1023246540b581390f9a0704783801b01361f043f296350b1e063a00dcff10232026c00d87c10fca58d40c78599181d006e8ca8ff102d610da00cc01902b2016c00c8159003606ac84e8f07012a00642a3918f0a42005c8cb84910a1a46344c087bb2c910096286918c803753ec8c9401982ea005c689801902b6075407a81c1213a3dd4a108f0701d6084416081191eea123c0369433057a1f041d487cd027205a48ba40199a2642740ba8017232e39040918ff10382054c05c801902022ab445c894c80333c1c0198f75003258d42478497052900667838f7501d600c43e087bf00324b3c8ba9579288e0a84113848280331f3408a81690271005e720801703b205d42a6804722ea00644d095db1fe200cc08a812b02d200948c780510072464c228801b009a016c783401ba2ea0984135826f04ce006c89791532332444c015918c809b03dc3d640398a86585c067814b0605006600b81d9003200e478380f70146464a00cc0191e0e00e60e080168033011c8ba919502e2013484e801702ea076400c918f0aa601dcb3e8995006604547f8946d2326036c243918d020a006c3d64019808e45d48ca817108a600e4028801925421f3c026909d002e51bc07a4019809a427404a804722ea005c0ba826b04de006c8a99199003201648c9404786fe44bc1bd9189008e3dd400b81d91c8208fc02f81c11e0d017e17286fb077225ac15087c10ffe25e48899523044e178c10a919904c653a2026c1ab002d011e1f08016803331748c64017a1b6038c00c801700e6465499480a100c25fe41bd909d2312011c0f795370509011e0bb816f1eea026c1919153008e01648c69199007e017cadb87c1009a01fa030d0db00e646540b780172652038c8ba8079213a02ac0f881ef231201847ba809b040604bc19187ed091e454c40d91992e8a1d244d696a2815701e484e917521b6005c0399329232a02840b7801901c65b3c7f881cb007654dc030838922a6055c8cc826f0c3d01e600b8073265200640f295e3036a4d2c78385ad016a22e4a034073ac02427486d80e30cb601962888ff0805f119c39f872f06fe08c420b8130802f006486d8e4100e6463c00b97f906f642748c4802f00f23dd4032816700fb08bc7f840658366017e172807e805f436c00c80172ff242741bd918900e6463c071919502de08143f492d5005e3dd404d95f900fd00be25a81ef28aa0a1200bc073231e006486d80e322ea05b4032919500ee01f425a81ef2b7a00bca2a96cf231a464c783801700be0f5a03ec073231e01948ca807721b645d40b6801901c601847ba801702e61064af19189213a08140d987ed05aa0b9440a912f2d5602ac8cc4065a1b645d40b68073231e006407181792c02) (ReplayFast.packedGroup 6 0x180400783ff18222fdc03d812d2e960f54019401395de3102007c00d0c0200dc613800f187e30440068601184e310460d8c05176e5b3443b88cf273a30c45fb807b0cfa04b431694f300f2153c013400f8c02306c0078c11180a005400996cc802b310460d934116da0f640184013868231043738c1b10e621dc43788611116233c43d939d277e245c0098af900ce015a009c6e709ea1c0404885692876222429b85b90b6e11540b69754801f306c6208bd300be2f22006cc110f22309c60d80a5188213d45fb93d1267a498499f934110be1b943758c3f1862310c39080210d0e0d0a005c1911881002600580850e121e0c3518bff001a0024608400d80160214608800b010a1c246078c130ce2303403a86f311520d9c3a0400b8e124f0c2c58015005a012400680990e120d843c186a3010a00ac009804927b2003401687070b8a005432f864f27864af401a83b3004a002c00782e7008a52aca4d805b04e603a4084801b033600fc03f81c701260dfc145812f07f9011696d8024801730245a6867105da00140f7800a806b1c243c186a3278a2eb2007c049002a00ac38487830d460d841f1949b00b600fc00782e5011d003638483610f061a8c042802b002600b400a8687008a003403e919d180a4bbc17284a0801b00b404287090f061a8c03e870906c21e0c35180850056004c8ce8015009200ac04287090f061a8c1b093c3257a004c01a800d00b6526c87785b5237100d6044804680274af4ae6844b089200d4046949900260f8a022c049005a00ac04287090f061a8c1b092bd234a0114644842f237a57342248f8b010e0b84a55800c808b00b438487830d46011460240498e1202143c186a3001215940168c05008a306a016d2bd010a00b40048c36805b005401580850e121e0c351836127864af404586f32f8e1d0414183ab005a003440d949924a6016c18f804f001e4bc40cd82a1007e014c1729139009244fa029c6f30c9e1c243aa82e706ea05042f640498a56014cbfc837f211e44f455290bc807f01c47ac402d81164f6438486f30e825f1c00a802b06c21e0c9e192bd0eaa00fc04a82dd05c200b404e403f847e0dfc0f780e4805b1a8c01f852b1e92411404d983b009200b4b4d403f8d46193c7c5913f09620b9c01f8a2f223e0aa456e409d8e120d843c193c3257a0224001802481370774a0c408fa27e44f42da90bc811700ac04287090f061a8c1b092bd2b9a112c22494a9006a1d24b75949907c5005695e801518490226351864f05ba0b8489c8f83096200fa00ac0850e121e0c35192bd0de6005460184e7085e094c8dc402b810a1c243c186a32786162c1b092bd011200240458b3d164610bc01588c3112a215421c8b1e80571834307802b1675022e042808900121c243c186872786162c1b092bd01162c1c047809b013a02661b98098813b133c5a18b0307b20dcc2fc409b811e1c241b08085011200249e1858b257a1bec3a0860d162a0266267824f0746230a047c70906c2022c5838085011200243c186a3257a2c9c04793d9160102569ad919c811f1c1c594832b23761bb41048b208117021404480090e121e0c35186870cbe4f0c2c58361257a1e1404584cf16522c845938671012a023c45486af2e42087a047c0991651022e042808900121c243c186a30d0e197c9e1858b06c24af40458671011e2c8459380950d5a22a404cc7a100ca23d41ea923516010256306860f00562c92047c3730ce20f2445588a924ae01d405e408b96862ca459b847d06e6093a044c70906c22c5a042d3c30b4a001203fc95d04ca1d2203ecc11085e301203dcc11180a309c61b8c1b117a2fda03cc3db15bd01de000802480eb49b43d097a7009501ce0138b5080e33e2c2da8f86806300c4a07402f8b3600ba036c843268501ae32088d707b2191c95c91e680cb49b43d0807080c71b04069400380061e4c9e2400387f2000c0db803280c3168c026405f89ea012c4398861012250ec37f837080b70434a55405994562fea01bc03719960b1c65b4057a73a5dc465f4055874e333a028d771119a226442986710b1e133c92291eb0d82257a027d499084901360ac885c808f0c7c1af800c808b1c1c14040438ce21d6446787a3119a2264267859300c65e2cba085bb04da11842b5977a808300045a8403f8cbe0b9cadd82cc8077018c93a978a80732c6c01c858b25022c5458885950b2e2c3427e8b0a80735f4c58b4019803202648ea829705360cec4fd400594fe00fc5408a8314ee23a44728a790076233446288cf10a6226443791d70f4600145398039150a1a2c40e876f019a29d49568a7d01fa220c06040058ce211f4346858f0792133c03196cd093e12642db85bb04da03bc22a8004807700ec54140398d4629e401f8a81150619c402097a507d6011453a80430071011601f80cb1501010e4378a771142192c3b0952514d101064378a7914ee168453a934514e100fe5418a770e3a010c46688c51132010453c8793007e29cc25b803114e900fe3738a77065a0f240e6842d0c1a00fa021c287150501065428a7723ae0334bb4403fae5229f201dc8f5007300045314037806e32242c68c80806f164c2c78cae80671bcc02b817c8063233c2c687010ad204da017c70509ea4e3c462875f0c7a18fc9ba402b8e120ce2011c31f0045)) (q (ReplayFast.packedGroup 6 0x1f9c46688c510de00143008013001e2ffa009c4d70096163c03140118002001c001800d001219c40208bb104ee1bb40088c01068a1a3460b84e70eb601b446680170299004601080078012001c008800d00262b5c1ae859115b1004e00080070032004c345800d001219c400e80410dda006a00ec00906ba11ecbd88591181d006e60b88f91819004e0008011002603f40124019800e0044006800901a20f741ae859116a5004e00280110f26020c03b400780220034610800515ca004c60a800900022d7c1ee800680270024572800116be47a4462886f0025004600680090ce2008c00c8c21177a00040168b5f0dda1d6c462886f00223054009d3451859004600c8c21004600040048bbd005a0014003c4f700121c6c0ac8c2d0022004c00391f08033008c0048671000200645a88bb10bfe2c3c1478005001219c4a7988c523ae232c44588cd1132224c2ff8b0f0dda1a2c2008cd71832171438192ad05da162c279801b009a1c6c5998c1c80373034322852d0bea5af200cc0090d1600341ae87210b22303c004800d06ba0c64004802300020034002835d0b2201840378c2901760adc16c401784da133423c80090ce2212c20f848b08b6005c2e185c50b8e39dc211879310721c74b8a401788f21a34338874d0cea258404b80d68013002462480171826009c6154017802e00243c8801a802f00246248005003a0fac95f92e100de006418c8c3b1856005c956401d9856307c0048c490b225f4c00bc8db002e00740048c49113200a200bc01700131d8c0018008802f31146248c2b003e236c44c801700535404006401780521484622860d0c2e005c61d40299856304c6248027af56235c93680270019007e4188c1e802f304c9f18c090d1a1c5c3c98c45001a00ac33984791856139c73b8e7b002e31242cb81fd11b6214c44c8035113647ac3508b18803b005c306879106a1004e18c80df0ce20074938847d099e01d40098031137a213c454816f05e2126401d95f6803b0c64605835d001900565a386ed160e01445d64009989200146158c1f001a005c300802b09ce007400f87151826180400a858b0ce622f49a2832110ea31140048032804f304c9a28c1e803f1804604401d880a18048e98c730d0e3024406801d003e2f545da88bd17bd007e609880d0b2639b48cf801f168622f459b401f8ea611e4339828d05ae193442a8028803b11e43398be519722d046748753051a171421782512dfe476442a88a7111e127494a82df24a9005e0078004802b11e423d8c8a801b2fec002800d002e25dc4bd8bf316961bb4005860117da0054b8e804317dd00560068005001618045f68bf3002e2d2c3768b0900a22fc2006cbfd000a00341fb800d002a020c00e401597f600340cc91db066200dca0280150d322d2c57780830dda5fa45f7401d804e2fba006c01d17f62fe45f986e7005e2eac00683ed16122fcc00e8bf9000a01bc5f68bf1003e0edc034402f97de4d645f8401d801a00141f5801d00b200bc5f78061003f2fec5f8801f17d900be5fd802f17e100765fd832f074e4f4c92e8bf107aa00bc5f7400d801a005e000800a801b2fec5d5800d00d62d2a006c01717de1c6c5d5858b007200fc614800d18ca13f40628c5a801b13dc5fd86912502007446d88d911ae2bb4449888b0c8200345b3806718c500fe2c88bf08073162c00b8bef009a001200bc017004f166c2ca8c5a802f2eac5fd87050eda235c0738017004e0154568402797f62eac03587050eda235c3d0881f16ca009c35d401797f62eac0358bf30072005c9ac8b6480732fec5d587050eda235c0738bf311b2222c0a38bf90dce22249ac839b032e0f9c5754037969607e45fd40098eee1dfc0044033806630ea008c791002100d617e8c690067133c3468853113212649c4978a806319c403a858f099e5e32016c3d900e500963c88024805730242668bfa80470a4cb6e800480431804002401b80460014a028076802f1b9c06a4015802a5c6458780031636002c58c8aff033200548ed8ac323d223148eb976701062c3200ac00300160fac58c803911ae1e8400088f515fd004e2c78075250d003637480b280170034002800b001f1694492950c8017004c0078c3f001a001460d8c410016005c5d485910042005200bc00d000a003c61f80130016310c6208c1b0106164400a88d700ca0f645db4015983630fc2c88a39255a1a6461b8019162d002e0418c1b1882002c6768b9917c653cc2ff86fd118a2cfc8eb806f2f92323a009c00d09ee0d04007878b000a14840ac82f9015d003e006800f074e00c2007c00d0e3a00142908c1b18820054009800f19da2ea4376875918ee2334467884b0f46018465280b10b1e5a2c8fd980b0b7611640b7857125b21fb491b400f8aee004c27b8c1b1882005c5cc801b0b22544c0078b6c802f15dc379874b0026310427b802b07b25efc0e281c70f22005a015cc410dda00ac0418be28027306c620863d0c7e19f4005801316da31dc01683d507b258a45db402d8b2200b2018c791262d00b69da8065118a235c43780c70ed100ae60d8c410b2249c43ac88c523ae4ab461b9513180900869308b6c802b003400a80048037306c6208ba924e22de200ac5770e1a1e441a8815910ba0e2c2d18080801f017461b400d800a306c6208c27001a) (q (ReplayFast.packedGroup 1 0x2d4c60186ed2606003c60740158026001c0018bb28027003400480110002001c0018013007a008400a4013801200340088001000e000c3a6802d025a) (ReplayFast.packedGroup 0 0x16001c0108007000600040048015005a004c008800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33862 : (runProg 6 (evenMask 217) (s33862,get4 s33862 0) p33862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h110 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7155,(R u1 Z4 1)⟩,⟨Z758,Z4602,Z758,Z758⟩,⟨(R u91 Z1596 91),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2659,Z6466,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z167 68),Z3761,Z7301,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R Z5721 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z6682,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4110 u15 15),Z7501,(R u68 Z365 68)⟩,⟨Z1179,Z5197,Z1179,Z1179⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5962,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z3002 57),(R Z6838 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4426 u32 32) u96 96),Z7721,(R u68 Z589 68)⟩,⟨(R u91 Z1376 91),(R Z5383 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2284 106),Z6206,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3258,Z7020,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7187 u64 64),(R u65 Z22 65)⟩,⟨Z859,(R (R Z4644 u109 109) u126 126),Z859,Z859⟩,⟨Z1735,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1735,Z1735⟩,⟨Z2680,Z6510,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7386,(R u65 Z202 65)⟩,⟨Z1076,(R (R Z5027 u15 15) u126 126),Z1076,Z1076⟩,⟨Z2003,(R Z5745 u126 126),Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z6732,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4192,(R Z7566 u64 64),(R u1 Z401 1)⟩,⟨(R Z1231 u120 120),(R Z5260 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨(R Z3073 u64 64),Z6885,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z639,(R (R Z4449 u32 32) u96 96),Z7785,Z639⟩,⟨(R Z1418 u27 27),Z5405,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2444,Z6272,Z2444,Z2444⟩,⟨Z3331,Z7051,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,Z7219,(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,(R Z4672 u112 112),Z916,Z916⟩,⟨Z1808,(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z6568 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3866,Z7424,(R Z277 u102 102)⟩,⟨Z1117,(R (R Z5054 u15 15) u126 126),Z1117,Z1117⟩,⟨Z2027,Z5804,Z2027,Z2027⟩,⟨(R u57 Z2926 57),Z6758,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4262 u32 32) u96 96),(R Z7631 u64 64),(R u78 Z472 78)⟩,⟨Z1288,(R (R Z5296 u112 112) u126 126),Z1288,Z1288⟩,⟨Z2221,Z6080,Z2221,Z2221⟩,⟨Z3099,Z6910,Z3099,Z3099⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4468 u32 32) u96 96),(R Z7832 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1474,(R (R Z5525 u102 102) u112 112),Z1474,Z1474⟩,⟨Z2507,Z6342,Z2507,Z2507⟩,⟨Z3385,Z7084,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R Z7256 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z978 4),(R Z4938 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z329,(R Z3958 u120 120),Z7461,Z329⟩,⟨Z1137,(R (R Z5124 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2053,(R Z5838 u112 112),Z2053,Z2053⟩,⟨(R u121 Z2944 121),Z6795,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4302,Z7673,(R u4 Z551 4)⟩,⟨Z1325,(R Z5352 u102 102),Z1325,Z1325⟩,⟨Z2240,Z6140,Z2240,Z2240⟩,⟨(R Z3183 u46 46),(R Z6958 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z742,(R Z4524 u109 109),Z742,Z742⟩,⟨Z1531,(R Z5565 u109 109),Z1531,Z1531⟩,⟨Z2599,(R Z6400 u64 64),Z2599,Z2599⟩,⟨Z3441,Z7120,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7161,(R u1 Z9 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4610,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1603 u96 96),(R (R (R Z5606 u32 32) u96 96) u126 126),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2663,Z6472,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z171 68),Z3776,Z7308,(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4995 u15 15) u102 102) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R (R Z5728 u109 109) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),(R Z6708 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4137 u32 32) u96 96),(R Z7511 u64 64),(R u68 Z372 68)⟩,⟨Z1186,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1186,Z1186⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5978,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z3026 121),Z6850,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R (R Z4435 u32 32) u96 96),(R Z7740 u64 64),Z599⟩,⟨(R u91 Z1381 91),Z5389,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2319 u46 46),Z6222,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3263,Z7028,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,Z7194,(R u65 Z27 65)⟩,⟨Z885,(R Z4650 u112 112),Z885,Z885⟩,⟨(R u106 Z1746 106),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2690,Z6526,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z212 65),Z3827,Z7400,(R u65 Z212 65)⟩,⟨Z1088,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1088,Z1088⟩,⟨Z2010,(R (R Z5789 u109 109) u112 112),Z2010,Z2010⟩,⟨Z2875,Z6737,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z424 65),(R Z4206 u102 102),(R Z7577 u64 64),(R u65 Z424 65)⟩,⟨Z1235,(R Z5266 u126 126),Z1235,Z1235⟩,⟨Z2196,Z6038,Z2196,Z2196⟩,⟨Z3084,Z6895,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4454 u32 32) u96 96) u120 120),Z7797,(R u78 Z681 78)⟩,⟨(R u91 Z1429 91),(R Z5414 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6290 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3352,Z7066,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7228,Z88⟩,⟨(R Z941 u27 27),Z4682,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1816,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z6580,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3875,Z7432,Z304⟩,⟨Z1123,Z5077,Z1123,Z1123⟩,⟨Z2031,(R Z5813 u120 120),Z2031,Z2031⟩,⟨(R u121 Z2932 121),Z6777,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R Z4268 u102 102),Z7637,Z493⟩,⟨Z1299,Z5329,Z1299,Z1299⟩,⟨Z2225,(R Z6098 u64 64),Z2225,Z2225⟩,⟨Z3103,(R Z6916 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4486 u102 102) u112 112),(R Z7842 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1485,(R Z5538 u120 120),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6354,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R Z7094 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,Z7270,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R (R (R Z4071 u15 15) u32 32) u96 96),Z7468,Z334⟩,⟨Z1156,(R Z5129 u102 102),Z1156,Z1156⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5845 u112 112) u126 126),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z2948 57),(R Z6805 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4372 u32 32) u96 96),Z7679,(R u4 Z560 4)⟩,⟨Z1336,(R Z5357 u102 102),Z1336,Z1336⟩,⟨Z2248,Z6150,Z2248,Z2248⟩,⟨(R Z3232 u64 64),Z6976,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z746,Z4534,Z746,Z746⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5582 u120 120) u126 126),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2608,Z6418,Z2608,Z2608⟩,⟨Z3469,(R Z7127 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R Z7171 u64 64),(R u1 Z13 1)⟩,⟨(R u78 Z786 78),(R (R Z4622 u109 109) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z6489 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z175,Z3787,Z7337,Z175⟩,⟨(R u117 Z1056 117),(R (R Z5004 u15 15) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,(R (R Z5736 u112 112) u126 126),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6714,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4162 u112 112),Z7529,(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z5994,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z3036 121),Z6867,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4439 u32 32) u96 96) u109 109),Z7757,(R (R Z622 u14 14) u15 15)⟩,⟨(R u91 Z1389 91),(R Z5394 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,Z6234,Z2404,Z2404⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),Z7038,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7200,(R u65 Z31 65)⟩,⟨Z895,(R Z4656 u112 112),Z895,Z895⟩,⟨Z1787,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1787,Z1787⟩,⟨(R Z2713 u120 120),Z6546,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3831,Z7409,(R u65 Z219 65)⟩,⟨Z1103,(R (R Z5037 u15 15) u112 112),Z1103,Z1103⟩,⟨Z2016,(R Z5793 u109 109),Z2016,Z2016⟩,⟨(R Z2883 u64 64),Z6743,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u109 109),Z7599,(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5287 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6054,Z2207,Z2207⟩,⟨Z3090,(R Z6900 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4459 u32 32) u96 96),(R Z7811 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1446 u96 96),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2461,Z6302,Z2461,Z2461⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,Z7236,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z954 91),(R Z4704 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),(R Z5662 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6606,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z311,Z3879,Z7438,Z311⟩,⟨Z1127,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1127,Z1127⟩,⟨Z2039,(R Z5823 u109 109),Z2039,Z2039⟩,⟨(R u121 Z2936 121),Z6782,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4287 u112 112),Z7650,(R (R Z519 u15 15) u27 27)⟩,⟨Z1308,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1308,Z1308⟩,⟨Z2232,Z6114,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6938,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z734,(R (R Z4498 u102 102) u120 120),Z734,Z734⟩,⟨Z1498,(R Z5552 u112 112),Z1498,Z1498⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,⟨Z3418,Z7107,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,(R Z7277 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5695 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z6664,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4080 u15 15),Z7474,(R u4 Z341 4)⟩,⟨Z1162,(R Z5135 u102 102),Z1162,Z1162⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z5854,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2974 121),Z6821,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4393 u112 112),Z7691,(R u4 Z566 4)⟩,⟨Z1340,(R (R Z5361 u102 102) u126 126),Z1340,Z1340⟩,⟨(R Z2266 u42 42),(R Z6168 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3237,(R Z6991 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4542,Z750,Z750⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2623,Z6430,Z2623,Z2623⟩,⟨Z3488,(R Z7136 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,Z7176,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4632 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1706,Z1706⟩,⟨Z2673,Z6494,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z182 1),Z3799,Z7347,(R u1 Z182 1)⟩,⟨(R u117 Z1064 117),(R Z5011 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,Z5740,Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6725,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4174 u120 120),(R Z7545 u64 64),(R u1 Z392 1)⟩,⟨Z1209,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1209,Z1209⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6008,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6877 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7768 u64 64),(R u78 Z628 78)⟩,⟨(R u91 Z1393 91),(R (R Z5399 u112 112) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,Z6254,Z2412,Z2412⟩,⟨Z3321,Z7043,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,Z7207,(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,(R (R Z4665 u112 112) u126 126),Z911,Z911⟩,⟨Z1797,(R (R Z5644 u32 32) u96 96),Z1797,Z1797⟩,⟨(R Z2717 u120 120),Z6558,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3854,Z7417,(R Z250 u14 14)⟩,⟨Z1113,(R Z5044 u15 15),Z1113,Z1113⟩,⟨Z2023,(R (R Z5800 u112 112) u126 126),Z2023,Z2023⟩,⟨(R u57 Z2917 57),Z6750,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4238 u120 120),(R Z7617 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5291 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2215,Z6070,Z2215,Z2215⟩,⟨Z3095,Z6905,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z7822 u64 64),(R u78 Z689 78)⟩,⟨Z1459,(R (R Z5518 u32 32) u96 96),Z1459,Z1459⟩,⟨(R (R Z2477 u46 46) u64 64),Z6322,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3378,Z7077,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,Z7246,(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R (R Z4914 u15 15) u112 112),Z966,Z966⟩,⟨(R u4 Z1833 4),(R (R Z5678 u102 102) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6622,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z322,Z3883,Z7451,Z322⟩,⟨Z1131,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1131,Z1131⟩,⟨Z2046,(R (R (R Z5833 u109 109) u120 120) u126 126),Z2046,Z2046⟩,⟨(R u121 Z2940 121),Z6788,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4294,Z7665,(R u91 Z538 91)⟩,⟨Z1315,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1315,Z1315⟩,⟨Z2236,Z6130,Z2236,Z2236⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6945 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z738,(R Z4512 u102 102),Z738,Z738⟩,⟨Z1507,(R (R Z5559 u109 109) u112 112),Z1507,Z1507⟩,⟨Z2581,Z6382,Z2581,Z2581⟩,⟨Z3425,Z7113,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,(R Z7286 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5717 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z6670 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4096 u15 15) u112 112),(R Z7482 u64 64),(R u4 Z351 4)⟩,⟨Z1174,(R Z5161 u120 120),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5895,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2981 121),(R Z6828 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4422 u32 32) u96 96) u102 102),Z7706,(R u68 Z581 68)⟩,⟨(R u91 Z1372 91),(R Z5369 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2272 106),Z6186,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3246,(R Z7008 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z754,(R Z4592 u109 109),Z754,Z754⟩,⟨(R u91 Z1592 91),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,(R Z6448 u64 64),Z2647,Z2647⟩,⟨Z3495,Z7147,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R Z7157 u64 64),(R u1 Z5 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4604,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u91 Z1597 91),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2660,Z6469,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z168 68),Z3762,Z7302,(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5723 u126 126),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2786 117),(R Z6686 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4118 u15 15),Z7502,(R u68 Z366 68)⟩,⟨Z1180,Z5203,Z1180,Z1180⟩,⟨(R u106 Z2164 106),Z5966,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3010 57),Z6842,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4428 u32 32) u96 96),(R Z7722 u64 64),(R u68 Z590 68)⟩,⟨(R u91 Z1377 91),Z5384,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2293 u112 112),Z6210,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3259,(R Z7021 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,Z7189,(R u65 Z24 65)⟩,⟨Z864,(R Z4646 u109 109),Z864,Z864⟩,⟨(R Z1736 u42 42),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,Z6512,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3808,(R Z7387 u64 64),(R u65 Z206 65)⟩,⟨Z1079,(R Z5028 u15 15),Z1079,Z1079⟩,⟨Z2005,(R (R Z5748 u120 120) u126 126),Z2005,Z2005⟩,⟨(R u117 Z2846 117),Z6733,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4201 u32 32) u96 96),Z7567,(R u65 Z415 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5261 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2191,(R Z6028 u64 64),Z2191,Z2191⟩,⟨(R Z3074 u64 64),Z6886,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4450 u32 32) u96 96),(R Z7786 u64 64),(R Z651 u109 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5406 u126 126),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2445,Z6274,Z2445,Z2445⟩,⟨Z3337,(R Z7052 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3649,Z7220,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨Z1813,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2726 53),Z6570,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,Z3868,Z7426,Z281⟩,⟨Z1118,(R (R Z5060 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2028,Z5806,Z2028,Z2028⟩,⟨(R u57 Z2929 57),Z6759,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4263 u32 32) u96 96),(R Z7632 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1290,(R Z5305 u126 126),Z1290,Z1290⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨Z3100,Z6911,Z3100,Z3100⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4470 u102 102),Z7834,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1476,(R (R Z5528 u102 102) u120 120),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,Z7087,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3722,(R Z7264 u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R (R Z5687 u102 102) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6642,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z330,(R Z4056 u15 15),Z7462,Z330⟩,⟨Z1143,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1143,Z1143⟩,⟨Z2055,(R (R Z5839 u112 112) u120 120),Z2055,Z2055⟩,⟨(R u121 Z2945 121),Z6798,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4303,Z7675,(R u4 Z554 4)⟩,⟨Z1328,(R Z5354 u102 102),Z1328,Z1328⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨Z3211,Z6964,Z3211,Z3211⟩⟩,⟨⟨Z743,(R Z4526 u112 112),Z743,Z743⟩,⟨(R u78 Z1532 78),(R (R Z5568 u112 112) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2601,Z6402,Z2601,Z2601⟩,⟨Z3443,Z7122,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3548,(R Z7162 u64 64),(R u1 Z10 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R Z4616 u126 126),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1659,(R (R Z5607 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2665,Z6474,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3778,Z7312,(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R (R Z4997 u15 15) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R (R Z5730 u109 109) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R Z6710 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4138 u32 32) u96 96),Z7516,(R u68 Z373 68)⟩,⟨Z1192,(R (R Z5236 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u106 Z2171 106),Z5982,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3027 121),Z6857,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z619,(R (R Z4436 u32 32) u96 96),Z7742,Z619⟩,⟨(R u91 Z1386 91),(R (R Z5390 u109 109) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),(R Z7030 u64 64),(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,Z7195,(R u65 Z28 65)⟩,⟨Z887,(R Z4652 u112 112),Z887,Z887⟩,⟨(R Z1761 u102 102),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2692,(R Z6530 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z213 65),Z3828,Z7401,(R u65 Z213 65)⟩,⟨Z1090,(R (R (R Z5034 u15 15) u109 109) u126 126),Z1090,Z1090⟩,⟨Z2012,(R Z5790 u109 109),Z2012,Z2012⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4208 u102 102),Z7582,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5267,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6042,Z2198,Z2198⟩,⟨Z3086,Z6896,Z3086,Z3086⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4456 u32 32) u96 96) u120 120),Z7801,(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1430 91),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6292 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3353,(R Z7067 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3675,Z7230,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u27 27),Z4683,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1817,(R (R Z5656 u102 102) u112 112),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z6594,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3876,(R Z7433 u64 64),(R Z306 u15 15)⟩,⟨Z1124,(R Z5081 u112 112),Z1124,Z1124⟩,⟨Z2032,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2933 121),(R Z6778 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4272,Z7641,(R (R Z514 u15 15) u27 27)⟩,⟨Z1300,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1300,Z1300⟩,⟨Z2226,(R Z6100 u64 64),Z2226,Z2226⟩,⟨Z3104,Z6917,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4487 u102 102) u112 112),(R Z7847 u64 64),(R u78 Z699 78)⟩,⟨Z1495,(R Z5540 u126 126),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6358,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R Z7271 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z987 4),(R (R Z4967 u15 15) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z5692 u102 102) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z6656,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4072 u15 15) u32 32) u96 96),Z7469,(R u4 Z335 4)⟩,⟨Z1158,(R (R Z5130 u102 102) u109 109),Z1158,Z1158⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z5848 u112 112) u120 120) u126 126),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2951 57),Z6811,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4374 u102 102),(R Z7681 u64 64),(R u4 Z561 4)⟩,⟨Z1337,(R Z5358 u102 102),Z1337,Z1337⟩,⟨Z2249,Z6158,Z2249,Z2249⟩,⟨(R Z3233 u64 64),(R Z6981 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z747,Z4536,Z747,Z747⟩,⟨Z1553,(R Z5583 u120 120),Z1553,Z1553⟩,⟨Z2610,Z6422,Z2610,Z2610⟩,⟨Z3470,Z7129,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R Z7172 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4624 u109 109) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6490 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z176 1),Z3789,Z7338,(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),(R (R Z5005 u15 15) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,(R Z5737 u112 112),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6716,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,(R Z4163 u112 112),(R Z7530 u64 64),Z384⟩,⟨Z1205,(R (R Z5241 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u106 Z2176 106),Z5998,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R Z6868 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7758 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u91 Z1390 91),(R (R Z5395 u109 109) u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z6242,Z2406,Z2406⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z7039,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7201 u64 64),(R u65 Z32 65)⟩,⟨Z899,(R (R Z4658 u112 112) u120 120),Z899,Z899⟩,⟨Z1788,(R (R Z5640 u32 32) u96 96),Z1788,Z1788⟩,⟨(R Z2714 u120 120),Z6548,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z225,Z3833,(R Z7410 u64 64),Z225⟩,⟨Z1104,(R (R (R Z5040 u15 15) u112 112) u126 126),Z1104,Z1104⟩,⟨Z2018,(R (R Z5794 u109 109) u126 126),Z2018,Z2018⟩,⟨(R Z2884 u64 64),Z6746,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z436,(R Z4228 u112 112),(R Z7604 u64 64),Z436⟩,⟨(R u121 Z1270 121),(R (R Z5288 u109 109) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6058,Z2210,Z2210⟩,⟨Z3091,Z6901,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4460 u32 32) u96 96),(R Z7816 u64 64),(R u78 Z686 78)⟩,⟨Z1447,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨Z2463,Z6306,Z2463,Z2463⟩,⟨Z3373,Z7072,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R Z7237 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R (R Z4714 u120 120) u126 126),Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5674 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6608,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z316,Z3880,Z7442,Z316⟩,⟨Z1128,(R (R Z5116 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2040,(R (R Z5824 u109 109) u120 120),Z2040,Z2040⟩,⟨(R u121 Z2937 121),Z6785,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4288 u112 112),(R Z7651 u64 64),(R u91 Z531 91)⟩,⟨Z1309,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1309,Z1309⟩,⟨Z2233,Z6118,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6940,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z735,(R (R Z4500 u102 102) u120 120),Z735,Z735⟩,⟨Z1499,(R Z5555 u120 120),Z1499,Z1499⟩,⟨Z2572,Z6377,Z2572,Z2572⟩,⟨Z3420,Z7108,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7280,(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R (R Z5696 u102 102) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z6666,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4090 u15 15) u109 109),Z7477,(R u4 Z345 4)⟩,⟨Z1163,(R (R Z5136 u102 102) u126 126),Z1163,Z1163⟩,⟨Z2083,(R Z5855 u126 126),Z2083,Z2083⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6823,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4396 u112 112),Z7695,(R u68 Z574 68)⟩,⟨(R u91 Z1368 91),(R Z5366 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2268 u42 42),Z6174,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3243,Z6999,Z3243,Z3243⟩⟩,⟨⟨Z751,Z4550,Z751,Z751⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2634,Z6438,Z2634,Z2634⟩,⟨Z3489,Z7143,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,Z7177,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4634 u109 109) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z1712,Z1712⟩,⟨Z2677,Z6502,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3800,(R Z7352 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R (R Z5021 u15 15) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1999,(R Z5741 u126 126),Z1999,Z1999⟩,⟨(R u53 Z2822 53),Z6729,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4175 u120 120),Z7555,(R u1 Z395 1)⟩,⟨Z1211,(R (R Z5246 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6010,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6882 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4444 u32 32) u96 96) u112 112),Z7776,(R u78 Z631 78)⟩,⟨Z1394,(R (R Z5401 u112 112) u126 126),Z1394,Z1394⟩,⟨Z2413,Z6262,Z2413,Z2413⟩,⟨Z3323,Z7045,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7209,(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,(R (R Z4666 u112 112) u126 126),Z913,Z913⟩,⟨Z1802,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1802,Z1802⟩,⟨(R Z2718 u120 120),Z6560,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z254 u14 14),Z3859,Z7421,(R Z254 u14 14)⟩,⟨Z1114,(R Z5048 u15 15),Z1114,Z1114⟩,⟨Z2024,(R Z5801 u112 112),Z2024,Z2024⟩,⟨(R u57 Z2918 57),Z6752,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4240 u120 120),Z7621,(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5292 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2216,Z6074,Z2216,Z2216⟩,⟨Z3096,Z6906,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4464 u32 32) u96 96) u126 126),Z7824,(R u78 Z690 78)⟩,⟨Z1461,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z6326,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,(R Z7247 u64 64),(R u4 Z144 4)⟩,⟨Z970,(R (R (R Z4924 u15 15) u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1834 4),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z6626 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z323,Z3884,(R Z7452 u64 64),Z323⟩,⟨Z1132,(R (R Z5121 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2047,(R (R Z5834 u109 109) u120 120),Z2047,Z2047⟩,⟨(R u121 Z2941 121),Z6790,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z541,Z4296,(R Z7666 u64 64),Z541⟩,⟨Z1316,(R (R Z5349 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2237,Z6132,Z2237,Z2237⟩,⟨(R Z3180 u64 64),Z6948,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z739,Z4518,Z739,Z739⟩,⟨Z1509,(R (R Z5562 u109 109) u120 120),Z1509,Z1509⟩,⟨Z2582,Z6390,Z2582,Z2582⟩,⟨Z3427,Z7116,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3758,(R Z7291 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z5718 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z6671 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4102 u15 15),Z7486,(R u4 Z352 4)⟩,⟨Z1176,(R (R Z5168 u109 109) u120 120),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5947,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6831,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4423 u32 32) u96 96) u102 102),Z7710,(R u68 Z583 68)⟩,⟨(R u91 Z1373 91),Z5370,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2276,Z6190,Z2276,Z2276⟩,⟨Z3247,Z7010,Z3247,Z3247⟩⟩,⟨⟨Z755,(R Z4594 u112 112),Z755,Z755⟩,⟨Z1593,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1593,Z1593⟩,⟨Z2648,Z6450,Z2648,Z2648⟩,⟨Z3498,Z7150,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,Z7158,(R u1 Z6 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R Z4606 u120 120),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u91 Z1598 91),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2661,Z6470,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z169 68),Z3763,Z7305,(R u68 Z169 68)⟩,⟨Z1018,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1018,Z1018⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z6688 u64 64),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4120 u15 15),Z7506,(R u68 Z367 68)⟩,⟨Z1181,(R Z5204 u120 120),Z1181,Z1181⟩,⟨(R u106 Z2166 106),Z5970,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3011 57),Z6846,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4433 u32 32) u96 96),(R Z7732 u64 64),(R u68 Z592 68)⟩,⟨(R u91 Z1378 91),(R Z5386 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2316 u46 46),Z6212,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3260,Z7025,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3603,Z7190,(R u65 Z25 65)⟩,⟨Z879,(R Z4648 u109 109),Z879,Z879⟩,⟨(R Z1738 u42 42),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2683,Z6514,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R Z7391 u64 64),(R u65 Z207 65)⟩,⟨Z1082,(R (R (R Z5029 u15 15) u109 109) u112 112),Z1082,Z1082⟩,⟨Z2007,(R Z5749 u120 120),Z2007,Z2007⟩,⟨(R u117 Z2847 117),Z6734,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4202 u32 32) u96 96),Z7572,(R u65 Z418 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5262,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2193,Z6030,Z2193,Z2193⟩,⟨(R Z3075 u64 64),Z6893,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4452 u32 32) u96 96),(R Z7790 u64 64),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),(R Z5410 u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2446,Z6282,Z2446,Z2446⟩,⟨Z3341,Z7053,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3651,(R Z7226 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u27 27),(R Z4677 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1814,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z6577,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3873,Z7428,(R Z302 u15 15)⟩,⟨Z1119,(R (R Z5075 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2029,(R Z5809 u126 126),Z2029,Z2029⟩,⟨(R u121 Z2930 121),Z6762,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4264 u32 32) u96 96),Z7633,(R u106 Z476 106)⟩,⟨Z1293,(R (R Z5308 u120 120) u126 126),Z1293,Z1293⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨Z3101,Z6914,Z3101,Z3101⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4478 u102 102),(R Z7836 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1479,(R Z5534 u109 109),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6348 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3388,Z7089,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,Z7265,(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R Z4940 u15 15) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R Z5688 u102 102) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z6646,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z332,(R (R (R Z4069 u15 15) u32 32) u96 96),Z7466,Z332⟩,⟨Z1146,(R (R Z5126 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2056,(R (R Z5841 u112 112) u126 126),Z2056,Z2056⟩,⟨Z2946,Z6800,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4369 u32 32) u96 96),Z7676,(R u4 Z555 4)⟩,⟨Z1329,(R (R Z5355 u102 102) u109 109),Z1329,Z1329⟩,⟨Z2242,Z6145,Z2242,Z2242⟩,⟨Z3230,Z6965,Z3230,Z3230⟩⟩,⟨⟨Z744,(R Z4528 u112 112),Z744,Z744⟩,⟨(R u78 Z1534 78),(R (R Z5570 u112 112) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2602,Z6406,Z2602,Z2602⟩,⟨Z3445,Z7123,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z7165,(R u1 Z11 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4618,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6482,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3780,Z7314,(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R (R Z4999 u15 15) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5731 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),(R Z6712 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4142 u102 102),Z7520,(R u68 Z377 68)⟩,⟨Z1195,(R (R Z5238 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u110 (R u106 Z2173 106) 110),Z5986,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z3028 121),Z6861,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z7747 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u91 Z1387 91),(R Z5391 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2402,(R Z6230 u64 64),Z2402,Z2402⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),(R Z7035 u64 64),(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7196,(R u65 Z29 65)⟩,⟨Z888,(R Z4653 u112 112),Z888,Z888⟩,⟨Z1765,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1765,Z1765⟩,⟨Z2694,(R Z6532 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3829,Z7403,(R u65 Z214 65)⟩,⟨Z1093,(R (R Z5035 u15 15) u109 109),Z1093,Z1093⟩,⟨Z2013,(R Z5791 u109 109),Z2013,Z2013⟩,⟨(R Z2880 u64 64),Z6741,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4212,Z7586,(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5277 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2200,Z6046,Z2200,Z2200⟩,⟨Z3087,Z6898,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4457 u32 32) u96 96),(R Z7802 u64 64),(R u78 Z683 78)⟩,⟨Z1435,(R (R Z5510 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2450 u109 109) u112 112),Z6294,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,Z7232,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z948 91),(R Z4694 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,(R Z5657 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z6600 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3877,Z7434,(R Z307 u15 15)⟩,⟨Z1125,(R (R Z5102 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2033,(R (R (R Z5821 u109 109) u112 112) u126 126),Z2033,Z2033⟩,⟨(R u121 Z2934 121),Z6779,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4278,(R Z7642 u64 64),(R Z515 u15 15)⟩,⟨Z1302,(R (R Z5341 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2228,Z6106,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z732,(R Z4490 u102 102),(R Z7848 u64 64),Z732⟩,⟨Z1496,Z5541,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6362,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,Z7105,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,Z7272,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z4972 u15 15) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5693 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6661,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4074 u15 15) u102 102),Z7472,(R u4 Z339 4)⟩,⟨Z1160,(R (R Z5131 u102 102) u112 112),Z1160,Z1160⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z5849 u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),Z6812,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4380,(R Z7686 u64 64),(R u4 Z563 4)⟩,⟨Z1338,(R (R Z5359 u102 102) u120 120),Z1338,Z1338⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨(R Z3234 u64 64),Z6986,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z748,(R Z4538 u120 120),Z748,Z748⟩,⟨Z1568,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1568,Z1568⟩,⟨Z2611,Z6425,Z2611,Z2611⟩,⟨Z3471,Z7131,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,Z7173,(R u1 Z15 1)⟩,⟨Z811,(R Z4626 u109 109),Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z6491 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),Z3791,Z7341,(R u1 Z180 1)⟩,⟨(R u117 Z1059 117),(R (R Z5008 u15 15) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,Z5738,Z1986,Z1986⟩,⟨(R u53 Z2819 53),Z6719,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z4166,Z7533,Z387⟩,⟨(R Z1207 u32 32),(R (R Z5242 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2177 106),Z6002,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6872,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z7762 u64 64),(R u78 Z626 78)⟩,⟨(R u91 Z1391 91),(R Z5396 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2407,Z6246,Z2407,Z2407⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z7204,(R u65 Z33 65)⟩,⟨Z901,(R (R Z4660 u112 112) u120 120),Z901,Z901⟩,⟨Z1789,(R (R Z5642 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2715 u120 120),Z6550,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z228,Z3837,Z7412,Z228⟩,⟨Z1105,(R (R Z5041 u15 15) u112 112),Z1105,Z1105⟩,⟨Z2021,(R Z5795 u109 109),Z2021,Z2021⟩,⟨(R Z2885 u64 64),(R Z6747 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z440,Z4230,Z7605,Z440⟩,⟨(R u121 Z1271 121),(R Z5289 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6062,Z2212,Z2212⟩,⟨Z3092,Z6902,Z3092,Z3092⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4461 u32 32) u96 96) u126 126),(R Z7817 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1449,(R (R Z5516 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2472,Z6310,Z2472,Z2472⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,Z7240,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z958 91),(R Z4732 u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),(R Z5675 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6610,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z317,Z3881,(R Z7443 u64 64),Z317⟩,⟨Z1129,(R (R Z5118 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2042,(R (R Z5830 u109 109) u126 126),Z2042,Z2042⟩,⟨(R u121 Z2938 121),Z6786,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z532,Z4290,(R Z7659 u64 64),Z532⟩,⟨Z1310,(R (R Z5346 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2234,Z6122,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6941,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z736,(R Z4502 u102 102),Z736,Z736⟩,⟨Z1500,(R Z5557 u126 126),Z1500,Z1500⟩,⟨Z2576,Z6378,Z2576,Z2576⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,Z7281,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5699 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z6668,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4092 u15 15) u109 109),(R Z7478 u64 64),(R u4 Z346 4)⟩,⟨Z1164,(R Z5141 u112 112),Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R Z5860 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2976 121),Z6824,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4406 u120 120),(R Z7696 u64 64),(R u68 Z577 68)⟩,⟨(R u91 Z1369 91),Z5367,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2270 106),Z6176,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3244,(R Z7000 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z752,Z4552,Z752,Z752⟩,⟨(R u91 Z1590 91),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z6442,Z2639,Z2639⟩,⟨Z3491,(R Z7144 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7180,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4636 u109 109) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1724,Z1724⟩,⟨Z2678,Z6506,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z192 1),Z3801,(R Z7361 u64 64),(R u1 Z192 1)⟩,⟨(R u117 Z1067 117),(R (R Z5022 u15 15) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,(R Z5743 u120 120),Z2000,Z2000⟩,⟨(R u117 Z2843 117),(R Z6730 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4178,(R Z7556 u64 64),(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),(R Z5247 u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2182 106),Z6018,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,(R Z6883 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4446 u32 32) u96 96),(R Z7781 u64 64),(R u78 Z633 78)⟩,⟨Z1409,(R Z5402 u112 112),Z1409,Z1409⟩,⟨Z2415,Z6266,Z2415,Z2415⟩,⟨Z3325,Z7047,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,Z7213,(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,(R (R Z4668 u112 112) u126 126),Z914,Z914⟩,⟨Z1803,(R (R Z5646 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2721 53),Z6562,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3860,(R Z7422 u64 64),(R u78 Z262 78)⟩,⟨Z1115,(R (R Z5049 u15 15) u126 126),Z1115,Z1115⟩,⟨Z2025,Z5802,Z2025,Z2025⟩,⟨(R u57 Z2921 57),Z6753,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4244,(R Z7622 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R Z5293 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6077,Z2219,Z2219⟩,⟨Z3097,Z6907,Z3097,Z3097⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4465 u32 32) u96 96),(R Z7826 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1469,(R (R Z5520 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2479 u64 64),Z6330,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3382,Z7080,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3716,Z7251,(R u4 Z145 4)⟩,⟨(R u4 Z973 4),(R (R Z4925 u15 15) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5683 u102 102) u109 109) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6628 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z327,Z3885,Z7455,Z327⟩,⟨Z1134,(R (R Z5122 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2050,(R (R Z5835 u109 109) u126 126),Z2050,Z2050⟩,⟨(R u121 Z2942 121),Z6791,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R Z4297 u120 120),Z7667,Z546⟩,⟨Z1317,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1317,Z1317⟩,⟨Z2238,Z6134,Z2238,Z2238⟩,⟨(R (R Z3181 u46 46) u64 64),Z6953,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z740,Z4520,Z740,Z740⟩,⟨Z1518,(R Z5563 u109 109),Z1518,Z1518⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3428,(R Z7117 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3759,(R Z7292 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z5719,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z6672 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4106 u15 15) u120 120),(R Z7487 u64 64),(R u4 Z353 4)⟩,⟨Z1177,(R (R Z5174 u112 112) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z5954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),Z6833,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4424 u32 32) u96 96) u102 102),Z7712,(R u68 Z586 68)⟩,⟨(R u91 Z1374 91),(R Z5371 u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2278,Z6196,Z2278,Z2278⟩,⟨Z3256,(R Z7015 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z756,(R Z4596 u112 112),Z756,Z756⟩,⟨Z1594,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1594,Z1594⟩,⟨Z2649,Z6454,Z2649,Z2649⟩,⟨Z3500,(R Z7151 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7160,(R u1 Z8 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4608 u120 120),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1599,(R (R Z5605 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2662,Z6471,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z170 68),Z3775,(R Z7306 u64 64),(R u68 Z170 68)⟩,⟨Z1023,(R (R Z4991 u15 15) u102 102),Z1023,Z1023⟩,⟨Z1937,(R (R Z5725 u109 109) u112 112),Z1937,Z1937⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),Z4127,Z7510,(R u68 Z371 68)⟩,⟨Z1182,(R (R Z5222 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5974,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z3013 57),(R Z6847 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,(R (R Z4434 u32 32) u96 96),Z7739,Z595⟩,⟨(R u91 Z1379 91),(R Z5388 u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2318 u46 46),Z6214,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3261,(R Z7026 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3606,Z7191,(R u65 Z26 65)⟩,⟨Z882,(R Z4649 u112 112),Z882,Z882⟩,⟨(R u106 Z1740 106),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2684,Z6522,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R Z7397 u64 64),(R u65 Z208 65)⟩,⟨Z1087,(R (R Z5030 u15 15) u109 109),Z1087,Z1087⟩,⟨Z2008,(R Z5750 u126 126),Z2008,Z2008⟩,⟨(R u117 Z2848 117),Z6736,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4204 u32 32) u96 96),Z7576,(R u65 Z422 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5263,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,Z6034,Z2194,Z2194⟩,⟨Z3083,Z6894,Z3083,Z3083⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7796 u64 64),(R u78 Z680 78)⟩,⟨(R u91 Z1424 91),(R (R Z5413 u120 120) u126 126),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2447,Z6286,Z2447,Z2447⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,Z7227,(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R Z4678 u120 120),Z940,Z940⟩,⟨Z1815,(R (R Z5651 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z6578,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3874,Z7429,(R Z303 u15 15)⟩,⟨Z1120,(R Z5076 u102 102),Z1120,Z1120⟩,⟨Z2030,(R (R Z5812 u120 120) u126 126),Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R Z6763 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4266 u102 102),Z7635,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1296,(R (R Z5327 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨Z3102,Z6915,Z3102,Z3102⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4484 u102 102) u109 109),(R Z7841 u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1481,(R Z5535 u112 112),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3390,Z7093,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,Z7266,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R (R Z4945 u15 15) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6652 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z333,(R (R (R Z4070 u15 15) u32 32) u96 96),(R Z7467 u64 64),Z333⟩,⟨Z1152,(R Z5127 u102 102),Z1152,Z1152⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z5843 u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2947 57),Z6804,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4370 u32 32) u96 96),(R Z7677 u64 64),(R u4 Z557 4)⟩,⟨Z1335,(R (R Z5356 u102 102) u112 112),Z1335,Z1335⟩,⟨Z2247,Z6146,Z2247,Z2247⟩,⟨Z3231,(R Z6970 u64 64),Z3231,Z3231⟩⟩,⟨⟨Z745,Z4530,Z745,Z745⟩,⟨(R u78 Z1543 78),Z5572,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2607,Z6410,Z2607,Z2607⟩,⟨Z3446,Z7126,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z7166 u64 64),(R u1 Z12 1)⟩,⟨(R u78 Z785 78),Z4620,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1672 1),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z6486,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3786,(R Z7331 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5000 u15 15) u102 102) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R (R Z5734 u112 112) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6713,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4154,Z7525,(R u68 Z378 68)⟩,⟨Z1198,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1198,Z1198⟩,⟨(R u110 (R u106 Z2174 106) 110),Z5990,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6862 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7753 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u91 Z1388 91),(R (R Z5393 u109 109) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,(R Z6232 u64 64),Z2403,Z2403⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7036 u64 64),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7197,(R u65 Z30 65)⟩,⟨Z890,(R Z4654 u112 112),Z890,Z890⟩,⟨Z1782,(R (R Z5638 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2707,Z6538,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),Z3830,Z7405,(R u65 Z218 65)⟩,⟨Z1098,(R (R Z5036 u15 15) u112 112),Z1098,Z1098⟩,⟨Z2014,(R (R Z5792 u109 109) u120 120),Z2014,Z2014⟩,⟨(R Z2881 u64 64),Z6742,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R Z7596 u64 64),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5283 u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨Z3088,Z6899,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4458 u32 32) u96 96),(R Z7807 u64 64),(R u78 Z684 78)⟩,⟨Z1436,(R (R Z5512 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2459,Z6298,Z2459,Z2459⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,Z7233,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z952 91),(R Z4696 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1822 4),(R Z5660 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6602,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z309,Z3878,Z7436,Z309⟩,⟨Z1126,Z5104,Z1126,Z1126⟩,⟨Z2038,(R (R Z5822 u109 109) u112 112),Z2038,Z2038⟩,⟨(R u121 Z2935 121),Z6781,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4284 u109 109),Z7646,(R (R Z518 u15 15) u27 27)⟩,⟨Z1305,(R (R Z5343 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2230,Z6110,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6934,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z733,(R Z4494 u102 102),(R Z7852 u64 64),Z733⟩,⟨Z1497,(R Z5551 u109 109),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6370,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7106 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,Z7275,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R Z4978 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z5694 u102 102) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6662,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4078 u15 15),(R Z7473 u64 64),(R u4 Z340 4)⟩,⟨Z1161,(R (R Z5134 u102 102) u120 120),Z1161,Z1161⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5853 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),Z6818,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4392 u109 109),(R Z7687 u64 64),(R u4 Z564 4)⟩,⟨Z1339,(R Z5360 u102 102),Z1339,Z1339⟩,⟨(R Z2264 u42 42),(R Z6166 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3235 u64 64),Z6990,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z749,(R Z4540 u120 120),Z749,Z749⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z5589 u32 32) u96 96) u102 102),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2613,Z6426,Z2613,Z2613⟩,⟨Z3472,Z7135,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,Z7174,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4628 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R Z6492 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z181 1),Z3794,(R Z7342 u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1062 117),(R Z5009 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,(R Z5739 u120 120),Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6723,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4173 u120 120),Z7540,(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2178 106),Z6006,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),(R Z6873 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7767 u64 64),(R u78 Z627 78)⟩,⟨(R u91 Z1392 91),(R Z5397 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2409,Z6250,Z2409,Z2409⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7205,(R u65 Z34 65)⟩,⟨Z908,(R Z4662 u112 112),Z908,Z908⟩,⟨Z1796,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1796,Z1796⟩,⟨Z2716,Z6552,Z2716,Z2716⟩⟩,⟨⟨(R Z249 u14 14),Z3839,Z7416,(R Z249 u14 14)⟩,⟨Z1107,(R Z5042 u15 15),Z1107,Z1107⟩,⟨Z2022,(R (R Z5798 u112 112) u120 120),Z2022,Z2022⟩,⟨(R u57 Z2914 57),Z6749,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4236,Z7606,(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5290 u109 109) u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2213,Z6066,Z2213,Z2213⟩,⟨Z3094,Z6904,Z3094,Z3094⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4462 u32 32) u96 96) u126 126),Z7820,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1450,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1450,Z1450⟩,⟨(R (R Z2475 u46 46) u64 64),Z6318,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3376,Z7076,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,Z7242,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z961 91),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R Z5677 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z321,Z3882,Z7448,Z321⟩,⟨Z1130,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1130,Z1130⟩,⟨Z2044,(R Z5831 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2939 121),Z6787,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4291,Z7661,(R u91 Z535 91)⟩,⟨Z1311,(R (R Z5347 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6944,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z737,(R (R Z4506 u102 102) u126 126),Z737,Z737⟩,⟨Z1505,Z5558,Z1505,Z1505⟩,⟨Z2580,Z6380,Z2580,Z2580⟩,⟨Z3424,Z7112,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R Z7282 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5704 u102 102) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z6669 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4094 u15 15) u112 112),Z7481,(R u4 Z347 4)⟩,⟨Z1165,(R Z5146 u126 126),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5866 u126 126),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6827,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4421 u32 32) u96 96) u102 102),Z7699,(R u68 Z580 68)⟩,⟨(R u91 Z1370 91),Z5368,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2271 106),Z6178,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3245,Z7003,Z3245,Z3245⟩⟩,⟨⟨Z753,(R Z4590 u109 109),Z753,Z753⟩,⟨(R u91 Z1591 91),(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,(R Z6446 u64 64),Z2646,Z2646⟩,⟨Z3493,Z7146,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7182,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4638 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,Z6509,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z193 1),Z3803,(R Z7376 u64 64),(R u1 Z193 1)⟩,⟨(R u117 Z1069 117),(R Z5023 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z5744,Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6731,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4182 u126 126),(R Z7560 u64 64),(R u1 Z398 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5251 u102 102) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2186 106),Z6022,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3072,Z6884,Z3072,Z3072⟩⟩,⟨⟨Z637,(R (R Z4448 u32 32) u96 96),Z7784,Z637⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5404 u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2418,Z6270,Z2418,Z2418⟩,⟨Z3327,Z7048,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z7216,(R u4 (R u1 Z39 1) 4)⟩,⟨Z915,(R Z4670 u112 112),Z915,Z915⟩,⟨Z1805,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6566 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3861,Z7423,(R u78 Z268 78)⟩,⟨Z1116,(R (R (R Z5052 u15 15) u120 120) u126 126),Z1116,Z1116⟩,⟨Z2026,(R Z5803 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z6756,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4261 u32 32) u96 96),(R Z7626 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z5294 u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨Z3098,Z6909,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4466 u32 32) u96 96),(R Z7831 u64 64),(R u78 Z692 78)⟩,⟨Z1472,(R Z5521 u102 102),Z1472,Z1472⟩,⟨(R (R Z2480 u46 46) u64 64),Z6338,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3384,(R Z7081 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,Z7255,(R u4 Z146 4)⟩,⟨(R u4 Z976 4),(R (R Z4930 u15 15) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R (R Z5684 u102 102) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6630,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z328,Z3910,(R Z7460 u64 64),Z328⟩,⟨Z1135,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1135,Z1135⟩,⟨Z2052,(R (R Z5837 u109 109) u126 126),Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R Z6792 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4298 u120 120),(R Z7672 u64 64),(R u4 Z548 4)⟩,⟨Z1319,(R (R Z5351 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2239,Z6138,Z2239,Z2239⟩,⟨(R (R Z3182 u46 46) u64 64),Z6957,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z741,(R Z4522 u109 109),Z741,Z741⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5564 u109 109) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2598,(R Z6398 u64 64),Z2598,Z2598⟩,⟨Z3430,Z7118,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3760,Z7295,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),Z5720,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z6678,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4108 u15 15) u120 120),(R Z7488 u64 64),(R u68 Z361 68)⟩,⟨Z1178,(R (R Z5195 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z5958,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),Z6837,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4425 u32 32) u96 96),(R Z7717 u64 64),(R u68 Z587 68)⟩,⟨(R u91 Z1375 91),(R Z5382 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2282 106),Z6202,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3257,Z7016,Z3257,Z3257⟩⟩,⟨⟨Z757,Z4598,Z757,Z757⟩,⟨Z1595,(R (R Z5599 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2658,Z6462,Z2658,Z2658⟩,⟨Z3501,Z7153,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33862 ok33862)
