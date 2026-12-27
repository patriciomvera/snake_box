import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s26731 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 8707655931444491223180) (lf 9371927886321861476428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 6936696425724523053070) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 7231952435987167510576) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401546) (lf 16107233392) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772698647) (lf 1022425977131155478) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 7674566193072293806102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 8191291225207982391364) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228128791) (lf 8486484153190006341676) (lf 4228128791) (lf 4228128791)) (node (lf 34638576148527) (lf 1022420481854636088) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 6936714446720102334490) (lf 53332287299617) (lf 53332287299617)) (lf 3514795)) (node (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 6789122472035066576908) (lf 13490512069) (lf 13490512069)) (node (lf 16175145129) (lf 7010609512704666730528) (lf 16175145129) (lf 16175145129)) (lf 3211591))) (node (node (node (lf 122887) (lf 837765197262700590) (lf 122887) (lf 122887)) (node (lf 131404458762415) (lf 9371954915616207143002) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085556937) (lf 7231916388498450808846) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347153) (lf 8560181059691454447664) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5436088337) (lf 1135024762902249558) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1022407286104293408) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087579) (lf 6789194535126662774806) (lf 6376087579) (lf 6376087579)) (lf 140753998905528)) (node (node (lf 10551960982613844508686) (lf 125356003328046) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 139650796044470) (lf 1044959920871243838) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214162190496) (lf 7674674281662374150170) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162391)) (node (node (lf 12416524453) (lf 125356808634426) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 7305703363693911605260) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 7674728328156437577760) (lf 1941707) (lf 1941707)) (lf 3539291))) (node (node (node (lf 1384583) (lf 131950455947316) (lf 1384583) (lf 1384583)) (node (lf 97318524526737) (lf 1022431474018287628) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 8191210130727875624974) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 8560172056890246201400) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423310975000) (lf 1022408385884373028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 191323345518668) (lf 7969840199041750106134) (lf 191323345518668) (lf 191323345518668)) (lf 140754468946156)) (node (node (lf 8338730055520019054755) (lf 12482723892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 140754334384208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062977070778040516) (lf 6493992592248802672672) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3522861)) (node (node (lf 11745452195) (lf 119861129461846) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 8560172032700990390284) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 7231916400593078714404) (lf 7584194605) (lf 7584194605)) (lf 3424615))) (node (node (node (lf 13624270987) (lf 13690830855) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 1022431474152505358) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 6493947550754970746902) (lf 119311441748167) (lf 119311441748167)) (node (lf 1126035161941164210) (lf 1153035866433257532) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 102816351084699) (lf 1022424878693253158) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114603743) (lf 1153040261929697302) (lf 17114603743) (lf 17114603743)) (lf 9445881521099733975230)) (node (node (lf 56628540203047) (lf 1026932871938015284) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036163) (lf 1152999579327774732) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243941) (lf 6936768493214165762080) (lf 62129454243941) (lf 62129454243941)) (lf 3309881)) (node (node (lf 97318390292645) (lf 138553498501216) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966939847) (lf 7231799294908138962958) (lf 14966939847) (lf 14966939847)) (node (lf 9298240007367613317292) (lf 6789194543922755797030) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9371954907919625748556) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 8191075022739054264334) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695729) (lf 7231970450385677025328) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745239183) (lf 17046683653) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 1044959918186889238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 6493992586751244533782) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249001705) (lf 8560289157077627813956) (lf 17249001705) (lf 17249001705))) (node (node (lf 6375858209) (lf 8855473077860397006892) (lf 6375858209) (lf 6375858209)) (node (lf 69823216705583) (lf 1044959920468590648) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 8191093043734633545754) (lf 123710025179297) (lf 123710025179297)) (lf 3227913)) (node (node (lf 7046766631) (lf 8265060179407863906358) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 7305631306099873546252) (lf 14027399365) (lf 14027399365)) (node (lf 1007725) (lf 7969840204539308245024) (lf 1007725) (lf 1007725)) (lf 3211601))) (node (node (node (lf 1171591) (lf 1026916381612605486) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 9371981940512506298464) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 1153018271159943182) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 8560226095687728234544) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 1080983766396960858) (lf 11879456911) (lf 11879456911)) (node (lf 135801968320663) (lf 1022418281220735008) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 7674638250666331865110) (lf 122610245066907) (lf 122610245066907)) (lf 1024123)) (node (node (lf 6509830161) (lf 8043744282121173909550) (lf 6509830161) (lf 6509830161)) (node (lf 4765294659) (lf 1022439174357893188) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 7674692296060883664922) (lf 1892579) (lf 1892579)) (lf 3244321)) (node (node (lf 15637881001) (lf 139650460008506) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 7231952416195958210572) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 7674737335355692335136) (lf 1958091) (lf 1958091)) (lf 3318163))) (node (node (node (lf 1646761) (lf 918834388602028086) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 140752723214348) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777861) (lf 7674728318260832927758) (lf 1777861) (lf 1777861)) (node (lf 679987) (lf 7231979464182001549372) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 8043564137036567134252) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 1022424878559035428) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338139) (lf 7969849206241004863510) (lf 6510338139) (lf 6510338139)) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 1026922976333217844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 140754334449752) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 7231862355198526914592) (lf 57731273252903) (lf 57731273252903)) (lf 3260721)) (node (node (lf 12550758539) (lf 131955757547606) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 8191291194421656813580) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389500973) (lf 7231952429390097743908) (lf 8389500973) (lf 8389500973)) (lf 3391851))) (node (node (node (lf 1155085) (lf 14630469637) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 140747018625038) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 7231817313704694988822) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 1153049060572987452) (lf 8523800679) (lf 8523800679))) (node (node (lf 1548443) (lf 126455380754476) (lf 1548443) (lf 1548443)) (node (lf 9224218816401005428890) (lf 1044959919260631078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 6051252716781923729434) (lf 17114587351) (lf 17114587351)) (lf 141304359002337)) (node (node (lf 88859811120685952419553286) (lf 1008926169741606964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 6789077436038792790028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 7674638256163890004000) (lf 62129454227497) (lf 62129454227497)) (lf 3473723)) (node (node (lf 95119232770189) (lf 138553766936676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 1153003977508569102) (lf 14966907023) (lf 14966907023)) (node (lf 7584210991) (lf 1153018272770555942) (lf 7584210991) (lf 7584210991)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 9298140915524447191126) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 7231862345302922264590) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510795824) (lf 1153024870511509552) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 1008918475777507404) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 1022420479841370138) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 7305649325995941199894) (lf 15101272279) (lf 15101272279)) (node (lf 16577798329) (lf 8191327260602071187536) (lf 16577798329) (lf 16577798329))) (node (node (lf 4228079631) (lf 100067235512366) (lf 4228079631) (lf 4228079631)) (node (lf 8523341879) (lf 1130512370738184252) (lf 8523341879) (lf 8523341879)) (node (lf 141302345441489) (lf 6936768489915630878746) (lf 141302345441489) (lf 141302345441489)) (lf 3178765)) (node (node (lf 3825606697) (lf 8265123229802647207990) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8560009903114404757516) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 7231979448788838760480) (lf 909355) (lf 909355)) (lf 3424599))) (node (node (node (lf 204817) (lf 100064618266676) (lf 204817) (lf 204817)) (node (lf 8781505959233624260750) (lf 1022401787203895308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1153022669206519822) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 1153043562209460272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940557) (lf 1026943869403299936) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 1022424878290599968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 6936804516513626652694) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2072827)) (node (node (lf 1335331) (lf 9371927869829187059758) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1022435875957178438) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8191210137324945391642) (lf 57731139018789) (lf 57731139018789)) (lf 3260709)) (node (node (lf 3959791659) (lf 117661435084876) (lf 3959791659) (lf 3959791659)) (node (lf 5436448837) (lf 7010609501709550452748) (lf 5436448837) (lf 5436448837)) (node (lf 2056395) (lf 8191291205416773091360) (lf 2056395) (lf 2056395)) (lf 3514795))) (node (node (node (lf 1812045835) (lf 12483354682) (lf 1812045835) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 1022405085873045518) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775720983) (lf 8560181040999756775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 8560145037491505184828) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 981879282806980652) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 1044959919126413348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 7305793441184017317910) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544365527102)) (node (node (lf 125905692565667) (lf 15033172020) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649893058) (lf 140754334580840) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608413863) (lf 6494001599448057430048) (lf 128108608413863) (lf 128108608413863)) (lf 3473717)) (node (node (lf 26941055082509) (lf 125358956118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989003) (lf 1153040261258608652) (lf 14966989003) (lf 14966989003)) (node (lf 16175177933) (lf 7674692301558441803812) (lf 16175177933) (lf 16175177933)) (lf 3408241))) (node (node (node (lf 81000834017446539126980612) (lf 15033171975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 1022401787874983958) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 6051252714582900473878) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 7969930293024530235454) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894349) (lf 8043699245025388494892) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860085) (lf 1022420481317765168) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 6936696432321592819738) (lf 6510338129) (lf 6510338129)) (lf 17249050849)) (node (node (lf 127005338427555) (lf 1135030259721961524) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 7674521151578461880332) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 1153018272367902752) (lf 15638257893) (lf 15638257893)) (lf 3547567)) (node (node (lf 103915728511117) (lf 139653412798566) (lf 103915728511117) (lf 103915728511117)) (node (lf 999913480043151502) (lf 7231817309306648477710) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 7674692302657953431590) (lf 16175194343) (lf 16175194343)) (lf 3441021)))) (node (node (node (node (lf 106501) (lf 1135001673158066220) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 8486529212276024311894) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 8191102044336818536462) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363505) (lf 7674728336952530599984) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214731789) (lf 1135019265344110668) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 1022435873004388378) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843417) (lf 8560027923010472411158) (lf 1843417) (lf 1843417)) (node (lf 17248755897) (lf 1153049062452035672) (lf 17248755897) (lf 17248755897))) (node (node (lf 6375530511) (lf 112161863598126) (lf 6375530511) (lf 6375530511)) (node (lf 140200551866543) (lf 1130531062436134972) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214564909264) (lf 8191147086930162090010) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293453)) (node (node (lf 11879653543) (lf 112162668904506) (lf 11879653543) (lf 11879653543)) (node (lf 6107521091) (lf 7674584201973245181964) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 8191210140623480274976) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145))) (node (node (node (lf 598041) (lf 112159246352436) (lf 598041) (lf 598041)) (node (lf 11215841098488869093392) (lf 1022413881831981068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 1153024868229808142) (lf 1794259) (lf 1794259)) (node (lf 9445818463007429755056) (lf 1153024871048380472) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252850316) (lf 1035953267681312868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772813353) (lf 1022439171941974048) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402715) (lf 8560117995003019984918) (lf 8389402715) (lf 8389402715)) (lf 2072701)) (node (node (lf 12013838499) (lf 9298239972726016966702) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 140754334302278) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 8560226083593100328986) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260711)) (node (node (lf 11745468587) (lf 126457528238156) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 1153025967607234572) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1153040262600785952) (lf 1941613) (lf 1941613)) (lf 3457381))) (node (node (node (lf 11476770955) (lf 1080966174210916410) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1022418280012775438) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 8560289127390813863950) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056371) (lf 7674737350748855124028) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 8043618180232095678508) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 1022418281623388198) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 8560181045397803286550) (lf 123710025195735) (lf 123710025195735)) (lf 141304358756543)) (node (node (lf 125355601207458) (lf 16912449588) (lf 125355601207458) (lf 125355601207458)) (node (lf 12027736542807803314182) (lf 7010402336126691033100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394278) (lf 7231871362397781671968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178809)) (node (node (lf 90673421238059478307651620) (lf 139652607492186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 6493929531958414721038) (lf 14027382927) (lf 14027382927)) (node (lf 15906676909) (lf 7674728330355460833316) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 13758472331) (lf 15301927012) (lf 13758472331) (lf 13758472331)) (node (lf 11363716799950966136868) (lf 1022413882503069718) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798002144061571270) (lf 6936696430122569564182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 1153043563148984382) (lf 2023639) (lf 2023639))) (node (node (lf 2214813711) (lf 8265105209906579554348) (lf 2214813711) (lf 2214813711)) (node (lf 16980091067) (lf 1022435874480783408) (lf 16980091067) (lf 16980091067)) (node (lf 53332689952801) (lf 8191075029336124031002) (lf 53332689952801) (lf 53332689952801)) (lf 3162371)) (node (node (lf 8486285992611741450374) (lf 112162400469046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 7674539165976971395084) (lf 7047028805) (lf 7047028805)) (node (lf 16175145189) (lf 7674674284960909033504) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 130304812884133) (lf 8265105227498765598796) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770662473870) (lf 6051252710184853962766) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 1153025969352065062) (lf 17114718439) (lf 17114718439)) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 8707709976289488486540) (lf 8412724216084984234060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 7010483402019495477262) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 8560118009296671146032) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 16912449541) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 1022431474689376278) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 8191075027137100775446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8560226106682844512324) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612439) (lf 9298140892434703007788) (lf 6375612439) (lf 6375612439)) (node (lf 4228341815) (lf 1022424879901212728) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738332016672) (lf 7231862351899992031258) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3383707)) (node (node (lf 2751782949) (lf 131953610063926) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 6936696424625011425292) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 7231970441589584003104) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293511))) (node (node (node (lf 188423) (lf 11678048302) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 8486529214475047567450) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 7674638246268285353998) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 1153030368069730352) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436219409) (lf 1008926172358901850) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 738678308073668640) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107521051) (lf 6936768487716607623190) (lf 6107521051) (lf 6107521051)) (lf 135255501242552)) (node (node (lf 10551960982613441822734) (lf 131953073193006) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 139650796044462) (lf 140754334236734) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 8560117997202043240474) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 15637749925) (lf 126456320278586) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 7674638245168773726220) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 8191237162221244547104) (lf 1941675) (lf 1941675)) (lf 3195229))) (node (node (node (lf 1646727) (lf 139646432870405) (lf 1646727) (lf 1646727)) (node (lf 132503030849709) (lf 1022435872064864268) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352197) (lf 8560145012202737745934) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 8560181064089500958776) (lf 974931) (lf 974931))) (node (node (lf 12215050374) (lf 1135039056553410672) (lf 12215050374) (lf 12215050374)) (node (lf 12416639145) (lf 1022413883442593828) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 8560136009401529499670) (lf 1826911) (lf 1826911)) (lf 1153060609606910140)) (node (node (lf 1351717) (lf 963872580610506804) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 1022439175700070488) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1062977070778040484) (lf 6789140497428692369440) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457327)) (node (node (lf 12550791339) (lf 123159664394326) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697860) (lf 1153029266142167052) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501029) (lf 8560081973902582349860) (lf 8389501029) (lf 8389501029)) (lf 3457383))) (node (node (node (lf 11476885643) (lf 13691314252) (lf 11476885643) (lf 11476885643)) (node (lf 12282388643) (lf 1022435872199081998) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 6789095455934860443670) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 8191327249606954909756) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797005) (lf 119858310889516) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029098) (lf 1022425978204897318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070935) (lf 8560289131788860375062) (lf 14967070935) (lf 14967070935)) (lf 9408965512754617893054)) (node (node (lf 88858040197222780681601030) (lf 1135019264605519924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503777987) (lf 5903633720499123699724) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 7010555469509138186272) (lf 57731273498697) (lf 57731273498697)) (lf 3359035)) (node (node (lf 103915728511147) (lf 139653010145376) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624729743) (lf 7674521152677973508110) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 7674638259462424887334) (lf 1957999) (lf 1957999)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 783720902222528556) (lf 1138823) (lf 1138823)) (node (lf 34637904994343) (lf 9298185946023162839116) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226405969936) (lf 8560009904213916385294) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 7674692308155511570480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222795) (lf 17046683655) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091763) (lf 140754333909014) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054346977304) (lf 6789140491931134230550) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17249001689) (lf 1153040265150922822) (lf 17249001689) (lf 17249001689))) (node (node (lf 1812127759) (lf 837765192095268910) (lf 1812127759) (lf 1812127759)) (node (lf 8523341883) (lf 140754334187576) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490641) (lf 8560027925209495666714) (lf 141302345490641) (lf 141302345490641)) (lf 3260681)) (node (node (lf 3288670245) (lf 8486421108292781178934) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 7674566187574735667212) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 8191201133424225517600) (lf 892971) (lf 892971)) (lf 3244369))) (node (node (node (lf 1237127) (lf 1035923580867362862) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 9372081019704308629600) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 7231952417295469838350) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 1153035865627951152) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 1135026961925505114) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 1022420480244023328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 8191147084731138834454) (lf 122610245001371) (lf 122610245001371)) (lf 1040507)) (node (node (lf 1297089471455625232) (lf 9298122879135705120814) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5033730115) (lf 1044959921273897028) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 8191201130125690634266) (lf 1859779) (lf 1859779)) (lf 3277089)) (node (node (lf 8560118009301034123428) (lf 9298140900131284402234) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 7305739392490930634764) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 8560181050895361425440) (lf 1958059) (lf 1958059)) (lf 3375457))) (node (node (node (lf 109962438246534) (lf 1008906381149601846) (lf 109962438246534) (lf 109962438246534)) (node (lf 132503030833297) (lf 140754333827084) (lf 132503030833297) (lf 132503030833297)) (node (lf 14497235140) (lf 8191237152325639897102) (lf 14497235140) (lf 14497235140)) (node (lf 111830139851395718072385586) (lf 7674701321951836094524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 9297942734051098345516) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487979) (lf 1022425978070679588) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825498701911) (lf 8191210135125922136086) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902529118)) (node (node (lf 88255274378863047984037892) (lf 13690830900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758963909) (lf 140752723886174) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 7674584212968361459744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 6862972516324592599178) (lf 138552827412566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 8560226075896518934540) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315497005) (lf 7674674287159932289060) (lf 7315497005) (lf 7315497005)) (lf 3457387))) (node (node (node (lf 42334217707533) (lf 14630469639) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834789) (lf 140752723230734) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 7674539171474529533974) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1153029269497610302) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845197) (lf 131952938975276) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 140752723427366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621479638) (lf 6125039693076896153626) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17249067249)) (node (node (lf 100617059377319) (lf 1135026961187029044) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7010438364923710062604) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 7969786161343779700768) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3506491)) (node (node (lf 103915728511141) (lf 139653278580836) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040648847) (lf 5903651735997144842254) (lf 16040648847) (lf 16040648847)) (node (lf 8523735143) (lf 7674674288259443916838) (lf 8523735143) (lf 8523735143)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 9371927891819419615318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948557) (lf 8560027918612425900046) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 8191210149419573297200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731791) (lf 1026932874287022156) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091735) (lf 1022424877887946778) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777879) (lf 7674584207470803320854) (lf 1777879) (lf 1777879)) (node (lf 16577667257) (lf 1153040265822011472) (lf 16577667257) (lf 16577667257))) (node (node (lf 6375563279) (lf 102266258800686) (lf 6375563279) (lf 6375563279)) (node (lf 8523341871) (lf 1022431477239513148) (lf 8523341871) (lf 8523341871)) (node (lf 123709622460577) (lf 7010555466210603302938) (lf 123709622460577) (lf 123709622460577)) (lf 3195149)) (node (node (lf 7046832169) (lf 8486484158687564480566) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1153009474932572172) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 7305766425083811184672) (lf 811083) (lf 811083)) (lf 3178841))) (node (node (node (lf 335889) (lf 425989) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 1022405085738827788) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 7010609502809062080526) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 1153049059767681072) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879587985) (lf 1035951068658057312) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 1022425977802244128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 7231952421693516349462) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2089211)) (node (node (lf 2617548835) (lf 9371972905825460846638) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1022439174492110918) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1153025968546758682) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861)) (node (node (lf 3959808043) (lf 119860458373196) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 7674692288364302270476) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 8560226086891635212320) (lf 2056363) (lf 2056363)) (lf 3375461))) (node (node (node (lf 1812062219) (lf 918836587625283642) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026328720) (lf 1022407284896333838) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1153030365788028942) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1153025970828460092) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 1008900880973856812) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 140752723410980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087639) (lf 7674728322658879438870) (lf 6376087639) (lf 6376087639)) (lf 115457101795695841518534718)) (node (node (lf 125905692598437) (lf 15301640244) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 5534662810227242549260) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 6789149504627947126816) (lf 131407143297191) (lf 131407143297191)) (lf 3522869)) (node (node (lf 33538393350157) (lf 126458467762266) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415695) (lf 5682272792713718054926) (lf 14027415695) (lf 14027415695)) (node (lf 16175177901) (lf 8191201135623248773156) (lf 16175177901) (lf 16175177901)) (lf 3441009))) (node (node (node (lf 9887797121270128132100) (lf 15033491552) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337380) (lf 1022405086409916438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 6125039690877872898070) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 8191291221909447508030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1548429) (lf 8265060173910305767468) (lf 1548429) (lf 1548429)) (node (lf 68723570860077) (lf 1022424879364341808) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338081) (lf 7010483408616565243930) (lf 6510338081) (lf 6510338081)) (lf 141304224686305)) (node (node (lf 127005875298467) (lf 1144039658134208564) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 8191029985643268849676) (lf 7047028807) (lf 7047028807)) (node (lf 16175145191) (lf 6936804522011184791584) (lf 16175145191) (lf 16175145191)) (lf 3178821)) (node (node (lf 130304812916909) (lf 138554572243056) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074081079438) (lf 7674539167076483022862) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114734831) (lf 1153024869840420902) (lf 17114734831) (lf 17114734831)) (lf 3473789)))) (node (node (node (node (lf 303109) (lf 1144008872412823596) (lf 303109) (lf 303109)) (node (lf 105015240155303) (lf 9372081014206750490710) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079633) (lf 1153012773601722382) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 8191237171017337569328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 1144026464598868044) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1022439171539320858) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777865) (lf 7010510428015306260502) (lf 1777865) (lf 1777865)) (lf 15638143161)) (node (node (lf 6375858199) (lf 117659421818926) (lf 6375858199) (lf 6375858199)) (node (lf 140200551833775) (lf 140752723607612) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976446263456) (lf 8560081968405024210970) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326221)) (node (node (lf 12416524455) (lf 117660227125306) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 1153011673955860492) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 8560145022098342395936) (lf 1958125) (lf 1958125)) (lf 3391835))) (node (node (node (lf 598057) (lf 123151745187847) (lf 598057) (lf 598057)) (node (lf 11216124826914795094032) (lf 1022420478901846028) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 7231979438893234110478) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 7674701319752812838968) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 1080989263955099748) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 1044959918857977888) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389353549) (lf 7010609507207108591638) (lf 8389353549) (lf 8389353549)) (lf 8389566525)) (node (node (lf 11476983971) (lf 9372080992216517935150) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1022435876628267088) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 1153035864151556122) (lf 130307766132933) (lf 130307766132933)) (lf 3309863)) (node (node (lf 11611234467) (lf 131955086458956) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 7305793435686459179020) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 8560289137286418513952) (lf 7584194661) (lf 7584194661)) (lf 3506533))) (node (node (node (lf 13624254603) (lf 1135009369739460666) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1022420479036063758) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1153043559927758862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 1153030368875036732) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 8264979109117012951084) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 1022420480646676518) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321435) (lf 1153030366324899862) (lf 15101321435) (lf 15101321435)) (lf 140203773386943)) (node (node (lf 125355869642914) (lf 17046683700) (lf 125355869642914) (lf 125355869642914)) (node (lf 118210990497987) (lf 7231763265011608305676) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 7674593220167616217120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211577)) (node (node (lf 90673421184014633310388236) (lf 125359358771296) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040845521) (lf 6789077437138304417806) (lf 16040845521) (lf 16040845521)) (node (lf 16980484301) (lf 7969930278730879074340) (lf 16980484301) (lf 16980484301)) (lf 3391859))) (node (node (node (lf 11611021453) (lf 15435874309) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 1022418280549646358) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 7010483406417541988374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 1153049060707205182) (lf 2023607) (lf 2023607))) (node (node (lf 4228128795) (lf 8855401020266358947884) (lf 4228128795) (lf 4228128795)) (node (lf 16980091053) (lf 1044959919931719728) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 8560009910810986151962) (lf 6510288977) (lf 6510288977)) (lf 3227907)) (node (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 6051252709085342334988) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 7969822190140798730272) (lf 15638241481) (lf 15638241481)) (lf 3293509)) (node (node (lf 130303739076749) (lf 8486466156383682871372) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 6125039686479826386958) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 7674728331454972461094) (lf 1958119) (lf 1958119)) (lf 3408255))))) (node (node (node (node (node (lf 548875) (lf 9060122629) (lf 548875) (lf 548875)) (node (lf 8707709974640019669132) (lf 8486511192379956658252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 7231844330904412749838) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1153022671488221232) (lf 1974385) (lf 1974385))) (node (node (lf 9961448974183116652550) (lf 16912449543) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638307581975) (lf 1022435872735952918) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8560009908611962896406) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1153035866970128452) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128783) (lf 9298167914032467279916) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705591) (lf 1022425979412856888) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 7305649328194964455450) (lf 123710025179345) (lf 123710025179345)) (lf 3178761)) (node (node (lf 3288670247) (lf 138550679928886) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 7010483400919983849484) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 7305757417884556427296) (lf 909421) (lf 909421)) (lf 3457357))) (node (node (node (lf 319495) (lf 963865986829303854) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 9371981937213971415130) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556881) (lf 8191147080333092323342) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 7969930285327948841008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 1026940570868416602) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 1022408385615937568) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905995) (lf 7010555464011580047382) (lf 52232909905995) (lf 52232909905995)) (lf 140753059381432)) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 139650796011694) (lf 1022425980218163268) (lf 139650796011694) (lf 139650796011694)) (node (lf 843875) (lf 7010609509406131847194) (lf 843875) (lf 843875)) (lf 3490079)) (node (node (lf 12416589993) (lf 131953878499386) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 8560081960708442816524) (lf 1794251) (lf 1794251)) (node (lf 1958115) (lf 8560172043696106668064) (lf 1958115) (lf 1958115)) (lf 3244381))) (node (node (node (lf 1384593) (lf 139647037456436) (lf 1384593) (lf 1384593)) (node (lf 132503030849705) (lf 1022439170599796748) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777875) (lf 1153025967741452302) (lf 1777875) (lf 1777875)) (node (lf 974899) (lf 7969930289725995352120) (lf 974899) (lf 974899))) (node (node (lf 14362534022) (lf 1144052852877934716) (lf 14362534022) (lf 14362534022)) (node (lf 12416630952) (lf 1022418281489170468) (lf 12416630952) (lf 12416630952)) (node (lf 53332690034775) (lf 1153024868766679062) (lf 53332690034775) (lf 53332690034775)) (lf 140754468946108)) (node (node (lf 55528894308389) (lf 981886979388424244) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495683) (lf 1044959922616074328) (lf 13490495683) (lf 13490495683)) (node (lf 1044961022799544484) (lf 6936714450018637217824) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211569)) (node (node (lf 11745452171) (lf 125358687682646) (lf 11745452171) (lf 11745452171)) (node (lf 936861435992506508) (lf 8191246158425383026700) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 1153018272636338212) (lf 7315693613) (lf 7315693613)) (lf 3211625))) (node (node (node (lf 13624369291) (lf 14362001413) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1022439170734014478) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 6936669408524805292054) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 1153040264479834172) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894363) (lf 123156845821996) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029082) (lf 1022431475763118118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 1153043560464629782) (lf 140202699612375) (lf 140202699612375)) (lf 17249067261)) (node (node (lf 88859811084653856798556166) (lf 1008923970718318644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 6051207673089068548108) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 7231916398394055458848) (lf 62129454243913) (lf 62129454243913)) (lf 3391803)) (node (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966939791) (lf 8191029986742780477454) (lf 14966939791) (lf 14966939791)) (node (lf 7584211047) (lf 8191147093527231856678) (lf 7584211047) (lf 7584211047)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 11543085061) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 8265123247394833252438) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078722576) (lf 1153009475066789902) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 8191201142220318539824) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783705509597364358) (lf 17046757502) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107957927) (lf 1022405086678351898) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854838808) (lf 6936714444521079078934) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249001657) (lf 8560289158177139441734) (lf 17249001657) (lf 17249001657))) (node (node (lf 4228079639) (lf 11677368366) (lf 4228079639) (lf 4228079639)) (node (lf 4228309039) (lf 1022421581634715708) (lf 4228309039) (lf 4228309039)) (node (lf 123710025113761) (lf 7674593216869081333786) (lf 123710025113761) (lf 123710025113761)) (lf 3293449)) (node (node (lf 3825541157) (lf 9298077847537477845046) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 7969714092754625363980) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 8560136014899087638560) (lf 909411) (lf 909411)) (lf 3260753))) (node (node (node (lf 1368199) (lf 1080959577141149742) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 1022395190134030348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609772716176) (lf 8191183109130111352846) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419117745) (lf 8191327243009885143088) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715085) (lf 1144034161180262490) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1022421579755667488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 8560081966206000955414) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1007707)) (node (node (lf 15100813457) (lf 8855419035764380090414) (lf 15100813457) (lf 15100813457)) (node (lf 5570601027) (lf 140752723673156) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 8560136011600552755226) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 1400875) (lf 9298167921729048674362) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7674674273965792755724) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1153030366995988512) (lf 1859787) (lf 1859787)) (lf 3440993))) (node (node (node (lf 1138699) (lf 1080963975187660854) (lf 1138699) (lf 1138699)) (node (lf 797232803100295312) (lf 1022399588314824718) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 8560172033800502018062) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 7969849227131725791292) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 9371729710346070769708) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1022431475628900388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338135) (lf 8560145016600784257046) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902529086)) (node (node (lf 88255274414891845003001860) (lf 14362001460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 140754334498910) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798886) (lf 8191093047033168429088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375413)) (node (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 1153035863212032012) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177957) (lf 8560118002699601379364) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 9887652990688889487364) (lf 14630838362) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286629) (lf 140747018821646) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 8191048005539336503318) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 7674737351848366751806) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319053) (lf 138550008840236) (lf 1319053) (lf 1319053)) (node (lf 1548349) (lf 140754334040102) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 6493974574551758274586) (lf 1843297) (lf 1843297)) (lf 17249067233)) (node (node (lf 127005338443943) (lf 1026943867054456884) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 7231799293808627335180) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960214593576) (lf 8191147090228696973344) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522875)) (node (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845455) (lf 6493947546356924235790) (lf 16040845455) (lf 16040845455)) (node (lf 7449927727) (lf 8560118003799113007142) (lf 7449927727) (lf 7449927727)) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 1026915282100977708) (lf 1597603) (lf 1597603)) (node (lf 97318524510375) (lf 8412724221582542372950) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 1153011674090078222) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 1153025970023153712) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473615) (lf 1035940073541779532) (lf 3288473615) (lf 3288473615)) (node (lf 135802505339063) (lf 1022425977399590938) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272279) (lf 7969732112650693017622) (lf 15101272279) (lf 15101272279)) (node (lf 17248887001) (lf 1153043564356943952) (lf 17248887001) (lf 17248887001))) (node (node (lf 6375858203) (lf 8412553062806469427246) (lf 6375858203) (lf 6375858203)) (node (lf 105015911309487) (lf 1022435875286089788) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441441) (lf 7231916395095520575514) (lf 141302345441441) (lf 141302345441441)) (lf 3244301)) (node (node (lf 7046897705) (lf 8486511180285328752694) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 6789140486433576091660) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7674701306558673305632) (lf 811051) (lf 811051)) (lf 3211609))) (node (node (node (lf 598033) (lf 425991) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 1022407284762116108) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 7969840194643703595022) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107209818288) (lf 7231970454783723536440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 1080987064931844192) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 1022431475360464928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 7674674279463350894614) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056411)) (node (node (lf 11208532131) (lf 8855473078959908634670) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1044959921408114758) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 7674728324857902694426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)) (node (node (lf 3959775267) (lf 123158993305676) (lf 3959775267) (lf 3959775267)) (node (lf 5436448781) (lf 1153024868095590412) (lf 5436448781) (lf 5436448781)) (node (lf 1663147) (lf 1153035864554209312) (lf 1663147) (lf 1663147)) (lf 3391845))) (node (node (node (lf 9597722763) (lf 1008908580172857402) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 1022408384407977998) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 47834326425623) (lf 1153035863346249742) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 7674728343549600366652) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 140754334023716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604059) (lf 8191237156723686408214) (lf 8523604059) (lf 8523604059)) (lf 141304358887647)) (node (node (lf 94569275629730) (lf 15435874356) (lf 94569275629730) (lf 94569275629730)) (node (lf 56630687899719) (lf 5903597691702104670220) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 6936723457217891975200) (lf 135805189808295) (lf 135805189808295)) (lf 3424567)) (node (node (lf 33538124849165) (lf 131956025983066) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966988999) (lf 5903633721598635327502) (lf 14966988999) (lf 14966988999)) (node (lf 16980484325) (lf 1153024869706203172) (lf 16980484325) (lf 16980484325)) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 15301640197) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11363716799950966136882) (lf 1022407285433204758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653068439) (lf 6493974572352735019030) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089207) (lf 1153035866567475262) (lf 2089207) (lf 2089207))) (node (node (lf 103364831690892) (lf 9298077842039919706156) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570810925) (lf 1022425978875985968) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 7231844337501482516506) (lf 53332690018385) (lf 53332690018385)) (lf 17248952545)) (node (node (lf 127005875364007) (lf 1144040757645852724) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 8559964867118130970636) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 7010591498306157215776) (lf 15638257865) (lf 15638257865)) (lf 3195205)) (node (node (lf 130304007577741) (lf 139654083887216) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159822) (lf 8191048001141289992206) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974511) (lf 7674701309857208188966) (lf 1974511) (lf 1974511)) (lf 3539325)))) (node (node (node (node (lf 565253) (lf 95666571739182) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 8412724223781565628506) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 6936768483318561112078) (lf 15101206673) (lf 15101206673)) (node (lf 141303419347177) (lf 8560172052492199690288) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957261) (lf 1008923973335646294) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 1044959918455324698) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 7674593214670058078230) (lf 15101272265) (lf 15101272265)) (lf 140753999036632)) (node (node (lf 6375858191) (lf 119858445107246) (lf 6375858191) (lf 6375858191)) (node (lf 105015844192430) (lf 140754334220348) (lf 105015844192430) (lf 105015844192430)) (node (lf 1153045214564909216) (lf 1153018271965249562) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162383)) (node (node (lf 15637749927) (lf 119859250413626) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 6789194529629104635916) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 1153025968949411872) (lf 1941731) (lf 1941731)) (lf 3440987))) (node (node (node (lf 79791760605869320014184452) (lf 123154362794036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914660876304) (lf 1022424876948422668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 7674701296663068655630) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1153025970560024632) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 1135032459483644004) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 140752723378208) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389402701) (lf 7231970436092025864214) (lf 8389402701) (lf 8389402701)) (lf 14020088513050675347516)) (node (node (lf 12013854883) (lf 12214255668) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1044959922079203408) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132901) (lf 1153043560733065242) (lf 130307766132901) (lf 130307766132901)) (lf 3440941)) (node (node (lf 12550774955) (lf 138552156323916) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 7674728317161321299980) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 1153043561135718432) (lf 8389533805) (lf 8389533805)) (lf 3539301))) (node (node (node (lf 10403045515) (lf 1144016568994218042) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1022424877082640398) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1153049057485979662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 7969930291925018607676) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 9297996777246626889772) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 1130506871703568422) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321431) (lf 8560226081394077073430) (lf 15101321431) (lf 15101321431)) (lf 9445881521099734106334)) (node (node (lf 125355869667493) (lf 981896874993221684) (lf 125355869667493) (lf 125355869667493)) (node (lf 14430052551) (lf 7674485122781442850828) (lf 14430052551) (lf 14430052551)) (node (lf 9076870067985174806694) (lf 8560036935707285307424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227961)) (node (node (lf 90673421238057828838834188) (lf 126458870415456) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988943) (lf 6936651389728249266190) (lf 14966988943) (lf 14966988943)) (node (lf 16980484269) (lf 8560226089090658467876) (lf 16980484269) (lf 16980484269)) (lf 3424627))) (node (node (node (lf 13758505101) (lf 15436144742) (lf 13758505101) (lf 13758505101)) (node (lf 34638441930791) (lf 1022420479572934678) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 7231844335302459260950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612443) (lf 9298122878036193493036) (lf 6375612443) (lf 6375612443)) (node (lf 138551150198956) (lf 140752723509296) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288929) (lf 1153009475872096282) (lf 6510288929) (lf 6510288929)) (lf 3260675)) (node (node (lf 8486322024707362447494) (lf 119858981978166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047094345) (lf 6125039685380314759180) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 8191183119025716002848) (lf 15638241449) (lf 15638241449)) (lf 3342661)) (node (node (lf 6936768500368374268044) (lf 8265123241897275113548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 6493974567954688507918) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 8560226090190170095654) (lf 16040911023) (lf 16040911023)) (lf 3441023))))) (node (node (node (node (node (lf 548899) (lf 100064618266629) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 9298167931624653324364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 7674566188674247294990) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 7010609521500759752752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96216999387275) (lf 16912539772) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 1022439171270885398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 1153009475603660822) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577650871) (lf 1153040265016705092) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612431) (lf 8855464070661142249516) (lf 6375612431) (lf 6375612431)) (node (lf 4228341807) (lf 1022435875017654328) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490649) (lf 7674584209669826576410) (lf 141302345490649) (lf 141302345490649)) (lf 3211529)) (node (node (lf 3825541159) (lf 139650191573046) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 7231844329804901122060) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 7674692299359418548256) (lf 893027) (lf 893027)) (lf 3490125))) (node (node (node (lf 581639) (lf 1008901983103090734) (lf 581639) (lf 581639)) (node (lf 7010555477762724118670) (lf 9372081016405773746266) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 8560081961807954444302) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 8191291214212866113584) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805715087) (lf 1035947770123173978) (lf 10805715087) (lf 10805715087)) (node (lf 135802505322647) (lf 1022413883174158368) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 7231916392896497319958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056315)) (node (node (lf 6509830169) (lf 139649654702126) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 1022431477776384068) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 7231970438291049119770) (lf 1876195) (lf 1876195)) (lf 3211553)) (node (node (lf 15637815465) (lf 138550948364346) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 1153018271025725452) (lf 1663115) (lf 1663115)) (node (lf 2056431) (lf 1153029267484344352) (lf 2056431) (lf 2056431)) (lf 3277149))) (node (node (node (lf 1646737) (lf 12214919222) (lf 1646737) (lf 1646737)) (node (lf 132503030849681) (lf 1044959917515800588) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728709) (lf 7305793436785970806798) (lf 1728709) (lf 1728709)) (node (lf 811059) (lf 8560226100085774745656) (lf 811059) (lf 811059))) (node (node (lf 117659959222406) (lf 95669054717996) (lf 117659959222406) (lf 117659959222406)) (node (lf 1531963) (lf 1022420480512458788) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 7674701301061115166742) (lf 69825498701915) (lf 69825498701915)) (lf 139105000063164)) (node (node (lf 55528894341157) (lf 1008908577555300404) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 140752723837016) (lf 13758931139) (lf 13758931139)) (node (lf 1062975421309026468) (lf 7010501426313609642016) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244337)) (node (node (lf 12550758563) (lf 126458199326806) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 8560181039900245147660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 6936804524210208047140) (lf 8389501005) (lf 8389501005)) (lf 3309929))) (node (node (node (lf 7453250302387237781643) (lf 14362402902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266796662946) (lf 1044959917650018318) (lf 102266796662946) (lf 102266796662946)) (node (lf 135804653084887) (lf 7010456384819777716246) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 1153043563014766652) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269901) (lf 125355869110316) (lf 1269901) (lf 1269901)) (node (lf 9224227824150619963546) (lf 1022435873809694758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587355) (lf 1153049058022850582) (lf 17114587355) (lf 17114587355)) (lf 141304359002353)) (node (node (lf 88859811120682653817520134) (lf 1080981565829988404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 6493929530858903093260) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227529) (lf 7305703374689027883040) (lf 62129454227529) (lf 62129454227529)) (lf 3440955)) (node (node (lf 103915460059301) (lf 131956697071716) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845511) (lf 8559964868217642598414) (lf 16040845511) (lf 16040845511)) (node (lf 8523751535) (lf 8560081975002093977638) (lf 8523751535) (lf 8523751535)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 11543085063) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 8412697199984778100822) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461164236816) (lf 6789140487533087719438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 8560136023695180660784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 981896878013235276) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1022407285701640218) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346862616) (lf 7231862349700968775702) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16577798361) (lf 1153049061244076102) (lf 16577798361) (lf 16577798361))) (node (node (lf 6375563287) (lf 1135002771930906670) (lf 6375563287) (lf 6375563287)) (node (lf 69823216672815) (lf 1022424880169648188) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490593) (lf 6789194537325686030362) (lf 141302345490593) (lf 141302345490593)) (lf 3326217)) (node (node (lf 7046766629) (lf 8486466144289054965814) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 8191075021639542636556) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 1153024869437767712) (lf 909387) (lf 909387)) (lf 3342673))) (node (node (node (lf 1630343) (lf 1135002772669693998) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 1022399588180606988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 8560117990604973473806) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 1153040263674527792) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456909) (lf 1026943867054456839) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1130507970812559392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1153018271696814102) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1007675)) (node (node (lf 15033704592) (lf 9298140893534214635566) (lf 15033704592) (lf 15033704592)) (node (lf 13356277955) (lf 1022431477910601798) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1153024869035114522) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 3154485291) (lf 9372026955618059157562) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 8560117989505461846028) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 7969930276531855818784) (lf 1859755) (lf 1859755)) (lf 3490145))) (node (node (node (lf 1006739467) (lf 12482723845) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026328744) (lf 1022401787338113038) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775721031) (lf 1153029266276384782) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 8191210156016643063868) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 11543150636) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 1022435873675477028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523620447) (lf 1153025968278323222) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902398014)) (node (node (lf 95119098552483) (lf 14630469684) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369609413) (lf 140753059471464) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563297027211302) (lf 8560027928508030550048) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424565)) (node (node (lf 33538393350181) (lf 123159932829786) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415751) (lf 8191327223218675843084) (lf 14027415751) (lf 14027415751)) (node (lf 16980517101) (lf 7010609514903689986084) (lf 16980517101) (lf 16980517101)) (lf 3375473))) (node (node (node (lf 9887797105876965343236) (lf 15033171973) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524332597) (lf 140754333843470) (lf 64325524332597) (lf 64325524332597)) (node (lf 122609976631447) (lf 1153006177068728342) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 1153030369009254462) (lf 7986798679) (lf 7986798679))) (node (node (lf 1548449) (lf 139649520484396) (lf 1548449) (lf 1548449)) (node (lf 33539064504365) (lf 1022418282294476848) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338137) (lf 6789122479731647971354) (lf 6510338137) (lf 6510338137)) (lf 17249050865)) (node (node (lf 127005875314855) (lf 1035951066443415604) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 7305586270103599759372) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 8560081971703559094304) (lf 132506789404901) (lf 132506789404901)) (lf 3350935)) (node (node (lf 130304007577765) (lf 138553901154406) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159878) (lf 7010456380421731205134) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735087) (lf 1153022670817132582) (lf 8523735087) (lf 8523735087)) (lf 3416479)))) (node (node (node (node (lf 106663500660870) (lf 1080958477629521964) (lf 106663500660870) (lf 106663500660870)) (node (lf 105015240155307) (lf 9371954913417183887446) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101206729) (lf 7674593210272011567118) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363537) (lf 7305793455477668479024) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435957263) (lf 1080976069815566412) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 1022431474957811738) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 8191093041535610290198) (lf 14564384969) (lf 14564384969)) (node (lf 17248886969) (lf 1153043564893814872) (lf 17248886969) (lf 17248886969))) (node (node (lf 4228046863) (lf 9297996778346138517550) (lf 4228046863) (lf 4228046863)) (node (lf 140200551866551) (lf 1044959920737026108) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345375905) (lf 7674638252865355120666) (lf 141302345375905) (lf 141302345375905)) (lf 3260685)) (node (node (lf 11342766245) (lf 9298167919530025418806) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 7231862344203410636812) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 7969849211738563002400) (lf 614443) (lf 614443)) (lf 3227993))) (node (node (node (lf 335897) (lf 1105972) (lf 335897) (lf 335897)) (node (lf 62125695672337) (lf 1022408384273760268) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761491) (lf 8560136005003482988558) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 7674692312553558081592) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14027202705) (lf 1135030260460388448) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1022435873407041568) (lf 1515577) (lf 1515577)) (node (lf 6510305357) (lf 8191183113528157863958) (lf 6510305357) (lf 6510305357)) (lf 2056379)) (node (node (lf 11476967587) (lf 9298194936729743179822) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 140752723689542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 8560172040397571784730) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227943)) (node (node (lf 3959775243) (lf 125358016593996) (lf 3959775243) (lf 3959775243)) (node (lf 5167947789) (lf 7674701295563557027852) (lf 5167947789) (lf 5167947789)) (node (lf 9224444023323630321834) (lf 8191327234213792120864) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613))) (node (node (node (lf 10403029131) (lf 1026922978682372154) (lf 10403029131) (lf 10403029131)) (node (lf 1080961228892078224) (lf 1022413881966198798) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 1153040261392826382) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 1153029269363392572) (lf 2056403) (lf 2056403))) (node (node (lf 6107389979) (lf 102266124582956) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559987) (lf 1022413883576811558) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523604055) (lf 8560172038198548529174) (lf 8523604055) (lf 8523604055)) (lf 141304358887615)) (node (node (lf 1026915284316102818) (lf 16107044916) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027664485213765386246) (lf 6493893502061884063756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266394310) (lf 7010510433512864399392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522871)) (node (node (lf 90671650296583557193433100) (lf 138553095848026) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040730823) (lf 6124994650483552600078) (lf 16040730823) (lf 16040730823)) (node (lf 15906676941) (lf 1153025969217847332) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 11610988683) (lf 15301640199) (lf 11610988683) (lf 11610988683)) (node (lf 11363716799950764785700) (lf 1022408384944848918) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 6789122477532624715798) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 1153040264614051902) (lf 2023655) (lf 2023655))) (node (node (lf 2214813719) (lf 8043744281021662281772) (lf 2214813719) (lf 2214813719)) (node (lf 12685107373) (lf 1022431476434206768) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 7674566195271317061658) (lf 53332690018337) (lf 53332690018337)) (lf 1157564759124345056)) (node (node (lf 6715398561535624495238) (lf 102266795671606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 5903651734897633214476) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 7231952427191074488352) (lf 15638257833) (lf 15638257833)) (lf 3227973)) (node (node (lf 103915460010125) (lf 139654889193596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065127054) (lf 1153006176531857422) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194287) (lf 8191210143922015158310) (lf 16175194287) (lf 16175194287)) (lf 3359103)))) (node (node (node (node (lf 1105927) (lf 819750798753185838) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 9298167939321234718810) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 7010555459613533536270) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 1153029268558086192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288604689) (lf 1080981567373705302) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 738678306463055904) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1153012774138593302) (lf 1794139) (lf 1794139)) (lf 140753999036600)) (node (node (lf 10551960982613844508694) (lf 123156980039726) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1144019321196298414) (lf 1022424880303865918) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1153045214564843680) (lf 7231952423892539605018) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211535)) (node (node (lf 11879653541) (lf 123157785346106) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 7231916387398939181068) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 7305793446681575456800) (lf 2056429) (lf 2056429)) (lf 3490139))) (node (node (node (lf 1187975) (lf 125351036878855) (lf 1187975) (lf 1187975)) (node (lf 97318524526761) (lf 1022425976460066828) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 7969849201842958352398) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 7674728341350577111096) (lf 958515) (lf 958515))) (node (node (lf 5838921751) (lf 1135033558995271782) (lf 5838921751) (lf 5838921751)) (node (lf 1405154423445192728) (lf 140754333990944) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 191321466421324) (lf 7674692293861860409366) (lf 191321466421324) (lf 191321466421324)) (lf 141304224653501)) (node (node (lf 12013887651) (lf 1135007169977434164) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 140752723771472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 6125057710773940551712) (lf 128108474179749) (lf 128108474179749)) (lf 3457325)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 8191237151226128269324) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 6789194542823244169252) (lf 7584194637) (lf 7584194637)) (lf 3359079))) (node (node (node (lf 11476787339) (lf 13690830853) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 1022425976594284558) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 5903651740395191353366) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 8560226102284798001212) (lf 1728691) (lf 1728691))) (node (node (lf 119859250946186) (lf 112161729380396) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911276699) (lf 1022421580158320678) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 1153035863883120662) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106302)) (node (node (lf 1368103) (lf 1008918473160097844) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 8190993956846249820172) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 6789194540624220913696) (lf 1908841) (lf 1908841)) (lf 3277113)) (node (node (lf 90673421238059478307602444) (lf 131956428636256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040730767) (lf 7010438366023221690382) (lf 16040730767) (lf 16040730767)) (node (lf 15906480301) (lf 8191327236412815376420) (lf 15906480301) (lf 15906480301)) (lf 3473779))) (node (node (node (lf 13758734477) (lf 16107044869) (lf 13758734477) (lf 13758734477)) (node (lf 34638441930775) (lf 1022424877619511318) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 7305631311597431685142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 8560181070686570725444) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214780943) (lf 8265123224305089069100) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 140754334122032) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 6493992588950267789338) (lf 6510223393) (lf 6510223393)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159881) (lf 6493974566855176880140) (lf 7047159881) (lf 7047159881)) (node (lf 16175145161) (lf 8560118000500578123808) (lf 16175145161) (lf 16175145161)) (lf 3162439)) (node (node (lf 8707709976289488486564) (lf 8412697194487219961932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 6789122473134578204686) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089199) (lf 1153040263003439142) (lf 2089199) (lf 2089199)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p26731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c32a864d1dc215640d2804b005e1adc428887d094a090c40882f305fa2b72252c6b3111a19a42f586b510da1adc42886a710460c240d9883705e2097416687690ece1db43eb87e50ee21f2c3ee88030b32192c25286d28e5f3eb432a864d0b4e1adc3978b410af218c4317869f034a02dc0258ee1005e1564443885110fa2b74178883695bb2c6456e854916212d067d685a71f3e2d040d285810c613eb632685a70afe18bc7d5c38f0d392d063978b409f5302d40254f9f8e5e193434f85810afe2d0658e8b410d6e26825a0c9e90b660bcc43c88e70096092c452c07b04051cbe5a0864d0e5e1a7c2bf85810d423e7c4f48abf114a16c42d3863501663eb25a0c64d0e5e1a7c3508f9f13d2169c7d4863516823eaa7d6c04b1dda00a41f94fab8c9a1a8434f85810afe1adc24c88b10096092c17e4b4189fe2d027d4c57f0b02229635a8499114a12e420f8fa8914b229450e8427097a27fa452c8a500953ea6458804a949700f40a587c59dd21c1a397c72f0d3615fc0d48f9f0f8a292a7d3c48f0e1700f438587989497169c31a86570b661adc22582fd01e608040ac8015001a0d44213804a8f8b03cc7cf872f0c562d042d88a4b07921f127d0cfa10e113e961bd80d10a02123c2078fa38f2e3e863f1878a95ab092c02547c5876a26da397c64d0b4e1814318862f0d3a069405b838f16a23e840e681f103d6292c56a8019031e3e8c2b687c50fd21cbc0a581331dc22bb27d1c373167200bc0254fa18d6e0bf27cfc6550b4e1adc2bc86310a8607ac17e4f9d8156012a7cdc1b105e60b427ccc2431f2f17dc1164f958196034c22d46c78d621b1a7c4c2d11f12129a7c9c0c505693e4635a85ff074a1b8c32884ac9f1f3ddc25985b708823e360df81bb002d3e2e199832f08953aa617b8ea89e671acc3008f329f131db43b887a09f0f1acc33e85f90dbd3e1635783050f5d0a2633982888d831ac43604f83816604ba3c8c7e50f213e0621c84ac9e57179c268866b1e553dfe05b804a9e131dc43b647c38fae1f0a3fbc6af060a3c22366c7f70ec61aac366864505993df676787ea9ef7183c11982289ef319a42f586ca9eef16b432d84b2851302fc1444f7584ca3dce2258f71868e005a7b7c3a30b6d3db620983f29ed70e6c1e14f69871a012a7b3c39f087212ca7b2c6b71d3e0ba475082651e4d3d8e385803c9d3f1adc2da81c703923a7a3aec7e30eb91d863d487609e9b12447a64f618ba218ba7afc5e70d953d763e585989eb717cc36e4f598ba60e9479f4f578cfe1b723f6c6b70fda12ba7aac6b701ba12c425785b50fdb197c17546ff8dfe1fb2381c7030fd61af27a9c1c30b6d3d4635b81c306321804371865305d53d3e1a783c29e7b3cf43c84f4d886e11f27a4c5df1e913d2e0de82f71e9301fc10146d18d561b427a3c3671d391ebe33686ce8e031c043d74f458bce3b727a1c43b002d094e0d3824c849f094c022824e890302fc1868161193511ee240865108f53d062f786ab0cda0c3c3664f3f8bea16da79ec7e50ff93cee1d383a3002d3ce635586690bd61b322a7c5250a9d3cde29485fb06ce1a0c2ae4f3587363c7a799c3190dbd3cc618d86de9e5f06740cb85429e5b14a429681789e571f24365479f8e021e7a78ec6b71e393ca63f7879a9e4f0eac1d480169e4b0e841ce80169d973b2c3cd433580ca0cd400b47c18f821ff2791c52b0a5a005a3c2c7d70f093c8675187ce9e3f177c7794f1d85f21b1a78dc5e71e331aac3664f178a4e17542a14f15827a09840bf4f138a4e17647794f119e0e1fda3e0c7e50f813c3e1028f0d815e0952785c07f04093c2612f82cc8d971aac3654f078ff21faa3a1c7d70e853c1615f803d0ebe1c2e3e6870a9e07065c09a81589e030a4c1624eff805a066410d81769dfb1fa43934efb81861a1c0624e9d8d0a3a72233c6530cbe11e222fc45f08ce198277ccef91abe06546b74ef98322064c6bf4ef7826a055a77ac5270a560d426d4cef51b4a0dd46d94d9f9b3e0dbc1b68da09b3f36a41ba8d9e9b573bdc6d5836d1b493bde1b983791b3d3bd61be83791b413bce35b81bd0b6d12ae25585b69de306e42ef8eef873e16da776c02f070e012a775c1f104ad3ba63f4872e9dcf065c016813502f53b9605780b11ad13b8e10d817c9dc300b40cd804a82fb00b40cc817c8eff1f9c3bf44218842012a76fc6b10baa1b0a76ec6ab0cda0c443694edb8722012a2c3c5870b163b6632582cd1daf1f743f287669dab126428e4ed388723aee35a84db1d753b4630183f89d9f1fe43b14ecd8d56097c33682d51d6a1b32765c6ff0ff53b2635583090bde06cc3688eb505a13ab629186670b8a3ab2763c5270a813b1634386609d871ad41cf84b29d4b1ad47524ec18d62176c3634ebf81ae0b523d5cea30f553af635a843d09c63aee1d284ac9d731ad421e84e3074a12d275bc527069e151a758c6650b920bd435e4eab8d563ada3b2c6ab1d621c0c3f58eab0eca1bfc3fd8eb78d9e1b4431d85850d793aae167863f1d553ad63fd8eb38fde1d92758c6ab0ec61fdc16786450d9d3abe12e82cc9d5b051c29c4eab85a2162c35e4ea9837a0b9a753c26106493a961d2843d09691f262cc87fb0fde1f22751c7f90fed3a86259865f05d13a7e2598441002d3a7629485fd02ea157274dc6810dc5) (ReplayFast.packedGroup 6 0x17543604fb3874a12b27d6c5ff1ead3e962ed86c09f3717fc27086dc9f2730340808be89f1f067c0ae4f89834e160a7aec7070e9608f2798c1b305a93cae33a8f0b8bfe1b721f8c5a907e137fe6ff85491d153bae19783689d9b033c7824ebf8cce3f1a757c0191f593a8635a8f8e957f1abc7c447f98d563caa030c02900c11fbe2938fea8b133f547c945878b12161a3f4c0a11f491f9e35b8ea08fcb1abc75f47e3860a3b323f0c6ab1ffd1536292854c8fbf1aac7f647d98d6a3f823ebc6b31e611f5635b8fb28f9b1abc75747c78a4a2afa3c9c02d0f251efe3578f9a8f6f177c78547af8d561eba3dac0af1dd514ce29185328a9714942a5414b8036052a0a6c01b0299052600d8148867f007419f433d803a0cf21a0c01d068101c600c807080e70064039406d803201b2037c01900dd01d600c80748183008c0604085804202120b2c02502c9059e012816682c700940b14343803a0d0a0b4c02502d10d66013835886af009c1ab46cf8d561b3a3d8c7ef0f691c363fc870c8f1b1fe43df40098f9a00223bcc7cd0ef11ce63e687388e631f3439847178f9a1c5a3a4c7cd0e911dde3e6878c8df71f8c37d47718fc61dda39bc7e30e6d1d5e3b887568ea71dc43a947418ee21d023c3c7b10f0d1c963d887248f531f5c7ae47a38fae1f523a7c7e50e9d1df63f287b68edf1dbc3be478f8ede1e3a3cdc7a90f8d1d2e3d4874a8e771ea439d47338f521cca3bac7e90f451db63f487748df31f9c37c47358fce1cd2325c7e10c951c3e3ef864a8e1b1f64325403d8e1e00f2383c70d00791c16383803c8dfb1c1401e40098dfa002237dc6fb001119263b6877110061b4a168c4d50616035c16786490d560b442cb86450b221b4c3fd87ef0f36129a166c6af05990b5635782d4859f1abc16742d38d5e0b4a369c6ab0da5129e35684a68a6b148c29a45378a4614da29cc5230a713e863598fa09fc7104c7f14fd18ba23f427a5c5df1e95129635884a49d531adc7544f9983723e627adc6b31eb53e462738f909eaf1acc7ab4efb80563bea78ac02d1e293cbe2938f2e9def065c77b4ee5815a3b920bbc02d02ed05e6016817882f700b40bd417f805a05fa1b4c02f06d11b8635986e08dbf1acc36f46dd8d661b72371c6b30dc53a6e3598e9a89631ad425844af8d6a12ba175c6b705d512d635a84b4895b1ad425644b38d6a12ca7c0c6b51f011b1635886c4828314b40a043378a560cda2aec5290ab9031601580c4818f00ac063408d80520232061c02b0185150e29385428a8b149c2a2455b8a52156a2acc5290ab1155e294855685c71adc17142e58d6e0b92173c6b705cd0ba635b82e89d631aa475845478a4e151a361c6b10d853fbe3548fee9ecf1ad47b345418b9a15027bbc6b51eed3cb60168f2c9737074c0e78b9a9fff0c4c26b8fec8df31be40044061811a017c03085b69ffb27cc492823511d90cce1b4852b066619827fdc5af0392071c330843f887e005a7fcc5af0b5a019c791454d8bd615327fbc64f0d393fd6014802d04552ce6294817516713fce2e2814703b13fc626784d5143d3fbe35686ab144d3fb62f686690da53fae29685af02b208027f4c6790d413f9e33c84930d413f9624e804a9fc717d41cd83f49fc310e43304fdf8cf63f767ea82ad1fb70b0c0254fd98cf61604161869e9faf010400681589fab00ac01682b49fa7301463e810b19e93f462fa84130c693f3e24d869c9f9b17d42bf84190c5d1c0e35487029f973a8c3d946718a4a17b43388fca9f93170c33181b306123f227e5c1610a993f262f786cd8d521b327e3c5230f661d3429a82730abe0adc34f4fc58cc6170c35ec6a90d793f0e2948b389f4319d47d04f338cea3cca39fc7d70e7d3f06284812e9d5f06cc7574b398ae619dc59c4f078ae617c431846cd8d7a3c1c3664fbf9ca214c4724476389a21b2a381c7030ec5118623086609f7b099c3304fbb84e61ee63dc87d70ea11cf60ec87b70fca1cf27dcc5ab0c693ec61bd8fb09daf3b5c3254fb7828e2b1a7dac18315d13ec67d8803c9f67086410f82ea9f5b00f47d880749f4317cc36f4b398be215622a0c5270af21502576c7d70f712b761888976957f17ac2a547098f1a1f3439546a78fc61c2401e45b39f4200f2252cfad094a16042d385b30c6a2b743538abf15da012a3e2c03d0f8a0522585c7b70fca1fc2576c0a9048e29bc35986b7020a0c8c5914793843605e2390c7930fce1c823edc7ef0fb6192a2d9c4a51f5a107c2d94a8b9516235c17888ce95170bcc17a89408b672c2c315858100962d2457f86570c9a16cc2d3802b005200b40178a8b14de2bb41158b3908fe08342298824941312ec5044fb18e5e1c1a3cbc7970fc63ebe394812a9617107c34d862b0b022c2a77ec4bb09722242585c04b0b4e00a42d9802d045600ac326865905622c2c57f8a8b14de2bb4140881f841a207a389cefd0e250d561aa8f049f3f10ac025493f84ba097c49f47558fca1d525a8c6670fbb1f943ee864a96831f8c3cb471d8fce1c7258cc32104512c464d3830513092b762d885a70b311f2e3c4872f8fd21c4a353c0b300951666014802f07e512963978fad0caa19342d386310c5e1a7c0d280b7094a012c770802f0ab2166445f44a58cc6170c05b864d0d3e148c252459996a22bb42a48b38894b)) (q (ReplayFast.packedGroup 6 0x1c2c24442a9804e00946298c1b055215442a985550d3a1a7c23690e09fd704f413342a9804a306c0158feb05520a8414b8fe7004e314c537901b066544f67819139227717647634feb804a306c0138c5314de29ac7f5817b027a11c40634feb804e314c7f58c5708da031a7f5c0251836066c0ce8fea8ef31de43cc447188e211dc3304877833605ea1ebcefb07ae030a41ac835101e051c43b5139826a055289bc1591e06068c2ac513584ca071c17151338aba409c2ab51318a8e068c763512f8bbe0812896c0af016e0f1a895c68d0cc11896312861b0b6d44a61cf84b0a24f10c425351258cda3c62891c1a102b944367e18f072242066488651218be215cc317511f8cf60aba31cd0390d9518de31c859b0c6d44761da8502a237197c2548e9f05d51c3612d86730e1905960c78164a23310f423c511786ce1a0c23c47638cd61d8a7d7c6a71f5d445633d907ca227176410151118abe183283ec6b720f9443e78488031e31136626c8ea48e8b026c11c806d0e5e1d12886c0b70499442e78c85910599442613082e2a20f1df429a470f8f521c3a882c1a302b9440e2b886a288b718fc31d863d0eaa1e44143845b056e121435051018bce16fc1ff860ca1ff06c416650fd898e3de287dc55f0466183a87cc34f0a8143de09a8176a083197c86b904105d11f4619c83ca8f631ec43e850f5816a04ba879c5d707860f2c76380b10afa15ec02550f18ac214ca877c6510d4543b633282f10d7943ae06e8f66a1d310f476150e78b02012a872c42d01560fe2871c68f0cc1438634d86930ab20a5c06350df8736180c83550dd838205c42fe8228a1b7432437e50d988da03121e6c9350b050f161e685a10789435e13281c705d14356399877aa1a70544868c5d90a85433e050878b08114336000806ea1970a142a48166a1931cd40b1820901193da60538f688f2f0e44216861f8c3e184c2db43f7807600dc019879709110fc61f883f6949717e43714165804a006c0998a4b02ca1cd439686fd0ace052a863c33d218b1dbc38d4fab87223eaa74cc0b7085937fe6ff8e98a187364421650c1873e3e02835c5df20d5292e00d85650ac2292a85fc04904a942de34285fd02ea1562856c5a10b6a07fa6c8c3bb078216da159c18d0036008c0658f6285570acc32982aa9aaf19dc3304d47888619825c2c39b07912abe05290ac8e3f07340aa43cf82720562038c0711b360de41e78d908a770a6c147866087af0a84330407180e242dc6cb43cf80e211246cb407180e20dc46c9837b1b2a31ec1ea83d91b320464601407186e2364c01783771b220dec6ca837f1b3600d41ec8c03079e0eb41df8415170a3da4027819d0346069c6ab8d471ac608340e890b90e3e01c21e7c37b1b2a0dc46c983771b220dac85f83d918060f5c775847708e20f3c19783d51b3200bc1bf8d9b155a2abc1a8853b0cc216dc09f801700c6044c67950bf86e2364c1bf8d9b06ee364401790bf0aee3da285fc37b1b2a0dc46c9837f1b360ddc6c8832f06d610542b88350a17b0a0409981668e3f1cbc38f50bb93c626fc25e89f6a173013c04250b78d2a3672323c65d0c9e0ac2320c6410c8e42d678c90b39d6a0b32858c19f02b142be545895911da0bbc4d350ad80aa0202855c39b1e7942a632282cca14f028404b8bfca14b0dec59e50458036060c82250a396622b9c2a48b448adb1c1c3cd856c9dd70e0477550a18266052284fc1ed02ad427610f80a90499426e35b82611d8942660de82e6a11b098484650978bf605cc2ae50958bde1b4a849c10b1805424613082aea11f098418b82e4a11b0c54845c1c305d51c867b19086891b1c84246508981aa0ba2843c79909193fee7fd82e2a10b027420787cb00e1420e0de82f705c5420605f8286a0ff0c2c4d2507d84c2198283dc5fb0d060d9c2ab5079828e199c29a47af86221eba83bc59705a941d618986cea0e70c4c837507185e21f32837c5ef0da11f5e34086010fad41b60dc8202a0d706e42db506981ae0b4a483c5c30b92241a833c4990d39419630083190dc50b6e16d86608513058414450639e7616da3abc7570c954186208839b207b17ec81e46e18cea1b8282fc055002d24d633b855c8f8317bc49a46718f8219c282ec6830ab126be18189aea0b7072417350598abe156282bc70d0fd541562da8202a0a70d1c225501585ee40520fcc1f90b6d41462ec85469ecb03747b2504f873e3cf2826c5dd20970bec36350498c0616da823c1bd05c541162d9840aa087071c820c1c91e8540fe1cf84ac8ab719dc2ad503d86ce0fba818c67d0bf21b7279ec5df00fe0f22797cf3d08b5156e2b885570ab6166c2fe8f2f206205da81dc439089540e678886bca06f04e40aa5035815608b2819c5e10b6d40c609a8542a05f097417886bd1efa0b3a816c4370895021e0e28087045940ae1a8844aa0531db419f5027833a05da812c33d20471dbc01e50219b7236b42298c86a03f1f6c3fd501d80ba023280dc49b0d41406634e90178352160a80ac1bd05d1404e0d282c4a0231d2c383500f83860b8a806c30b0c920b42805c25d059d40262c1869c84771c1c3a5823aa00f0d3c21b849108954016208900387363d3e2eb8f4ea00310441cd83ee9fff19d436e4fed89321a927f5c4850d493f8612e82d49fab175c1a78ec69f8f) (ReplayFast.packedGroup 6 0x49062fc867d0ab148fe2ff922e8f431abc3ce87a10fba3c242ca82d4a47b01dc07a523b89c245c2917c39b245d3a6e300831b1d3548e62088b84a46f16843194eef8ba23bba91ac0af010148ce6b68ced021e31d26bec1a5049932de602811918f930b66168d7d18ee04645ff4c2d985a32dc0838bdaa463041c5ec522f88220fd2916c31903860b9a258c4af0962197c2da82e8896b194425a508b8632422a8e7d1cf05d148ae2f4860ea45315c4913c6770ab1403e18a900e86cb00bc1b28016a4473bdc1148231033e488a3c6c78d0f9d489605b82568fdb1fb42da84b0a44702a412b52218a8e44c40aa521f8ba618d290ecaed0f4614d40e7860ea1f717f411490fb0ab1486e2e186630a69485e90b855309620eac00b521982e6050290bc441075212b290ac39f00fe10962ef83ca884310942105213837a07fa7bdc5fd216e05d42af8f7aa42306e42e985b6957f135406b86d10d9e16442c78643157d483e20890aaa41b1af478887aea4173ac47889072a4130374903c26105d142c62ef912f2162080a3fac2f5035e08d47588ff30e821fd2902c6a50a2618da81cd0391e313e7e2148f9ea3fb43b47be9070a1ff097417790fea3e709848f950c38162430a873c57f21cd355e2948d569ff71adc7fd4f758cbe3dd23e4c6ab0f9147a62de91fca3170db48c541678312059a8bcc04122f10cce0178332a21f19b4887519386fe47a20b4c18902d1432e04c91928c830624865458d8b1a1902806c4d520191fbe2ce87eea3ff17e48ff51258bce4492247c37f091d3ea60158fa886b30de41ac4f6983523da2901c4cf0f5d47d605791f4a3d7068c8f543eb8cfe0faa850c183214115562ce8554a29b16748a6504b8baa412a8bbc59d22ed425e3429096a173024485c509f833e427a853c0a3214d241e2de89068a9b19a42a647c78cd21f1a3c9c1990f251ed60d287b49f5b02947d652018de23e92379c6f3045d43de0cb90f6855300841544a4b8cfa292a252c59f0949443e182910f0fed47fe33e91328f9314943e48f3880cb019406f4c2d81fe040c61651fda0724492836c24320d947ee17d86c29eb719d47ad45858b0a162c85a51f98d0a15728fbc1a5009547d60cf81ed04ad3bfe0cf81548ef30a4477f448b89f61de2243c4870072122a8f9c315202a0932862c4470cc10cfe01180cd0d4d052e0c485310266052a01dc03b006601d4862833ea3e317d431991ef8b420fd28f6c60307e547ae29f8158a3d3065406986a6a3cf174c319448f81a6123a8f2c01d0ee21a9c001c00306791c4e389812a8e931d243954edb834e3b6a8f1c06500c616da8f0c0b50859477e2fa839b0ba216da3bcc37507621de419e4f5b8dd63d6a8eed0151de6476e06c8f22a3b317441cd8fe323af077c0548060a3ab1944350422f8b9e1b02113c22f0b56089a8e9c571216d47462ea86c6a39f168c36351cd90061b428e5c151028147263f98aed0a71403e130900e8f573d7c3d5850285270a4c06151c78e5e46aa8e2c50d025d470e2988952a383016c1b451bf876a46ee02791ba9d6f175c75b4169842205a28dec3d9090546ee048806ea37300741ba8f62a36f0e1402541698a9205a2103c42706a107f60fe85a3040d46d634886608ef31de42445187a30e0d028d9c155227605628d8c4fd025546be04e83b300dd46b61da91ab80a201ba8d4c67f09d245c28d3c1a9009546968d08c1ca34710e425951a1814e04ba8cfc19b058946762bc85cd0c61466e8c9919a854f0a7c15386609f431bac7d0519b8e4e04aa8ccc295051619828cbc1a31dd9464e397876d2325465621c84aea3270edc19e800500dd46461b78408a31f0edc037518d808a0a2c162433186620d428c5c0270652409202dc5fb0ab1016602c805b0b6d44e60cb913886b30ca42a48358a29f174c8a75189871e1444216435786da0ca41ab833d230f1db43c051718bfe1b8a7d6c60322e10fae274906487c713a47d6422387c60fac2db41df8432088c2db41d783ae162c0ef518588d203120b3c02506e61524383873b02cd460e23780c4a303060c099814c9db702dc76d517f93b615844ee517d80ba3c8a8bbc5af22ed45ee015802d0c8d45e6014803f04620952530c09314c145de102916d040545ae3058ab4a2cf459c595837516793ed68b58fb515a145d614b817aa2e702948b8c055011945be3af82c0a2db149c29690b0a2d7063c0c48ac0a2d3007400d8ac8a2cf0df41bc8b268f8b04cc3e25165813202845205163a2c62bec0c28ae8a2c7064c0c48ad688cb0e1423251618a4e14b45a1474d9d9e1d328afc53115614576013802315013d7604f8f5ca2b713f455451598c9e196c23f83d508f9455e27f8b3ca2ab193c32e85290a5a05ec0bc831b055d454e27f84fd16754546293852d034605628a7c24b0c693bd67d28ef4a29b011405880b70fdd452e8a58aa48f371e6c38344658a5214ac2328368a29715245595149807a1dbc1a15147871202c41df842ca28b149c29480430082160a8a1cac50a622c0a8a0c5270a5222cc4588561116944fe2bf862e9f57193c7d550e187060fe25a1c1a102b109ce333853104e52cce5998b4308a62a1a80dc2430c611c2e0d482c480af015c7914555808a02cc05687ee8aa7036c00b448d858a09ec24680c08553008c1548be88aa3))) (q (q (ReplayFast.packedGroup 6 0x4db62d285ad0cba16748ee536b8d420e4c7c453699642041407d8a6722fa2a729b3c64f0a4e14a40ce86a126cb0e4c2c1416b8b4a16bc0b5822aa3f317ec1b391f8a6c7149c9ae5361871e3e729afc91d046a238a8f7c59b23dd4d7621b909aa6b713fc27e8e92a6b3124c34e4ec5a5263b122c8c3a50b214d5e2ff839b07f13db62fa802f00520e6c7b653558556099a33ec5f90cfa49529a9c5f50b420f443175351870a0e3c1f7534f8ae649629a6c3a51f014d2e34382630cc14d2618590751d6a3cc21ccc399094d4d1e33d87d8a36f00bc8db534587360efc19783f29daf10f476b53438ffa1d3c12e82ef0cce4d060a38276a67f104428c533d819e3eba99dc39b08220fca99cc5ef0d99163e335858ea0b7023480e905a8da710e496b45918bfe0fe216ac4d10862163c83b82d50ff61644369533787060da299ac66b09ae1b4a999c63f0d794cc633486d2a65f194425486dca65b01e41e547038e060b4a859c5390efa1fc47e24f1995da41e2366c6cd1e3218fc8594f199e3218ec366532b8b7a1af2994c1a302ad4c9e13281c705d54c966198d8101fe32ea991ccc501fe30e2990c6690c7148861a49220a4971ad492552d987364b623e2c0250f894c7e21880d7094d1efe17987bf1efa3f1298ec041007e0952836c5d320d94c6e26e8478a5d31744974531986120c3c4bb531785da3f12830c30b05e640e249bc31112f91c26384840c925724ac8308936a62b3d8493a8fd1215602bc1294f119e221b42989c3090da1425e1b3903d212e3cea854c6d10d9e16448544fbf9f7e373a398c7310ebd4c462f386d0a2670d8c89945858cda1612987c5f71ddd4c3601380250a9d4c2e7908f18a6131264350479b8af218da2b5c79b0ad54c1e2f384d70cd61b2a982c3ef26070e141b453018cf21a8a966d1951f0203a496652ff868e485297ec3db0b6d22962e988a4a5f7478c06f52f980ba037a8d3c391234d4bde62d80ff19c94bd62e786ef0d814bce265866b1ebd4bc624c8520a5df0bb476052ed886e124c23e421589d60fba09dc199027608540bb46e38cea1b8a3e2c1830f8911ae23583f0a5d702bc12b52e987364b9e20983c282c305844f852e58bbe06f417b87b700fe0d3c0a88f250795444619290829ec3104c2fa8f60a093070c8244f178f4644423d4c3970f51156678b91390ab14b8e47792e1828e256a96fc2f112b51e7e185879e9ea71adc7a94ef18d6a3bc2777c6b51ddd1fde26e87f68adf17342b7454f8cd2153a939c5d124e548661319218a0f3171483c4f6980523da25a1c13916854b7617c80dd259a1f9a86dc02521b51236066848c9f77171483c81471f754b6e2ee86c69eaf166c7ab44df89be3d5a8fdc5dd23f549b633e926ca5b3104c1f752d789ce3eca96ac5e50c194b4e3b382d2a4cb137493252d183660b32967cf81259b168436352cb86fe1542964c24323cd4b1e1d284b2a58b0cbc1a850779d663ca483b501b8ba617dc80d52c38bea0fca308c3ff0b7e1842960c5e70c1915be2f8856e91e312e425e88f0a57f17d4831525b8c1a496c1dc5077a0ee129a95ec5a907954aee35781b10b821ea291acaaf246a0e9c1fa4abf89ba14623cfc2d11d6a2afa3b5c1b90bee090c114458f9e12200c3b5879f08621344369858f094d4ae6248851ca22f16d411547f7886e124488b458584be0c142c286bd0fee47a20f7c1b9045507860f081ef0b6d418626e9060a56f01e41d083c8a22706f488952b584b20b52940c1bd0499492635a9248a3d3161481c47f78fd6164476787f69e1717d494044b589ce0e9425a8f0a928f179c8f448db91b63ac44a3436586ca1572887c1b1221d43ee0e090faa5670e949084ed78d060d9c06184828b27165c2c98ed70fc91e86181825f01ae1e82958cecb0ec54abe2f38762a4c71a1493152ad84ba09da955c14720f21ee63dc8276a55309740d8814705a61d363a68276a54f0c2c87f50b5861217bc0d990b4a54b3b3c3d952a38d024a6a950c5ab04054a7e2e982028a9f17ac2a7529da01e44d40bc505784ba415c876529b8bfe1b7a94cc30723f94a5e06e9014a52b04e4330529384c6005a373c5cf0dce1b02948c0dd1d711f262f587c8a51f358c65280ff183d4a362f79038a517194c3714a0d89ae2832927c5f5082618ca2c6c6ab0b19442e7bb924f0965192e06e908c8b2b0374894458d8b1a192c3ee8f090ffa442a2c6c5950b194a262138ee0a50f30e40838d8e9ea717dc7a952118bee4842942c38708f54a0e03f80f4a50347647e8527f85f23b0293ec6b30c023d4a93dc4e71d3542fe02390bea4f31acc3008ef0a4ef36e462b80ff19c13c2e2738f0a8adf15bc319524f8882493c2db52758ba2104c5c2527388260e6c1e35271848606e47a450ab882642aa937c2f9201d49b62fc8556a4d7157c83d52698bee0c92933c6570cb6477a932c4110a35498e2fd8556a4c3142c79e525f87f6146a87dc17121f549761be86a6a10319cc840525b8abe0ce476352598cee155a92bc6530d454956016802f0ab9494e2da82008f971f2c204525185ee3d92258c0dd09611e363c6860ea4871494921524f838a070400b524d8b8a14ca925c43d0cc1492630183a50b6d491e5d683b117511ec63d8860ca48b164c3ee52438cde1f7282cc7430f46084c307815f20b1) (ReplayFast.packedGroup 6 0x9d68b382ed13ee149c4f585c3111a453c156827502d616942ce90e70d2e256c13c873d8466092c12388ef124e051c83c81af0e79459e4fb888d0a4e27ac8a782ad02d64584873895b25be092c8b352df855a453c34b888d02d6439c4fb85a50b3a09e631a842b084e09e28a7c2ad04ea149c8b08ad113d6256c0a388ef13ee0ab48a7916102d616bc2ce888d01e6155410089d91f5612e437a89e2a29f09d42d7865d162e453c07382e923b727dc96f89a8a29f09d4156916115a22c5c2d7859d148e08140ea88eea2970bf44fb8a8b162d29c65198aa703a22a8240dc2051036476a527ca71149e03fc54643558b5e16749bf42ad93ee0d54156917b0b5e16748a5820100fe26fc2aa914d897627628a5c95b13ee149c4f5827511de41e43be87f11d610ab61aa917b0b5e149c2ce82ad13d627dc4ad8f23213a2b1c0a388ef21b301dc102509d92b616942d6865d0b3a4b7c17a89a923ba23ba7aecaa1155209b455542ad9eba0bdc0b58f5d06aa0ab27aec2fd1eba1e4c8bd827502d616bc32e914b05d64364126909d015e3fe286cc65b0a4e14ac02481a701e60314523844d24ea0d44595844b076e43641ab8b34a29745ec8ed4f5d81d2423277bca8b13ed2b36022812e892f06340c88ac286ab193c1aa91510d450d561aa917b02d616942ce84970c66126c5664497a2f61694293852d0afe16049948695229e012a1aac16b092e0d54582c51321e9125e32786a30c4e1a821aac16b04ea125c1c7827b0c9e197432a852922a22c2434f862d15f622240c8849306aa0ccc59a47d18322027c11e4497a2a22aea13ac16b0c9e157c13a86a30d3e1bd49c384970fa22c141c7864f0cba149c294852d13e2452c0ab8ef7008a3d728a5c38f0c9e19742938f03229a3d76158846d025e452a582c64f0abe1a8c1c7816b0d3e18b4302865d0a4e14a4296815902b63c0c0c081cd056211b44f8888b1112158c58280cf1eba2bd42a48ad6960b2b642a48b04a5c316bc2ce80f301d2080484682fc8fa3193c2af8275092e05ac34f862d270e1bd44fb85af0b3a4e0433185c326d20bb47e287f315da23bc07992e10b5a167429c87d121754da64ad9167940223ba2b5c3bf06a1125e9c3816b0c9e157c13a869f0dea1a8c8bd85a50b3a18cc3c9849708da2b34224856a959b149c296819f15aa055a2b5c5a50b3a157c0b586330c0a16b4294852d0ad606649b4456ba286157c8b3827b1f0615aa236c5290a5611b41b444978c9e157c13a86a30b4a16740b58633092e03143c9456b832a45a48af80cf26da00949ba8acd159602842a4856aa6eb14c40998b27164a02840b3536d958214c4570536982f24dd48f64fb7a3b60baa156c64f0cba090c12481f11e5a4da41564a0185ea3eda13cc5551401081e293852b0712081c7ed4275911a149c4f589f704f2170c15b895b26da26a496f90ed0fe21d3c331825d04e909e615b93870cc6256c47782f51d621fc43a7814704f14df68ed82e89f5716942ce862f1f5602dc7ed47938c9e1974294852d055e1e4c323515fa2be2a829b9c0ed01c23fe29b4c5af0b3a08041218322a65b0154791449d8a4e14a424e4a09803606347d74a01940212e45044a01944212f45004a298b5a16749964a25945212e451251978346465c4bac39307991556296852b26f912764b9856112e905ae4fa937b1112222c446852713d64e340b5916112b64e3c161849d0d2e1a645688b45028a4e4c9b493951fb645348528554a6d3193c32d937308fe2aec7809368a72b0e049c45393a6f62d142949393166a3bac9c45393939a114c0628a888aab13b4047855515764e460688faea71f256c8b0937b0a4e27ac477814715a21a5c569538d82d627d4293849d0dee41348b0869713d64dec477895b028e2b4224ec16b13ea4dec24e8b4e9697051c477449d8a4e196c29490170d360e34225416b8c9e197424e937702d61a849b382b1271a04bc5a589e295fb2b4c57e81d114912d2e55e84f3230a2d2a9c6c64f26114e2e0ce8f2ca6ef149c2949317808e01142c1416b893a149c98b85290de2157c4fa85ad0b3a27ac4f889e30b7617940b593770efa1f4c30683fb07fe0f0c4df5377a09a23bc293938b13d505ae4fa852713d614a424e9317209a23bc9bb855f22f60e342c18f2302d61f4c3be938ba0f2256a0b5c52913e2179429389eb0b76183c11a8927011605aa98bc527093a1a542af931713ee241c4f588ef0cc64e2419c85330efa1fc4758895aa713196c225531793ee27d424e93770a4e1a5432d85bd13d6112c331855f0b5e149c2ce8529262d4e1629489f0a62f0ce41c685330b061df40d187f1262e07fa850c2bd0e6242829bbc5290a4e12742d285ad034e3e249bb8391070e0fca9bec5531eed4dee293852926f627aa971c927046a23ba1aacafb004e2c2429480cf013e27c41aa89cc893b4e1c9c2937d15a2127497153878a4e27aa9c2c9f50a524dee2b089f0a6df03a40798ff8893b193c2d285ad0cba1954294904d0d3e1a8c9bd86f7093a14449b753838a6227aa9c0c1ff26ff03cc100537d8a5a149c0ad904d0c9e197478182b1018a4dee32793798d3e1a8c24a86f6a6ef02a412a93758c9e197410f821d05594dce327865b0a1e145423c53718a4e14b40f5819f02ad45ae55d916b154d4dbe283833307dd)) (q (ReplayFast.packedGroup 6 0x13ac2328b25055e2b840628a7f0a523c8c5148a770d362cac2a4898b165a0a1436c8b1e9317264c4ca84b7131529de47f84eb160621740628a7f055e2b8414080cb1e4628a447f84eb08ca2c9432785a50a4e14b436f8a7702b22b248b4813309361a540258b2b011e059a53bc64f0b4a1b7c47f8465164a0abc5708529009201147d08695085a2cac0978b270a922ac427f8994855f23fc32785a50b5e14a4296802d0aaa13ac9c482af10ee158c0bf88430d3e3c8c36c808b04590abe062864f0b4a13ac15782910d321b7a157c64f0cba0abc8aa86d9033a1a7a50ec62d1d3125a607b80ff1526295c52e473981960a040b182bf0e721d7a47fcb2914ee2a4c25085ad0cb612b4293859d0a5a25a482686c702b603bc5648ab109e623fa4b4c5ad0b3a29f41e58a3d165229dc54984a10cb612b4293852d1522056c56488ff09e62ac40778b0f03aa23c448148ff943a25a40a388fe952329dc5498a7d165245dc07780fd156129f65948a77152612842d6865b095a03b455884f3139d29de52b8a5d165203840838ab094af00a48be49f18a5214ac99b421d8332087479649738a2e2cb2462c21f2039222e1da807490bb1b64596481b87ba08c2398c02503121c120a4c2bd0e620522323c1a70c52160a0b1c1870502058a24ec9d1028e238a1aac093013e295a156c5af0b3a43620b5c64f26ce1a7a0b0c49d01ee03e4526415782c20bfc0b58927055a055c2d7865d06063edc4d442ad8b4a16bc11dc029005a08c20b5c157061a05820abc157130d05860ab898702c2249c1aa864704762234156852913e2149c4f589f70b86055c421937104660bb40b5864f1f8a1fcc3d1885d13ea18a412282470d46222c22480c3236e4db48a182811035222e0b5815716122ba414080c31511217629489f126f6222a156c85d02ae210c156864f02d6439c34f485d82d6211632785270a524dac34f48438a5214b40cc817a86ab0d544ad474588921a8a24eca73021629421aac64713ee0d54332825b04760bb429389eb13523f1417b87f1093a19563a7827686ab0b1c323823b05fa19540ab85a50b5e14a41aa8ee7163119560b089268c8f08ec176895b0b3a1b04826852704b627ac47786670b8a1bbc4fa937b2555158e294852d033a05ea11dc161270a191c11d8b0c893b256c5a589ea8477055c422865502d62c040ab85270a5214b4011828101962b6c0bd817f044a3b8c0c0819d14b62bc458b8095108625cc24e8563047519560b58b010caa055c294852d0572217456d817f044a3b8c7738a5b15e22b1c0618a7d02162a4402b8a3b03a2013c3a2485d82d62c040ab8281108b030c53e4655805600b432a46478a4e167453b8fd7108a1b1c46282f505e2191c42e4a7794ee41344ad88ef05de0cec4d44a77a13a27da445c5e50c1d206e53b8a890a922a020b0c20902ae14a40b085290a5a055c104817f064a2b7a32aca7d05022b6a0b5c16b1036195424c8ff68cab206c44581570c9e169432e86550a4e1674294852d0a561a644608351058a010491c90850666417c99d508581da49927d5d2e313e93bd658b8ac715e228ec58983b503a2182c842481b82ae206c460c0490589206e460904d11163bd4377881a965f4b7c5974a25a54a2aca460c9f702d616942ce8fab214a230434c862e9183222c7d5838b1182055c43b816b0c9e197432a852914494296293852b11163eac1c583511182055c43b816b0c9e197432a8529214a289637b8493066615545758a24a14b16942ce842723ee1a643184fab82d63fdc460816b11161694293859d0a561bdc7d5838106a2104c31981a50b5a16741e480af00952d165a2837f06fa2cea5a2d0a516893eae7d59384a2970dcc1b88b449f571bdc8b0888b02ae21dc0b585af0a4e167429590a31f560dc497392df0c5a0e241a883ad077e08048a592a501a2009c7da93750a92291c5688afb01364da29bacac115ae28dc04f936983a23aba8a5c15710ee05ac2d7865d01c203bc1748ef72296152456d52e782ae05ac2d2859d07f6404c31952df967a152457252a5954a152455d4faba2c22b2c37b888b02d616942d785270b3a14ac7d58049034a0d443198af5077e080451f81d111dd2306445815710ee05ac29385290a56010c01788c106a22bac7b686f695d72bac5a748778a5214b443b52258b5a16749734b37964a14c45654aeb95d6152459b5167876e3aba7d5c1570589222e8b08fab1115453e0d292249f57196c34c844a9d9b2d3c596853115a5222e0b58527169e2cb49c18ad290374e3c4fa416182c2249a323c5af0cba167417480e7103516660768520867716bc32e937c860316942d6859882c305844c342ad8b4a16bc2ce8247045602ac31a427593520c044c3416b8e16055e13a816b0c9e16942ce86ef111a055c3188fab0d3d055e13a904d11de2234293852d02d61bbc7ec81570b4a16742bf82ad0c6a0cec7ed80b115f90cee2d2859d02d609d437782ad0c6a15fc77a904d11de2224445888d0a4e27ac2968fd902ae09ec3238fa912b6439c0a3808f084e2b245628aa1137e0cec24b8ecc8c8f09d4327855f209a23bc29389eb0cba0abc32382ff27160c544d4895b0e7b41e495290fe855b05ac2af852713d609d482688ef0b8a2234377859d0d860bb44ad873d21cd09e651e83b5164d) (ReplayFast.packedGroup 6 0x49428d811d0dea095c29389070de2130c47e85af0cba14a4331834b14ae230455780f505da0bf497086bd05d61fac17f8ea326221f04368411d80ae049428d84c31fee3de43ff87fb0f861bfc98687ef023a114413c8029010a015c09285270dea241c1a58a57155e03d417686bd0cca254a228c0291f8a0bb419d8a8a823b015c092851b09863fdc7bc87ff0f864c343f780290b3a14b4295811d08a24adc00b44518f16015c7fb86f1024a16bc32e8aaf14ae03d437a82fd05d60a4c228856113e51fbe13c8385005223fc47e8b4500ae454c79180550e8a1fbc10e8fb5165e428c0509390823b1bc408e49018db248ea47fc0490082021247ec5270a5a056215dc027003e0aec52f48f981a2033c58348f787020fca47ac18f1f5d1d1600d801914691c6e07c80568c8f06047968fb48ad702845304451953a03dc54440858a4e16742958084870b00a415dc5270b3a14ac1c0808586a24adc791405784f20aec228838500ae1d1401480a7089203bc076917722c2191c042856b0092095c37a8f828c8f029c28b812e8ad70cec296852b168a005c026856b15162c5458984fb1de915ae2d2859d0c661b1c323811d0ad627ca323c59d0b5a0f243638b17167a2bec52383b503a623d22b5c529091f15844f7411d8a4e27a202bc38508a20aec02b82790b3a15ac07780e11eee03b428b86c726e623fc08e438588a20aec13c83850ad64dcc3139144870b09e42288385071a02121c2c451057609e41c6848f0a4e14ac1a8855f0c9e16b432d85af0b3a14a422785170c4e0f642c183dd03461a5425684790402031452b83850c8e1c6c4e5852711ee283c25c8a1491ef16bc32e8663249a1df43f88fc51d620bb417982e912851c6e47c88f7097223f2323c0ef1d81123e29385290c8d114613c82bb00ae2944293852b091e0e341a880290b5a1674296845120be0f22228c52b0a4e123c2248ab7071a0d441d68529089e189c1ec869702d228cc2c18ab315522a9c2288181004e0dc40698972891f00a4247838901561c6c8fb87448f17193c351471b889e16bc2ce898b040229c455d852907b20e2405585ad0cb6112452b8969151a12cc5548ee1144a2404250871a891f2aec4c58aa1031e006c01485a50b5e1674294852d156a0df42248ab7091e2a9c8b586331326028c3c5833f14e63c8c02a8a71040224244ca819b22e92656293859d0a5628941c092b706a11e2e0518449156e00a43c584fb081e3c8c1da80551465123e014852b0a5a2ad4247809d1329123e4c5821d015200a4296852b091e265682f8a32891f2a940128449156e2aec55a837d1542063c00d89951ec61e6451b8aa909f6123a51bcabb15422a9400d89950266069402583811566059c13d82c4932b112455b80d3155206940258381144a0d2c29483b51371264e32784850d45262e8b087458c9e1d124b9c09b1d5d25a6293852b07120d441d6844f14662adc52b8a8d00a201cc38a8b41091e13bc38dc3dd15710aee02b82bb15791146293852d039a4ca453842bb84f2112413c8ff705763da453542bb8c9e1a82042c5ad0a4e16742958084823b14a4014802d14be299c52a8549132902161a880ed0791015e04182790a4e14b429580850e362acc017838106a20eb402b844f07aa10545198ab92376046408e871514e62ab43ae846d156e0a4c9b780c322ee056c554804b04f63d7406981810575015e293852b07020d44017896900ae114454649698b5a16741e4471b84f21c6c4b4808312e62a04015937292e7042c0708a9492d3113c04180e111ff00bc7fc471b84f2020c2b5408584f21c6c47f80848ad703b42b548ff91fe16b41a985a501060fca47fc5270a560e241a8844f016a167447f487781c221dc51848ffa47204ba43bc0b502261e3e8e28a448e6f0824106938b146d1c462d285ad07e505a629385290e6d021629385290a562ad41c4844f06a228cc1d68019009e024403787150e221c74042820902d24e2c552820d154e1cde3158f8882d32aec0b48449156d0a5e14b887682d30dcc39b802123262aa48b08aa1031e0cfc53980c3052609ec14b8aad02d22a9238dc5ad06a6169404183fb07e515ae2d685270b3a14ac1e4835100864dca287c6050b05114604185a50b5a14a477583f508e60582227c5270a560e242b5438596660e14227845115010e16598845715090abe015805684f34e24157838527120abc47f82790a0f16b42d283f4870b141c596427984f229fc014917d152603dc2878ab084f325a4593802927120abc2768f23009a015451e8279013a01bc38d878f23222c941c2846c92d34e2415788ff8a222cb2287c2af0b5a196c2ce80ed01c212cc1e58a9311fe09e4596850f165212844d948ff92e60abe157938890bb00ac017847e855f124c157481f91ea23c447942af91fe193c32e80c5055e4e2440f82b512d2155442e84ea92d3031453f8029007e297407f812f1561207e0628a7f103e3ddc07089691561207e47f8465164a0abc57080c514fe16942d685af0a4e167429484eb13163f5c0148ac922d229741f9813313261b044ca854916561a6c8a28b030c560a045798ff5103d265645388b3097222fa4c9c03f005223fc2328b25055e2b840628a7f0b4a16bc34c86d90dd61a54581812f22f22cac065828115620d540b3498b91fe)))) (q (q (q (ReplayFast.packedGroup 6 0x28941e589fa86ab0274019835486b30d54327865b0a2614148de8a5086ab2ad428a8b3e855f16b42ce83ca852f013419c9388825304a451f8a2f006628cc02683390cb60384518844b08ca0aba094ca2f006628cc094845708a629145218509006628cc047812e825301341948a2f0252290404b8a2d14ae28c414b82af821e291214bc033146600c4047804d09163f045214129806628cc0948877145904a60198a33145e023c52b8a31021e1e3a019c0990066024c516802922fa00cc04c8093145a459451883dd01fa2912019c03304f215aa019c04d012609e41c18a5f06520d540b48a670a5a149c84f8a530a6200d40478033005604a41c7804b068206643b98a550efe0d62094c2790a5a0d54293909f0126294c1c180330056297c0b48a67006a023c094846d009a0ca4298918706b104a613c852d06aa149c84f809314a60e0c01982af14be01340b48a670a6216bc32e8529083204a414b87b514aa296c17483590a921e044d18ee923020bbc0a5412986aa05a43c540338126297c026835502d2299c298864f0cb6149c5268033071e105c531847f08a604a450a403381260d540b4803314cd11b652a84518332012a019c093149a013429883550066023c293852908a229541ac85490f0622e439d91f7217a2962228c02d108647dc3c94383812609e41c183d5009a0ce432d845108da112a228ca6502062932227c04d06722cdc2a4936c871b19b412f82d482d30e440b443558e360d5413cc0292659081e0c98195031e081c577404d84f21124026438586de3d8a15dc3731ec50ab6293852d22c6427c7da4207a2c22b0a0abc0a91189021e8e38704810b16942d785290a5a066c0bc817b1dc20a4405b903480bb199c955405786f610247d18488809b015c13c85270a5214ac02e838d06a20eb48a8804d089e039c03e88ff010a160c776802b0052007c0168605070a15ac0438b3b159e2cc4573836f2089021e3f48a9701ee2a0a026c05d0a5609e42939151071a0d4402b85ad0b3a0f243a281690e36021c1568af91586034427e804d0ac6055c0c18ad6809b454413c838d0b3a149c29583510b5a0f240b48ac30b5e0804294804d202e081c21188b1107a051c4094157871a05a457c85290ac6030c56b915914f20094775815715e9013613c838d0b3a149c29583510b5a0f240b480570e360eb4296917b002e0134389806e855b021c02b805d04f20e342ce85270a560d442d683c902d21c6c8a883ad0a5a0aec156802b0186005c026806f0e2a1cbc3ae8727040e23e413d849708a1081e1c685270a52081c80b449784f6049409582bf22b5114622882bf160d0ab613c805d071a149c295835122a216742d683c90576021c02b81690e361d141d6852922b20e1477582ad150a2b3c0e880750e321d2c2288b070fa208e430280ff01ee08249bb8a63203a2a62228c697168d0aee0b485270a52060424b818b030a160c562928915810ab68ae82ad03a229d456584fd02ad0ab603a872f0e4e46c2043c05700ba09e41c6859d0a4e14ac1a885ad079205a438d91510e8a14a45218a39146a034427e818b010e45645178eeb004628fc0abc3710239021e13c838d02d228e48a88a350316015c068871b0e8a00ac0438a2d26de1cdc51d81cf02561d2411c408780ae034413c838d02d21c6c1ec8a3f004e0dc47d7405d84f201741c4852b010e00ac29383510c9e030c20a804b02ae0a4c35141578c9e055c0cd86a282af19747ef408784f201741c485270a560d4422785af0a5a055c041808702b63f5c9b790b0810f015c049852904f245647758451070a45742278745010e291c5218a2f147e28d427e8453031e1542043c279089e1d1402b80930a4e14ac1c48351075a1694294852d23761c5435381811f6a191c016817b002e012c05b808701fe125c1488a7a82af14a413c805d22b23bac22780570a4e14b41568a5701d2055c8bb815a855b015c13c844f0a5245647758451055a149c15d81571fae3fe215dc05701320064294827907124564775915d0a4e14ac1a883ad089e14b401480ab002e012c026818105750ab65168a2f14ae0ab238dc09f013228e215dc385057511468a58b3106fe2cd21c2c0d101922a1215dc7050e5e01bc51782ad81ee28c20abc74522ba299c5318a53145a293452f837f01a213f40c78099023b114c2a8405d80ae09e48a98b4511fe23f402e856b055a04745318a530576055a08ec05704f201742d285ad070a03440648a85005604721c2c05704f223fc47e805d0ad62d142d285ad0e360e147da802d02390e1613c88ff11fa0e14010805722a63eba1c2c01b0e8a039c54742ad80ae01743c58a6701fe041454482931641055e068801b11e9047647b808480bb1e2c13c88ff00ae454c092865d0b3a14a40148385010a011c7fb811d1e46015402e92b701ea055c10e82ad13ba1fbc013802515c50ab612b8d7d0dde1f5417e41578b4a149c2ce85290c6626d40ab89dd13be15844ed4157967a0ed4523411d80ae3fdc092864f0a3604744808156823b3fdc3788529023a27bc08e8057024a146c26182790052155447f88fd0b4a16b432e859d0a5211448ee89a31e460ab417689071f8a1fac7518ecf12130c2c85449078a4e14a43cf8a2288a30474293852913ca09e40148085008e23fc02b878b1fee) (ReplayFast.packedGroup 6 0x4bcc44448fd897a12dc441886925ea10e443f85370f663a8c97992d711111e1643788fd110617543c288890dca1b023c2c5d50032006c2f592f523a221fc17692f30ffe1e1439f87a31012217c1ff85bf24b6165c82681dd10192026404834f073643ca47ec86f11fa21a41d28809097a217c4fdc34f21e523f625c886e90b323f44fd84bb10be21ec51f8865200e21d4419885905ea483c4064a3f948a1ff451f8877111129163be8a43200a21d2521c01b003a14e62e18538947f17ac3b14a258cea1a824fdced310d1250e0d082c491fb21ec44188fd0de247ec40648fd8de2006400d92f510fe17043628fc705da21d429b87bd0e8207740d882f9109d14de2dd8536912f135c05f8f2f112d22ee88b91ec912f135c76e485b80360bc49564537803600742b085368f731ee475648598b863f14585801b003a14e6331853890af2664178894a823b033408e47d190ae0edc3e8485797460ec45cf485583a6073c5cc4841976a07446ea48398be649a232cc65904ca06f495f47db8a46199c12d87da905f3c4499541798c0217e40bc482d871e3dfa1c1cf93022e0414643430d804e0e0a144c30d051120a64fd90f68e73061c39c42d58cd60b523e2c01b0f8901762e2805c80c7018c50a48278d6e4122236c31308d92086296934a903b138c76b480b85de202a2c4c3a7128510ce18a8588873310cc1cc459189ce164240cc5bb2439205e2fa91d8902b199c7dd480b8cce4aa23f0c6f524091f7e00e918a8d7700b48bc45638766479438a806f0002001447e4385a3060f5a1c1c0a107090bee37f8eb304ba43b42c582cc83b73c643ff4069805200bc1f884c3145e223451184eb074a0fcc8f685ab0bc617d42fd8069116a20b444f89ed06261f7c3fd8eb30dfe076c46186c725ba0bec42c884121fe205a0edc1db1f8a22ec51284bd112d076e33584bd0d76225c82790eb102e0e0c42c4069911a288c017802907e213ac1d283f30bf616ac8f68a2f00d2076c44e882711661f843fd86ff0ac622dc2de86bd05da16f431d8855253220f22b1d1a301d21b1a0edc029005e28bc44683f1144613ac1d291ed07e6178c03481db09863de43ff8aed0ff6158c75991a301aa0374428830b110e1b1c17682cf1d92097440e4563897a218c2de866907860ce487885628c7703743f34563944a3d9c82780dd102a0e0c42b41db805e00a41f88a2309d60e941f985fb10f901a64468a23005e00a41f884eb074a0fcc2fd85ab23da28bc31d863f00d222cc41581db117e1b1c17690b525ba268a0edc663097a22e4512889480d32234511802f00520fc427583a507e616ac8f68a2f00d2209c0ed88b70cca20f20edc63f0c761b1c17690b525ba2152034c02f00520fc4261888d144613ac1d283f30b5647b4517806903b6199425e883883b718ec7af87fb1d66076c41792dd209a208440e92a71015076e31d863f03b61b1c96e82ed216a21420edc63f0c76468c06a80dd2692216a034c63b005e00a41f884c3111a3d7c3ff87a30e7e288c27583a507e6178c8f68a2f079201a42b1904f105220bc40c85c1035e08d40ed860f0286157c2b08543117920a633191a30986035406e8f4f0c7e18ec414934910ad158e017802907e2288c27583a5145e0f2444683f30bc647b4760904f05da49fc07583230966158c4288811221e211a51ec2ed0f3d28de17c91d0944710dc5114a35805200bc5178a3187361b1c07983c8945f166c2d083f2945b041408b8c8089170614808848a944b0e7c7a74a23805e00ac249867908fd287601f812e943313ec6d84a15838e005a507c04d067248924fdcee70ae6406c89c43ed87da0f942db4625a30614ec061413b8ba23f0c29484a51e0e448409d839b0c49077e054901d0736077a043c019010d0d06194836d06811bf600c80910df9265695184ea932719ec351498b871e28724b9c6e3044a3b424b4c67926b107662e081af046a076232ac2ef04ba051c33386550fe1250e0e2808b00cd242602591f7034e1a7a483c0b71db647dc34f49018b9a15e42a148ff8056012a47ec01d07660dd481248f98b3616ac10248f797fa08446a848f58b7a4a62462c105022e31d243bc67510871bb47cd4813a1fe051c7678ebe8fdf38445d381d51b891fa636f859b0d811f5637886c48fa30ed470c47b584ba42d23c9c2f90f1f173c37786c28f170bc43bfc3090efd1e0e33584cb0c711e062f8934e8eff06cc99c46cd85e61b323aec39507951d2e12d87188e933b3c75184cf12111d163ff87a325811cde2f3860e8e4f179c2de86388b1309847a381750d0a1622139c2731d591c6e1cd83ca8e33148c5a841138226042c64147139812043c5ea465b99e6424c63d46478bbe08022b5c30b04ba0bc48f44563805a00ac32f86510569125e01680290b6a16a4118438187024b12245c20d0471120e493846d8616244a1c1c5c920c10d66222866086ab1a047cd4129806604a407680e7151a09e40b04129852e04a404e835900662ad404d8af706aa3e0a1acc08f06aa04bc094809b012200cc5288aa707ba0f640198169043a289455d8ab3005229cc02683390c9e196c29385291572120c22b8a1922be067c9b043558252026c048809d0066013419c85ad0b3a14a414b835906aa144c4f8850514e629445538ab3157205a410e8457076e)) (q (ReplayFast.packedGroup 6 0x33bc63b8c0982162ffa5facacf07f636a450b801b17ea1c1c6428c7318fa1ccc298918097eb0acc3af82bd17f6042c6754b6b880e25424b7c4ff12a125963af82bc907b2e048df8bfe9077302c8df8b908bcb31c463b826d18f1152e119883d107625c44b2804b0b7a06040cc8f63061a49041be896f0bca19bc2a54ac183022dac56041f183e2093c97582fd0c0206640e1831904612fbe68b80f7195104460888d13022e31825f2cc291a3a042c65741118222042c6524bdd96621c525e8cd71185203fc6574bcd9ae203dc657450189f214047164bc3870631146ce80ff199d2e6e1d991af0ac61c542b48b318ee20d0a562c02117a9024604e809118a92b065628ac091a323445bf4a7596621b6453a4b978196158a510c02914412dce0478b4b0052012a5b5c02d00952d7671483791c312ac65b986d916d5058e09981628eef2ab4558810502022f4a204c777076a102215ec28105792d5e0858ca896a32d4404c80a117452d465bf809d1ad12cce5998bfd01222dfa5a5cb4b16ae2d425a2cb45180d2d5e04e809716a92d465c58091180d2d2e04c80a101262d725a3ccfd181a042c6434b45945a365259ec0ff0206309259dcc5501fe337a1abc45706ad029601480a5009529d60898a74966f2ff463a81191ad92cce04c809316ad2cc65568a74965f2c9c4f0412d825a012a596c4ff1c552cae4eb84b713792c9e5938b29897a12e44d94b27936a2c9625d89ce931f179c960898f26151c6e52d800b01bd16c638d842c8b3f167c2d883c8964312f458fc80d11bd2c66411823510212c5669d8db501ee337a588c5e10ef90ff61fe840513692c3e6618b75076a074c46f4b0d81fe31aa585c1d100e92c1e04a809b16a90476011811c9607239c11a892095f3041c07f8ce295ef03fc0828ccc95eb074447342bb804e0aea579c8e5046a247a577c4b911c5000e00e82c10eb61d7c3b680031ec52b9e112810b18152b8e058842c95c3213c4934adf8b62169c1fa4adb8d661ad4275483380a20ca44194ad789f63a5a567c02500422fea564cac9159e064c0c28dec959f2b246f081891c052b260c381950322379a563cdef030a3812562c189032a354a560cd5d030e35fa55bcd91010128260678a08956b065492e4ab381e62f7244bc66b112d2ac66338cf301fe2fba556caad022203ec0868bd4955b196c07c80f717bd044e389811301ee03f45f24713955a044c3894aad97d6317c08c8cf8954b2a941da83b117852a9674283b717992a765e883b31d0d2a663728a9581de1b12420c3750ac51fbe3f78b9b10812a4e1c4842c952300a455780551e4a0cdc00b46e189c21b82166c2f30362172499982cc951f0c747c347b38cee1eca546cf251e3d0e3606b838c951306e4542c5270bb216da366c1b10d9919c63388f40950719ac26586ce950300a49b04a7f826e055253ecb8703a2352253cc6a920ad29de24c851a822703e40894a7597da33b407f8c60842b180c10a4a718022099a0bdc13d02f5294e1998a5306d11eae1ff87aa931f19b4334866b131d2886054804a942f2fe4638810b19d128362668a0d142e134c5104a6b8a7e4412533c561140929962678a63861643fc530ceb526210676016819d009511ee23d8fe8942704e40ad481384ba0bbc409485590aa284a52fc67906ce0d7480c4a5b883a105c02543f98b42166c014802f07f111ee33c847b14b61a741b39016941b1354506427385de09ca3f2c25f03621f923c6c1d50a62239a2a5c78d0a95297633c92ec942737440e88bb2899b133c26684c91425296e33c92850d3908ee2d1859b0475296600e801b00322e5a52ac5610e79156633b85710ab109ce12e873d21fe157c3b487670d4a2bb43a782b704e5294e00a826694a331b407f8bf48adb14c41bc856c949b04cc39c4a458abe0172507ca0f1e15290e33282f10b0928fe2679310943f031c6674a1183223eba4a2c66108960ce40264911862e3e8247ec56120f123465b380ff16ad22262df83ff25a921fe46882f3128921ee12e871890eb132c2638a1090df2ce458848698996134450f4865839e217e13688ce8f8317ac2f387c090b706ec8e54859834a06840fe481d8032026c7b142fb85e20bea23cc43d09c611e440e484fa63224441828912906746bc1d990c6901b26ec11a891890131bc47e347bd8a4e19823ddc30921291ece2b98f072242495434e87a9871e241a3c3c5eb26611e167f1917324e91df602c8080887f0e4421643a78d0a17ec92a91f906ce41ec0b9819d08f210fc1d3903d07f20e447ce4479a0f647e40ce817306ce1a142fd9255212e11e479d936107f11d4e1cd912d01523bac1f94741846a48aa2cbc6ad0f5114de2bc862e8773216443d886f0ea6219443d83b9110612e429b43b9a5ea21fc1dc88751f8e1b9444485971ef21ffc3d187410abe1df42e0904b10191df696083ff1012217a3a0cebd10d212dc7ea885e8b2f131c29bcebd10d10ee697a887f0032006c00e85bb0a6e1eec3de87870e821df436086c50bba176c176880d10be07741ff859707711df697a887f0a6e1df43e987b31d4615842dd85e50dca183444484f11ef11d4e437878510ea1d4c521853711064bd443f475391fa217c3d987bd1d461d4c51f88830cc612e443490eb109e216c4194a3f8bb64bd4360887f0dca) (ReplayFast.packedGroup 6 0x2bc3598661077602322a5c18d1cbe37f4136872c811b01dc04680ff0a951796136856992aa15844a9454b81ee2fca1ddc1e5015e1144300823f245a02940258231001a152a098d241015e1acc1278601245a0eec65f8b131cbe198458883ad02610eee1368a8b12b104c6011818d019e04c40a682b381ee34d20a6c01b0a620de48a44131841200d4049814d043e0aac529826702620acc298834312a61dec136873b1be239643208e4a85671ce46fd414d949a305a02ac0070dca1a2c34c849b09321a54359860500aa11142248b310a8a0acc5fa814c85672e046bc8d7f1a8635dc4c580b70b6211442ef878d1ae60ab607482b2829b1acc34a868b088a112459885450c0a001c02a849b093205345b18c8518e231f4640898b016e16c422885df07761e3463c414d88921acc34a868b088a2cc452c8545093612643028023019615a41dd80f5055a352c5bd8d4f1a92262c05b85b106f217fc2ef824f04120f040a68bf887831bf438e90b8855b032c30282ad131602dc2d883ad0bbe093c10485e50d7636345c883c11ab91cb614090a08d7714c41bc83430ef61cec0b18b7d0f1a35522f2c0cb170e35646c183c1850204cc0ea826d02910eee35986950d1611142248b310a8a1b9424d84990c0a03a41e083bb1a9515a60168199144220b45b98c071b4236a45c584058d4e013c38a918e8783181415683bb816e0aca156c2ad1b650ace4c585b10bfe168c2ef824f05fa3d4418c881a855b36845c583c50a620edc4db414d82ae0f7437140558d161a6424d84990d2a02bc8fa8ac108a2111422480e701e6052c6408db31a9636842988d791ab604cc6c38145050209b402a90c90e5a05320a5c98b00fe0eec03c83c10bfe093c97580411e461acc330927d0b6e085c09f9354828b33dc0858c06800f0fec372868b0d32126c24984990d2a1acc22284491662151400381450152288422881812482052c1e28a59056610141568cb910762da2156c3750142008c06482ac880b0fec1e28e4117520ed427f8a6714050ace1fd83c5248202842a280cf05661ccc20242b387f60f1401180cf14b20284159414b815211449208a210302151407380f3029615a43988cb88ad303240f880f71a3d052e0548451248228840c080cf029607c4202456384da470a0f8c37501420ec48f281f0880b1cc466b414b819e28840c080a90142008c2f2814a855b1a9c0f8c37509fe0ec4867414b8046033c2018405003609b40a54145800e1acc598854507f607c41e282ad0ac6051435d8cb2828b13fc1d8895f140615a40a28dcc8ac706340ca8c9901fe304a156c3fb078a1514156856319722da4659883b99160ed429884ff1405158e52c80a107f6008c06486bb06ea158c01e8b95175e1dbc298924706851aee07f8c2a855b29641fd83c50142151406786bb055a1cce1ba856316ea2d9429884ff0762280a156cbe116da335c01082ac8e0f040c08080ff16b21b645af46bb80460fec1e280a107fa13fc99e42b389fe0ff47d742ad956a1c548df41f1800e1acc598860501ce02bc0f884510566060415692eb1e1a012c33081e50c0248b400686bb0a970c6c13342b3815e15141598707181e322c6e48021019200742a547078e0e2f6c07c8c628e0f006c228924100460324383854b81420dd42a547078e623902159c0af08a249042a282b30e0e3264398c4ff22fd1c1e01184050142033c2f2c375003a152e27f8fae880b03dc68142b38c0a07c405782b312de09b455980f918c90ace00d8023056609b42018375014213fc504440381ee349a159c023019e052e8b780a10a9610147b140078d662cc42a283fb107602a456084512482001c1e2814b170235fc6a18d77076a14c45018a0b09721b4c4ff414b8a8a2d2c52c83fb078a36a42a2814b0bca0acc2018b630ac631f22f2cb7b1a9202742b1440380460fec1e28da904da0acc383803d0d4e1cec3b787150bca360c07484028bcb158c1d88b7d06862e442b090bc88072e1c8d68cf485670274203840317222e1c2988a0282970fec1e28acf0566101c201895e800f02a41fd8da90a8a03cc0038d7f1a86354c6bb8d730a620ec41a1877b0e6646040a582f513d1001e2f280cb000d17961fd8da9190a179463b400780aa0fec6d485450e621794011883d1a9e352469f801d07620a048bf840721b6001c812483d80aa0fec6d4826d1b1a35546c18281026614c41d890c90ee60d0a398c3fb1b522dac1598c8518e231cc63e801b02661cc42988ee902990ace01182b31a9234fc8dc89648567008c1fd8da900360acc01e875f0ede0af46ae8c451ab120ee3598b31142e20f441d8bf5831a06546a74b31a2da067c94a91b290772b142a2883d169620ea562c023158920f61fd8da9170235fc41e8d431aee0ed438a853116612d2e1fd83c501962d8c6428c7118fa0ed429889b6907729641fd8b4b1b5200f4353876f0e2a20ec5fa8c010ac62dea600cc4517eb2e1c8df8c04959f0fec1e28b63190a31c463e83b50a62258250bc60501ce02bc8fa81f1158211445fa85e5142e30246774a17959e0fec6d480cb1802025c50b801b04da00f46c68d830ede311629883b1068530065fc826d18012fd65fa8c4488a300b42284bf587f636a45b58bf50196321463bcc7118e631f409985310762053486a8342988b))) (q (q (ReplayFast.packedGroup 6 0x380c00c802301920de486581390e09053e30284990936001c00180a508921b9434c8695007a053c8c486d3015605940cb813107aa06641bc8af9184d066670d84f3165d065e067819716ce329c5ec8019219600843824197819e008c0cb801d0e0a432c468419781fe30820b2cb7f1aca31d46b78ac517fa006406583790809053e3e8814f019e05940cb8199003a47948128715000a01bc1418ba283330a0c70c419782ca008c0008b67195232b45cd8ca682cb05945ae4167973e021c68a414f96fe359463a8da9172e35a209cc18f0271052e38a90cc827305e46df4131826238741b68e2082630de41b98e16814b023c2168b50807b05e40cb4003800e1b9434586990936124c24c86950d661814222844901ce03cc00180a50262053c1188ae3075a3f5403f807902ce052c09c809f032607cc0648c8b007a32c20b3cd1f01ee32ca0a7c60b027332e407b8d228263328407b8d0e814b1a5424c849309361a6434586e5000e111422480e701e6000c3598605014a04e409882ad15c6066400e814f06f2059c66e414f813e064406782b3039a01ec03b81fb03d244ec7818fd7039e012c7918c9d029e0094245801717c63eb47b742b3955e44e40e78c6b01f22f8a0e7c0cf004603dc78282811a1906661598cd28263027c0c880cf0a8a04c41d6807f039e06640f9c7df06f24794394812b03e60cac6498c9109e60f5464b432b81ee040c6838d0507aa34220f9c8350299073e0e788651a0603dc64741cf880632f2098cae3039e07cc09841cf997e03dc69441398d66073c09c82ad9faa01fc03c814a8273182c09c83b1050713fc4da41f19426056c2968660839f182c0f8807f0333066443281ce83e306640e7826d12a20ffc4a541cf993203dc68541999a5a03dc661413999ae03dc69b40a58d2a1264249849b0d321a2c3728007088a112407380f30006181409c8179014a1acc53a82790cc20664509807f15c62fba0cccfd522762aba0bcc181227a2b220b2c37506fa3872052c0cf03e2029209cc6050a8a065c0bc81391a3603dc656413982ca065c06786b3014a14c40cc8139075a2b8c0f98e0a8333023c094809312a619841368e0b183a10b454083d900fe06ac09e8a90832f06340ca8dc282f3028406781791b86387427f887100360dd47d741798142033c1be80a5003a0594298813907fe22bc7d74165991203dc67f41398a620534011883f04da328a052cd1501ee329a001c6b30c0a3be400180551af2357c6bf8d77155235cc0588661085a3f5403f8a131a8600f629881cf11cd000e3598605007a029409c80b1085a0eb47ea807f00f23d9c2ff800302973f5c5098f230cc1000e0018d8d10ca353a001c165003a02c4304860702960de40bc8aa118e22a8c54f8d450cc22adc01180cb04b206b48128f0500060cb4195828304de1c3a0bcc379003a21942988c790686008c065902282cb35244328d82829708dc0a54139990233dc086810f1b2a1b646d840a587f6028c3058da91b1a321467d8da50762008c065801d1e0a000c13d828104fe09b46ae8d9b1a9e2b9c87b403d8d66181463a8d6f154e35946b080230196198401e8d691dca10b47ea807f1426158c6a0403d9ade35941bc801d0762029401e87df204a05343b78d67064e35041a18369027214bc2fc9136814b35846b790a7080e02940b28197248245fc7ea8153155d05966b28d6f0a8a3504298826d12d9052e4728aef11d902369af8ffd09722bca02acd5f0c1635fa003c6e50d161a6424d84990d2a1acc302800700aa0594046814b088a11240bc80f5055a262c05b85b108a217fc369859d0b46177c3308199049d0ab665a8e371c8e38fc6e58bad004603240ea8379031e02648b3417981d20ab405b845102f10ab665a8e471c7e372c5d68d21004603241bc818f01320edc043414b89361a2c34c8499015e114422280e7029608c669080f7196905963598449088a2cc2046c055000e1b9434586990936124c24c86950d6618142228449011a05944c580b70b6211442ff86d30b3a168c2ef8661049e05e407a8199833208c418c881b20c908c653880de83330c6c1554179816e0ab20b2ca590a8a033c0b28c93173237646ee802301320de40ca90cb0e0905961e286b30c0a05940cc91550cc205e41188e5f17963a0c13683b7129508c60c683c5019e08c40f9c26d1296256425e895082f3066409e8179005a1acc1dd81e303e6418a1ddc24f05fa178479d927c82cb033c92081650776337472f8bcb03aa152a1ddc18d019e1794118ccbf00462ecc72a80990c8105960c683c5019e181407483bb039a0bdc0f181f302ca334c66e8b71193a0de41db8099004a3aba0b2d24102ca059e07b8d3882cb008c0c680cf0c0a08c404c86bb02ca4c740b341658482059235dc04d0c830edc0a641678d66059c330423181ee2de20b3c1010d66059c36b82310b6d059e1558a5302cd08c618e82631e7505960e686b30412180411f8a2100962dcc118800d02ca0c6c5728fbc87771acc12782fd0bc218047a8908b03860c6432e83ed0461059e0678df5176e39b414081330132059a046c695089215142228055000e1b9434586990936124c24c8605015e039c079845102960234098cc9301ee341a046c0af08a21814098808d19a633742b18cbe811b023407b8a96811b) (ReplayFast.packedGroup 6 0xedc05240138026037a0bcc13d053a099a0b3c04d03fa28e45788afb0f1a2b0a08bcc0b022e32120a7c39b07e5045e08b8d9a829708b479641279d8e15140938a2e827304e471d8cc7050237d209cc139196a09f464e413984fe0a146f5404f8eee013a09ac10d19e104c65f880ff18d102560838bd2810f04f400b407597c628b4663406d8bfe0fd402ac3f107460da2027c65b155a2fac08b8c5e807b0104949402198c203f4655400781ee04040818d30800b00bc1f8400397c6182c5f340018c0a1a5424c849309361a6434586e5000e000c224803d012a015401083c5000a01b403a800106f20db465c8e4301fe0f646174001878a3f541d686b30c0a021c0008cb914f600e46458445009e1982000c01d01920002043c01d16d22ebc01180c9029a40943ef8b95064e04c45d540759faa0eb47208ba9196601d407f813880eb03240118eaf010e074c68f80e91c6901b61e28fd5075a0154067806d00ea1f7c0008379026a052c66c814f07b22f9a0a7caf70db22be20a5c3c501fe052c1ec83dd02063a320a5cfd50d6631441cd83cb0bbe052c6098a131e064904199414b83a2219447288ed186e12e417e90eb11c504d65ba8bc707b21c1a000d1e50e2a04d40378001029d04d63ef8135032e0f645b741358fbe040c38383d907ba2f1203acfd500ea04d40a58cd70aca159c09c89db13ca020c1cd84f30bf20f2c66a85a30bbe1b641168b0282970f1407f8139189a0f641ee8e7f1d12115c27989c282730f142b2856713ca4904781839b0796177c4738b0303a205b45408c10826b0f147ea8bc106e6159c5dd89db09e60f545df4075809a3f5403680cf078a0eb43598075026a04e40e681d1191e284c1ac4139875a3abc4078871110a485425c886a826b033c0118eaf103a3c142e081d10ebe02fc16089cb138a19948e48eb080eb01d45b6406d94b201b41dc407582061c1c1ee8bbe800b0f147ea83ad0c0a025435980051aee2aa45c08d7f088a198401c8d43009f284c1e785df008a16c201cc3790a622f745854005878a3f541d68605012a1acc02780051b560de41cd8c8517220f2c2ef80390eb61cbc8dd83d9181500e601c8fd505820afc140827f1aba01c478186d91a9e43040e8849d11ca12e44764005800a29cc5b184450cc204d43b8871500ea2c2c0e68a1318e104d66428343067a14c4193832918e231fc098cf03238102968f2814b02c9001600e802301961f7c81291e50e0a0c9c00287150eda01bc1a18b91171214c48e08f0316f5013e1d68c7d1b4a013c2b2856707360f2c2ef88e714fa2794036cf032481013e0658023170e006475781cd14fa44e40528f0480431a5434c8007089200f402a860500060254010804e80ab064c0c5819102f23732010c6e50d32124c24c86950c0a008402a837506f20db40369189015604c45f38cd907aa2be2098c0ff18a20f540818c58824f46cc00a8135238101b65e58499088a0edc4de89b509724b5c4d9405580aa335c305837319a633441ec83d517c2041c66a40558c0a01548c480ab01fe31341b98c4707aa040c625405587fa3a0c1b98e7d01fe31241f481031d0100863028055026204e48c480ab0da6065c0b38bdb004201b41db81271369059e0b38861110a12ec435419796a604140838ab0827304e40cb8cb90c1632d20cbc167076e21820b3c0cf02c904e65b8860b16e904c63028023019204c48c480ab02ca1c1a098c0c9004600740b28131175a182c5d740558c0a015409c8cb319ae033c3058cd3231202ac5f0802100d904e600c86050046032409c9189015601b4081810118961b6461d4139826238fc3058e40826303240118faf1e0a02fc4d884bd139501563028b6d1782182c5de9189015603fc5ad404f8c0a000c224803d012a001c34c86951df204c40278da91b560de41ec83d5190a302c08c8dba809f1a5434c8003089200f43028095000e3be4098868b0d6604e402a8a73190a182c6409189008a02ac5ea804f088a19841db918f0e2a1dc41a1852f0a620f3c63840559df218140b380cb00aa35e48c480ab17fe30b408b86d91ae9059e0118165803a1a9c38a83b7231e053e0029024827304c400e860514662e045c88b630c16008c0658b8b1ec64624222875f008a02ac3308b5502162ddc0748b831e0a0b04140826d16fa2dec09e91b2826318145c38c7d1b4a35dc01180cb0c1636848c480ab180a01b46d583d5196e368a052c2811ab101b602780190d4e0f0438a823500d90256047809f0146025404d8b55170e2d8c5c59189075a0f741ec8b8f06ae2e2201ec4490006001c34586990936124c24c86950c0a11140528fd5029e04e41e28fd5075a1acc01e816502ce04c44f8839b0cc20f2c2ef8a13032e0de45d28cad1b8606640748e0f03aa217a0ccc0f71a35065e5cf8ca71c3a37042b388e703aa382407480f71a29059e3598165019e059c00e91e50fbe1c540cb9025000a01bc5d083d911a1065e011800100de2d9a0b3c04d173e329c330802302ce3abc07481cd1c12284c0ea8dc082cb2dfc6b28c751ade2a9c01180cb06f205343308eaf1a820734509414f878a1acc0478129166616c43308a8107a60f7c1ee83d90bbe1b8c9368a13035604f44b9829d02fd02962248003000e1a6424d84990d2a1814052814f02732e746af8e011942)) (q (ReplayFast.packedGroup 6 0x1961e280648747041c0818be883e3025c0518c2882d7321c6de81191819059e04d809d1c5502e605c8b368273158c59940b9967a48c46554013802600047954021804248ca009c13901ce1acc00081390cea059c00991850892111424d83c5055e150c33083dd01c203a436f82df07360f2c2ef85d709ce037c00581f1120e1fbc0cb8a8b11d9004e09c80e70cea04e400086b3088a004c52b86610bfe139c36f82df25f1019655287ef11bd004e22284990d66000409c867502ce181405c80650aca004c36d85e109ce05ac9bb8443066d059e07486c4802701943598675088a1ef409c856505be149c2b886db0936126430281671d32004a0cbd3231b1d059e09c86b30cea11143de8065089202e40b3853d00023f1c074849909ce1fbc47288f111d9004e273801282cf15f481b854680cb000433a869f01721814032824f0fae404a032c13901c202e400086750d3e1acc224844508a2448c2b286db01d21b1430285e10936139c032816b0b5e059c04283a30d4d05ae33082df25f501962738139088a000419b8064817304e40008605032e1a6c20286db0cb602e42ce85af26ee21140b59197040102e60008139032e1814202865b0936111424c8675230a1acc330870f01d21b140fe8e991f06139c20180b88e1f068c1e7465b8db604e422286750d66149c3de85d905be478c32d4197888a112433a86b322761a7c074870f0dbe065c8b0827e832f21640cb82c48e1f21642d288f9079e1982383ca7f0b6d0e2e1c586fd87020cc41f946bb812602645b0435795160d5c4ac46a79d9a2c0a32dc4e701bd190647184b711c9004e00992fb260628ba05ccb3b1b69019633a86b30cc20b7c33a869f1f9e1b6c97c80650026037c1f9801123824c0c3bc80b905222a3a304c0450589159600084058cea4a6a09cc4e102710236302808c827304e400086752536126c202807d00fe01e42ff86b30c0a04bc2b283dd088a03140b090c30cc204fc16e81cb0fae099a2b2c6750272101403e8001025e4a6c17f807f0bfe3e94801856507d245cc1128f330fae157406382fd0c122a2c4f789e9134e256452a88ec8c13363c66285e581ee34ba2b2c139080a01f4000812f018a1092202c13900023e9435986752536112422283c5064e0abc3308415025e101407a416182c2293a2b1c09f160d152e2ef82028a87166c95e4145828a150c07c8b0c8a872fcc07b8be288cb239417a89508273139c24c849b02720004362846501ea0004062860515c6100c58a446582721192298c48b113212dc45544c1896e240a245c891116e12ec451446580021b1424c91a1025e02d4062840318aa34ec0858cde88a311443de40af815e2422228d13b0a8a068481b4283814246e41d887a7098105e64a589b713321cf446f41398cea00043598605050614141ee8443008a11142ff83d107aa4a6c09c86c11f8e167433082f9231a05e44ba869e827319d400086052536111422485ff088600fc02286b326de198416b918d0d3e04e40bc897520a20bf209cc139206d0a0e00080ef0506031458a428388921264062800101de03cc5528283084a0fa46cf8b9319fa369c4198dac82633f4c09880f901ee2f82212cb47084a2fdc07f8c6e88870e3c216442581f203dc5f440a9815224220a2c1451901101616b82fc833b2f3468e40b981720674770869e88072c9c0f443fd9ac6043467643df8736176c1e443c38742019a0cec19d044a02e21ddce0d1ac2040c65143738b3a16b41e143439e4a3dc40f940218042040c07b8d18834f069c510433788ca1c42193c39b08490ace105820f17f509fe2ce85af040907ee78182b083eb07940fa85b683f316742d7820283cf168482a413d8b364a8209cc1e703f1049e2ef83c880730c2c56e40018d32124c1a180010a2a1a540939241227204bc05680a7016a01147c18a99066e07ec3598445089203846ab813d04fe04e401c427fa11e48b40bb41398002145434a83430892038409780ad014e02d47c18a99066e07ec13f41278002145409780ad014e02d401f80451f062a64345849b06861a5419b81fb0d6618141b983c500da049c36c815d088a03849b98661064e423c9168f15077604e415943bb878a0eec1ef87d107fe2bca1efc94b03d20f0617a88de864f057413f803980722a2c193885512b20d5c46e427f878a09fc1ddc3bb0c162c3c61b810b1a590eee6888c1d0216328a1d1c60104550dce0008515025e029c05a80450d16126c1a186950d660ce42218eeb009a198481b85ff07e628bc1cd854306610d5e54582ef11d90d0e00085150d2a0cdc3598445089203b489d91770d1604bc7c18661008a0f3c0fe433781de0002196c32d136a26cc25c89bc865b0cb425e84b713ad0cce4b1895d0972257a196cb2513c10cae18b9090864f345c5ab8c22858325e41ff897e856700e415982ad855a24f2159cffd0fa22632156c2f511a90a1648e84b9123d09fe54581e884fb168492942318b7a16ec4f4422d934615844d040399766397c6e88e551c16026c01c41fb892603120f9c0171e860cda0f4c9bd07fe2782000c493018a00020e8c6652655073e8b6819f03d640dc330414b851a19842d7814a8357040407f8c3c8333066407d80f719490666689810118c100e61db8038832f11148cc418b867201341989032814b) (ReplayFast.packedGroup 6 0x120c01c89a5134225044cc88d71d3a179c3338147045a0ffc29a411f8cd60e0436788010e4a048408f808308a628bc6c98a9306460c840c08e9d262d03fe33584c301fe2e340bc830b134a1eac4cc41799b2e1b3c0c088010abe1c0488e8178831b256c4f589a9101623ba07fc66b047a13fc0c68e5d07ba03fa11ec2ff0616120c08089a11282235c91181471929063627f84c307021b3c3ff87a3031a0c8c190818123323a742af931714d64b043cb8ddb12ae09b4722418d89fe1ed41ee8e7082d71e3c038c16b1eca08f403889c3133e278c4f089df0cd6179c0c68950847b05ac7b28071047a1bdc857895c847b05ac03886f709e60e9411e86b5097a25743be83d507b6215c2ef92830b6e036c0dd8342847b01c437b816b13e6272c4fb92f30ffe1e8c1d289f710761ad4279877d047a0f541ed832306423bc40dc8e9d137a2a144f791010ac227a2038c16b1eca01c21dcc151120101c6038816b12aa0ee44f189c3133e0c2c26b84c50ada393a1dcc07109860ee4262c9e3138619ac4cf830b115d0ee60b5807112aa278c4cf86050ada0ee41858d811c9a392c06880a106f61c2409543b982d601c44aa89e10986278c4cf856d06160f746c08c3301f21d921abc6510d390aee873869c80e305ac7b28070827313141ab407180e204e485781df8eba161209cc1390b1a25720c0c77f064104e62fa807102d61ad42c681810c42104c0ef8181018a04e20c0c71d09fa13fc72e41398c5a189c20c841f07aa0f7409c804b0f0206041dc80ff1b1231e46c68d85019a0dfc22982bb210d03fe27e8cc101fe30d22c6d0af00e305ac7b280708adb1ad49598322868b063c2b6433f88721c44257423d9cee13f46ce407182d616341d285d30bea3a8435a88610376154c25492112156073430280c501ce112c7c5834506921e0441f81fd02b247ac022818110b240740fd8139064642ec1dc884f0e7a08f43a387b500e231ec19f8d968f6b13f461f80ff199107ee92b867b03f514ee29d89928eff46644c9477da6b636e427d8db48b1b4d340b5435786ae28646db45718d6a3d62279c58d0f69131627784f309e236ba1abc4fd09fe3a420efc0b10ef905ae0b587bb0dee28342758e6682d713141ab87bb0dee1dfc2328b2f0d6e3d2c03f85df01ea15c406281df02d51eee26287bb165d1dfe4f084c586ae13143bf895c898b0d5c26284b910d216343da88d10ae203d403f886f929e0bd4471486986ae1dfe37b877f11a1131626288690dee13ac3da486991a21eee3bf83568f6b36f427e8e968eff174435b841325d2477c95b83471429131643a84c514350d5e46e835711711d7627784f31b111c766c484fb1b0d16166c584fd1cc50d5e46e858506ad1316262871c8b1b13bc2798db886af23444eb89f7139621a4335843106ae25644fb895d0dee43e44f4852304ba1ed433389251066163443789ee86af275c4e5843113ee19ac43488d11fde1d7446284310cd643e44f4835712b249c412e89250e321ff43dd475d9ebe1ff43fd835712b23ca42ef807f04ba03d438c80d513d2129c1a7875c8b0b237445c84b913b212e446889c1099619ac4af895d0dee43e44e885c30cc61dfc31c8585123a17ac4be8b3913a5257e178894e92bb399427e8d8e91bb23744aac9e1133e0bc44a848618ba63cfa0a6c04d029a1f7c565446b8bea104c4308fd088c311ac23049098792185c2db4907809a0edc1d88a408ecf1d3c3b349058ffa1d3e3a7934091bb267c46dc9cf11a71e7c4f1454999b6339c2a48c9e91a32ca459548c593aa12e44f948b9934e12e44ce488b8b92222a457c6cf0ff63acc37f88af11720bec16688d2917325c487f8904915f236c4d6488b83621c0a1bcc04d06f20db459a486b81522a0431a486581e60aba430d1d707e5217e78491cc800b00a4002417382e6005a42acf3b07e9203e185880e908317d40a74245848a091c025483f84922b5241ed0ff11c520ee18589a6906b17d491b83ee90671aac334901f1ef120be7e88695105b1744927481d8bd64c8240dceb50f75204e2e28812901f4d0c3c3475b81520cda389caeb117119767ab86c0815300a40544217842e08842db411182221d6a13ac84f04ea2b821d1c0ab0885044e0d181f7206d0256089871314a2040c04a416b82d60e8c97b46598cba19623f2c09d10811f462f3882e8f7b0274445411381aa044a1c6c30507191ece3788ed48f630c0c3f247418b9e1eca283c5c10e810cde19b85068ef3138491f432b8d020caa3bbc5f525b106860d081548bd314444c5457d8afa054a2b5c5e920b10636332856a829306340a446838d6a442a1b2c68306c91dbe70a8d1d022a38c23adcc1f17b204345f6473da51e23145ec810117f91ce618587388e7744540614483890611b418389a88e732984167473387020fba398c1a3028111861f8850708c10b6e35b82da8e5b177c13e83ca8e3b21d4513471189d61c3e1d291a28dbf339469e810b18b514d63d88534807b00f481b46a79e363c8439b465b8a5614a42d685a5260919063208bbf07622f22320c3b5076e3a02120d207064908fe120823f0095178676092db155d15c606e84ea8acb190446f45639e4e468a2a3c9d10ac2274a29ec9b70ac226e20a9c15321a1021e017805b06c6021a228c5bb0b82239a201c0ab2039))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc8a040af815e09fc026852716362d3c524878d15a502a6094804d0a5214ac24987df26062cd48ae814c80670a5c019804d06720abc073849304f202a2052d0af163500ce00f85270a5a07e414b801f0b3a1b1c24c85af03fe0294468803283f3056c7eb81f900ee3c8a054c0c502c102962d7859d03fe16b42d785271eee155431d80d510a221e441b880b102100ce293895113c2276c50088e4803f013419c88650a5214ac14b84932606007c2d680330bd227144f280a5209a4bd43728215049d029614b801f00662714294852b09264c0c07986990d2a17a4483833311a24dc417685270a5222445018a0513f2281c4fe936f1f8a19bc3548431043a1fc42278719161209a45684033803e0a5c3278033071e1ea4054802b01d20582019c01f052e193c24d875a803f013419c886509820a5c24985290a564c0c34a83790d3201340798033003e2c2455d8a4715f6033c0c880a4803f271426083a30dde03cc01986eb052e124c47986990a5214ac9818527040e03a47bb881f0056007c7eb848b0a6225d425e814c903f03a49b783dd018a283440f8ab88747013419c8865052e27141d188f289830a5c47989c5009a0ce42d2859d098218c443283a38746263c9b744c1809a0ce44329151052e167436088f3071e2714294864f0b4a16bc293811f01e61604435820113e2279457e84c093e327144f2848b26dd23ce4e2804d06721694293859d0a520dcc479863301e6241c4dd89b522d614f48ab49e581d23dda479c04d06720dcc4e28529052e1694293859d0d2a18d49b281a301e6241c4798abd09fe2cfa479c5af0b3a080457e88f2938b126414b49ad9d8242ba04dc27f009a149c4d6403380662a9c04d8a32935f214441b82f1110d052e148814a935b2a845558a330f1a2aea45dc6031175263e021803f085925d64ba8aa9019629ca4bac0c9019e29ea4b9c1c104991fe623a80c6852b0a5419042a586460c8415281ee89571ad425543fd8ff22b1a0acc13d03fa079c7898158833306641fe8c7483870f4431a41458d6e070c31185b6826b25cc4ba813518f104c609883b1028925be7d2896e931b310c57b8d9a9317399427d8e6092eb040407d8c6492e7360465d80f71a491eae3d58e7692e330cc65d810b1a4925be7e3902a92db124c0094965a4e60e6c775846a92c7176c91c495f8b463ee24aec5f523de18d248bc47f0702112a0c7c195031e371a484c67909261a8a482c4fd259522262e886b707420724484440d89123e8c2064741886e11fa383c4f51ad5103e305840e8b8b44140d185d70e0d07760a385c503b917c637785f10e8120ce333890486130c2442f92d08bdb4d7c4ea45378b9a14da2ddcfd9009514d62dd85348af715ec1a6913a8b2f1584444423d886208f2129c2530c5d108e29285ed0b2d0d8e339874a82e71a14931805b06c605ca1e4c4230ba20f222bbcf43222915d6292883282e307040b8435f8bf60d7c2ba925882df19dc2bb816e82db05b42bb922691e317ec91348dd8ca61a8216ac25d05a923163328a78917319dc88141c383864a02457c5f70486487a40dcaf313bd1f36184881b0f9921ee332894690eb3ad42c2420f841e08446f2416f82de016a434c261223d21862d085a90c5d0e1e1c38e068e8b4d4c96147018e021d146cc484f8eba33cc08d8c5e903f2a6c07b8a868ff3061c0c88de885d74454130904305d51f0688d84b28f772304304842c8f6b272c4cd82f112990e1e7df8dcf15ea2ec2029c05100a62d8202ac055070e47c21fac5a10b5218ca02ac5f507ea47c42b98054878707141e147018e8a1c023d5c4fb1ce91e5e36386f68e8b1d140038c6d0212319a21fc0b70c5610fa3bfc5a30b5618ca3aec10f022a31ea3a2c0fb01ee332a398cf431ee50e1e1c383f08e3b0e4457143bd877a4bf2384c5c30cc642ca381c66504ba1c0a380ccf9021a320a2b7c3810ade3baa260c8f10982207a357c651089516161848f30837f177c0f38f49079606fc0dd8f708adb15b42c2462d8c062a22313c6890cc116363a293108b0b26bc4c1456d8622260a0e9c1d309f613f46ca45658e620f32262c561131d077e3e086d083a739c427f8d9682e305c4115407186160c4c48b4039852e01c401c81d303be47443638ec125b616e42e789c3139e278c4ed88e5136a277c33586ad0862148c1cb85e70ff21d8c0d787fb123e403c4bf87db12a1077e8e892db0d8e1e3c2dc85db03bd08f62f392b1094d077e4e189cf133e278c4ed88e5136a277c1cb852303621fe20e9cf65007201c48e886c725b6168421c84b301aa267c4ed89511016239201cc071007213ac26692db1d8205ac96d81df23a204e4262823d09fa2e3c0e981d51ada3e3c6a6423d847a2f3a262c6c70b9e3b042d0859b0bc24384571423d83a607547168f8f1bbd00e67b28038831b1abc43d416b91c603fe25b88de807301c40b586c70bba176c01c80ff13b2048625b89be81ff03fc4e084b7136103fe266866b01fe1fec759856503024a9c0904181933a05e625b89988243253c25b894a823f4c5c21f403980e205ac01c899b139a2724267830b262247444e292db11c24d0c4a640ff9ebe41fc367403982d601c48e886b10d8e0cfc76092db018a10e42d084ad098640ec1c080d50b72168c2cd80e7031a03fc27e811f0616) (ReplayFast.packedGroup 6 0x2841ee8e2a88c7118c70a8aff0186186e77d829f06b1118e08491851c610a6e57f80d1019e03247178e05195e030c062829b051e118c1bc408786e2021c2a88caf089a03122ddcfcd0b7516a67c4925684ab16dc2d482f70cb244d479e8f4b04420bdc0de87b7033e02dc30d82548cb306f417b807f25ca42c230ac325107208aa2c7c41b0c6d15ae24a86f508362afa0fac61503e9149606e85628503306c1408be8896b17fc25a932f25ad070e12186b30a5a1bac7ad85f30385141e283887f05ea0bc446c45079356240c177896a899740547538ea8894719e42e643df869e40b21b1d1d125b6239a182c9b107be25e497a89bb0bce413446f8305136e28dc8e8899905da443a182d2f51376252c82688df0cd61aac18289b509963d7c3fe934306c6266421883c913650c164a5904d11be1f54378849905f22664182827287bf26c41ef84a325ea26ea251c9990cf6413446f894b05de097425189b50de2126440493090d3a26dc15b87128947252c12e904d11be0bbc0d885e70cd6132c7af87cd0ffe1fec9a189191d6626dc16991d301aa26e429292bb072a468c25189b287bf19ec4d8866b0d920be41e4926f0f1e1f5448c8a0d062641d43ff87a31376246482686c723a2237c228859b0a0e20340d7856b0a7905ce931802f02e5090612082e687934b742d18f1c861f1e8c7bd42cd861e19b49464127899e0c2c178874905f61fac3fd8eaa81d719e4038c43706f1016e342805a80b31d6c02c920f082213742488071200a03ac2cf8963086e19e452e89450186196412c82af122a42bc522890a81d71244842405981d64ba41a38f6d07360f242fa85d100e2244c35b852900b22852075c0eb24022492075d0051da621dc3ad85c9124e2484491891b052e179c33586630c720bd448640719da60b3409386cf01d621dc03840eb8d9e049c0e682c71da610441ef8fa51d821ba4176824f0646163c4988fab0906035c0758d128b1f1e7c48e4071858e24bc49c893b01ae179c038875705a240342c7866912551d5e177890e8d9f0b343798924824f0b3436784110736049c4b188ca8d9f0b3476991730ef2483c46488cd11964bbc3cf42cd90ee0b3480286cf0eae1d6e90788c68eaf0bcc3cf46cf858e24cc06b920f119a120c3df42cd90ee3b4c498875b125a17d41cd83c922e648bc26e89290cd6130c18586cf0ff63acc37f82cd0ead1d6e18585e7009a1d5e90788c88e034bfc7c642b3856623da1c9c39310c24d4214bc2970e0227623a9c4d50e03135c4e0429789aa134c4e640078e020a5c0034217842e18d21c7c5d3071d0a2621882888e8b22bc29683d31f311cee189891c8e370c4c48c42898ce60a2222dc79d0cea116a389c55f102912ae05f8984803f007c255461f803e187a381c01f12c9051600f81448b8b007c2e246cd803e22222bbc01f0aed0bae00f82ea8cdf007c8da42a7803e0a9a1dec01f0779198600f930e8c4f007c313446b803e11aa0fac01f03e915c600f85708cb7007c8954217803e085a16dc01f05b5196600f873a8c9f007c5464385803e0e121f6c01f07d918ee00f882683c3007c0f04359803e0d62319c01f268d18be00f91d68c4b007c76245e9803e4d722e6c01f249516de00f8f348b5f007c7a945ad803e478a2d2c01f24f9167600f92788aab007c86f453b803e4922298c01f1ddd14b600f92108a57007c8624529803e477a293c01f102d016600f80588447007c1114513803e4662238c01f08e10f5e00f83d68983007c83e448b803e41aa22fc01f2229113e00f90e28877007c6a34415803e426a030c01f00c1103e00f87d88747007c22f438f803e3bca1bec01f0b6d0de600f866086e716f4960434583663f82144c5250eae0a2219dc5d122410cde2ff885486670c4489243098b9a18ca180c6650cc6254a15ec6650cc62582054c0a91b9d0abe00f853a82db0c444c240078e0205b4427800718cd0a5e084884e8507007c153832084ff25e448c8671137109e600f8624847b0df4207421d89a208f2103c2f10e0507e62f78308831f1d141f841718f821fb20b6c0fd0eb905a621d90528067032c01941618ba619620a6c5fd02e1052e2fe816c825313fc141411d8336052a057c4db0e3502a600d8344813710543a9408786e20472042c653010d01362e486cc8067061c15e401f803e00cc14b804d0a2a2872026c2970066007c02683390b5a167436080850a26026c1e580e11eee029624585311dfa12f4447409b81da007a042c297015e00ce14b801f160a02142aa804d06720dcc019859d0d8e0cb2042c01f052e142424a865a806703bc00fc033010a0a5c0528695003e00b4094802b12ea45b405483ad0bd2026c0738906813700a40158160803f0a5c0528033009a0ce400f85e914523c8a00fc03322da007c2ce86c7052e029434a8085009a0cec0a69177013642bc5808b171626063c51d80cf0fc9053614b8279066d04a6094819503122b62094cb09030e2ba2052c0330c9e021434f816906020292057c029066d0296019864f010a1a7c14b8393108a007c2ce86c3107e0cec052408580660a5c32786990d3606948b080af071e02dc04287a9236e013419c85270a523b3438940af852e1a6434d89c502520a5c34d869922c2007c019864f093602ba094cabd0b4a16743178b4f167e)) (q (ReplayFast.packedGroup 6 0x1ac423f80c310420a0c75c8343010e0d2408f805d11b603e202ec1d301f20c2c4ad88ef00ba27aa07cc8d7128201744d040cb8b12017c12783f307f6120c0658fab0bda1e7c0ef87ff0f46269446b85c1258101ce1f3836108e60fa41f0837d00e6013a07bc493205a03dc36385cf1d8203d407c80b5152503e681680f701ea3b048e883810d8e16842cd91a107e503de76091d107021b1c2e785e1228e28ba065cd63183e03e468940bb8176030617c91ce817717a432982f91d8247440618493011710dc48b408790ba11fc31280c280e70b7409f83230b12005a029c28f08f90146469899e807b180418c86e280771a1c7bd81750bfa43ec0e283648067022c03c83c280370e5c10e400d801a30e4074800d187203bc5fb802b17d203dc606400d80363034076801b181a00bc629802d183600ac5f4800d00820aa45b0801901c22fdc02980bb0066313c1b68329076e0cf43b987710df21c5409980730e3e3052019c02b17d2006c60680e117ee02ec0198c31005e314c020803d0892315c229848c8037006c60a805116c21aec00c8fd70a5e01040068155039a00ac5f480c9005e314c0168c1b055200ec627853f0892317462b818908a6241201dc02f18a600f400c82a906520d043b68705076e00ea00dc01b00a300ac5f480e700a1006e0438c4f005a306c0c1801b00562fa4064802f18a60aa435d803d0892315c229808f89fa1542043c02d1836060c0158be9019200bc62982a906da021c5b086bb03aa459a043c1250056039c212403d86da0dc4627844918ad00ce41b8033005a00ac140800d008200f460a8fd702aa021c0fb8c391dbe023a043cb610082003401e8c1502aa0734019802d00560a045f480cb010e30340708bf7021e02ec62d80c10e461cbc3de8c550123143487a40878082003401e8c1502aa41347eb8033005a00ac14080871872023e4d7884726c6219a043c02b17d203a4028c0f717ed00f6015826d187203bc0748424806700b401582811836061c5f480cb005e314c5348a6d0552114c22b845908aa315c62d8033007a021c1fd850510961124627836d00a23054134827104da1f7461c87ad01e62d840b286bb0a0501460158be9005e314c2298c5708ae316c2828043007e00340208fd702aa46cc2a085d900a21c742d84087807a00ac5f4802d0502306c0c380cb01221d7c15f403d810e00ac5f4802f18a6114c62b82b70cf61a7c01e8449189d00ce019808e812300bc6298c5506de00b40158281100e2fa422b8c5b08a6315c60d818701960aa41868f63181a14244258407080221344208848811f00b40158281106100ce0438c55005e314c015802d17d2115c62d845318ae306c0c380cb00661d7c402808e807b3154015802d17d200bc629845718b6114c62b8c1b030e032c00e803d00661d7c047c30d181a142450e403d803a00bc6298c5506de00ac5f482b7005a0ac4130885105560bfc1408c1b030e032c005800f0552023c1368c151e0a00f404881f103da2d82047c02f18a60ca400e836f0cbe09640168c1b030e00ac5f480cb008229bc1548c39011e30541e781cf022614bc0f88b610e0a0ecc814408f987200ac5f4802f18a6115422c802d1836061c0658a69055209c42c380ef118a04a4606408780562fa40178c5308a6315c15b802d0cf60ac413088510d3e096415582ff08ae316c22a84590502032c60d803f001600345378a6914da141402883d1088610fc30f8613233a06b47eb8c150266021c39a81630412072c0e6814904e209b476c4087830e032c3ac82be80a300bc629802b17d2114c62b802d18360eb40288c310196061c1408449189e0db4194833d0ef61d8415f405188a61a6c62b4025811e01440438d71004a46845f2408f810e0a6a012c05101c2347401291a1185203bc708806f1c2a0b2406182a104c237a41138211122501be14f80c2804b01bc7028aff033a030c77d80ed06b20a8c5d38e2f1bd20ff406980250032014409790f5011e029c7158c291f6246fa0cece1501c23474015805101da03bc70882e50d8a0b244aa90af134e06fc0b3c4bd10ad01be57f80e11a3a0a4c70a811504f238c2028c051195e01bc0b38e2f01a638141498aff04f21dbc0ce829b81c235c20cec29b00df01bc7178167892201440628cae80df014465780c500a232bc0ce80e1090a113468e806f1c62128428c84ed02ce12241b5837f06ee0dc47d48e331c3e388c0d1844708ee0cbc4b78051195e038426c80c301da03bc26081fd0a0e38420b3c051195e2bfc0708d1d1c62128427687950eea12fc0618efb01da2e9c1db8e1f0a560a7c3b7406f80a232bc0ce80e11a3a13b4062850d089a38ac1bd80ed09122e9c3ca83b502ce471a028c19d09da0fdc07084091c5e38ac1bd8d1d01da2e9c0b38051076a1f2c037440981c23474284810f1c610fde2868e31021e038468e419d9ae2021e092808717a232bc0818e3107ba38ac1fb865905362cb40ce812b174e1024395419d810e0494073819c87ef0dbc1f48e22810f0a6c0928aff08c638bc0438e3101fa13dc0848d1d1c2a0a4c06180c501ce1a1c151829f174e14741fe8019013221c47d783770a56387a043c4631c5e031422684731c4611bc68e80270536039c5d38019013213f41fb808688df03142378aff01f6385415380c28cb3) (ReplayFast.packedGroup 6 0x3400586c9000a00a401590f5012a00be0398710805b221c002800b001a1b24439802f0dee00b2017c4bd012d00b6014802b21ea1092006c00d001621cc0168887097221b406e8851024e20da016c02d0986002c00680d50d92413441b8811005e214406e8a2309d500be017825d05de06c476482d310463c244018f791f0a21f474e8846805b0034439802d110e002c9a6886d096e218c76082ed05f21e7c428402d897212f443690c110c50036002800d110e00b49a68a23001a221c261800500d222042de800b0bce20dc33288670cd618e44d780dd005b21b425d803e801b0014020802d0a160034057402d8de200b201fc41110c500b6002802d0a3a03941fc86c2805b1444016400d85f21b12005c88d0086003437686eb007e00bc00580290056060c2c886d901be04bc0274043801a053c3758042814b0bd440840438082029401f8005008610b42ff85b704a2060c36c802f00521644015812f0dca1cf440d8ffd03d312e42f6414f8dda003600688771119029618c814e80d3106c002402d87f21b02007c02f005a003c02080430d8208bc7e3896f0b360f341ab400d911a19f43598005007e0104021800d0bfe0f8c052842d1f4a22fc46188a1002605d403488bc814b00bc0148591000a104c97a80a4801b0f8c006889d0cfa22cc359802f0052010402185ff0b22228c77e8f6d116a05d400988b100d3160c2b081f0801b0f8c0068069097a26c2034c675001a19f4359804100863db444f85ff02ea004c804400d8d7212e4006896d1e56139c0528f6d11510036002802b001a338427e90f5190d003625c86b9001a115c2298e970cfa1acc017802d0082010c2ff84e7014a229c7b68dff02ea160a006c005005e00ac74584fd21ea4082002c069001a089c4408211110e07dc00284db241e07a2113c069001a089c440423b8cca20da113c8730422221c0fb84b910da413c25e8862842347ec0fbc03f005e00b4014804104ae009445d8b1883e300bc016802b1d1e37fc229854883bf0be43ea414f892e08ec2d2400d829e07dc00680971f4200bc01492c3074a125c0ef81f0812f3db4431400d829e01a473a802f1cde0dbc014800d012e00ac667860504220ec473584491cee1eac22980cd0819084604b840b0f121cbc08591bb1a66039c5dc41f780d208bc44341df8626208a0c7c1af0845053e0178029029e130c1f8414f829e063c014802f25860e947b681df113607c625d88ac83bf3db4014802f031e1ae496183a5000a1384052418fa5ea221a0a7cf6d005e1e0417f8069001e00a4021818f258615e41ca85b5074a0d441178a23029e029424c85991549053e44c8895111e224c4d886690bd63de433185c308621fec81c85750f923ca417682590596449c844885280d3077c0a7806883d321b425d8862829f00bc0148591000a1b540f481df0d7202940178029029d07b621b885c83d307a40f6888103be21cc37281f1005e00a4517888d14620014261803f005e00b401480410bce413412b88bb1632308c6f188630c221f3c75192f31ef24c44108882b1e6e20920f8c3ff146a218a0f6c1e903be001446188b703da1b6436a81f1007e00a4015812f00e907c6017802907fe053c44c41ed83be1bda0f4c1df005e00a437788b71eda226425b88ab074a4b0a0efc00503be07a4378888709863de43fd86ff09b621b425d8863106e3ac4907881083d30014270888c83bf21f4017802d0bf624d20eac0dd2329074e33a86e50d41073e33a86e50d3906b6293882e83574a1c733419d9c4e13bc712419589f21c1a0c8c6d313a905261cd8148831301fc1934183805200bc0029357131d05d61cd80f71faa171475b416386ce156a0a4c5df06f904ce0998ed312a904ce09490af110e047c75e81290292058c4f986d323b6179c27686f702660e944de895904ba42bc35a87b525e61ffc3fd87a31d66184411984391f02468c1ee83db018a035487a83830b0a2f0c7f0892506420a941bc81ad053a08aa099c6d30265058e0948149215e1ad44ac825d02c603541d2852d124a0c1c7988f091006052418386d31d7a476c3da81678bde4cd20b1d0af0ba617d40b34133a15e04a40a4904f09da1ad48ed83a502c607a44f985d3026617d4296825d124a133c0b380d5269219ac33487b508f227ba0b3c129110e0e9475090ae82cb0f3c31341638252476c0a490af0d6a0e9441d84cf02c6174c09985f50a5a09741918925110e39cc27187b50cd64d2406a8ea082c704a48ed883b074a13b485786b50dee39d419181b90a7616e44f984ed0dee476c857883b099e39d42c683210646157c31690b7091e27a20aac0e1007105264d38129935e04a2099c9590226253c41b8129a15e10e475d8955023e059a092c5130d41047e1d2934d0d6a485482787010779044e4ac90af0226255490784bb10ad044e25c895881ef01fc07b40f980fe254c07bc34f064d032e1cf9261207d027e067809f142101d65a281ab00e902ee21b86b10cfe1974000847d01860a9c8d44087832206543074073a5ea017607b805d0d7e17542ed84930d6219e4045805f84f23f9a02ec437017613a475c80f70926288c358867905da03bc075904d01e601cc23f80c310423cec1eb8f37055e157c14182590986017402f80670b56032a02fc05f07d90176816855f086e))) (q (q (ReplayFast.packedGroup 6 0x7f40d18391037a4a7c2c186770a9604dc0ab851d02ca197c1718697027a3c0c0ac856507b2053419282b108e203120b2c1a30d6e05920abc39103460e2209bc675027a1b7437681bd03fa444c0f3904d0a9604dc0ab840f0659055e32f82df079e055c56680f482af1b7407a85150a2e1ccc2254137a516411a094c5d1078d047626b89b0821f06948f9901282171bd4085810f25e1042e085811d085610a40f6410f823a042c0d284990dea02cc151867b0589042e087810b0dea163a087c4990dea043a08ec6f51fda16040f881290dea3fb42bf811d25e104a637a8fed0c564bc40598250823b04b42c087e0821f106c290410b8afe1604096410792020c2409b81e11dfd040e1cf82aa81a70bf4857801881a325f405f89c081930d5418e40b78bea0182050cdf71c260834620409f8d6a0e52024c07f037d00c60248030813b1ae40944093802a0cd2048c04b0fcd023e0fe838680df0a6408e40578746118201ac49b005900c61a691b30a890076326865708f9006600c8035003200c473080b5003a331408791c51ccd00c60188c3900ae34bc00e810b198900c6018806f003214248d0406f803a331402b8d2f021e399a018c0311cca0dec5da809d076a0fec4c5805700de34ba02bc0e1003100c6076801980ae2ed40478e6501ea363c27e8099003200c400e8cc50192008c58e8101032e394c1ee81571cc200941da837b013e38e40488e57088e144c0498e69032616cc11e40939b1e026400c801d198a03240118b1d0cde0b7c7f58df3030a3e9a048c0992335023e0188d8f003a023c27f8e6107ba065a047cbb50892395c01880f5003200746628d8f0192008c08081971ca60f740ab8e61004a0dd43f2809f03260ef471c40579b1e007466280e70bc900c66c78e67003a040c662401d818a023c72b81071cc2007473380311b1e124c73284f701a2028422683b100ad023e0498e5b08ee007473380311b1e124c73284f70122113458e80d3075a061c73083bf069e14ac35080b7168606fc047418781a2028402b40d38126396c19780311b1e124c73280d1003a399c27b844d163a0e040838e610142015c0698187155e0afc2ec8222830f0ed45da41078126396c0188d8f003a399c1ec81071871034e00e80310355024e249801d06a6119c58e80ea812300c400e92b8811f1fbc472403181c234bc0488e65006239841bd801d1cce13d40768bb5076a0274037c7cb235500c687a8031006b03846974031803a031406a8ea50062007473384a1163a03b45da8efb006a14ac72b83b7136500d600e8e6700de024a018c3ad003a399c0488e65018a13b4250844d097e1e943d38b410e2e00c48d5808e806300d40188488812704547294091818600747338b1d0c36038472981151a5d009e7d98a0c803b461400e802701262ed404e80911cc1024e076801c804f007404780271cb611cc06240278126034c062844d004d034e04981871c71009e7328371004e006471c80d30e41024e58e8278811f03b45da401d818a11d46c78093163a007413c808e803b2c7400e80191cae2ed429580e71a5e03ec061829f1ca5023e71c84691cca11cc72d8371004e363c068844d011e061e58e8187070a37ca1dec69b1cd1024e05080931cc20f7461c40b18bae0d3c8988fd507360f2c7b580b1072200b21c4c12d23c102de0d28389016e23fa1d9c9e306260c2c188891f133e42344bf4395887a446413c847e87071b9454c896d0ef90dfe2eb836a86ef19e49bc436f892a146a026c30b0099086e10d922684a7104c2fa85d104a63f421b6c4d3263d074e4b681d286d70e6c31d4365839203641734361a54e0c2c42f43098af20c221abc3570dca269c1b084bd133d0d8637683578c023ffc2738877133a12dc4cf42a7886e0a9c52e4343886213442ba420790ea081a1a0c2c709050cf626183a714190cde11d843a866b17ec89940df81be03d2194d0f501e90c9e1858a3e83ff086c0ff430d8abe05ca0e1cfa10ba6070c18e43078dca1b12175c5f3071d0b761278024840f17bc98941b38692005a0aac1b3040d00160028154823f001408f4255800a0952169c0050a490b2e00285ba8593001438042bf800a3e3215dc005066d0abe0028576855700144fd42a9800a0baa0b8c00502e10a9600287308547001415d4039800a00e20dfc005037d091600282448543001441f423f800a08fa14ec0050ac507ce00281f2853700141a1412d800a04b2141c0050c9d0a060028a5a82c300140b04063800a018a134c0050f51095e00291a684a30014873423b800a4a4a117c0050d05089e00292508423001421041f7800a485a0f8c0051f3d07b600291f6832b00147b24183800a154a0a7c0051db503960029042815f001482040a5800a3fea04bc005066901ce0028fda80d300147f2404b800a3a7a021c0051ee901060028f3a807f00147a14017800a005a016c005009500ae2808e2480531404713400f9ada06546b4400d8206300a005c1430a7100160148069001e00a40058005058e221c44085bd0bce08ec41b89af148600ac42388670d0e12440f64005944600a424c800f001a002c00283fb0082221c428888110ce16f42f3823b0cd620dc01580a5202a3aa4329826105fe0b1478d86a31e2e1ffa015c66b09ae18e2007c02909321bc40074029805a) (ReplayFast.packedGroup 6 0x3e947e38051018226dc25b80848183001437280511f4a4134369816b000a1b9433a86d30fd20bfc36282f900a23e944098180810b1b9425a89d080bb1b9425a405180ce413447280050dca19d497a83071f8e1fa44ef82f912da276c17f8273133d001600292cd0242017403380851f4a49fc3778051139e2754532899c80a33b041768fa50dde49fc090805100ba13543cf89a51342199c0a381df05020a644bb81d90ea21ffc7af864504ed0216028805d0d56019c0cb80d1010a26d44ed80db133e04944e1866b0862006c95780d50ffa03043a5897e81b70484028805d01b64a9a042c05d01a213540cb85e702420d840bc80d1096e01740288121032e034426a8085060903460cb860500a20174033904d139e26cc0ee84cf01a21ffc7a28a3f12fa49bc39d40d180ce01744e784cf024201444e881df13a6413424e85e7000a1e8c308935f024a49bc0a580c701a2057464b41978242014402e8067032e273c4ea89d1099e1e4c2f8899d101e274a0cbc06725ea095c4ef412180ba41340cb812111c5065e02e904d00a200141e492f511ae23ac06d919501aa0a7c17692ce80a30174826805102420a4c471412180ce413447284b711be49fc7608a3d11ad0146058805125ea01740338a370526273c4ce819714c62752028c05d146e474417680510f3e05e202ec067052a27644f1805d00ce278c14a89d9024227ac14a89d9209a23bc93f8ec113520bb412e81b104590a5600292cc83b3051c576873f20f207642af90b712250a0612d8fa524fe3b0437782ed134a20cc7a241df8cd223f47e58f5e80bb12dc05889be800b4134033805d000a23bc4f5866703be26a412e81b105de0a04388874f01aa4b4a140c00500ba077c4d4828109c62762140d04d11de0bbc0d8825d13d608b6333876720d1077e03381de800b0174033800503bf0f2427581258cf249fc07fc493014b05640454085a4fe0f2404289d1096e26da042c67924fe0be41e48667028e02143ff8aed20f223f42af907b13a612dc4dc40858bce019c76e93111ef20bfc0528261058226049358534800b0a042f3904d00ba11442618005010a235c4d08667028e03fc3ff8edd26223de44bb82ff09060a6401d90b70fa6157c88340ff8502017400280851342413446b8aed20f2157c83d822c810b036c271808481b741340338f0910060c9c47281df13b50216185904d00ce4a9c09288e505a20bb44d680fe800b0a0404287fb1d660012042c067010a267c979899a810b179c033830b064e4cd44e1400580ce13ac14085e700ba130c82682950e2219ac06d80e90d8a3b0436380050d161a54182859b0d96103c3ff87a3010a0a6415192a711ca165c1b142a380ce267c1169100810b02142ab429f84ba0c2c167405d80ce4bd48e8829309d6019c074805c8533179c82689a306c223a214ac99b254e2382149c5d50d8e019c074802e85030a0451b8281209a4bd447589f50986269483f92a71e12200c3c389ed0ab2178c3684281a09a4bd447589f513ce0a044d281df254d0a0603389df079249fc4ea8257896e26ea0efc1470cce0bbc12e874c832f132426789d8824b20f44ce40718d0e01c2028c06700a102ae75e899a80df1ab40cb406790ee202437886b109321b1437986c10b3616842d185dd05261ecc290828101d2077c07981252246019c833867b0ff20f7414a804e80cf0e44348870b04ae405c055921900ce005c01f8f8b00de1572092c6f109320a4c29081df0d8a03a43d986b10d42475433d87f907ba049402742938de22a52140c14f229e3fb210bc5f7042d07764ec89d1129e267447189d513664a9c0ee8768824b0494190425f849e17b401240c184c20302092c67b024908f618580d705a9088e765933480d3005c01f8349089644c4034420f8d0e1732101cf8b06d107f61ab8912832f097c18184310b260db421887a082cb3cf403f83c507420e740b240a1832e02820fdd173018602520f8c0e9007100a60148d6c83bb1cfc576852303620bbc75690791fe6077430383af257507b675888e683cf196c33d86270d45078625589ca837f1adc1e980ab0b5e02da0d5c41b09d5065e1078c19041630920c9c6eb1449061e1288636830b0a8490f4165847614aa0acc437082a030a017c02f232901b681883e300d9014e32f805282af0a441e6414da26a056209ec0ed096204f424c81bd209a152c196413d837a444c0fe814d16860ba407081bd222607f40a68b4305c604f409b82930a36297401c414d837a04f40a681570a96413406e851b0659055e0fe81bd21ae0ba40ac81a324ad053688981fd037a055c0a6816501c202ba0a6d2570299055e0ab813d0a31055e09b81bd253e413437b88dd029b0384174413d826e06f494f904d029a04f40ab86a50a2e1bda0abc13d016a2164016841721e904f60a686b702ae495c07581fd22263c0c0a6815703fa444c09e80c503f504f609e814d244e06f40ab925705d2079c877929f095a444c826854b026e0b8c06a82ff07f6080c2dc8185030e0e5c25d89f7139608744f94187937e26e44dd84c5136d06164ea89d913a213144e94157826e06f494f904d222607f442c8b4305c60a4c0ab82810ded055e28e847b0071053609b81bd253e152c0f3813d222607f40d183910b06055c0a690e506ce00e20a6c6b72226)) (q (ReplayFast.packedGroup 6 0x64404e8ed313a9027604e827b0ada0c840cb8281013a272413d824c813b02744ea89830d0e05542728e9b018a139435a820d22e1055605485e912ae27d44d281271da6277a04ec9d51392260c04e89f509ae05541308632851727b4219892282ab02a44d2907f0476255a04ec0a912ae18cc12c8261134a02740aa89bb0b8e4a6493d892282ab02a43328f67016203544f3888b0b8623ac0aa828a851f12e4054428b8b3a248a140cebd13a909f6185823a84ef21dc4ef420d854e0c7209ec2f7027902d664d820d17bd01ee84680e9201d01de05a80b3014e2572034c07b00ee01a2139c2f31115099e96381f181c207c210bc413042d098e26e849114ba10dc33c931b06ba098c1b780c3058604b2131c41d00e6030a12bc60309ba1a1c917900101120d4c1ae854f02be3f7210bc6b30dd63e842e8839b042d054e270933e80631764763815300620d24096801701b248f20ffc5d9037a099489a815110b607fc888424b8496229209ecf83027901b637a806c84a7056452e40df825a037a021c6b701d617a42498085008601e436641138226253a064c22d0dda0322126c0bf143d08ee17d87fb05e242a47be8eaa846306f42ec857d1e1e484a117c46502ad031611785e9018908be195822f0d2e0c5c33a82c30552098415a80d902e603a494e41e9903607a40d8422f862e4a8a040c0dd010108b637686e083571af47e28665129105ae33c80a480db15ac29081ab0a39019611680ad00ca145422480b502d602cc34a822f032e0fd41e2806d039d08be00986eb13be12f4054416b80ca1454224822d015a02d41e28695016605ac00986eb137505ae0a289b5032e0fd425c89b300db03848d14065845a02d40538499045e031407780e1015a11241e28445016601140238aa500da18dc4af879b089e05ac1e7806480db01b43888013137501b6257806d141a1b7a117cadb15bd08b624c812e830b17cc0c2422b90ae0512114c2ad0269083e0ca813283c306c416e400d823200320c3c18704a2404c3524005800a07820fbc00506ed04ce002813282270014089416d800a05b20efc0051075077600290ae83b300144aa41d3800a23420e7c00506590236002808c83970014118418b800a062a0e2c005217506ee0028ff0836300147fe419d800a24fa0cbc0050ded063e00289e882f700144414171800a23b20a2c005137905060028884826b00144c24121800a249208ac005132d042600289ee81fb001451540fb800a269a066c00513ed02a600289f2813f00145134063800a256200ac0150d1a018c04f870f09520b6a04fc063002a027c16c9194813f3d54031c015000a0bf421c80e901e6018c2598051202609f2048c26303ed023e207826505a50206993817107520eac00b40158da6001400a8ed30ded018e028894280470a8412281ca802b001401180150dea1bac35a86991f0602040318133011e1a6437586f50c32188c04080631f061ad4346812101220a3c11d809f075218ba04fcf83264a120c122803906b6027a048c6990211018e130845f22120b94220806281033e0c14581088047001400a80fd0dea1bac34c86970efe4824099802301020a441458323041e17dc11591a10071020637586f524121ad404091a1011f04d413c80fa81033e5c2418971018a0a3c251402381c21bd437586991d7a00e200ac0fd0d2e005401180dd07ea0242011c6090c3206941d28144802b045430480fd0d2e00542fb86610046004404792c90101023e0548023002a045404786230a75023e83685f701fa0c2486e82292246066c0bd808e81531bac190408fa33e0502011c68d04ce103a00ac005022a04cc46080fd0dd6181435a868d0d321a5c18f82751c96394472690131c0e028c00a82670cb6173422080c71976008c06685f50a62479c1848351034202a472440159182182400a80110ae217d4298830901020d44891808e822b182407e86970efe069408a81bb12e504560d286090d6a099c32d8441057e005c0e2824c81fb1bd434c80fd0dd643d401c40fd81fa188435a8617074a0df4251813f04ce0b8475c40fd81fa107c0394109841e00e207ec6f50dd6001420c86f681f703ec07e8109022a33c207ecd8101fa349207dce4f1a5603ec6c5416b81da3e0c94f4157800a27820a5c00513ad049634088428243186431185ac81b717dc12882450c61034e33d825102d502ee0028ef6813700140694067800a272a02ec0d9202900be56b8e94805317442fa8fd10136094a002c0050052019c017894d00ba13a405d402f82961b9c02e402b828e199c3dc402981b6019c002894d0052048451b8124805300a4002879f05da12dc760894a805300bc002894e801f003c01484f70055019e06d8005005e253c002818f00ba1b9c4ab896d00ce1b947d24067800a019c37389570cea2a6437281d30706073c2798fc70fd206a42ff87bb07aa0e440ab418f800a113425b83051d820bb417c879f128106062e5818e82f3067c1e7416b8d3e3f3c03941498bfe05220a5c00512ad0486002894081b7019c002895081a3067427d84f11c590176002895a805f017475e800500ce41341e4895112b625344678941061606c401780d525ea255c2f392f30fc61fec49e8eb3256a18ca060c3a50c0608ba042cfe70e1625a2028c63304c60a72002c0050dca) (ReplayFast.packedGroup 6 0x1ad40258198844310e413341b3811a0daa01fc03f0366112a0cbc6b70332065c11a80e50c4e0a3a10dc3250442086a107c66b09a21994393411b93b22674521897c80271bb435984e1046a004c08d409d85da083a001c605000501de03b809c842f085c04e406d80da02720c3c187013906160c2809c84631814118404380860272125c24b01390b2e175809c83c318140f040d381a60272011c0230139036e06d809c805300a404e425f8c0a097a094c12901390b0630a809c8327064c04e410b821602720dfc1bf013902de05b809c83ef18140fb4107820e02720e1c1c301390aee1c7809c835b06b404e41f583ea027215ac78501390ace165809c85631d1404e415382a60272156c33b01390aae457809c8323064404e42a986120272153c95d01390a8e4af809c854314dc04e405580aa027214ec6050f2d0a6e2b7809c85330ee404e40a981520272122c24501390a56417809c852720d404e428f905a0272145d2e901390a263028a5e850b244404e42838eee027213dc829013904ee09d809c82c3058404e427792020272128c2510139093e3c0809c84934c5404e42479ec20272121c76b013908d6507809c841749d404e41fba4e202720f9d0ab013907a6933809c836314c404e41a78a5a02720cdcf5b01390666294809c832f149c04e418ba1f202720bfd13f013905de886809c82b72ce404e414d8c0a06c209ec6051f1104de7d0809c82333f0c04e41179fa2027208ac4a5013904462bc809c821b18140cb41058ae60272080c247013903a6375809c81c71bd404e40d18c520272062c61d013902e630c809c816b17dc04e40a18bea027204ac5f30139024e2e9809c811b174404e40758afe027202bc2430139013e213809c808b107c04e403d88260272019c41b01390086124809c802f18d404e400d81ce0f12001c00310ee005c48f8121001a12f448c4017807a21dc00681ce801f26244c884bb0229003600684e70b29003600783eb013a004c18c800d01d24c9c01982a4801f21dc00182850241003604e822d001a037489a8365002e073c4b68168801b44d4001922d21320b9c84785a30392005c9109099118e243409082f5226a056c49081471a02373c08680c31919000e010867522e2082413b80210006093c17b80c5001e003436a9013226a420c85f809d09d201040098f130b5100861048003049e003c13b86ed01ba1b5c13d400f80060824062824f018609dc3768f83217e027480a8ea920261b6404a81a70002495a006d13501b2005c33a80928007000c13b86ed001a2b3409e82f70db205340718ea8801b02740078045001a09dc0078f910db244a40104045841209dc376808c801b0274007820904ee1bb406e808c8007027400782770dda082400186d9001a206c02285950119011658f84bd0361008613b86ed041206c4590881a801b09dc00186d70b6e00343769297039d0036007800304ee0c5c36c820905be0b5c00681fb026d003613b86d905be197c257809d0dda08240464003800603141414003813a003c1048021001a0114027886902fe409c8ff8a4b07aa01d43058117131a04040828002809f08240cd80c502ed011613b804f0dda082402b400d8042013c00782770dda0824022800d00af099406e908303d10036010804f01b2005c010804f01ba003c05a800d014209dc04e86ed09d2004c0b481ce808b0acc080810504162f5a010c2090cea45c404e800f046a031401093271d5206c446788d50d52199412d84e707d213a447191ff11c20a244744021818a09dc1049173013a003c11a86ed203a0fa42748045004244d40a691ff02ee238446a848111d1008606e809d05ee0232007c0c50186003c077809d04ee044400786ed0db204f401080b921ea015a05cc6d90dda046202bc0d1045d008637686d900262c148d0802104ca0aea010c6b700ad003e13b81110db21bb4104809d0316008405c82d9080645cc09b83bb045e0004007418b818a030a088c0c50222062c061873c8317044406282090cea1adc8b982830332036480e85ff22e20fa41f28047008a03a489a814d002e07cc14d834903160b8429541118412044405380ef20b5044606280e102220a0e8d480c68233383465183bb0232469213bc8771e5609dc10484e70506078425c825e8507139c20286db04f716dc0e7427784ee101436d82090516206c27389cf202a0994141827b13690a2e10482dd080a1b6c2db89b509ce0a064e7827b8976055a13bc20904ee009406e81e904aa073a13bc405062e404c33a809d09d2004c35041538bea0e4a054c39b0151044e099811282371bb40a9400d82360032029c65300a50526359814882cf0c4c0b3424d8dda137a0c8c5d10e0502a62e8846a813b06444fa809d015212e413b419183220274126879f134909360c8907f013a135424f80a9134a08ec0894191813a02a40c887fb09761bfc4dd825511d63ac44ab41918322027426a90731ef20a2a0c8c24d0322030c26e8a5c849b0274054824d130609ec04e89a5071a272213dc2550162260c336809d09aa02a43d787fb0dfe09ec218895703db1bfc35487db03d909ee05489671d6223ea126c4bb137508363548eb10e1a1faa0c8c9df051e02764ea8ed313aa0274047809d13aa0a040aa403d89ce00f20aac0dd067d023e33a808e813b)))) (q (q (q (ReplayFast.packedGroup 6 0x4940ac8156808300d40208ed3021a4a4419084e31cf1010601a814f019900260048ebd029500de07d80630266402a004c063006a017c0ab815901f6097406b80cd029e12548168339008213540e6844d0bce05ec0a081290ffe1fec57687a31e523acc1a283991fc241dc2c581b7036a18f432184350d4e183437d80090a66028c39487470f32063c11c84870afa15ec01b8087025a098c0958d7a82b319e40ac8126829f077c2f4816c825300d406685e71dba4c4409a85e903bd017e24f8035019a13b402f81250ffe28fc04c81df086605b2092c0630082124c01a80cd15da1e8c880802507be063c0e586670249017e01a80cd09aa04841898035019a048483787ff0f4613b40868679086e124c0208fe70252440473c8b23004a017c1ef82890e8100d63648003006a0a3c00180fb02e2018c36480350da6052c058818f01ae202a0a4c4d1028505163b181439da6052a020c55f008225a4086826303ed049e26e8f4c8083157c359800300823f540c785610212124c07585f920ba4c041468fea824b018c2999079067206240b8411d81d2276407189cf023a1fec37f894f0296049c4ce8eb1097a238c01282f703f5047626787af1ef225f40ad89d281ff03fc32581b3039d03fe0ad810901f603fc1858f3881ff1fec75992a6819312dc012409982ae042487e814a80df267407d84b9133d00d606686d30296009401a822d008202640128125026a07f417f8ed30dda019c002814b0ce6134c1cb806f08b60db204cc2090191010633f88431d7a0102047c4b7029501060a58025006b12dc0ab4025828a00944df803512f2049404781ce806b00d44cc808f1366035c4a58665008216f4181902e811f009436989be808300944df8877016e073a01ac025006a26fc43b89b4806b12e401289bf011e26ca012c145004a00d402089b511be2464267920b1295010601a8025028a01044da88df12f2480c3fd86ff1d62252a020c14f211a037401a81ce804b0094085804080af015c17b86b7034e42b480781bd04960ac404c827b058101060a78227039d00d6012810a806319e407f402580623b4c0a28025057a16f44da84cf006a25e404e920c806b051401282bd029e098402092970e360592018c025028a053c36486ab136e26cc33184d5023a25e402089190e3641cc3e887ff0ffa0bb4576894b0286052426585e901aa26c4335803104d600d4186921a823b00944db89b3029e1aac33683330ffa073c4a584990e9605ac21889b08083051401289b70cc616f42f3814f201e10cc1769321137100960a2814f004a0c4438d894b12f21994807908d08660bb406e89b9136619a426a8726804b053c01281d50986089c0bb40258d920474261802509d6053c35b80eb04ca01049b181630d9204340bb89690c5a157c13f4025828a047426193110ffe1e8c2de814f02ee0bdc2ec80250abe1cdc1199213222605440344177828a0594332894a82cb05140a187d0823b047498887ff0ff61e8c37f81cf028a053c24c894b03a20f04012857d0af6157c096925f06e504760a782530239053e4cc814f136608ac3cf414f9da6053c1858998829f053c0a289990476252a0a7c4cf1369052606c81c90481050e4a583c1028904f63598601091504ee4ca831709d504a6191845f0649044e4cf88f5123d027e0dd809e81f326a449391fd12b503de0a38708805300f408b819901520e6c01482ad03ca3bac0944029811a05dc01440cf833613a407486b30276091c08b839b042e00a40fa819081970bc408940b980ae07ba05bc4e70335025e77583ef05060cc2013c4c3004d00d60a289bf26221ffc0f08aed243626da010c2f700423d2c06e80e3039d008601081bd049600d405b81610d1a02e415d85b701c203a407186b70cb6025c01c8299014902de02b86b701a203a4877925703ce444204cc0930d6e02dc0df82aa806310c4922821c804b0bdc8698030803f179c2ec82f709aa0c4476e87fb1e52129c06a90d70062157c353823300d2444a00cc74b031d0006012801f00fe177c04c801900021a7c13490131e7a0f1495b859f073a0cda04cc02500fe177c0a78b848033009400c801f00fe1a8c34e81a520260434108859f02c9006600c802503c60522012c07f004a1cb43238347057d009601281888003000424c810c804b0ce400c814305da03e43848062803f483c00f82330cee19d433d80f700fe177c086802502d21abc1a582bf0402250c0d186a4804b19d412a810d0cee19ec32680f70d1e155413a831f0ad239ea00fc01901de19dc33a867b0032095407c80f700fe0734907810d004a07ac00f849b0d261a3c11f8275063e05f46fc8bb91c7a367473d8dd7019e02642b387c4803f19dc33d86af0696404c09e86a48033095407b807f0bbe0a3c024801902d2007c328867b0cee1abc1a59013057e04f410290b10d4a067c008829d0196037a00fc04901ee01fc00f85a711f2150c0bc852a803f177c16784391d864304164801e859f253c12a8941051e256c12a81130f3d006624c810d00310a3e4b68169057e052200cc1130031099e16f835883c314f425d8546813f03f4264809e8347068c287401b83c21f5c0b880cd0bce018c04d908d01aa10cc06e8109029619a426a86cb0ffe2bb447e818f00364d8c033401b80360dfc0a2404b81ba) (ReplayFast.packedGroup 6 0x3400080030016002400285bd0022043400d8261003a2764471894f0bce3ac43f987eb0f861e8c75193071382004c17f873b0076095c4e940138016007400280010006276400688e3129e3ac43f58ea3260e2704332801b00261f4479c84c3074e274a00ec00121d6002200dc001000600440868ed3000a002c00680010006004c4ec894f12fa24dc43d4013813a21ba008c001001243ac00680010006002c004800513b2238c4a7825f1d621fcc3f58aed1d460ccc4be843313a623f41bf89d0801b000412a800880030024002800d0026004400d81cd21820004261827c8037006c04d40118022006c04d80130d6a155400440118022003400285bd068203e200dc01300223b4c0864013802200340058009000a27642f38013021a483c02688e280270044005800d000a006c00e80130016276478d866b0926270200ec01100162764185800c8037004400589d9001a0c2c00e800b002227640068b230016006c4e08679000a253c35080eb010a08ec2618052803b002c00889d9001a001417f801b138219e44a786a1086e25a411d811b03523c0428984c30039006e00580050cd63c6c009c7fb05f6253a008c00b0da61acc0068009000a16f44a790ed073617fc0ba89d12532195448e813d11c50036005899d015600142de800b133a0024081809d03561fac75193070da626a2005c009003600c4006899f0016004c4d4400b8036003401a899b09aa00142f380090062267c01385bd200e12444a089a102d240b419c800b0c8a004446b81dd00550046006801b000a16f400480270bce1354018899f006a266c80389a1092205a48168339001619a44d1866d12ee0d2c24f82bf00220bb40d587d10fe60bfc187846c802301fc024912f2162067c00880de801718e436582ed03ba1ffc03f82bf15da002c897403589aa00142f380090062006c006899f004e16f43358639241e0772006c00d000619e42f48085021a030c093400d8006127c0048005006a00fc12a8041001a23844a686651d620bd43f58ea3052e002420880050e4e3de433689c712f605bc1af812d14ed00362f3876309a20032020c0050062270c117820f12a100fe00189cd000600c44f18431007d00d60018035139a10c424f84eb007f0024907800311de0014802895b060227ac29187f5041a249c03d8986806b0024001849f09d6483c26180050b7a00d44709005129a0c0417a920b241a016403d897a806b179c001849f09d6130c3b1800d88621ffc3fe87fb0dfe2bb433580050012104490786b70d524014180872705da00d446788e703da1c64114825904d619ec29c8379067200340574035800a19ac004900506021c9c17687910bce483c35b86a91d62254c29188190fba157c2b4825911e217ec24c867724b20de4351835301ca117417180bf052208a2018c4b90009009e0028665128100060048001119d006e06b82c70012001406584b90036199412e8027241e004c3cf827311dd009e00282c7019612e400d80090736001425c825d0cca035c16380090f3e044c13989e3027a239200dc9510012001490788cf0026256c2f3804c802717fc12680128013001401284bb003600240138877139d009e00c8004803f273c3c189c08037001400f85e70036002401284bb129e238c758804d0fd626747518333260e25f42f489c0803700240128005229a006c00480050b7a009c4a7899d21da1fac751832704fa0c2c4e787531e721fdc4e94027800a12ec012401b803e006c00286b70012009435484bb129e2744332802704c2117c038805d085e27043a993070cd61c9c3ff87fd15da1c64135921b0abe05cc0f04027800a1994004802509762744354897d126e096c3368333128e1ffc3fe81cf15da1d5438c8031093210bc4e0844b21020ce4136853880370bdc00485d90afa009c0ff857b039e126400d402785ee0984807805d04620544157401f801200944ec84bb0009006e034812d007e036407a40099da63af400280091386006625e80248013002436981c4801319ac38780dd000a179c364809d087216f438780d5004e18e431f86650e722502002c035019a0024033800502ae4bcc3fd8eb3003200940478439258e055406a81df006d00660048067006a0334002815725e61ff433586ab0032052c21880b100c6063c0c6874b01f604d412a801a803300d4002810d21d6047c04d4005828600240338431006a03340a4866b0bce1aac031823d01f6001412a8025072e010413081351dba1ff400c8255004a0e5c2df801e8083405484180d505fe088c8934005806a033400480670bce05140028035019a0024033806302e208f407d85e70ffe2bb43a18041021210cc2fd8121029a0c4c0d7821302be016c914855f20f2063a020c7ff15da001401a80cd0012019c0318171047a03ec47e818f00f602c40908181004900160b880630012019c2188035019a0524276866b0bce1aac0bd8141026a05b400288971dba096c24287ff0ffa1cfc3aa879100320a1c22e82b705723e541b888b90212490c7d3827104de02c411b802500d6075a004c035019a002402081571da613540a54041801200d426780cc80130024020801b00be03ec769814b006a03340ee879e803700d4086801a80bf17a4020c135006a03342f38edd0ffe01040a5800902e21fec75987b101f6)) (q (ReplayFast.packedGroup 5 0x1060008697022a0944088869b0cf613b4020800100ee13ca020c69b04f2022c01d80288017000412440058016001201fc00b013d00ee00582208073002c19f4035801602ea019c00b099900c6005833c8057002c10a4029801613aa013c00b01990086005895a803b002c477401b801627aa00bc08d016a091406d804f002d004625c8006801f002c04f80d72691003605a80b8800f0004003800b13c6003418583b301ba267a006c00b12a2278c0068001013a003c325899f02b618cc02889dd012203542f586690986192414f400f80161ad400781550102065416b80ea801f002c4bf895113c6055c521899e801b2544005891f13c6003c4e181670ff63acc1898157001a41c40aa899e801f3af4006c001000f002c006800f000623941178007159a13ac5068951050200940c589db02ba051c6e980f10415003e00789cf133e270c11e8950801f002c4f1400d8016124c4f1800d001e0764006800f139e1e7c4cf400f8bd2010c007400d8cf2003435b800301d6099402180a504ee04440d09300801b267c4e7800d001603f40ec879e801b002c4a88a4313c5002e000819b09d204dc00080e90016003479981c301350036005800101d221dc05b831d000e00245668f83058a237407780e101da0ba419482a28017000443b80b70d660c6c0748029039d001e0048001000e21dc0364007801a002400884eb0016117c06181f1000d002e004800b002213ac00080e503d2009409c8280801b00240058011141a13ac35b8001001a006c19282b50cf6098401280390a5603cc320401b8112040402a400d8012002c00884eb0002003400d832504a21a8c00e86af1dd60a4c10f83f08037028435b831501a6264c06880c500c20152006c0030012002c0088a0d09d6000400d8261062a01cc0cb8d7d00ea0094006805480370024005801109d6000400d8697003a07c4460810f04060a4a00ec3250002086c08c822500a9006e0008009030d004600082850cea03a40c9870b0d39002e000800a80131adc0008009026e1264008401390de052a004c6b70002002407180e9002313ac0d681ce801b2abc149829b0c81002600080090066002e01e81ce8013019400080a100061adc1508009033608d40a980250a3e2834005864101422abc91a82a6801702841c0824f012d0026000810b0002019400184eb0276033c00480a105422abc1c580250276031c0738130801313ac33a80650d6e099c35b80f505ae0d62002c9d909720332001c0030002066c04a82cb01d20f44049817f0309000e001800102c2000480a91110042015a001c1bd00020bdc125809304c2405401082b28003) (ReplayFast.packedGroup 4 0xda00dca83000d003e3458378800b001c0028001074a028435a80270042003c01281f3033200f4145804b006a0074083833901ee006a007c027097a001a005c007001e002c00080a1097a009404681b1022e0a2c1058249043207049a281830181002e000800703a6002c1248247007a0e6c14581051dd600aa007c0070016003c014803f005a121400384f321ea00ba016c001005a003c01f8007169a08d40e9402d801e00a4249800700820004022802d0ef90106000800f0052001c0208473169202a40e94041825e001c93b83dd0ef900b600080a1008e011405980a7015a3a4c15481170dfa2a74012400f80c6003c0e6801f0135002e4b48fe70016021200fc0dd0e1d003e0b880010126009c0038227099e04cc07d825d03f204840dc853a801b00040718007000a0004344810502221a542af801f0002038c00384c7005a000c020818f00c6042404c80fb0cce1ffc400825d0f861c941a187c70a9a019c1a9815f0e8202f40078121001a090c04182ff01ae048a007c669001d010600080e3002100b600384b90059007e00080e3023a052c4e8894f13a60c0448e85c30bd61e2c338899d12fa1adc001826110de03ac00f402d831e05c403181db0131005e1618017005a0d2c145401780fa082a005c0010d2e01d402080170015))) (q (q (ReplayFast.packedGroup 3 0x3600880fb000200440038005001a133c25b879f01ae067401282ed03ba081c0fd8120801b0004003800b093e00340048909002e0322004c00500320024007806701f608f4031400f801e00640a540098002006400780090d6e001c0478025011a00f40cc92b7038e0a9200cc0010016003c00280070022006400180331382047448e88e30cd617bc36587fb0dfe3ac44a74019800e0064008800f0036032c4ce401b8002002c0c58011001e0014000811d123a26747e489d0801f006c01280010d6a002c21c803b041643ac14a81990936003c03c813f0045006e00384bd00ce007c00281df00361fec759803901aa) (ReplayFast.packedGroup 2 0x18c189816d01fe048200ac00b000a003c00384b90002047439d400d801a006400a81331339005600c8017000e001426780090016006c00a89410cca24240008111020a26844d185c31039006e0378019802e00340038005099e002418580cb0eca08ec06a84bd004a43a44a74017801a052c007cebd0011)) (q (ReplayFast.packedGroup 1 0x544a780130cca3ac481c82cd0fd619a44be8ea313a600c483740098022001e0008007001e052c004800d0086032200ac001000a0034001801502e2) (ReplayFast.packedGroup 0 0x810b0002001400780090016047448e85ef000e003400188e30b92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26731 : (runProg 6 (evenMask 217) (s26731,get4 s26731 0) p26731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h74 h78 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s26731 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1125,Z5686,Z1125,Z1125⟩,⟨Z2045,Z6936,Z2045,Z2045⟩,⟨(R u117 Z2847 117),Z7635,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z277 u66 66),(R (R Z4456 u32 32) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1349,Z6206,Z1349,Z1349⟩,⟨Z2240,Z7196,Z2240,Z2240⟩,⟨(R u121 Z3038 121),Z7805,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z711 15),Z5167,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1564,Z6494,Z1564,Z1564⟩,⟨Z2472,Z7310,Z2472,Z2472⟩,Z3337⟩,⟨⟨Z970,(R (R Z5438 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6782,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2710 124),Z7444,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4200,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1164,Z5822,Z1164,Z1164⟩,⟨Z2067,Z6974,Z2067,Z2067⟩,⟨Z2899,Z7671,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z352 4),Z4616,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1381,Z6294,Z1381,Z1381⟩,⟨(R u46 Z2299 46),Z7227,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u15 Z729 15),(R (R Z5241 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6594,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2506 u110 110),Z7347,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3422⟩,⟨⟨(R u68 Z1010 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z6822,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z7462,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4300 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1211,Z6006,Z1211,Z1211⟩,⟨(R u121 Z2126 121),Z7006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z7710,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,Z4708,Z517,Z517⟩,⟨(R (R Z1420 u32 32) u60 60),Z6350,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),Z7252,(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z859,(R (R (R Z5327 u32 32) u90 90) u96 96),Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z6672 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2607 u122 122),Z7399,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3534⟩,⟨⟨(R u117 Z1062 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z6861,Z1966,Z1966⟩,⟨(R u53 Z2757 53),Z7504,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4423 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1274 121),Z6078,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z7176,Z2217,Z2217⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7758 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5118 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1490,Z6418,Z1490,Z1490⟩,⟨(R u103 Z2435 103),(R Z7286 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3260⟩,⟨⟨Z935,(R Z5357 u90 90),Z935,Z935⟩,⟨(R u103 Z1802 103),(R Z6730 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2667,Z7424,Z2667,Z2667⟩,Z3586⟩,⟨⟨Z1103,(R (R Z5636 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u103 Z2014 103),Z6909,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2805,Z7567,Z2805,Z2805⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3922 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z5692,Z1129,Z1129⟩,⟨(R Z2052 u39 39),Z6943,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2872,Z7644,Z2872,Z2872⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4465 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1367,Z6226,Z1367,Z1367⟩,⟨(R Z2264 u42 42),Z7203,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3083 124),Z7815,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u15 Z715 15),Z5183,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1568,Z6526,Z1568,Z1568⟩,⟨Z2487,Z7317,Z2487,Z2487⟩,Z3353⟩,⟨⟨(R u4 Z980 4),Z5447,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z6786,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2723 53),Z7448,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4232,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,Z5846,Z1177,Z1177⟩,⟨Z2073,(R Z6981 u64 64),Z2073,Z2073⟩,⟨Z2903,Z7676,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),Z4636,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1387,Z6306,Z1387,Z1387⟩,⟨Z2334,Z7232,Z2334,Z2334⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z767 15),Z5277,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u1 Z1663 1),Z6618,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7356,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩,⟨⟨(R u68 Z1016 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z6831,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z7468,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4324,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R Z6026 u64 64),Z1221,Z1221⟩,⟨(R u106 (R u74 Z2177 74) 106),Z7010,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2928 57),Z7733,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),Z5065,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,Z6370,Z1450,Z1450⟩,⟨(R u15 Z2405 15),Z7260,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3211⟩,⟨⟨Z885,(R Z5334 u90 90),Z885,Z885⟩,⟨(R u106 Z1746 106),(R Z6688 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,Z7403,Z2623,Z2623⟩,Z3548⟩,⟨⟨(R u117 Z1069 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),Z6871,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2762 53),Z7514,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3803⟩⟩,⟨⟨⟨Z228,(R (R Z4437 u32 32) u96 96),Z228,Z228⟩,⟨Z1290,(R Z6097 u64 64),Z1290,Z1290⟩,⟨Z2222,Z7180,Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R Z7768 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5122 u32 32) u96 96),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1498,Z6442,Z1498,Z1498⟩,⟨(R u103 Z2444 103),Z7293,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3293⟩,⟨⟨Z942,(R Z5390 u90 90),Z942,Z942⟩,⟨Z1815,Z6753,Z1815,Z1815⟩,⟨Z2679,Z7428,Z2679,Z2679⟩,Z3594⟩,⟨⟨Z1108,(R (R Z5641 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u103 Z2021 103),(R Z6916 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2810 53),(R Z7577 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4140 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z5794,Z1146,Z1146⟩,⟨(R u103 Z2058 103),Z6951,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2883 u64 64),(R Z7651 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4488,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1372,Z6254,Z1372,Z1372⟩,⟨(R u106 Z2269 106),Z7208,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z3087 124),Z7834,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5209 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1572 15),Z6544,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2497,Z7333,Z2497,Z2497⟩,Z3372⟩,⟨⟨(R u4 Z987 4),Z5481,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6791,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7453,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4256 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z6991 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,(R Z7686 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z373 68),Z4652,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z6318,Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z7238,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z811,Z5291,Z811,Z811⟩,⟨(R u65 Z1692 65),Z6634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z7367,Z2576,Z2576⟩,Z3493⟩,⟨⟨(R u53 Z1032 53),(R (R Z5589 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1935 46),Z6839,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2749 117),Z7476,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4372 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1231,Z6042,Z1231,Z1231⟩,⟨Z2196,Z7020,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z7739,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5080 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z6394,Z1471,Z1471⟩,⟨Z2413,Z7265,Z2413,Z2413⟩,(R Z3235 u64 64)⟩,⟨⟨Z897,(R (R (R Z5345 u32 32) u90 90) u96 96),Z897,Z897⟩,⟨(R Z1761 u66 66),(R Z6712 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2649,Z7411,Z2649,Z2649⟩,Z3568⟩,⟨⟨Z1088,(R (R Z5626 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u103 Z2005 103),(R Z6877 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2782 117),Z7525,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3827⟩⟩,⟨⟨⟨Z251,(R (R Z4443 u32 32) u96 96),Z251,Z251⟩,⟨Z1303,Z6170,Z1303,Z1303⟩,⟨Z2230,Z7188,Z2230,Z2230⟩,⟨(R u57 Z3014 57),Z7782,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z692 78),Z5130,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1507,Z6454,Z1507,Z1507⟩,⟨(R u46 Z2456 46),Z7297,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R u124 Z3302 124)⟩,⟨⟨Z956,(R Z5401 u90 90),Z956,Z956⟩,⟨(R u4 Z1827 4),Z6758,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2694 124),(R Z7433 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3620⟩,⟨⟨Z1116,(R (R Z5646 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u103 Z2025 103),Z6924,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2833 117),Z7591,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4184,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z5802,Z1158,Z1158⟩,⟨(R u103 Z2062 103),Z6968,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2894,Z7661,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z345 4),Z4508,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1376,Z6274,Z1376,Z1376⟩,⟨(R u124 (R u106 Z2280 106) 124),Z7213,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 Z3097 124),(R Z7848 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5235 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1594,Z6564,Z1594,Z1594⟩,⟨(R Z2501 u110 110),Z7340,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3378⟩,⟨⟨(R u68 Z1002 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1888 53),Z6800,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z7458,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4268 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1203 u32 32),Z5982,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7000 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2911,(R Z7696 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z384,Z4676,Z384,Z384⟩,⟨Z1396,Z6338,Z1396,Z1396⟩,⟨(R u46 Z2351 46),Z7246,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3158⟩,⟨⟨(R u65 Z845 65),Z5308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z6652 u64 64),Z1712,Z1712⟩,⟨Z2585,Z7386,Z2585,Z2585⟩,Z3503⟩,⟨⟨(R u117 Z1053 117),(R (R Z5593 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1947,(R Z6855 u64 64),Z1947,Z1947⟩,⟨Z2753,(R Z7482 u64 64),Z2753,Z2753⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4408,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,Z6058,Z1235,Z1235⟩,⟨Z2209,Z7034,Z2209,Z2209⟩,⟨(R u121 Z2941 121),Z7748,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z633 78),Z5107,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,Z6406,Z1476,Z1476⟩,⟨Z2428,Z7276,Z2428,Z2428⟩,Z3247⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R (R Z5350 u32 32) u90 90) u96 96),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R Z1788 u39 39),Z6722,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2661,Z7415,Z2661,Z2661⟩,Z3581⟩,⟨⟨Z1098,(R (R Z5631 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u103 Z2010 103),Z6905,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2786 117),Z7540,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z4448 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1314 u10 10),Z6186,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2236,Z7192,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7795 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u15 Z707 15),Z5158,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1536 78),Z6474,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2463,Z7304,Z2463,Z2463⟩,Z3317⟩,⟨⟨Z966,(R (R Z5431 u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1834 4),Z6773,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2703 124),Z7438,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3637⟩,⟨⟨Z1120,Z5673,Z1120,Z1120⟩,⟨(R u103 Z2029 103),Z6932,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2843 117),(R Z7604 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1126,Z5687,Z1126,Z1126⟩,⟨Z2046,Z6937,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7641,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z281,(R (R Z4461 u32 32) u96 96),Z281,Z281⟩,⟨Z1351,Z6210,Z1351,Z1351⟩,⟨Z2241,Z7199,Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z7806,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z712 15),Z5170,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1565 15),Z6502,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2479 u64 64),Z7312,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3341⟩,⟨⟨(R u4 Z973 4),(R (R Z5439 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z6783,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,Z7445,Z2715,Z2715⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4204 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,Z5823,Z1165,Z1165⟩,⟨Z2070,Z6976,Z2070,Z2070⟩,⟨Z2900,(R Z7672 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z353 4),Z4624,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1384,Z6295,Z1384,Z1384⟩,⟨(R u46 Z2304 46),Z7228,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u15 Z731 15),(R (R Z5243 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6600 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7351,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u68 Z1012 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6823,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2741 117),Z7465,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4309 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1212,Z6010,Z1212,Z1212⟩,⟨(R u106 Z2164 106),Z7007,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z7716,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z4716,(R (R (R Z540 u73 73) u76 76) u79 79),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨(R u124 Z1429 124),Z6354,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2401,Z7255,Z2401,Z2401⟩,(R Z3206 u122 122)⟩,⟨⟨Z864,(R Z5331 u90 90),Z864,Z864⟩,⟨(R Z1738 u42 42),Z6678,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2608 u122 122),Z7400,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3540⟩,⟨⟨(R u117 Z1064 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R Z6862 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2758 53),Z7510,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4424 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),Z6082,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z7177,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7760,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5119 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1495,Z6422,Z1495,Z1495⟩,⟨(R u103 Z2438 103),Z7290,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3263⟩,⟨⟨Z938,(R Z5361 u90 90),Z938,Z938⟩,⟨(R u103 Z1803 103),Z6749,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2669,Z7425,Z2669,Z2669⟩,Z3589⟩,⟨⟨Z1104,(R (R Z5637 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u103 Z2016 103),Z6911,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2806,Z7572,Z2806,Z2806⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z5696,Z1134,Z1134⟩,⟨(R Z2053 u39 39),Z6944,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2878,Z7646,Z2878,Z2878⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4467 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1368,(R Z6232 u64 64),Z1368,Z1368⟩,⟨(R (R Z2265 u42 42) u60 60),Z7204,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u124 Z3084 124),(R Z7826 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5194 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),(R Z6532 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2488,Z7318,Z2488,Z2488⟩,Z3355⟩,⟨⟨(R u4 Z982 4),Z5449,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6787,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z7450,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4236,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,Z5852,Z1178,Z1178⟩,⟨Z2076,Z6984,Z2076,Z2076⟩,⟨Z2904,(R Z7677 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),Z4644,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1388,Z6310,Z1388,Z1388⟩,⟨Z2336,Z7235,Z2336,Z2336⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5283,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1666 1),Z6622,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7359,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩,⟨⟨Z1018,Z5564,Z1018,Z1018⟩,⟨(R u117 Z1917 117),Z6832,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z7472,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3758⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4344,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1224,(R Z6028 u64 64),Z1224,Z1224⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7013,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u57 Z2929 57),Z7735,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),Z5071,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1452,Z6374,Z1452,Z1452⟩,⟨Z2407,Z7262,Z2407,Z2407⟩,(R Z3232 u64 64)⟩,⟨⟨Z887,(R (R (R Z5340 u32 32) u90 90) u96 96),Z887,Z887⟩,⟨(R u106 Z1749 106),(R Z6706 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2634,Z7405,Z2634,Z2634⟩,Z3550⟩,⟨⟨Z1070,(R (R Z5623 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1975 u110 110),Z6872,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2763 53),Z7516,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3806⟩⟩,⟨⟨⟨Z244,(R (R Z4439 u32 32) u96 96),Z244,Z244⟩,⟨Z1293,(R Z6098 u64 64),Z1293,Z1293⟩,⟨Z2223,Z7182,Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7775 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5123 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R Z6446 u64 64),Z1499,Z1499⟩,⟨(R Z2450 u79 79),Z7294,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u124 Z3295 124)⟩,⟨⟨Z948,(R Z5395 u90 90),Z948,Z948⟩,⟨Z1818,Z6755,Z1818,Z1818⟩,⟨(R Z2691 u60 60),Z7429,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3595⟩,⟨⟨Z1113,(R (R Z5642 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u103 Z2022 103),Z6917,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2817 53),Z7582,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4164,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,Z5795,Z1151,Z1151⟩,⟨(R u103 Z2059 103),Z6957,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2891,Z7657,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z339 4),Z4492,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1373,Z6262,Z1373,Z1373⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7209,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3088 124),(R Z7836 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5222 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1573 15),Z6546,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2498,Z7334,Z2498,Z2498⟩,Z3373⟩,⟨⟨(R u4 Z989 4),Z5483,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z6792 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7454,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,Z5970,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6992,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,(R Z7687 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z377 68),Z4656,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1392,Z6322,Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z7240,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z814 1),Z5302,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6642,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z7369 u64 64),Z2581,Z2581⟩,Z3495⟩,⟨⟨(R u53 Z1038 53),(R (R Z5590 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z6842,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z7477,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4376,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1232 u96 96),Z6046,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,(R Z7021 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R Z7740 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5081 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,(R Z6398 u64 64),Z1472,Z1472⟩,⟨(R u15 Z2414 15),Z7266,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3237⟩,⟨⟨Z903,(R (R (R Z5346 u32 32) u90 90) u96 96),Z903,Z903⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,⟨Z2658,Z7412,Z2658,Z2658⟩,Z3570⟩,⟨⟨Z1090,(R (R Z5627 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u103 Z2007 103),Z6901,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2783 117),Z7528,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3828⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R Z4444 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1310,Z6174,Z1310,Z1310⟩,⟨Z2233,Z7189,Z2233,Z2233⟩,⟨(R u57 Z3015 57),Z7784,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5131,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1509,Z6462,Z1509,Z1509⟩,⟨(R u46 Z2458 46),Z7298,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3304⟩,⟨⟨Z958,(R Z5407 u90 90),Z958,Z958⟩,⟨(R u4 Z1828 4),Z6761,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2697 124),Z7434,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3632⟩,⟨⟨Z1117,(R (R Z5648 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u103 Z2026 103),Z6926,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2834 117),(R Z7596 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4188,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,Z5816,Z1160,Z1160⟩,⟨(R u103 Z2064 103),(R Z6970 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2895,Z7664,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z346 4),Z4512,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,Z6282,Z1377,Z1377⟩,⟨(R u124 (R u106 Z2282 106) 124),Z7218,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u15 Z724 15),(R (R Z5238 u32 32) u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1597,(R Z6566 u64 64),Z1597,Z1597⟩,⟨(R Z2502 u110 110),Z7341,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3380⟩,⟨⟨(R u68 Z1004 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6805 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2737 117),Z7459,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4287 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1207 u32 32),Z5990,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7001,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),Z7699,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4680,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),Z6342,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2356 46),Z7248,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u65 Z849 65),Z5312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z6654,Z1724,Z1724⟩,⟨Z2598,(R Z7387 u64 64),Z2598,Z2598⟩,Z3505⟩,⟨⟨(R u117 Z1056 117),(R (R Z5594 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z7486,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4416,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),Z6062,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z7035 u64 64),Z2212,Z2212⟩,⟨(R u121 Z2942 121),(R Z7753 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z634 78),Z5108,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1479,Z6410,Z1479,Z1479⟩,⟨(R u103 Z2429 103),(R Z7277 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3257⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R (R Z5351 u32 32) u90 90) u96 96),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1793,Z6723,Z1793,Z1793⟩,⟨Z2663,Z7417,Z2663,Z2663⟩,Z3582⟩,⟨⟨Z1099,(R (R Z5632 u32 32) u96 96),Z1099,Z1099⟩,⟨(R u103 Z2011 103),Z6906,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2787 117),Z7552,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z4449 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1341,Z6190,Z1341,Z1341⟩,⟨Z2237,Z7193,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7796 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u15 Z708 15),Z5161,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1546 78),Z6486,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u46 Z2465 46),Z7305,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3321⟩,⟨⟨Z967,(R (R Z5434 u32 32) u96 96),Z967,Z967⟩,⟨(R u4 Z1836 4),Z6779,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2706 124),Z7439,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3639⟩,⟨⟨Z1121,Z5675,Z1121,Z1121⟩,⟨Z2030,Z6933,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7606,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3910 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1127,Z5688,Z1127,Z1127⟩,⟨Z2047,Z6938,Z2047,Z2047⟩,⟨Z2859,(R Z7642 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4463 u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1358,Z6214,Z1358,Z1358⟩,⟨Z2242,Z7200,Z2242,Z2242⟩,⟨(R u121 Z3040 121),(R Z7807 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z713 15),Z5176,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1566,Z6506,Z1566,Z1566⟩,⟨Z2485,Z7313,Z2485,Z2485⟩,Z3351⟩,⟨⟨(R u4 Z976 4),(R (R Z5441 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z6784,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z7446,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,Z5831,Z1172,Z1172⟩,⟨Z2071,Z6979,Z2071,Z2071⟩,⟨Z2901,Z7673,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),Z4628,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1385,Z6298,Z1385,Z1385⟩,⟨Z2306,Z7229,Z2306,Z2306⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z758,(R (R Z5245 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1604 u79 79) u96 96),Z6602,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7353,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩,⟨⟨(R u68 Z1013 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6827,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2742 117),Z7466,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4312 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1215,Z6018,Z1215,Z1215⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z7008 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2922 57),Z7718,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z4732,(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6358,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2402,(R Z7256 u64 64),Z2402,Z2402⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z879,(R Z5332 u90 90),Z879,Z879⟩,⟨(R u106 Z1740 106),Z6682,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2610 u122 122),Z7401,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3546⟩,⟨⟨(R u117 Z1065 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1972 u110 110),Z6866,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2760 53),(R Z7511 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4433 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z6090,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z7178,Z2220,Z2220⟩,⟨(R u57 Z2953 57),(R Z7762 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5120 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1496,Z6426,Z1496,Z1496⟩,⟨Z2439,(R Z7291 u64 64),Z2439,Z2439⟩,(R u124 Z3291 124)⟩,⟨⟨Z940,(R Z5383 u90 90),Z940,Z940⟩,⟨Z1805,Z6750,Z1805,Z1805⟩,⟨Z2672,Z7426,Z2672,Z2672⟩,Z3591⟩,⟨⟨Z1105,(R (R Z5638 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u103 Z2018 103),Z6914,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2807 53),Z7575,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4137 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,Z5789,Z1135,Z1135⟩,⟨(R Z2055 u39 39),(R Z6945 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2880 u64 64),Z7649,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4468 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1369,Z6234,Z1369,Z1369⟩,⟨(R (R Z2266 u42 42) u60 60),Z7205,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3085 124),Z7830,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1570 15),Z6534,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2489,Z7326,Z2489,Z2489⟩,Z3357⟩,⟨⟨(R u4 Z984 4),Z5452,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z6788,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z7451,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4240,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,Z5954,Z1179,Z1179⟩,⟨Z2082,Z6989,Z2082,Z2082⟩,⟨Z2905,Z7679,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z371 68),Z4648,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1389,Z6314,Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z7236,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z799 78),Z5288,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1668 1),(R Z6626 u64 64),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7360,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨Z1023,Z5570,Z1023,Z1023⟩,⟨Z1924,Z6833,Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R Z7473 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3760⟩⟩,⟨⟨⟨Z175,Z4356,Z175,Z175⟩,⟨(R Z1229 u96 96),Z6034,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,Z7014,Z2189,Z2189⟩,⟨(R u121 Z2935 121),Z7736,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),Z5072,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z6378,Z1469,Z1469⟩,⟨(R u15 Z2408 15),Z7263,(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3233 u64 64)⟩,⟨⟨Z888,(R (R (R Z5343 u32 32) u90 90) u96 96),Z888,Z888⟩,⟨(R u106 Z1752 106),(R Z6708 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2635,Z7408,Z2635,Z2635⟩,Z3563⟩,⟨⟨Z1076,(R (R Z5624 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1976 u110 110),(R Z6873 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2780 117),Z7520,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4440 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1299,(R Z6099 u64 64),Z1299,Z1299⟩,⟨Z2224,Z7185,Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z7776,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5125 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1500,(R Z6448 u64 64),Z1500,Z1500⟩,⟨Z2454,Z7295,Z2454,Z2454⟩,(R u124 Z3296 124)⟩,⟨⟨Z950,(R Z5397 u90 90),Z950,Z950⟩,⟨(R u4 Z1822 4),Z6756,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u60 60),Z7431,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3596⟩,⟨⟨Z1114,(R (R Z5643 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u103 Z2023 103),Z6920,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2819 53),Z7586,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4168,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1156,Z5796,Z1156,Z1156⟩,⟨(R u103 Z2060 103),(R Z6958 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2892,(R Z7659 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z340 4),Z4496,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1374,Z6266,Z1374,Z1374⟩,⟨(R u124 Z2274 124),Z7210,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3095 124),(R Z7841 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u15 Z721 15),Z5229,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1590,Z6550,Z1590,Z1590⟩,⟨Z2499,Z7335,Z2499,Z2499⟩,Z3375⟩,⟨⟨(R u4 Z990 4),Z5489,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z7455,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,Z5974,Z1186,Z1186⟩,⟨(R u57 Z2102 57),Z6996,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2909,Z7689,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z378 68),Z4660,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,Z6326,Z1393,Z1393⟩,⟨Z2347,Z7242,Z2347,Z2347⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z840 65),Z5303,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6646,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7371,Z2582,Z2582⟩,Z3498⟩,⟨⟨(R u53 Z1041 53),(R (R Z5591 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1939 46),(R Z6847 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2751 117),(R Z7478 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4396,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1233 u96 96),Z6050,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2204,(R Z7026 u64 64),Z2204,Z2204⟩,⟨(R u121 Z2939 121),Z7742,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,(R (R Z5089 u32 32) u96 96),Z599,Z599⟩,⟨Z1473,(R Z6400 u64 64),Z1473,Z1473⟩,⟨(R u15 Z2417 15),Z7269,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3245⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1773,Z6716,Z1773,Z1773⟩,⟨Z2659,Z7413,Z2659,Z2659⟩,Z3575⟩,⟨⟨Z1093,(R (R Z5628 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u103 Z2008 103),Z6902,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2784 117),(R Z7530 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4445 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1311 u10 10),Z6178,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2234,Z7190,Z2234,Z2234⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7786 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5136,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1518,Z6466,Z1518,Z1518⟩,⟨Z2459,Z7299,Z2459,Z2459⟩,(R u124 Z3307 124)⟩,⟨⟨Z961,(R Z5411 u90 90),Z961,Z961⟩,⟨(R u4 Z1831 4),Z6762,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2700 124),Z7435,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3633⟩,⟨⟨Z1118,(R (R Z5649 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u103 Z2027 103),Z6929,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7599,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4192 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,Z5817,Z1161,Z1161⟩,⟨(R u103 Z2065 103),Z6972,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2896,Z7665,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z347 4),Z4596,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1378,Z6286,Z1378,Z1378⟩,⟨(R u124 Z2285 124),Z7221,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u15 Z725 15),(R (R Z5239 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6568 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2503 u110 110),(R Z7342 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3382⟩,⟨⟨(R u68 Z1006 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6818,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R Z7460 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4288 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1208 u32 32),Z5998,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z7003,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),(R Z7704 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R Z1418 u60 60),(R Z6346 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2362 46),Z7249,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z6666,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2599,(R Z7396 u64 64),Z2599,Z2599⟩,Z3530⟩,⟨⟨(R u117 Z1058 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z6857,Z1962,Z1962⟩,⟨(R u53 Z2755 53),(R Z7487 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4420,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),Z6070,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,(R Z7036 u64 64),Z2215,Z2215⟩,⟨(R u121 Z2943 121),Z7754,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z635 78),Z5113,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,Z6412,Z1484,Z1484⟩,⟨(R u103 Z2432 103),Z7281,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3258⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5355 u90 90),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u103 Z1796 103),Z6725,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2665,Z7421,Z2665,Z2665⟩,Z3583⟩,⟨⟨Z1101,(R (R Z5633 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u103 Z2012 103),Z6907,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2788 117),Z7555,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R Z4452 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1346,Z6194,Z1346,Z1346⟩,⟨Z2238,Z7194,Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z7797,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z709 15),Z5163,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6490 u64 64),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u46 Z2467 46),(R Z7306 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3323⟩,⟨⟨Z968,(R (R Z5435 u32 32) u96 96),Z968,Z968⟩,⟨(R u4 Z1837 4),Z6780,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2707 124),Z7441,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3641⟩,⟨⟨Z1123,Z5680,Z1123,Z1123⟩,⟨Z2042,Z6934,Z2042,Z2042⟩,⟨(R u117 Z2845 117),Z7621,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3914,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,Z5691,Z1128,Z1128⟩,⟨Z2050,Z6940,Z2050,Z2050⟩,⟨Z2866,Z7643,Z2866,Z2866⟩⟩,⟨⟨Z310,(R (R Z4464 u32 32) u96 96),Z310,Z310⟩,⟨Z1364,Z6222,Z1364,Z1364⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z7201 u64 64),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u121 Z3041 121),(R Z7811 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z714 15),Z5179,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1567 15),Z6514,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2486,Z7314,Z2486,Z2486⟩,Z3352⟩,⟨⟨(R u4 Z978 4),(R (R Z5442 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z6785,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z7447,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,Z5837,Z1176,Z1176⟩,⟨Z2072,Z6980,Z2072,Z2072⟩,⟨Z2902,Z7675,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z365 68),Z4632,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1386,Z6302,Z1386,Z1386⟩,⟨Z2321,Z7230,Z2321,Z2321⟩,Z3105⟩,⟨⟨(R u15 Z765 15),(R (R Z5246 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1659,Z6606,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7354,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩,⟨⟨(R u68 Z1015 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6828 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2743 117),(R Z7467 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4320 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1218,Z6022,Z1218,Z1218⟩,⟨(R u106 (R u74 Z2171 74) 106),Z7009,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z2927 57),Z7721,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5060 u32 32) u96 96),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1447,Z6362,Z1447,Z1447⟩,⟨Z2404,Z7259,Z2404,Z2404⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z882,(R Z5333 u90 90),Z882,Z882⟩,⟨(R u106 Z1743 106),(R Z6686 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2611 u122 122),Z7402,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3547⟩,⟨⟨(R u117 Z1067 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6867,Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z7512,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3799⟩⟩,⟨⟨⟨Z225,(R (R Z4436 u32 32) u96 96),Z225,Z225⟩,⟨(R (R Z1282 u73 73) u90 90),Z6094,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2221,Z7179,Z2221,Z2221⟩,⟨(R u57 Z2955 57),(R Z7767 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5121 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1497,Z6430,Z1497,Z1497⟩,⟨(R u103 Z2441 103),(R Z7292 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3292⟩,⟨⟨Z941,(R Z5386 u90 90),Z941,Z941⟩,⟨(R u103 Z1808 103),Z6752,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,Z7427,Z2678,Z2678⟩,Z3593⟩,⟨⟨Z1107,(R (R Z5639 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u103 Z2020 103),Z6915,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2808 53),Z7576,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4139 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z5790,Z1137,Z1137⟩,⟨Z2056,Z6948,Z2056,Z2056⟩,⟨(R Z2881 u64 64),Z7650,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,Z4484,Z334,Z334⟩,⟨Z1370,Z6238,Z1370,Z1370⟩,⟨(R (R Z2268 u42 42) u60 60),Z7207,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 Z3086 124),(R Z7832 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5206 u90 90),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1571,Z6538,Z1571,Z1571⟩,⟨Z2490,Z7332,Z2490,Z2490⟩,Z3359⟩,⟨⟨(R u4 Z986 4),Z5476,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z6790,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z7452 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4248,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,Z5962,Z1180,Z1180⟩,⟨Z2083,Z6990,Z2083,Z2083⟩,⟨Z2906,(R Z7681 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z372 68),Z4651,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,Z6316,Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z7237 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z5290,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z6630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7361 u64 64),Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u53 Z1027 53),Z5583,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,Z6837,Z1931,Z1931⟩,⟨(R u117 Z2748 117),Z7474,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4369 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1230 u96 96),Z6038,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2194,(R Z7015 u64 64),Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z7738,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z6382,Z1470,Z1470⟩,⟨(R u15 Z2411 15),(R Z7264 u64 64),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R Z3234 u64 64)⟩,⟨⟨Z891,(R (R (R Z5344 u32 32) u90 90) u96 96),Z891,Z891⟩,⟨(R u106 Z1755 106),(R Z6710 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2639,Z7409,Z2639,Z2639⟩,Z3566⟩,⟨⟨Z1087,(R (R Z5625 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u103 Z2004 103),Z6875,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2781 117),Z7522,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4441 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1301,(R Z6100 u64 64),Z1301,Z1301⟩,⟨Z2228,(R Z7187 u64 64),Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R Z7781 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5126 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1505,Z6450,Z1505,Z1505⟩,⟨(R u46 Z2455 46),Z7296,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R u124 Z3301 124)⟩,⟨⟨Z952,(R Z5398 u90 90),Z952,Z952⟩,⟨(R u4 Z1825 4),Z6757,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,Z7432,Z2693,Z2693⟩,Z3613⟩,⟨⟨Z1115,(R (R Z5645 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u103 Z2024 103),Z6923,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2821 53),(R Z7587 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4176,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1157,Z5801,Z1157,Z1157⟩,⟨(R u103 Z2061 103),Z6965,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2893,Z7660,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z341 4),Z4500,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1375,Z6270,Z1375,Z1375⟩,⟨(R u124 Z2276 124),Z7212,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3096 124),(R Z7847 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u15 Z722 15),Z5233,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1592,Z6562,Z1592,Z1592⟩,⟨Z2500,Z7337,Z2500,Z2500⟩,Z3376⟩,⟨⟨(R u68 Z999 68),Z5492,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6798,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z7456,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1198,Z5978,Z1198,Z1198⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6999,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2910,Z7691,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z379 68),Z4668,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z6330,Z1394,Z1394⟩,⟨(R u46 Z2350 46),Z7245,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z6650 u64 64),Z1706,Z1706⟩,⟨Z2583,Z7375,Z2583,Z2583⟩,Z3501⟩,⟨⟨(R u53 Z1043 53),(R (R Z5592 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u46 Z1942 46),Z6850,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2752 117),Z7480,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4400,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1234 u96 96),Z6054,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2207,(R Z7030 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R Z7747 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5102 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1474,Z6402,Z1474,Z1474⟩,⟨(R u15 Z2420 15),Z7270,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3246⟩,⟨⟨(R Z913 u66 66),(R (R (R Z5348 u32 32) u90 90) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1787 u39 39),Z6719,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2660,Z7414,Z2660,Z2660⟩,Z3579⟩,⟨⟨Z1097,(R (R Z5630 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u103 Z2009 103),Z6904,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2785 117),(R Z7538 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z4447 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1313 u10 10),Z6182,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2235,Z7191,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7790 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u15 Z706 15),Z5157,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1534 78),Z6470,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2461,Z7301,Z2461,Z2461⟩,(R Z3314 u96 96)⟩,⟨⟨Z964,(R (R Z5418 u32 32) u96 96),Z964,Z964⟩,⟨(R u4 Z1833 4),Z6764,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2701 124),Z7436,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3635⟩,⟨⟨Z1119,(R (R Z5652 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u103 Z2028 103),(R Z6931 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2836 117),Z7602,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z88,Z4196,Z88,Z88⟩,⟨Z1163,Z5821,Z1163,Z1163⟩,⟨(R u103 Z2066 103),Z6973,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2897,(R Z7666 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z351 4),Z4608,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1379,Z6293,Z1379,Z1379⟩,⟨Z2295,(R Z7226 u64 64),Z2295,Z2295⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R u15 Z728 15),(R (R Z5240 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1601 u96 96),Z6570,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2504 u110 110),Z7345,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3384⟩,⟨⟨(R u68 Z1008 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z6821,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z7461,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4291 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1209,Z6002,Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z7004,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z7706,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4704,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6348 u64 64),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z7251,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,Z3199⟩,⟨⟨(R u65 Z854 65),(R Z5325 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z6670 u64 64),Z1735,Z1735⟩,⟨Z2602,Z7398,Z2602,Z2602⟩,Z3531⟩,⟨⟨(R u117 Z1059 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6860,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z7501,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4421 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),Z6074,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z7173,Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z7757,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z5115 u32 32) u96 96),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1485,Z6414,Z1485,Z1485⟩,⟨Z2433,(R Z7282 u64 64),Z2433,Z2433⟩,Z3259⟩,⟨⟨Z917,(R Z5356 u90 90),Z917,Z917⟩,⟨(R u103 Z1797 103),Z6728,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,Z7423,Z2666,Z2666⟩,Z3585⟩,⟨⟨Z1102,(R (R Z5634 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u103 Z2013 103),Z6908,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2789 117),Z7558,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z4453 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1347,Z6202,Z1347,Z1347⟩,⟨Z2239,Z7195,Z2239,Z2239⟩,⟨(R u121 Z3037 121),Z7801,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z710 15),Z5165,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,(R Z6492 u64 64),Z1553,Z1553⟩,⟨(R u46 Z2469 46),Z7308,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3331⟩,⟨⟨Z969,(R (R Z5436 u32 32) u96 96),Z969,Z969⟩,⟨(R u4 Z1838 4),Z6781,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2709 124),Z7442,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3642⟩,⟨⟨Z1124,Z5681,Z1124,Z1124⟩,⟨Z2044,Z6935,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7626 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26731 ok26731)
