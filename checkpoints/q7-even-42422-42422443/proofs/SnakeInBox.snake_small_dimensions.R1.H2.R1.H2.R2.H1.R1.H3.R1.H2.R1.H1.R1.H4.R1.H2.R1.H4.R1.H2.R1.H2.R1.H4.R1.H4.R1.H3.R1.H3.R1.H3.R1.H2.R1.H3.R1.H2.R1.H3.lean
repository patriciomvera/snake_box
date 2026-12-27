import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s30801 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342663) (lf 7010555462912068419604) (lf 548869)) (node (lf 11476983971) (lf 1135020364855738446) (lf 11476983971) (lf 11476983971)) (node (lf 4228325425) (lf 125351037141022) (lf 4228325425) (lf 4228325425)) (node (lf 6510288929) (lf 981896877409255500) (lf 6510288929) (lf 6510288929))) (node (node (lf 5033271307) (lf 3187075) (lf 7231979443291280621590) (lf 5033271307)) (node (lf 6862972516324592599178) (lf 1135039055815114757) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 94564845781036) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1080989263351119972) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422724115) (lf 119852807471109) (lf 8117396142730743578656) (lf 3422724115)) (node (lf 97318524526737) (lf 131948911968284) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405666967695) (lf 837768493582991412) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566517) (lf 8117315066942334484492) (lf 8389566517) (lf 8389566517))) (node (node (lf 119859250946194) (lf 8926183478) (lf 8117414170323392626744) (lf 119859250946194)) (node (lf 105015911211163) (lf 981879282806915102) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 131948912361526) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162395) (lf 6493992582353198022670) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7231979442191768993812) (lf 1204363)) (node (lf 8412526037914533249156) (lf 138547525812308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5033746499) (lf 119855223881758) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971941) (lf 9298239990318203011150) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 42334217805837) (lf 3244417) (lf 7969714100451206758426) (lf 42334217805837)) (node (lf 103915460059277) (lf 123151745007644) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 9298185928430976794668) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 8117206980551277395980) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 918828890909671468) (lf 8117459193125526880288) (lf 810731505810817156)) (node (lf 92484965266054652776169490) (lf 1026932871938015260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 101553901350691461298454544) (lf 98964502904884) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980476124) (lf 7231979437793722482700) (lf 16980476124) (lf 16980476124))) (node (node (lf 51129505521685) (lf 102263641784378) (lf 7969930291925018607676) (lf 51129505521685)) (node (lf 4094074925) (lf 1135002771930857502) (lf 4094074925) (lf 4094074925)) (node (lf 14698504347) (lf 102261427175482) (lf 14698504347) (lf 14698504347)) (node (lf 3326241) (lf 8560145012202737745934) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7010456384819777716246) (lf 1105927)) (node (lf 7046766631) (lf 9060728918) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 8264925065921484406828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208364209916567371814) (lf 123153758814292) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 113811198713999) (lf 102263641554972) (lf 7969840201240773361690) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 1135001672419213340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 7600896323561772761134) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194287) (lf 6124994649384040972300) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 8117360117232259432486) (lf 3825410071)) (node (lf 103915996881045) (lf 138546787287068) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966728) (lf 1080966172666970166) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3162371) (lf 8117234003248553295886) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 102263507894330) (lf 8560226106682844512324) (lf 34636831121431)) (node (lf 138551150198956) (lf 119852807667742) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057741) (lf 1026922976467779642) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195187) (lf 6493947549655459119124) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1384583) (lf 3309929) (lf 8560009908611962896406) (lf 1384583)) (node (lf 15637881001) (lf 123154228822112) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 8264979109117012951084) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 9298167939321234718810) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 131950455947292) (lf 7674584212968361459744) (lf 5436088337)) (node (lf 131403519221903) (lf 837768490630152220) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 95665968021550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 6493974566855176880140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942553) (lf 981883680853491717) (lf 7231970450385677025328) (lf 14563942553)) (node (lf 3825655861) (lf 125351171489820) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 8456405046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3260685) (lf 6789095451536813932558) (lf 3260685) (lf 3260685))) (node (node (lf 2214846481) (lf 1080976068271767557) (lf 2214846481) (lf 2214846481)) (node (lf 34638576082975) (lf 112155958018078) (lf 34638576082975) (lf 34638576082975)) (node (lf 138553499295948) (lf 1026932871938080844) (lf 138553499295948) (lf 138553499295948)) (node (lf 3473723) (lf 7231844334202947633172) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 8560081965106489327636) (lf 286731)) (node (lf 55528357404707) (lf 119852807913477) (lf 55528357404707) (lf 55528357404707)) (node (lf 516145) (lf 8456405022) (lf 516145) (lf 516145)) (node (lf 15101304993) (lf 1026932873683042380) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476770955) (lf 3416479) (lf 8560145016600784257046) (lf 11476770955)) (node (lf 26941055082509) (lf 131950456062064) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1080958476085805100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 138546921832550) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 131950455947294) (lf 8117414157129253093408) (lf 10403111059)) (node (lf 132503030833321) (lf 102260219002908) (lf 132503030833321) (lf 132503030833321)) (node (lf 16040714439) (lf 918833285667848244) (lf 16040714439) (lf 16040714439)) (node (lf 1908953) (lf 7231916387398939181068) (lf 1908953) (lf 1908953))) (node (node (lf 18143888236565) (lf 125353251864630) (lf 7305793459875714990136) (lf 18143888236565)) (node (lf 103366643761306) (lf 1135001672419213342) (lf 103366643761306) (lf 103366643761306)) (node (lf 15101272265) (lf 131949851967542) (lf 15101272265) (lf 15101272265)) (node (lf 3440925) (lf 6936768483318561112078) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3473751) (lf 8117450179329202356244) (lf 1597587)) (node (lf 56628540153895) (lf 119852807929861) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624729795) (lf 1135030259721961502) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 131948912230484) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 81000834017453136398098436) (lf 94560953008133) (lf 7010510430214329516058) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 138546786844700) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1080958477025542188) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 98966248267908) (lf 981879282806915077) (lf 8117540257918819696672) (lf 98966248267908)) (node (lf 33538930286629) (lf 112158642372636) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573321) (lf 8855419039062914973748) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104060407996) (lf 8117459182130410602508) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 33537050976269) (lf 1008908580038639674) (lf 7305793463174249873470) (lf 33537050976269)) (node (lf 8389107757) (lf 927840484519739422) (lf 8389107757) (lf 8389107757)) (node (lf 53332555817037) (lf 981886979388653626) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260711) (lf 8117540248023215046670) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3514795) (lf 7969687076654419230742) (lf 581639)) (node (lf 3825606697) (lf 119853613268997) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 810742497772208172) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1135039055815114836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842263877932630150) (lf 8926167068) (lf 7969849208440028119066) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 837765192095219740) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 8855274920576303972398) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913489) (lf 6125012663782550487052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893717) (lf 1008901982968873006) (lf 8117396146029278461990) (lf 5972893717)) (node (lf 101167217803412) (lf 138546787303452) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855446076609906933904) (lf 112155823800374) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3449251) (lf 6493929531958414721038) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 112155823800325) (lf 8117540278809540624454) (lf 34636696870927)) (node (lf 4228341807) (lf 8456159262) (lf 4228341807) (lf 4228341807)) (node (lf 51132995575837) (lf 1135009369001082938) (lf 51132995575837) (lf 51132995575837)) (node (lf 3473717) (lf 7231817312605183361044) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384581) (lf 3506539) (lf 8117315072439892623382) (lf 1384581)) (node (lf 3959808043) (lf 1080989263820882020) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 9297996777246626889772) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1080983764853375066) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 138547525812252) (lf 7231871362397781671968) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 98961818288156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 9298167915131978907694) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919390896) (lf 7231844329804901122060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 32437673631771) (lf 98962892029957) (lf 8117414165925346115632) (lf 32437673631771)) (node (lf 12416622761) (lf 131948912361500) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726246480931749908) (lf 1026940568519524406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244303) (lf 7305604285601620901902) (lf 3244303) (lf 3244303))) (node (node (lf 6509830173) (lf 112158642372613) (lf 6509830173) (lf 6509830173)) (node (lf 69823216672815) (lf 112157031759902) (lf 69823216672815) (lf 69823216672815)) (node (lf 15034171598) (lf 112158642438220) (lf 15034171598) (lf 15034171598)) (node (lf 3375425) (lf 8117288049742616723476) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 8117396136133673811988) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 123154362794068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094042145) (lf 131948912230430) (lf 4094042145) (lf 4094042145)) (node (lf 123709890961617) (lf 9298239989218691383372) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624270987) (lf 3539325) (lf 6125039693076896153626) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 138547525828732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 981879283612598316) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 972881979761164350) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 8455962629) (lf 7674701306558673305632) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 1080966172666970140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781587041621250719886) (lf 918833286875807796) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15571026104) (lf 6936804511016068513804) (lf 15571026104) (lf 15571026104))) (node (node (lf 15944730714125) (lf 8926511158) (lf 7231979464182001549372) (lf 15944730714125)) (node (lf 4094124077) (lf 837765192095219742) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388745191374922) (lf 8043699252721969889338) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3359007) (lf 7010591488410552565774) (lf 3359007) (lf 3359007)))) (node (node (node (lf 106501) (lf 3227993) (lf 8560226080294565445652) (lf 106501)) (node (lf 783718705347707014) (lf 125353251864662) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55530505150531) (lf 1135032458745249822) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132901) (lf 1026940568519524436) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918828891648401540) (lf 95666571690012) (lf 7674638252865355120666) (lf 918828891648401540)) (node (lf 130304812884133) (lf 837764092583575580) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 918829986595913774) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 7010429357724455305228) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517438318590189256710) (lf 94564845453317) (lf 6936768495413189017636) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1135020364117164060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595473) (lf 1008905281033994292) (lf 132505178595473) (lf 132505178595473)) (node (lf 1040509) (lf 8117540246923703418892) (lf 1040509) (lf 1040509))) (node (node (lf 85837127663781805736280084) (lf 1026922978682372154) (lf 8117459209618201296958) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 1026919677798285342) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605909) (lf 8265123232001670463546) (lf 68725718605909) (lf 68725718605909)) (node (lf 3457325) (lf 6789077440436839301140) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3457381) (lf 6789122477532624715798) (lf 1630343)) (node (lf 11879653543) (lf 119855828156506) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 94563637575724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 119855223881814) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973581) (lf 123154228576284) (lf 7969930273233320935450) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 981880382318559260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 918829987267182638) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 7010456379322219577356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 95666438127662) (lf 7674701309857208188966) (lf 10268893333)) (node (lf 34638441930775) (lf 119853613269020) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107619411) (lf 1135019264605519926) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 7231799294908138962958) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850933027127310) (lf 112159246434380) (lf 8560280156475442823248) (lf 10551816850933027127310)) (node (lf 4228309023) (lf 1008908577555300382) (lf 4228309023) (lf 4228309023)) (node (lf 123709890977997) (lf 1135009369135480890) (lf 123709890977997) (lf 123709890977997)) (node (lf 3408183) (lf 8117261028144852451348) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646737) (lf 3359091) (lf 6936804516513626652694) (lf 1646737)) (node (lf 11611234467) (lf 125353252077668) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 8043699245025388494892) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1135026961321525338) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 9060728860) (lf 7010555469509138186272) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 98962892029980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758518798) (lf 1135002772065714222) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958547) (lf 8117288045344570212364) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 1135006071204577332) (lf 8117423173124600873008) (lf 50031738724379)) (node (lf 94905178124558541550665770) (lf 131949851967516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1540279456911474710) (lf 1026943867054456886) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 3227925) (lf 6789122473134578204686) (lf 3227925) (lf 3227925))) (node (node (lf 15033704600) (lf 113255469662213) (lf 15033704600) (lf 15033704600)) (node (lf 12819316910) (lf 1008919572671741982) (lf 12819316910) (lf 12819316910)) (node (lf 53332555800657) (lf 112157031841868) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 8117306064141126238228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 7674692292762348781588) (lf 1138823)) (node (lf 125906229436579) (lf 131948912214021) (lf 125906229436579) (lf 125906229436579)) (node (lf 466977) (lf 1026940568519524382) (lf 466977) (lf 466977)) (node (lf 1013430876934635680) (lf 113256543453262) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1155085) (lf 3441023) (lf 7010483408616565243930) (lf 1155085)) (node (lf 103915728511147) (lf 102258473943068) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 8855446056262632734764) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 5903597691702104670220) (lf 16175177901) (lf 16175177901))) (node (node (lf 83417800140907063963435012) (lf 783720902088310828) (lf 7674728328156437577760) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 112155823800348) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 927840484922605620) (lf 44535523155985) (lf 44535523155985)) (node (lf 1007675) (lf 7231970430594467725324) (lf 1007675) (lf 1007675))) (node (node (lf 51129237069837) (lf 927843786880041018) (lf 8117423179721670639676) (lf 51129237069837)) (node (lf 33539064504349) (lf 1008901980485435422) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696388194831515674) (lf 927843783591706682) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178785) (lf 7231979438893234110478) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3359067) (lf 6125012669280108625942) (lf 1155205)) (node (lf 1384489) (lf 138547391594582) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1135039055815114782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127558718357668) (lf 119855223881812) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 43433863667727) (lf 8925921308) (lf 7010591495007622332442) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 1008900880973791260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 1080959575597170734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 8117234002149041668108) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134634630) (lf 94566456066053) (lf 8117396144929766834212) (lf 10134634630)) (node (lf 93091568025198314593222676) (lf 123151745450012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556881) (lf 1080962875072053300) (lf 123709085556881) (lf 123709085556881)) (node (lf 1024113) (lf 5903624714399380570126) (lf 1024113) (lf 1024113))) (node (node (lf 18144022454295) (lf 1080966174076698682) (lf 7674737355146901635140) (lf 18144022454295)) (node (lf 139100906021037) (lf 98964502642718) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 1008908577958264890) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408175) (lf 7969669061156398088212) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 7305631311597431685142) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1080987064797626464) (lf 12416524453) (lf 12416524453)) (node (lf 109964519030918) (lf 1135001672419295276) (lf 109964519030918) (lf 109964519030918)) (node (lf 909421) (lf 1135039055815114838) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 8926314524) (lf 8560280126788628873242) (lf 2214731789)) (node (lf 105015240155303) (lf 1080959575597105180) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 9298086850338686091310) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507191877809) (lf 7969687071156861091852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 918833285130780677) (lf 7010591507102250238000) (lf 10805780629)) (node (lf 11437260579666835947558) (lf 123152148201500) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 51133264076821) (lf 113258154016822) (lf 51133264076821) (lf 51133264076821)) (node (lf 3293449) (lf 8559964868217642598414) (lf 3293449) (lf 3293449))) (node (node (lf 18144022470673) (lf 1008918475777507404) (lf 18144022470673) (lf 18144022470673)) (node (lf 8523341855) (lf 1135009369000722462) (lf 8523341855) (lf 8523341855)) (node (lf 123160135155916) (lf 927853681880711244) (lf 123160135155916) (lf 123160135155916)) (node (lf 3277113) (lf 6493974571253223391252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7379454317793767374980) (lf 3506547) (lf 8117396137233185439766) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 138547391594598) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 927836089694666796) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1080987064327864416) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 98965106622494) (lf 8560081971703559094304) (lf 7674638256168252850316)) (node (lf 62125695688749) (lf 112155286749212) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448519) (lf 98964502659124) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 8117306059743079727116) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 112155286749189) (lf 8117504237917893689392) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 94561624227870) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 125351171489846) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 7305631307199385174030) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1026933971449659397) (lf 2617548835) (lf 2617548835)) (node (lf 12819316910) (lf 113258154016798) (lf 12819316910) (lf 12819316910)) (node (lf 53332555735073) (lf 8412697194487219961932) (lf 53332555735073) (lf 53332555735073)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 7231916391796985692180) (lf 90119)) (node (lf 93469629776035) (lf 113258624172110) (lf 93469629776035) (lf 93469629776035)) (node (lf 4228325409) (lf 6845792286) (lf 4228325409) (lf 4228325409)) (node (lf 6510223393) (lf 8855446073854818779212) (lf 6510223393) (lf 6510223393))) (node (node (lf 1812062219) (lf 3219847) (lf 7674701301061115166742) (lf 1812062219)) (node (lf 1417261) (lf 1135039056419192944) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1080958476085788716) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 1135032458879664228) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812127763) (lf 119855827861534) (lf 7010609512704666730528) (lf 1812127763)) (node (lf 132503030849709) (lf 138546787041308) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 8855274923874838855732) (lf 13893198023) (lf 13893198023)) (node (lf 7852564565) (lf 6789194529629104635916) (lf 7852564565) (lf 7852564565))) (node (node (lf 119859250946186) (lf 119852807667717) (lf 7674701319752812838968) (lf 119859250946186)) (node (lf 104466222637226) (lf 1008900880973791262) (lf 104466222637226) (lf 104466222637226)) (node (lf 12691760790363645214744) (lf 138546787434550) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244315) (lf 7010510423617259749390) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3539285) (lf 7969849205141493235732) (lf 1335435)) (node (lf 8412526040113556504708) (lf 8456404997) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570617411) (lf 1026943867054456862) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1080977168723214414) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 94566925828103) (lf 8117288053041151606810) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 125351036698652) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 1026915281496997932) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 5682263784414951669772) (lf 16980484269) (lf 16980484269))) (node (node (lf 83572884127876) (lf 94563637493765) (lf 7969930276531855818784) (lf 83572884127876)) (node (lf 1482805) (lf 112157031759900) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 981883680853770292) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980476092) (lf 7674701295563557027852) (lf 16980476092) (lf 16980476092))) (node (node (lf 33537319477261) (lf 981886979388424197) (lf 8117504244514963456060) (lf 33537319477261)) (node (lf 4094074909) (lf 95665967710238) (lf 4094074909) (lf 4094074909)) (node (lf 120960977551514) (lf 1080966172667183162) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195173) (lf 7305793436785970806798) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3539291) (lf 7231817313704694988822) (lf 122887)) (node (lf 3288670245) (lf 1008926172224684122) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 783720901618548780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208364209366475784230) (lf 125352782102612) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 113811198697611) (lf 112155286536197) (lf 8117414153830718210074) (lf 113811198697611)) (node (lf 1433647) (lf 94566456066076) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 837765193840148526) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 7010438364923710062604) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 7010591501604692099110) (lf 5972893719)) (node (lf 846777897163456660) (lf 8456405020) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8265082710607389065360) (lf 1135009369000722486) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227907) (lf 5682272792713718054926) (lf 3227907) (lf 3227907))) (node (node (lf 34636831121423) (lf 102263642112058) (lf 8560262135479863541828) (lf 34636831121423)) (node (lf 138551150149804) (lf 125351036895262) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555702301) (lf 8855464078357723643962) (lf 53332555702301) (lf 53332555702301)) (node (lf 3375413) (lf 6789095454835348815892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646727) (lf 3342697) (lf 6789140491931134230550) (lf 1646727)) (node (lf 1400875) (lf 123154363039840) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 8412553061706957799468) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 1026940568653824090) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 138546786828293) (lf 8117306070738196004896) (lf 5436219409)) (node (lf 105015105904783) (lf 918833285130780700) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 1135002771931185198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587536) (lf 6789122472035066576908) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14564139161) (lf 981883683739484212) (lf 7305757426680649449520) (lf 14564139161)) (node (lf 3825639465) (lf 1080989262411497500) (lf 3825639465) (lf 3825639465)) (node (lf 102762089264516544363790356) (lf 125351037157430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3326221) (lf 6936669404126758780942) (lf 3326221) (lf 3326221))) (node (node (lf 6509830175) (lf 1080976069681348684) (lf 6509830175) (lf 6509830175)) (node (lf 69823216705583) (lf 981896874993221662) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101288655) (lf 112157031825484) (lf 15101288655) (lf 15101288655)) (node (lf 3506491) (lf 7305631310497920057364) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3539277) (lf 6936804515414115024916) (lf 548875)) (node (lf 55528894275619) (lf 119855693643860) (lf 55528894275619) (lf 55528894275619)) (node (lf 516129) (lf 119852807929886) (lf 516129) (lf 516129)) (node (lf 15101272273) (lf 1080976068271980620) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 3441021) (lf 8117459187627968741398) (lf 13624254603)) (node (lf 59926403915789) (lf 138546921832453) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1135001672419557420) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1135039055949430896) (lf 7315693613) (lf 7315693613))) (node (node (lf 84672462880915) (lf 138546786844677) (lf 8560136014899087638560) (lf 84672462880915)) (node (lf 132503030833297) (lf 981886979388424220) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893165199) (lf 918833285802065972) (lf 13893165199) (lf 13893165199)) (node (lf 1908921) (lf 7674638245168773726220) (lf 1908921) (lf 1908921))) (node (node (lf 18143888236557) (lf 138546787041285) (lf 7969876246530466807864) (lf 18143888236557)) (node (lf 104466155389082) (lf 94566456066078) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272217) (lf 138546921832502) (lf 15101272217) (lf 15101272217)) (node (lf 3473693) (lf 7010555459613533536270) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3490135) (lf 8117459186528457113620) (lf 1597603)) (node (lf 56628540203047) (lf 119855693643862) (lf 56628540203047) (lf 56628540203047)) (node (lf 111063963566275) (lf 123153758814238) (lf 111063963566275) (lf 111063963566275)) (node (lf 107598678058756990325784612) (lf 138546787303508) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 774698310208405636) (lf 94566925828124) (lf 8117315074638915878938) (lf 774698310208405636)) (node (lf 130304812916909) (lf 8455962652) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921925) (lf 1135001672554086444) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 6493920523659648335884) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 981879285692973100) (lf 8560280130087163756576) (lf 1237015)) (node (lf 33538930286613) (lf 113255335444508) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 981883683269722164) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735103) (lf 7969930265536739541004) (lf 8523735103) (lf 8523735103))) (node (node (lf 51129237020685) (lf 1008908580172857402) (lf 7969876249829001691198) (lf 51129237020685)) (node (lf 8389107741) (lf 98961684070430) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057755) (lf 1008908577555529786) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375405) (lf 5682272796012252938260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171591) (lf 3375461) (lf 8117261029244364079126) (lf 1171591)) (node (lf 7046832169) (lf 1080983764853276677) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 8855247897879028072492) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 131949851967572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927837190414786694) (lf 8926183452) (lf 8117423161029972967450) (lf 927837190414786694)) (node (lf 34637904994319) (lf 918829986595848220) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 9297996778346138517550) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 6493947545257412608012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825475609) (lf 1026916381478387758) (lf 8560118003799113007142) (lf 3825475609)) (node (lf 103366241058964) (lf 8456421404) (lf 103366241058964) (lf 103366241058964)) (node (lf 8855446076609772716176) (lf 112155958018102) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3514795) (lf 6789077437138304417806) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 112159112200268) (lf 8560280150977884684358) (lf 34636696838159)) (node (lf 4228341791) (lf 918836583665713182) (lf 4228341791) (lf 4228341791)) (node (lf 68725718556701) (lf 102263037935674) (lf 68725718556701) (lf 68725718556701)) (node (lf 3506485) (lf 7305604288900155785236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646725) (lf 3539307) (lf 6936768487716607623190) (lf 1646725)) (node (lf 3959775267) (lf 1135032458745249797) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 837764097147093036) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 119855223980122) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 8455946245) (lf 8117315077937450762272) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 981883680853491740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 1008901982499110958) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367650955440) (lf 7305631306099873546252) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50029859676187) (lf 1080962874132037637) (lf 8560136023695180660784) (lf 50029859676187)) (node (lf 12416622745) (lf 138546787434524) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400518164) (lf 1080983764853276726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260687) (lf 7674539167076483022862) (lf 3260687) (lf 3260687))) (node (node (lf 87046200935750735069642768) (lf 112159112544332) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672799) (lf 1080976068271767582) (lf 69823216672799) (lf 69823216672799)) (node (lf 1835214) (lf 981896874993303628) (lf 1835214) (lf 1835214)) (node (lf 3408193) (lf 8560009907512451268628) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 7010609506107596963860) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 125353251864660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499761) (lf 138546787303454) (lf 499761) (lf 499761)) (node (lf 123709890961569) (lf 1080976069211586636) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476885643) (lf 3359103) (lf 6493974574551758274586) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 94560953024540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 8855419034664868462636) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 990896378270679102) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190542357) (lf 8926511134) (lf 7969849211738563002400) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 1135009369000722460) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1712209) (lf 8855355988668131672116) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 7010591487311040937996) (lf 1024123) (lf 1024123))) (node (node (lf 33537051025429) (lf 918836583665713157) (lf 7305766440476973973564) (lf 33537051025429)) (node (lf 4094124061) (lf 918829986595848222) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388745191374874) (lf 918836585410691130) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3408159) (lf 7010609502809062080526) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3277145) (lf 8117540251321749930004) (lf 172037)) (node (lf 92370185240710) (lf 131948912230405) (lf 92370185240710) (lf 92370185240710)) (node (lf 55530505183301) (lf 125352782102558) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 119853613269076) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 98959536390149) (lf 8117360110635189665818) (lf 1171471)) (node (lf 130303739076749) (lf 918828887084204060) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 95663149203502) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 1080958476085460997) (lf 7010555471708161441828) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 113258154016796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 9298185932829023305780) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751521) (lf 8560280119092047478796) (lf 8523751521) (lf 8523751521))) (node (node (lf 85837127663781805736280076) (lf 102261426962437) (lf 7969930293024530235454) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 98962892029982) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 981886980193992762) (lf 51133398294557) (lf 51133398294557)) (node (lf 3506477) (lf 6936651393026784149524) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598033) (lf 3506533) (lf 6936696430122569564182) (lf 598033)) (node (lf 12416524455) (lf 1026943869269082208) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 981879282806997036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175145161) (lf 1080989262411497558) (lf 16175145161) (lf 16175145161))) (node (node (lf 2214731791) (lf 125351036682245) (lf 8117504225823265783834) (lf 2214731791)) (node (lf 91277957943850287122137102) (lf 1008901980485435420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 9298077843139431333934) (lf 130306155323533) (lf 130306155323533)) (node (lf 7583965233) (lf 7231817308207136849932) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805780631) (lf 95666572345390) (lf 7969849215037097885734) (lf 10805780631)) (node (lf 31339772698647) (lf 1080983764853276700) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 112158642372662) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 7305586271203111387150) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850933027094542) (lf 981896874993221637) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341879) (lf 1026922976333217822) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218715) (lf 927853679062138956) (lf 139103322218715) (lf 139103322218715)) (node (lf 3424567) (lf 8559982885914686996500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3391859) (lf 7010591492808599076886) (lf 1384601)) (node (lf 12550774955) (lf 125353386295396) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 8412634126500250615852) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 8855464099248444571744) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 94560953024517) (lf 7674638256163890004000) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 1080962874132037660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 98961684086836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 8560009903114404757516) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 98964502642693) (lf 7674728336952530599984) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 138546921832476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12617969311018801217558) (lf 1080987063388209206) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3277077) (lf 6936696425724523053070) (lf 3277077) (lf 3277077))) (node (node (lf 15033704592) (lf 113258623844430) (lf 15033704592) (lf 15033704592)) (node (lf 1564858) (lf 1026933971449659422) (lf 1564858) (lf 1564858)) (node (lf 6510321753) (lf 1080976068271849548) (lf 6510321753) (lf 6510321753)) (node (lf 3178821) (lf 6494001592850987663380) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 7969840197942238478356) (lf 1204359)) (node (lf 125906229502117) (lf 131950321729620) (lf 125906229502117) (lf 125906229502117)) (node (lf 401441) (lf 119853613269022) (lf 401441) (lf 401441)) (node (lf 827491) (lf 1135020364117213262) (lf 827491) (lf 827491))) (node (node (lf 42333143932939) (lf 3473791) (lf 7231844337501482516506) (lf 42333143932939)) (node (lf 97318390292621) (lf 112155286552604) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 7010402336126691033100) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980732527781374738436) (lf 810742499852582956) (lf 7969876233336327274528) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 112155958018076) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 981883680853753908) (lf 62128917192781) (lf 62128917192781)) (node (lf 2072701) (lf 7674692288364302270476) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569883) (lf 102260219002885) (lf 7969876248729490063420) (lf 51131384569883)) (node (lf 68723570860085) (lf 1026916379263352862) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853195) (lf 927843786276061242) (lf 14832853195) (lf 14832853195)) (node (lf 3211553) (lf 7674701296663068655630) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1220741) (lf 3391835) (lf 6493947550754970746902) (lf 1220741)) (node (lf 2751782949) (lf 138547525812310) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943860034904068) (lf 131949851967518) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 129757741613220) (lf 123152148201556) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81604190059559036492267526) (lf 9060139036) (lf 8117396139432208695322) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 1026915279751708700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1135002771930923054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 8559955859918876213260) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 94566926499884) (lf 8117414159328276348964) (lf 1253401)) (node (lf 103916265447589) (lf 125351037141020) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 1135006070600597556) (lf 132505178579089) (lf 132505178579089)) (node (lf 1024097) (lf 6124985643284297842702) (lf 1024097) (lf 1024097))) (node (node (lf 18144022454287) (lf 1080966174210916410) (lf 8117459212916736180292) (lf 18144022454287)) (node (lf 139100905971885) (lf 102258474139678) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555767885) (lf 8855446063959214129210) (lf 53332555767885) (lf 53332555767885)) (node (lf 3440943) (lf 8117243013746342936596) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1106053) (lf 3424615) (lf 7674566193072293806102) (lf 1106053)) (node (lf 15637749925) (lf 1080987064931844192) (lf 15637749925) (lf 15637749925)) (node (lf 113263121064070) (lf 94566456148012) (lf 113263121064070) (lf 113263121064070)) (node (lf 893027) (lf 131949851967574) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 131948911755269) (lf 6789140497428692369440) (lf 3288473613)) (node (lf 97318524477583) (lf 1135002771930857500) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 981880382318870574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856721) (lf 8117261023746805940236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393365) (lf 918833288956182580) (lf 7969822198936891752496) (lf 12416393365)) (node (lf 11437260579666835947542) (lf 1080987063388209180) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 48933972254741) (lf 119852807913526) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 5903651735997144842254) (lf 3326217) (lf 3326217))) (node (node (lf 2214846493) (lf 1026932871938015237) (lf 2214846493) (lf 2214846493)) (node (lf 34638576148527) (lf 102263037575198) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553499295962) (lf 112155958083660) (lf 138553499295962) (lf 138553499295962)) (node (lf 3359035) (lf 6789122476433113088020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006739467) (lf 3539315) (lf 7010609507207108591638) (lf 1006739467)) (node (lf 11745452171) (lf 8456552453) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 981879282807242796) (lf 15638012103) (lf 15638012103)) (node (lf 130857723052202) (lf 1135030259856408672) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1204243) (lf 102263641554974) (lf 6936804522011184791584) (lf 1204243)) (node (lf 7583703087) (lf 5637586972) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 837768492375031860) (lf 114912858267791) (lf 114912858267791)) (node (lf 13651140117477859147826) (lf 6494001588452941152268) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 120409073868939) (lf 112159112134710) (lf 8117540266714912718896) (lf 120409073868939)) (node (lf 105016045559979) (lf 837764092583575582) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348821) (lf 1080989262411497526) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 7674566188674247294990) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 113256543404037) (lf 2885984291) (lf 2885984291)) (node (lf 4228358201) (lf 5772050462) (lf 4228358201) (lf 4228358201)) (node (lf 6510321697) (lf 981896875798642764) (lf 6510321697) (lf 6510321697)) (node (lf 3162439) (lf 8117315071340380995604) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3440973) (lf 7674638249566820237332) (lf 548871)) (node (lf 1351717) (lf 113258758389838) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 131948912214046) (lf 516153) (lf 516153)) (node (lf 15101305049) (lf 9298167931624653324364) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3375485) (lf 7969849206241004863510) (lf 9597722763)) (node (lf 26941055131685) (lf 1135039056553410672) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638077641) (lf 1135001672419541036) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 1135039055815114854) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 6845349893) (lf 7674692299359418548256) (lf 10134659219)) (node (lf 132503030849705) (lf 8456159260) (lf 132503030849705) (lf 132503030849705)) (node (lf 113813078204559) (lf 9297996781644673400884) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852564533) (lf 6936768482219049484300) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983751221386) (lf 119855693643830) (lf 7969849224932702535736) (lf 981886983751221386)) (node (lf 104466222637210) (lf 1026915279751708702) (lf 104466222637210) (lf 104466222637210)) (node (lf 12691792317210438467608) (lf 8456552502) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3375389) (lf 8117315068041846112270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3408215) (lf 8117423157731438084116) (lf 1597579)) (node (lf 8412526040113757855876) (lf 8926511188) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13356277955) (lf 123152148201502) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1135020364251758670) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000833945388945089052676) (lf 95666437472263) (lf 8560009910810986151962) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 6845349916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 94566456541228) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 5903624713299868942348) (lf 15906480301) (lf 15906480301))) (node (node (lf 810731505810817156) (lf 94566926155820) (lf 8117504229121800667168) (lf 810731505810817156)) (node (lf 31339638579237) (lf 1080976068271767580) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 98964502921268) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980345020) (lf 8117423153333391573004) (lf 16980345020) (lf 16980345020))) (node (node (lf 51129505521677) (lf 981886982274367546) (lf 8117540273311982485564) (lf 51129505521677)) (node (lf 8389107765) (lf 837768490630152222) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1135009369000935482) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 8117450176030667472910) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3277149) (lf 7305604289999667413014) (lf 188423)) (node (lf 3825541157) (lf 1026940568519524357) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878448541828) (lf 8043591158634331406380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 138546787434580) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 112159112134684) (lf 8560136011600552755226) (lf 783705509597364358)) (node (lf 26941189349415) (lf 810743593928343580) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 8043618181331607306286) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436039342) (lf 8117243009348296425484) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2214797333) (lf 95666437783598) (lf 7231952430489609371686) (lf 2214797333)) (node (lf 103366442524836) (lf 123151745466396) (lf 103366442524836) (lf 103366442524836)) (node (lf 8855378520966094717072) (lf 102263037575222) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326211) (lf 5903633721598635327502) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 927853678659469317) (lf 8560280149878373056580) (lf 17044242358287)) (node (lf 1564735) (lf 131948911968286) (lf 1564735) (lf 1564735)) (node (lf 68725987057693) (lf 1026922978078392378) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391797) (lf 6936669407425293664276) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187973) (lf 3359083) (lf 7305658333195195957270) (lf 1187973)) (node (lf 3154485291) (lf 125351171489797) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 837764095536480300) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 8855464095949909688410) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 138547391594524) (lf 6494001599448057430048) (lf 9731956877)) (node (lf 105015105872015) (lf 927840484519739420) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 95665968037934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919587504) (lf 6936696424625011425292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7969822190145161576596) (lf 1008905281503756340) (lf 7674692308155511570480) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 1135032458745249820) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 131948912230454) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162383) (lf 7010456380421731205134) (lf 3162383) (lf 3162383))) (node (node (lf 2214830097) (lf 1135019264605519877) (lf 2214830097) (lf 2214830097)) (node (lf 69823216705567) (lf 1008918473160097822) (lf 69823216705567) (lf 69823216705567)) (node (lf 15034171598) (lf 1080976068271833164) (lf 15034171598) (lf 15034171598)) (node (lf 3522875) (lf 7674566191972782178324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3359055) (lf 7231952420594004721684) (lf 286739)) (node (lf 55528894308389) (lf 119855827861588) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094107697) (lf 123151745466398) (lf 4094107697) (lf 4094107697)) (node (lf 15101272225) (lf 1135019264605732940) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403045515) (lf 3473789) (lf 8117504223624242528278) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 138547391611004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 94566456410156) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 846773493613166640) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 138547391594526) (lf 7231979448788838760480) (lf 1220629)) (node (lf 797232803100295312) (lf 1008908577555300380) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405532684431) (lf 8043699249423435006004) (lf 131405532684431) (lf 131405532684431)) (node (lf 1777849) (lf 8117360102938608271372) (lf 1777849) (lf 1777849))) (node (node (lf 33537319477275) (lf 138547391594550) (lf 8117450199120411656248) (lf 33537319477275)) (node (lf 1548349) (lf 810743593928343582) (lf 1548349) (lf 1548349)) (node (lf 123159866572952) (lf 918836584202731578) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490077) (lf 8117360104038119899150) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7969930269934786052116) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 119855827861590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 125351171489822) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 8456421460) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 94567060045852) (lf 6936768489915630878746) (lf 918813498284261508)) (node (lf 130304007577741) (lf 783720896249823260) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 8043591159733843034158) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523751535) (lf 6789068428839538032652) (lf 8523751535) (lf 8523751535))) (node (node (lf 47832447049751) (lf 1008900883457245228) (lf 6789149506826970382372) (lf 47832447049751)) (node (lf 31339638464533) (lf 113256543404060) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353743) (lf 8855446060660679245876) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884832075838) (lf 8117504218126684389388) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 51131384569877) (lf 1026922976333217797) (lf 8117450202418946539582) (lf 51131384569877)) (node (lf 33538661785629) (lf 981883680853491742) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 1135009369000951866) (lf 53332555816989) (lf 53332555816989)) (node (lf 3391789) (lf 5903633724897170210836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3391845) (lf 6125039690877872898070) (lf 1237127)) (node (lf 7046897705) (lf 1080983766262743130) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 9297969755648862617644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960348811304) (lf 138546921832532) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 927837190347636870) (lf 119852807454725) (lf 8117450182627737239578) (lf 927837190347636870)) (node (lf 34637770711055) (lf 95663149137948) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 837765196658720814) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161873) (lf 6789095450437302304780) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972959257) (lf 1080959577006932014) (lf 8117414160427787976742) (lf 5972959257)) (node (lf 31339772796951) (lf 1008926169741606940) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 1026932871938015286) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 6936651389728249266190) (lf 3547567) (lf 3547567))) (node (node (lf 86440483642843358226989070) (lf 112159246417996) (lf 8117540284307098763344) (lf 86440483642843358226989070)) (node (lf 8523341883) (lf 102260219002910) (lf 8523341883) (lf 8523341883)) (node (lf 68725718491165) (lf 9298239979323086733370) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522869) (lf 7674539170375017906196) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3285391) (lf 7010555464011580047382) (lf 1253521)) (node (lf 3959775243) (lf 1135032459349426276) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 918828887621337132) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 9298239996915272777818) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 8926511132) (lf 6789194540624220913696) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 1008905279020367900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364581849158054887438) (lf 9298239972726016966702) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1085497268139327664) (lf 7674566187574735667212) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 50029725442067) (lf 1080962875541815348) (lf 7231979457584931782704) (lf 50029725442067)) (node (lf 101716906541208) (lf 8456552476) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 1135026961187029046) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 8117261024846317568014) (lf 3178773) (lf 3178773))) (node (node (lf 10805772432) (lf 112158642372615) (lf 10805772432) (lf 10805772432)) (node (lf 69823216607263) (lf 1135019264605519902) (lf 69823216607263) (lf 69823216607263)) (node (lf 1786062) (lf 1008918473160179788) (lf 1786062) (lf 1786062)) (node (lf 3506497) (lf 6936714443421567451156) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7231970434992514236436) (lf 1204357)) (node (lf 125905424130211) (lf 6845792261) (lf 125905424130211) (lf 125905424130211)) (node (lf 499745) (lf 8456421406) (lf 499745) (lf 499745)) (node (lf 123709890896033) (lf 1135019264740130892) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624369291) (lf 3383707) (lf 6789122479731647971354) (lf 13624369291)) (node (lf 90673421238059478307602444) (lf 98959536406556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 981879285223211052) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 5460875833932270125068) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801155093) (lf 8455962631) (lf 8117423164328507850784) (lf 46732801155093)) (node (lf 1080961229026295952) (lf 102263037575196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040507) (lf 8117396131735627300876) (lf 1040507) (lf 1040507))) (node (node (lf 51129237069845) (lf 918836587491065914) (lf 7674701321951836094524) (lf 51129237069845)) (node (lf 8389107771) (lf 95663149137950) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191309338) (lf 8855355991966666555450) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3490079) (lf 7674692289463813898254) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3293529) (lf 8560280123490093989908) (lf 303109)) (node (lf 95668787273862) (lf 131950455947350) (lf 95668787273862) (lf 95668787273862)) (node (lf 55531042086981) (lf 138546787434526) (lf 55531042086981) (lf 55531042086981)) (node (lf 129757943210180) (lf 1080983764853276756) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 25840603766799) (lf 98964972404764) (lf 8560081968405024210970) (lf 25840603766799)) (node (lf 130304812884109) (lf 94563637493788) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 1008901980485500974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 7674512144379207122956) (lf 7449927759) (lf 7449927759))) (node (node (lf 83573018345606) (lf 1080958477495304236) (lf 7231916400593078714404) (lf 83573018345606)) (node (lf 93091568007182266614972436) (lf 5772050460) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178579145) (lf 1026919679543509044) (lf 132505178579145) (lf 132505178579145)) (node (lf 1040497) (lf 5534689832924518449166) (lf 1040497) (lf 1040497))) (node (node (lf 85837127663780156267462668) (lf 102261426962439) (lf 8117504245614475083838) (lf 85837127663780156267462668)) (node (lf 103916399665325) (lf 1080962874132037662) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 8855419042361449857082) (lf 68725718605901) (lf 68725718605901)) (node (lf 3522861) (lf 7010438369321756573716) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598041) (lf 3539301) (lf 7010483406417541988374) (lf 598041)) (node (lf 15637749927) (lf 1026943869403299936) (lf 15637749927) (lf 15637749927)) (node (lf 927851487757353094) (lf 1008900880973873196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175145129) (lf 1135032458745249878) (lf 16175145129) (lf 16175145129))) (node (node (lf 3288473615) (lf 125353251864604) (lf 8560226083593100328986) (lf 3288473615)) (node (lf 105015240155307) (lf 1026916379263352860) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 918829989951537198) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074449) (lf 7305604284502109274124) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 837768490630152197) (lf 8117423167627042734118) (lf 12416393367)) (node (lf 30239992635415) (lf 1135026961187029020) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 1080977167783411766) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227913) (lf 7674521152677973508110) (lf 3227913) (lf 3227913))) (node (node (lf 10551816850382935736334) (lf 981896877879017548) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 102261426962462) (lf 4228243487) (lf 4228243487)) (node (lf 139103053766861) (lf 927853679196356684) (lf 139103053766861) (lf 139103053766861)) (node (lf 3473719) (lf 6051252713483388846100) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646745) (lf 3424627) (lf 7674674279463350894614) (lf 1646745)) (node (lf 11611234443) (lf 131948912361477) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 8855355984270085161004) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 1026943868799320160) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 94567060045854) (lf 7969786161343779700768) (lf 14027071633)) (node (lf 1450033) (lf 1135006070465789980) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 981883680853508148) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 6493992581253686394892) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 98964973010996) (lf 8117450194722365145136) (lf 85231410240267290920763402)) (node (lf 94905178124558541550600218) (lf 783720896249823262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1540279456911376406) (lf 1135030259721961526) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3326229) (lf 7010483402019495477262) (lf 3326229) (lf 3326229))) (node (node (lf 123156108083344) (lf 113258758062158) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819316910) (lf 1080977167783411742) (lf 12819316910) (lf 12819316910)) (node (lf 53332555800609) (lf 1135019264605601868) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195205) (lf 6936723450620822208532) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 8117414150532183326740) (lf 1335431)) (node (lf 6641602578041397330052) (lf 138546787287045) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806195463340117327904) (lf 1080983764853276702) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 843875) (lf 1135020364117229646) (lf 843875) (lf 843875))) (node (node (lf 24740957921293) (lf 3506559) (lf 7305631313796454940698) (lf 24740957921293)) (node (lf 103915460059301) (lf 5637390364) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 1008900882987483180) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 7305550241306580729868) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840614172431630340) (lf 94566925910060) (lf 8117450185926272122912) (lf 83418980840614172431630340)) (node (lf 3557187619) (lf 981896874993221660) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 1008905279020630068) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 114852565098911132447113276) (lf 7969840193544191967244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888187405) (lf 102263507550266) (lf 8117450201319434911804) (lf 18143888187405)) (node (lf 33539064438813) (lf 95664357097502) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853147) (lf 981886979388637242) (lf 14832853147) (lf 14832853147)) (node (lf 3244321) (lf 7969849201842958352398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3440987) (lf 6789095455934860443670) (lf 1351813)) (node (lf 3288670247) (lf 8456421381) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311491) (lf 138546921832478) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1080987063388209236) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370651179753903570950) (lf 102258473926661) (lf 7010609509406131847194) (lf 81605370651179753903570950)) (node (lf 8707709976289488486540) (lf 94564845453340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 95665967775790) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 5682272791614206427148) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 94567060717612) (lf 8117423166527531106340) (lf 1677910037)) (node (lf 103916265447573) (lf 6845792284) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 981886979388424246) (lf 132506252353737) (lf 132506252353737)) (node (lf 925793) (lf 6493920524759159963662) (lf 925793) (lf 925793))) (node (node (lf 34636831121435) (lf 1135009369605242938) (lf 7969930296323065118788) (lf 34636831121435)) (node (lf 103916332548268) (lf 112155286749214) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057749) (lf 9298167921729048674362) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457327) (lf 5903651739295679725588) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3457383) (lf 7969714098252183502870) (lf 1187975)) (node (lf 12416589993) (lf 1135030260326170720) (lf 12416589993) (lf 12416589993)) (node (lf 113263053914246) (lf 837764094328520748) (lf 113263053914246) (lf 113263053914246)) (node (lf 893003) (lf 138546921832534) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 131950321729564) (lf 6936714450018637217824) (lf 5435957261)) (node (lf 105015240155279) (lf 95665967710236) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1008901980485746734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856689) (lf 8559982881516640485388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877013) (lf 98961684070405) (lf 8117396151526836600880) (lf 14563877013)) (node (lf 11437260579116744491030) (lf 1135030259721961500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327403610133) (lf 131948912214070) (lf 64327403610133) (lf 64327403610133)) (node (lf 3195149) (lf 6125012664882062114830) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793629) (lf 1026932874152804428) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576148511) (lf 927853678659469342) (lf 34638576148511) (lf 34638576148511)) (node (lf 1135030266232520908) (lf 981896874993287244) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3391803) (lf 6936696429023057936404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812045835) (lf 3252619) (lf 7674692293861860409366) (lf 1812045835)) (node (lf 12550758563) (lf 8926511206) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1008900880974118956) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1080989262411513956) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 112159246352414) (lf 7010591498306157215776) (lf 1543675923)) (node (lf 7583703085) (lf 119852807667740) (lf 7583703085) (lf 7583703085)) (node (lf 16040730831) (lf 8043618184630142189620) (lf 16040730831) (lf 16040730831)) (node (lf 8389566565) (lf 7010510422517748121612) (lf 8389566565) (lf 8389566565))) (node (node (lf 102264984453258) (lf 8926167094) (lf 8560280138883256778800) (lf 102264984453258)) (node (lf 105016045559963) (lf 918828887084204062) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603593) (lf 1135032458745249846) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 8117288046444081840142) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1135020364117164037) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 119852807913502) (lf 4228358193) (lf 4228358193)) (node (lf 6510288977) (lf 8855419052257054507084) (lf 6510288977) (lf 6510288977)) (node (lf 3227975) (lf 6789194534027151147028) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 8117360107336654782484) (lf 155659)) (node (lf 29140078338083) (lf 9060401236) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228259873) (lf 138546787287070) (lf 4228259873) (lf 4228259873)) (node (lf 15101305041) (lf 1008918475173527628) (lf 15101305041) (lf 15101305041))) (node (node (lf 10403029131) (lf 3391869) (lf 8117423158830949711894) (lf 10403029131)) (node (lf 24741897609229) (lf 131950321844336) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 94566456393772) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 131949851967590) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 6845349895) (lf 7969840204539308245024) (lf 10403094675)) (node (lf 132503030849681) (lf 918836583665713180) (lf 132503030849681) (lf 132503030849681)) (node (lf 13893197967) (lf 837768495193604148) (lf 13893197967) (lf 13893197967)) (node (lf 7852433461) (lf 7010555458514021908492) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983751221386) (lf 123154228576310) (lf 8117423177522647384120) (lf 981886983751221386)) (node (lf 855787295844155546) (lf 1080958476085461022) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691792317210304249880) (lf 1135039055815114806) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3391773) (lf 6789194530728616263694) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7674728321559367811092) (lf 1335443)) (node (lf 1368103) (lf 8456404999) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1080987063388209182) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 119852807929940) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 9059942428) (lf 8117306067439661121562) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 131948911771676) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 9298239971626505338924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007367613317292) (lf 6051198665889813790732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 98966046916740) (lf 94566926172204) (lf 8560226086891635212320) (lf 98966046916740)) (node (lf 29140480991253) (lf 1135019264605519900) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 981883681659109428) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104060407996) (lf 8117450174931155845132) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 51131384602653) (lf 981886982408585274) (lf 8560280145480326545468) (lf 51131384602653)) (node (lf 4094009373) (lf 918833285130780702) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817045) (lf 102263037788218) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227943) (lf 8117459183229922230286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3318163) (lf 7674539171474529533974) (lf 319495)) (node (lf 7046766629) (lf 1026940570734198874) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878649892996) (lf 8412526040109193527340) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 8456552532) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 927820697673220230) (lf 5637373957) (lf 7674701303260138422298) (lf 927820697673220230)) (node (lf 34637904994343) (lf 95661135872028) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 8264979110216524578862) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 5903651734897633214476) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 981880385204600878) (lf 7674674288259443916838) (lf 3825410069)) (node (lf 103366442524820) (lf 131948912230428) (lf 103366442524820) (lf 103366442524820)) (node (lf 8855446076609906966672) (lf 927853678659469366) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3416479) (lf 6124994650483552600078) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 927853682350473292) (lf 8117504250012521594950) (lf 34636696870935)) (node (lf 4228341815) (lf 138546787041310) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556749) (lf 1080966172667330618) (lf 68725718556749) (lf 68725718556749)) (node (lf 3424565) (lf 7010456383720266088468) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3457387) (lf 7674593214670058078230) (lf 1253509)) (node (lf 3959791659) (lf 1080989262411497477) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 8855274919476792344620) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 1026940570264436826) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 138546786828295) (lf 7010510433512864399392) (lf 10805715087)) (node (lf 131404458745999) (lf 98961684070428) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 8855446057362144362542) (lf 1695823) (lf 1695823)) (node (lf 8892402629997261095088) (lf 7010483400919983849484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 1026919680013271092) (lf 7969840213335401267248) (lf 1269787)) (node (lf 11511025036863824265240) (lf 125352782102556) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974708232082422267924) (lf 138546787303478) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211535) (lf 7231817309306648477710) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777233) (lf 1135019265209892940) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638307647519) (lf 1026932871938015262) (lf 34638307647519) (lf 34638307647519)) (node (lf 1835226) (lf 1135019264605585484) (lf 1835226) (lf 1835226)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3440975) (lf 7969822183543728963604) (lf 548883)) (node (lf 55528894341157) (lf 123154228576340) (lf 55528894341157) (lf 55528894341157)) (node (lf 499769) (lf 125351037157406) (lf 499769) (lf 499769)) (node (lf 15101206689) (lf 112158642585676) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476787339) (lf 3506557) (lf 8560280124589605617686) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 138546921832455) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 8412697176895033917484) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 846773495223779376) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004465171) (lf 138547525812254) (lf 7305766425083811184672) (lf 29139004465171)) (node (lf 1080961229026328744) (lf 102261426962460) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16040714383) (lf 8265060178308352278580) (lf 16040714383) (lf 16040714383)) (node (lf 15638143161) (lf 8560081960708442816524) (lf 15638143161) (lf 15638143161))) (node (node (lf 51129505521691) (lf 138547525812278) (lf 8117540271112959230008) (lf 51129505521691)) (node (lf 4094124085) (lf 95661135872030) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 918836584336949306) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 6936804512115580141582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3211609) (lf 8117504222524730900500) (lf 1089541)) (node (lf 783718705347707014) (lf 123154228576342) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 46734412128323) (lf 1080989262411497502) (lf 46734412128323) (lf 46734412128323)) (node (lf 130307766132933) (lf 1008926169741606996) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918828891447050372) (lf 95666437472284) (lf 7010555466210603302938) (lf 918828891447050372)) (node (lf 103915460010125) (lf 810742494416699420) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 810743598894448686) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 6936642381429482881036) (lf 7584211023) (lf 7584211023))) (node (node (lf 84022336846697872777953286) (lf 1026915281966759980) (lf 7010510435711887654948) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 1080977167783411740) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573265) (lf 9298167918430513791028) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523849841) (lf 8560226075896518934540) (lf 8523849841) (lf 8523849841))) (node (node (lf 51131384569869) (lf 1026922978548154426) (lf 7969885257028256448574) (lf 51131384569869)) (node (lf 68723570810925) (lf 1008905279020367902) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294605) (lf 102263037804602) (lf 51133398294605) (lf 51133398294605)) (node (lf 3440941) (lf 6493929535256949604372) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3424613) (lf 6493974572352735019030) (lf 1368199)) (node (lf 11342766245) (lf 119855693938778) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 810742499382820908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960214593576) (lf 1080983764853276758) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 119855693643804) (lf 8117459189826991996954) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 95663283355676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 918829987132964910) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584161841) (lf 6936669403027247153164) (lf 7584161841) (lf 7584161841))) (node (node (lf 5973155865) (lf 1135002772535476270) (lf 7231979452087373643814) (lf 5973155865)) (node (lf 34638441930791) (lf 1026940568519524380) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 1080976068271767606) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7010438366023221690382) (lf 3383707) (lf 3383707))) (node (node (lf 10551816850933027127318) (lf 112155958018053) (lf 8560262142076933308496) (lf 10551816850933027127318)) (node (lf 4228309039) (lf 981886979388424222) (lf 4228309039) (lf 4228309039)) (node (lf 105180088500219139439820828) (lf 1080966173606936634) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3359031) (lf 7969687075554907602964) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384593) (lf 3482023) (lf 8117360108436166410262) (lf 1384593)) (node (lf 11745468587) (lf 125352782102533) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 918828887755554860) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 1080983765792981082) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 8455946247) (lf 6936768493214165762080) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 1026919677798285340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 1080959576537169966) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958563) (lf 7969714092754625363980) (lf 958563) (lf 958563))) (node (node (lf 50029725442059) (lf 1135006071070359604) (lf 7969849220534656024624) (lf 50029725442059)) (node (lf 1531963) (lf 1135039055815114780) (lf 1531963) (lf 1531963)) (node (lf 1540279456911474758) (lf 119855223881782) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 3195157) (lf 6493974567954688507918) (lf 3195157) (lf 3195157))) (node (node (lf 123156108083344) (lf 112159246762060) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819316910) (lf 112158642372638) (lf 12819316910) (lf 12819316910)) (node (lf 1843297) (lf 1026932871938097228) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 7231862348601457147924) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 7305757411287486660628) (lf 1335429)) (node (lf 99517413499043) (lf 8926314580) (lf 99517413499043) (lf 99517413499043)) (node (lf 466993) (lf 1008926169741606942) (lf 466993) (lf 466993)) (node (lf 123709622460577) (lf 1008919572671791182) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 6936696432321592819738) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 3624124444) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 8412724198492798189612) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 5682236762817187397644) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801187861) (lf 9060728862) (lf 8560145022098342395936) (lf 46732801187861)) (node (lf 1080961228892078224) (lf 927853678659469340) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434573) (lf 918833288486420532) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007707) (lf 7010609501709550452748) (lf 1007707) (lf 1007707))) (node (node (lf 33537051025421) (lf 918836587625283642) (lf 7969849227131725791292) (lf 33537051025421)) (node (lf 33539064504365) (lf 981880382318559262) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 918836587021303866) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522847) (lf 8117414147233648443406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3342681) (lf 5903651740395191353366) (lf 565253)) (node (lf 95668720124038) (lf 138546787303429) (lf 95668720124038) (lf 95668720124038)) (node (lf 97926090784102505085681668) (lf 8456552478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757943210148) (lf 1135026961187029076) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 43432789811215) (lf 98965106622492) (lf 6936804518712649908250) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 981879282806915100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 1026916379263418414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 7969660049559096819724) (lf 7449927727) (lf 7449927727))) (node (node (lf 10201784454) (lf 1135001673023848492) (lf 8117360116132747804708) (lf 10201784454)) (node (lf 93091568025196665124454420) (lf 119852807913500) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353741) (lf 9298239976024551850036) (lf 132506252353741) (lf 132506252353741)) (node (lf 1040481) (lf 5682263785514463297550) (lf 1040481) (lf 1040481))) (node (node (lf 85837127663781805736230924) (lf 1080966172666970117) (lf 8117540274411494113342) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 1135006070465789982) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398229021) (lf 981886981804605498) (lf 51133398229021) (lf 51133398229021)) (node (lf 3359023) (lf 7674521155976508391444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598057) (lf 3359079) (lf 7231844335302459260950) (lf 598057)) (node (lf 11879653541) (lf 123152148201477) (lf 11879653541) (lf 11879653541)) (node (lf 927851487757353094) (lf 1080958476085542956) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080992018976014504) (lf 125352782102614) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5435957263) (lf 6845333509) (lf 8117540254620284813338) (lf 5435957263)) (node (lf 97318524510351) (lf 95664357097500) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 927837186387722286) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 7674539165976971395084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877015) (lf 837768495663366196) (lf 6936804530807277813808) (lf 14563877015)) (node (lf 34638307581975) (lf 119855223881756) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076869) (lf 1135020364117164086) (lf 51133264076869) (lf 51133264076869)) (node (lf 3260681) (lf 8117243010447808053262) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1008918475643289676) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 1080966172666970142) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 9298086866831360507980) (lf 139103322218701) (lf 139103322218701)) (node (lf 3522871) (lf 6125039689778361270292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3473779) (lf 7969822184643240591382) (lf 1646761)) (node (lf 11745452195) (lf 138546787434501) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 918828890439909420) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 9298240000213807661152) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 95666571690014) (lf 8117360113933724549152) (lf 14027202705)) (node (lf 3288719405) (lf 98964502642716) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1135006070465806388) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 6789140486433576091660) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 98964502642695) (lf 8117459201921619902512) (lf 85232590831888008332066826)) (node (lf 94905178115550791936065562) (lf 810742494416699422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1540278906820018198) (lf 123153758814262) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3162391) (lf 7231844330904412749838) (lf 3162391) (lf 3162391))) (node (node (lf 123156108083344) (lf 1008919575154917454) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564846) (lf 1135020364117164062) (lf 1564846) (lf 1564846)) (node (lf 6510321745) (lf 112158642454604) (lf 6510321745) (lf 6510321745)) (node (lf 3260741) (lf 7010510426915794632724) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 8560136008302017871892) (lf 1597575)) (node (lf 8412490009117514285188) (lf 138547391594580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 1135026961187029022) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1008919574685155406) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3539327) (lf 7674566195271317061658) (lf 42333143965709)) (node (lf 95119232770189) (lf 119852807471132) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 8855464070661142249516) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 7674485122781442850828) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190675) (lf 918828887084204037) (lf 7674737335355692335136) (lf 99516071190675)) (node (lf 3959873587) (lf 1008918473160097820) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 1135006070466052148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104127525053) (lf 8117414146134136815628) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477269) (lf 102263641767994) (lf 8117459208518689669180) (lf 33537319477269)) (node (lf 68723570860061) (lf 1080959575597105182) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733373595) (lf 1008908577555513402) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277089) (lf 8117423154432903200782) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3473755) (lf 6936669408524805292054) (lf 1613957)) (node (lf 3825541159) (lf 8926511190) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 783720898799976492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208364209916567371846) (lf 1135030259721961556) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 81605370723237347941498886) (lf 102263507337244) (lf 7674692296060883664922) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 1080958476085461020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 7527109347266800336942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194319) (lf 5903633720499123699724) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214797335) (lf 810743599364210734) (lf 6936768496512700645414) (lf 2214797335)) (node (lf 101716973625493) (lf 131948912214044) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 1008908577555300406) (lf 132506252353681) (lf 132506252353681)) (node (lf 1729451534465237088) (lf 7010429358823966933006) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 18144022421519) (lf 1135009369739460666) (lf 8117504248913009967172) (lf 18144022421519)) (node (lf 138551150198964) (lf 5637586974) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555767837) (lf 1008908579568877626) (lf 53332555767837) (lf 53332555767837)) (node (lf 3309873) (lf 6125012668180596998164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3539303) (lf 8117288050842128351254) (lf 1253511)) (node (lf 15637815465) (lf 1135030260460388448) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 8043618180232095678508) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 8855446081551400173658) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 131948911755271) (lf 7010501426313609642016) (lf 3288604689)) (node (lf 131404458762415) (lf 98959670804508) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 1135002771931168814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 6125039685380314759180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 98964972666932) (lf 7010609521500759752752) (lf 12416458905)) (node (lf 1515577) (lf 123153758814236) (lf 1515577) (lf 1515577)) (node (lf 51132995510293) (lf 138546787287094) (lf 51132995510293) (lf 51132995510293)) (node (lf 3244301) (lf 6493947546356924235790) (lf 3244301) (lf 3244301))) (node (node (lf 2214846489) (lf 112157031759877) (lf 2214846489) (lf 2214846489)) (node (lf 69823216705591) (lf 112155823800350) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297944780) (lf 1008918473160163404) (lf 138553297944780) (lf 138553297944780)) (node (lf 3440955) (lf 7010483405318030360596) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3449251) (lf 8117414151631694954518) (lf 2885787659)) (node (lf 12550758539) (lf 9060728934) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1026915279752036396) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1135032458745266276) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 9060384798) (lf 7969822190140798730272) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 123151745204252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448463) (lf 8264979113515059462196) (lf 14027448463) (lf 14027448463)) (node (lf 8389566549) (lf 7231871351402665394188) (lf 8389566549) (lf 8389566549))) (node (node (lf 119857170497674) (lf 9060384822) (lf 7010609525898806263864) (lf 119857170497674)) (node (lf 103916399583387) (lf 94563637493790) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106603545) (lf 125352782102582) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 8560009904213916385294) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1135020364721520718) (lf 11476967587) (lf 11476967587)) (node (lf 516157) (lf 123151745450014) (lf 516157) (lf 516157)) (node (lf 53332287299617) (lf 9298140910026889052236) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 6936768486617095995412) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p30801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c13c82ed0cf613dc06352fb8c8600fc9778a6d05a63bfc49b820f25ef25bc01d803d0e160d228d4d1ab235215b484052f384ce0e4495152f18e2a1acc3964eff807200f4181826f057527fe382861b0d160bdc13283a10c4e0a3c427887f0f5d204e17b88128f770c641b0835885a70b4c3dd8efe8fbb19dc37447bb929e00fc9778a6d0072287c21a89e70f7627fc26f47bb892a1eea169c94f25ee190c53c86b70c8a00fc9778a6d0c36263411582d30c820bd417b8859126e22243ee92f2a1d31ef43f04eff80d2016c00b823114f2253c01d8039007e26341158ff91dfe4bc487451fda3fa1bea97cc22b131927fe29387bb93fe02e448642d38d6e08ac3dd82d2a5ef0f5c54652f5912a1eda979c039007a0aec160826304e60e344de92a313194bc60ce88e4a5a74b4c02c514b85ae0b741c540a980b24b4c05451458d7e14b43714a5d80ce01940f64a3980ca01a4186485d807a00fc896914b0c464512321c6431519204e13282ce8c87190c4ff86bf0dc614b497846438d721c5401f92ef14da186c40986c114f2253c1eb872d113621bc42e8a39131a08ac32148138e6e297435c87150dc6144c29b89e7091a28e427588131092227439683d3131928e653c844b1471216e42d887f101d4bc639b8a5ca5df194431a52ed8e762982975c86f10a14ba6359863e8eab21f43aa80588f43205c0f587e70f414b9e29092b7a56e0162972c4490a214b8e427887f11154b860aa8078a5bf1cc461552dd905a1dde4408776a5b7162c03c52bf82be4afa96cc7311bd121ce44488730df54b1e0f592c70ef54b5696a811b105e1dbe441876ea5af1cc439d8a62a5ab11ac2c352d3a5861d4a923c0fd02611d76923875ca5a314fc03c52cf87ae332a966cdd1078e362a965c8990fa721fc3e94c4d87460e9c62652c98e0a21d643f88750df51f1644487c48ecb22043b252c790fa1e72962d2a70fc14b0e441875ca583058495fc0f300f14af607a8078a57747a43e852b98b0e1d5e02c875710654ade95b8754906320c495bc87d102929ce5388a7300f121060b18078830715442c9884110921f8c44e83750cca1cb20c0c1830042060295ac2a907814ace18186c105dd47be38b831f02e647bc2c992b18fca1fc4421482790fe209a957c84910254ab607b8078a40f1c640b885b7240d4aae3f887e4a5531f54953c86f10b9495638c83df24a94a968f98884a5471c641e39254a40b1c641e58173253e0dcc3359204a54303dc2a58077062d4a7e1e591dc901b225440652598c3a496294ec0e9018d4a6e225863ea5331a543915297831e06847e35295814210d425e47e9912a1fa2949d025033e4452948c5270a214a3e24a84daa51b120403c528ba50e0e223c0c8810f014a263ab8058a50f19e42d1474f8e9e1eaa942c6970dc5219e433866ca5071a64940c49f24e51d1e3a38886a4ff09e433d4839912a20e293ec27f02f60e2293dc6950d7e1b8a93cc6bf247949de0848138a4eb15ec2b8431384be0c32187c31300de0c3a939c6bf0cf51276250849d005949c630e864290cb1d3c432866ca4df094416c830ca3b721048ed91fe8e971d2c420526d911220ea935c09502f2128c016449b8936125c01645478a8e20ea934c02902fd499e92d8898a4cb2234403c86f100d1c9e2eb8726a4c71a9491e52618a9e16bc2c8525f8d3618da92ec69f24791eee32087bb24b721fc42d52598896190a92bc85d10de20a292ac31f06e1494e2c884bb107222544015251a1e241b40dc90aea49f20e444a88848f7b21bc3de475790da1d5a22bc42508ad493601e824f03fa0882925c0f303ed4926027825105b208ba055c039055202aa923c8830f35491630786e8a48700ec0ad8078a45b11ec916524180a210a424a8454a47f443c23391168a07140c2148454a47b09cc33d523b892a19ea916c04f245904860838120a47305f40bf8381246f168433d5235820e056c0905233a43202b4918c26f0d4a48be24c867aa45b08cc0158458a457057c0f6522988ee13e42a4522780a211ec03c51278d9e1b4c893522585520c5a911c2af2431488619d836ca43f486405686a5057148761be817ca43703b40f65219807202aa3d1c8830f45484e0279212a42b093c90a521782be07d290ac04f03fa08ca909c233002e01e2908c04f04a208d23fdc8810ff5483e2998078a41b1f744448792a4171c4c3ed87e30e9e1d2c44288410b261654378865d0e3948261f080b903a1481e1bb92058df2165a901c20f075a1d22900c69b0e4547fe38a83eb0e59196e32d871d110a1d3c3ed887106e219a437d465b8cb6197c37d837123fb21d443f87dea3f7041409351f98e2a0f947f691eb0e591d262e484350e06028430d862d109e1d248fbc7af100a479c33584bca3eb01b42c651f3912a1f6a2a3c747112d15062a080710a8d46468c88f17095e46528f3c69123cd478e30d87050d16478a8f8c4990b451c9e35087269fdb1c541f28169073a099c1ba47ef875a083c08b8fec8e9b1d343f751ef82e60de28f6c12d039d47ae44b91e991121f728f3c0a10525479618d8370a3c7083c31651e1863e0dda8efc7170a9e16c42c851dd8e2e05cc1ba4893912a224a8edc74b113947660508ee4a3af0e9c0f9c0a1036507c60f8806d03e54756246844b09d5474e0368073062d) (ReplayFast.packedGroup 6 0x28a052c031014904ce022813282630114098412f808a04ba08ec033023902ee02180ba817f010c05f40bd808602f2116c047045910ee01b843a823700cc08d484d8e324782227c049089d11460248450889b012422644538092114a320c61d0c811eb644487ac8f0f22243c3481b9112206a424c88910991d6e44a875a8fff225442b47cf912a1f3a3c8c8950f211fde43687f68f5321b43d447a590da1e923b0c86d0ec11dae436876a8ffb21b43ff474390fa1d0a3d3c87d0f4d1dee43e877a8ee321f43b847f190fa1ff23ebc7f10fad1f363f887cc8f6b1fc43da47978fe21e5a3c7c7f10f1d20ae424882a904321244104809909220223cac8490f291e36424878c909f21bc43347c790fe1f1a40ec87f10391fe643f884e8fcf1f9c3fc48618fce218a41bc7e7106d205e3f3881690031f9c4004847908e21823dfc8470f7d0c8644183208feb220c3fa474191021d0237dc87b0df521a643c86fa8f8321dc37d475b90e21bea336c86b0cd91d66434866c86431f0419040598eb601623a9c75900b11d463a980588e8b1d4402c40118e8a00423a1c74300214cb621a86890e0612f404c82bf040a18b23f2c7e50fe2227c396483b87ca05cc1b986f90e2a0dd433586650e5a225c444883b0b310dc638c837086f31c641bc43738e320dca1bbc71906ed1c76389871c8e5b1c5439645958e2e16522ccc7170b31164638b85908b271c5c2c945978e2e165a313c61b0c4d18ae30d862a8c53186c314462d8c3618b2901c69124054c460259310a5fb1a6497e529d80964a7242ec69710b93bee34b8efaa56709bc95940ab81de02aa22bc05108ad49de02692768a0701442815235807648d2916c2552459048601d81208463013c1184233809e08ca11bc04f046d1166028845888bb014422e445580a2115222dc05108b508d60278234843f00f410f40af807202ba056c0390159049e01d8126824700ec09140c980960322066c04b019947ee01d91fa8273013409c4137809a04da065c04b0195031602580c4818f012c06340b1807202c2092c03b024904d60268134825300ec094421d807a0872112c03d0449088601e8220844700f41114441807e110221fc03f087d111601f8444888700fc2214447807e111a98ac04b26294bbe34992ee9dff1a6477f532b8a9a3572994c7311b111d063a08010a64f038c99153258c1a1632991c46325cd4c86062808f0123024433d531f80b204643b78752a63b16740c0531b9d7e3eb40c89036a343468488285fd220d4686301860123414b560a4803725a94c6689f915706a641aa98bd31721f6105c87753178832106c8ab44f589ea181c2a1531581d613dc988531384de03ac07882ed242a0aea988c091018d4c3e025804f05d94c36345820f051d39fe30d861d1cfd4c1e20c90f6a5fb0c2c3ed52dba0c61862962cf25204a067488a50638b124b6a6ffd063164e379c2d98dfea42706240ce8eda9fc73f9479c84e91fc547967738fdf035644528efcf5b1d32064479c4f779eee415c0e2909aa29f172421a8a5ca25f428c82f81c51ef9433600c801b02fd418e83185c90b6e38da831cb410b5e2d5252ed029219a06447934887910e076c0f18b5c910f30a40f48aa890bb1afc29386e88fb71afc29886e88e9f1afc329852b0dc513b6449884a85a7187435b822b0c8108be3a787da80b70b4c39882d3045e3bfc02d84ec8fd7076c7ee44ed8e2600fc97789c114e224ec4c883950d0e1bf497987db112a221438e873b0b4a298477d89eb0b8e289202dc05b045e0b4c398827910ba1b04389803f25de019c032803b007a01a4035897514e20d2434386fd11da1fac385867b242629f451f86e309160bcc2898a25016613dc2e58a030e3a1ad4225888d102213b23f5c8ed007a00ec1a4835f007e4bbc53886fd0d0e3bfc49d86c10e26019c032806900d60f1452e891303b61cec53090630b4a1c7444388890fd6107417a86e924264bf2831c0391df627ac2e680a11de11ec643787b080b70b4c191822f00ce01a41b68eff007e4bbc983801500ce016c09a803d0e62264449d8913147e0d84107812d20c53bee01c803f0a6e139248dc49123bd217601c803d071a0ea43db82bf12351fa630681f4845f0b4c42e822e8f6f00ec01e834a845f1cc43db803f25de016c0348017045e00f401f899112a229c453e83f113820f3c30d86b70456453c897839504d2188c95192c50c811ede77d81d7007600f44c8895112ea29f41e786b704560d2c1a4838d076a0d7c49d826505ee0b3c20e87e90f6d43968498fd903223b8277dc05b00d2005c1178065007600e401e899112a225d453e822b06960ed4186893b11da0bdc77d8ff3033a439242ec2d30e6200fc9778067064601a41b6805b002e08bc4c8895114e229f41e7831906c2186c35b822b10ba0d6432287d70c821fc442f509184d24a8a7ebc26923c93b7e8488edf03223f5a985d0511ee2071484a5309853219ea983c73114e14c1635f852d0dd14c0e2a88592902321bc408530187ae0f344a052fba5ee3b940c89096a5ef06240ce8ecea5ab156c96a52a9841e4c024ffc20f13fd263630a81f68c874aa43dd42d394ba00fc9778a6d05a63bfc49b86430c8a4bec4c692f726031a2c30d870507420c641b0862725ff0cc4428c85110de1f2297ec0650026)) (q (ReplayFast.packedGroup 6 0x4bac403878f0f2e4ea42f68101071a0edc1dc81df02d64e6c5e241df978a19849ce81db036206cc0508c4b022e320a080c827103a1c8c080867303ab059c1c44101a4024e0444e836f0e2e1c8c338867d0d4632240ed81e103be236c46f8b3f164a2d1c55f8b6303aa186c3818435197218b443485690c4a15f4123820f041204041908750991332245e24e53891e12f2644d3a723fe2d1c7148df31912394c3319294a78b045c2b453a990861e3c5b8816b03b64ea41c683b726a14ea690093c4a64f4c9c94f53a590721e12993d327076e0e342d293a9274a4f442c9854f0e6e38f29d4d3a902d64eee9dd8b70a753210c3c793a927ae4d42993c58f264e17629ebd3a90e6e2d6c71e8d2d022e0e8c0d853d182d64eee39b8b5aa73719845b8535196e2392c9a88d38a73304b49e8537d8d460ee4391529fa53e3a2c94f939b07b21d2c44e872d0d663a1294fc5a527324e84421874b2556223c3988dcf253e1bcc0b9937ca53f0e549dd929ea7ab042409a53d39cee3a2a9d6c73127594e663989398a7a30d8418c835aa70f0f5413293869cef1cc439b8e76a6fb0e541e5937ca79f4eb474553cd8d461c8a972c5fd096907568ff83eb025a1aa40ea857701664b929e5c06d02454f266d18b111b2a370c2a7848f0e061a2421a8569097a02640d492faa78f0e6441d53c3a7024f0a330c717167e1984579539d8e2e4e729e2c83d103a20fc9758e4b1d02384c5b8854f0e061a2421a85690c5a043408b8205069634e29e1c5930b2205ac2478b24a74b1694725854f27494f0608b8b70a77f083c3828626a77b19ac1bc53a1a7024e829cdd39b1cb14eee32f871ca77309bc15e53b784de19ea9dac17306ed4ece0b593b18a9e164a9ccd39917894ebe21a862ca7332dc40ed83ab0b4a4e64725421b84360d2a9cccb7102d61bfc2a793990b26210c3a5878f111e06cc38e80990cfa1a1c3478e811952086c13983b5057d4eb639d8e78a757124435e84f2a753078c0ed8b5aa74f0fac096886d26f2073a24ec49d0cf54e662a7871316e205ac2c9939910794e4e380868f27254e962c9816b16e14e8e2b2881b10494e862d2938d0b254e6e2d2939b10d94e7e3599391113247fa9cecde50cc2344a0c1c171030535ce3808d72a73705ac5b753999a723a1c18c870127214e5e35c91fea3b71a3438e4889825a112c2bb466782e622242c9866523b519862a783190e0e19843338590a72b086c31b4d4f84560b3a333c6630cce353c8ff4661907a1d2c43a889d0cc247fa9c9c3af0e394e4630e8874a71f0f746e7538d82e605ac58852218d7a48829c5c27f070d4e2617a938781721af41685385837206f484252758a9a49d29c1d2b10b294e062a8854f1c514dfe18f8372a6fb482c1b9537b82ae04da9bcc79710851bee3e686faa6ef12542f2425384a608d29bac06f00e607ba9b9c3810cf54dc6036854aa6df05a41b942b1856219ea9b6c15302694dae10d869f0c754da61db8728a6cf0c6c1bb536587224d8e1338374a6c31b0c33d535f8a9a15829aec37d07e54ade13c83f68a3f4adc28f535b811e03329acc27307054d5e0449218a6ab223c9a9c78d036507ce0ed81f2a6a3045c0d85329822e0ec42b4871d1042223a2b8c1b90ae14ba6403881ea43f175c99c4d81a4da16426b9c3b10e3935ae21b87e700b1359634d87209abb47542884d558e8e20926a7c873112d350634d8634997310d49744c57811a03125e2d3291b022f146b98d651b121acc39883d91b0e1cb444b926d1aba19bc339867d0d421a8c6a78c570bc6487c6b54c5798ae36246b286b3178a0f64396889b254e204438a861d1aaa17b4225848d0ba649c4279884f0e4a089c05980b904ce32e46a082ed076e474c9a7c25d06d909de17782f104ee08ca9a6c27907054d2e9278594a6930f943f2883aa68f40dc9a2d09d0ada42829a1c08d0199494e3449252a5d316bc9748866a683086c1a2533f912e49b4433524fa49e1c7299ec68f0e394cee09987770e89487e90f85510b3221b424785a51a9e4ce63508720a53b023494e532b811a031a994cd731b022f146b293291b0e4cac2f18d891ad61acc1ec85510e5a225c9368d5d0d42353c24785910b6e2c02995cd65178a355435a844b1b120f64396932b10e3226c44c92a7104e21c42b78645266f15e438845a98b524c8299ac82110a54cce35085d50e4121fe28a887ea66303ac065532f902220fa993c6a10e4535ce6b987371b114c8e2a885b52643123c2c8531384ae0892981c54f25ef12442c852e98ac24afe40e883ca4c3123c2ca5253886a1892923c6870e3948ce1348378a44b03a4065522184ca213a90fc16b1601484e21284589abb1c846ae87371ae535762eb85d31a9e35746b58867891e219a903c049264d47be0249322815300c405451e18e2e494a32dc7130cb5475602593209faf0c049894895891e481a444c3dd23dd060e38c8182910700e491948818072487a3a4c6910e9121fe35a91d489eb130c27a487d8342484a43dc19f25ed21e638c8fd690ef011492348718c3a4ba2437c25d257d21b638a930290d705541b648678e2e4982431c2592441215e077922486eb1c641ba46258c36189208cc033023118fe30e863e842700d41094211806a084221bc037086d10e601b8438814f00c405340a38062) (ReplayFast.packedGroup 6 0x503639b8adca817099c1b8540987d647b2a03c34b068a056c09141f582c203d40fa54058c8e18929cac69f2729500e0cc81c50ecd500604280e5243202b49e880c527cf125436193e6a7ff039c0f644e58ab603f408e44dd89ca19c426e44c989b2132433d47a181c21e8428e53fd84fa0e229f2c461083e046c9f28436a7f7056409153f989ce4f4291dc443087e1a7491d53f7806203743a2528d82be039c94653f58db61b5433d53f3867e049291fc4810d2e48fa3dfc55b083e10da17fc7530f7e0bfa9f8c3d707920f3c6a253ef886e1f9c3b141df80e6077a006c12f001a08b29f6c31504ba097c38853eb88f6116a9f4c66f0cea13829f3c6a5276d4f963f38774a7a7057c431524180ee01bc2a4522988ce1d52394c6a30e5118be26284d30cf5058e0a480fd0ada04ca02ac45f02c643c491480f72222118c234910f221a109421f93d322260154302845f02c643c491480f7222211a48868471222e118c88784250c5e03bc92084e08c5f18bc2214055a7a6444c02a845f0b1948a60b190f127ca4434236846108d2445c88791110dc248a49f2910d08d244449e9860b22254f960b190f100aa00fc9f2911108c611c4887911704be489a9f2c45f27a6444c02a860b0b194f6695387c0a47f18bc2204163a7a6444c02a845f27b2445c91f847108da44448868425087e058c2c653e38232001c05153e18d3a18da9efc10702454f669e993d922254f763198442a7b713ec22a405580aa444c9e9c46b221a1194887842508de444422f843c8ee3021c056443d89f211520b1c52508a9015602a911108c611a48878ce72219015621e816321fa01b422f93dd00aa182c9ed84cd27a501560ae815720aa10f49ee816321fa01b4039845f09f2443c230910d00aa111c30580578ca2152a02ac4f9221e118488684a91dce4f747ef80fd00aa014c22f84cb23ca015c221802b09fe3dd403d87710149015e02a805300ae4f7a3b3c07b017a02949618766a7bb13e491f53d3a21a118427c910e887b117c21e910d08c2116c887443da7ba44440b190fd00da117c22b923f087a4f4c2a2443da7c200ac9ee911102ae41540ae8fdf01fa058c87e807300aa132c266843d23ca4f8c3b8c75f0ee20464191832d0442437a9f1c15d27ba444426584cd23ca3b9c9f084a9004a01b402980a500f6031c7ba53e188be115c91f93dd2222055c82a815d1fbe03f40b190fd00aa014c02b843f0952132c2668ee723ca110c9efc61f0c66437c19681190ee61d843d280a50012084a9eec45f08c611a4887845722194f6e2a593d38dc24f4a05fc07b017d4f66387841721f94f5e87e93d3882e43c23c1c10302ee04c43bd8782a7a3021407280c6a79f02249e4c0f101594f0e12c821ea75f0c641b08330a74703cc90b5329837e04fc94f81030ed21dec098528d807e4a3295bcc61075236f2957d1fd10f14a7e04180bca4271d4c904c8470c9d34b6380932899cf11d49094c9983f20842415c2dd01d20c321f0c2d904a50d6e1f08269241248341ba41d387124adc1c2410186b6166c2ce85a50202174c2ea939b03a62d6c73c8e3d1c0634b408b83a307b2076c415871f0772326405081b70f0a224c39693a30d5249fc67341d386b604042d2859d0baa4e6c0f18fe303a60e341dc87371c96384c69c8e5b19521c1c08b857b0a9a02842b281b70f1e208a0e9d39b24024df439b81d29fc71cdc5b8482ba73648044158273071139ce0ae8128991309cc1c3482b96b638f47018d2d1ce6480c64c41d396e2392c7098d391d02480c654410186b6040473b86070c1217442f181d30e622dbc7088e21253e1ae43ca92af1056123472c8e490a9a076c5e293af09d6112c74241d38b4a3a2c5b88e4b1c26388c72d8c890a9a1a343ca8809105612340ed8bc507a204b49d781d3039e15dc25d905b016611240c8813702a23f8a9d7c3d1025a074c2748576863b02840db4207863a081c19b4e779cee4f3a9d4c57b022e15342b253a7a0aa3b0c734c0ed016139960a981369cbf039c0654e4f810e05fa1add3a702022d4c7378e5f1c9e0f6471a8bc5025a39941c683b71a521c1c1b08319022e0ccc1ad87cf8f9e1f0a732ce4f178a38d42a68715240239949d491ff0d6639a29d4c5d71bfa38d421a86890e06186c2d2889b11324bac40e88750c5a15a418c8205021a0d2c6944e5f8202397a9d3c1011cda1cc473753a387da4e8635d872ca73b07147ba539987464e629cdc3b70e4619cc1c453998f8e4e36383836106324e0608b8332a6a30f449cc533d86324e4293ac57b0a9a49d4383811727454c9e12392889cbf397c39b8e6ea53f22740808c891cda3a2c1ec93d30bc638848edc6b90e59322644785a50e6239bc5b883ab275a17447258e1310d31bfc8ed4661876615f637f933c86431a249d741e186360e3c1b941018b1e04040c0938d253e16942be883f107a210c1908807103a1e3c95585d90c1221a41ec866103c2312e0ed88df87e64262330c3d90b1e06049c6920127924d94330883a90d3373c5b883cb26ca076c1c98ca9212e0eec9a841e1871a2c440f0837307760c6c579466187264f3455f457d82024e82190d29f0bae163c2f34209872620ea0f0cb1126ca2afa0efc06d0629040694f85a5264e175c9e1929f264e175c303858f0b4a20fc41e88430e96))) (q (q (ReplayFast.packedGroup 6 0x1f9c83594f529b253548778153288e08e407d802100360054a63946722c2033c03c9227090a458c8b293e501ba12a4a5e54f58292051c8b3870f22ad536601394f8a9ab00a4a6c8fff0fce41ac08490ad03120514a23823901f6006c00a802729ea53548b2848500f2055c8b3855b29f2519ca7dc0d901a6528ea518f04a9f3011ca5d54d5a9ea511c3f3906b021242b47ff94d529ef1c248b354d581c206240a2823901f600842ad94670092010c8b194d51f1153d67ff87e720d604248568189028a511c11c80fb005201c4067870922ce156ca3380490086458ca3d8f88a88f1f9c835802908be511c8b194c722c211ac234916722ca055ca4d84550a5e1632a49d49322c953ce0b080f5293553c69ed8f888fcf1f9c8b1847b29df00a422c47e79ffe00a4a2387e722ce5364a74c56d027a0114019823901f60084013841f0ab653ac27283230442187c21c87f30fea1fec3bb94e90ea153ae2b68045047203ec010876d0ee61fec3bb928929d3113414a80cf09ce02dca6047e7a88e1f9c095802704661c3c98c544788c2531c8b047e79ffe04f402280330472511c8b38487298e458420f870f29de01643f394e90c3e10e42af91690c0a53ac2c654e9804e53a411054ef8042006c00a80cf00f2058487780e101a64594a76cf8909fe031aa75c161262d53a67ff944722ce1c3c1a354c78052093aa23c027005253640b187790ede04f4a2384e50c3e0c8c11047bf827a011411c8021090a12048b2916127ee1efc78242398472531c8ab54e7804e08caa23c55b083e058ca238438a9cb0584a4154e38b3a176aa70c775106e160aa61c021243108e611c80270e16530a3cdc79b03d5537e2ff9165087b11dc21e54dd846244faa6dc481088553661279160a9af11ec22c54d58a16031aa69c59d0bbd53460c88f0501da533e26a80aca99b006c00a847d2579532e21b8f050952532607680aca98f08e4013823f297553160769218a98745ac12094baa983031c7c454bf895212bca5ec0ad1e0952ee119913ea97306fc0dd906b021242b2a5bc55b296b10fc8b04425884a11d421f54b381ba12bc05254b180fa0292a57c46308994b1e09f81b9258e04c2a56c26100f152ae23f8078817b01ec06880bca953194434986e4a94f03640698f0528823e22a52c1bf294750047c454a1810a0394056549f899a02b248bc917122601e2a4ec10728f948a60249228a937005400d8078a933004c00c8078a92f003c00384b327de0292a4ac87310b249c2a49c4830879524626a843e9ad7012420f8d6aa91f474c13781dea46b0cf491a53dd8112022c33d424f89024f720fec24f03f9523627480bca917071494f54678066519aa44c033029211bca33543d8d3250f2a43c15727a952160729218a90700e4076807889ef13dc280867aa9030e3c1e488789bff0eec394450d8d264512282cdff0a0a14342e585c7163914362828b370b9a3772282c5b90b6216d458c42e18a0a143433d42d785ae0b8433d47bf88be01c43f987bf095202b214ac56d0261029e14480a6851b0a3432f8294a64f00d40a1804508e64c9aa3fc507262151f60ae8122a8f7142c22a51f580e247d211dc5e70bd6127c2d14213804603120fcc23b03f2084aa3cc50b265551de2a485430d2e138aa3ac08f05ae0322a39c4750a16115aa38c03708d64a22a37c47d099610faa36c083017521ee43d8ea3031a3abaa35c2b9057e03bc056484990922162a34cd77078e36faa33d2890ee6046aa32c0e5010a0312a31c03d00720afaa30c0d928bf01f4051415182a20414091545d89a202b29f1c7550ea21d7c3b793e2a8b7006402e80aca8b302140645457831203fc96a545582a607b2a29c15902510dce1b981b10f1a1f8aa28c107024d513e06892888ebb1d740f5544da3e61f0aa25c0210159512609f8130a88f1fdc3be544583c607a4553544386ee19ac2cb544189fe4f42a1fc5510b2550f618586e8916f211c3a94643879e0b4c1158642916322d445b8078915f22bc4588078a87711f4220543986120984372543782b604a2a1ac73516b550ce18186e4a40f13a4903543180ea01cc32b542f90864aac1b9542d892216523abc7570b0150ae337867305dd50a621284428f371e6c3b7811883fb07f410e542781de4862a12c27d0705508e31d825b0c694e2e0bd938aa8430574090541f81de03dc26f541d8dbe1b6433d541b8aa2166256ec25904491bb63768adca833191495454178d2a2b6e1db87228ddb1bb4556873115b51bb639b8ad28dd71bb433786eaa82b1a5c29b86e2a537187494d541383963dcaa06c155026d2b6634f82bc95af021c1c34ad184ae0c32566c83910cd2b2e17e828e958f21943d547c1909e1f02556caad0ba62b442d28acd243e2b2c247854f0b221d2c44e8add15ae2b1c56ac6b307a61cb2567d3af06321bea564d2eb107d2b164048852955b2b3490f8acb281a1c84392867d0d461a6c34a8aad15aa2b6421a8ac5076e2b2456392f30fc24bac312864715ad2b165668acb15aa10d430d8aad281a2b14107862d159e212aa07c481088d2b3ea068add159e2b1c38a854d06321d6aa06d40d15aa1c0c566540da81a2b4ca078adb0d36504c56c92010e422b343838ac50ca218dc19d86050e21504e39a8adca8231a4c3288637067e1c42a07c6ff1599) (ReplayFast.packedGroup 6 0xa47478e8d02c615742a994b70886187c1a6855922ca132c8b4434d808a03749fb87530eee211c099864b0c9e0d341a986ab2929058ea70811a810302fc8358045001645ac3df916708e60b047ff823901f6008401484e50102058c3bc87770ede046c2ac9169299e3c149fb916508fa132ca5b40819ffe002c8b582c10f7e459c8358045017e139423980330472009c3d285831e0a02047c4882f22ca13a406b845310020162417c021293d0206013800b22d61e9405f87bf22ce11cc1608fff01f6539c98c808106da0c8c9e8811909ce1db43fd84528b07009c005916b0f4a02fc83587bf22ce0b047ff882f0462160c06e80d122ca3e24a6682e502be457c1a891568b0701142728473006608e407d802124521d14a33875f0ff61ddc2ac845310ee45a42738583298120be05f906b008a002c8b587bf22ce11cc1608fff006608e407d9319010253341b691650646037498f47a58c7a52ea2c1c07b038a029485684a90c1216742ec44e588e600cc11c80fb005201c406780ed01ce48a4a338f051f121d7c244d4b700f6110625480a4817f41ac022800b22d61efc8b3847305823ffc0198239004e13948b1856d091243bc2c191610882033c07680e701ea48a43a28f051f1245943b487fb09d202fc22982c30c7a53722c1c7bf22ce15b4005916b08e60b047ff855b083e53a48988623087310e43fa882f0b051106005916b0f7e459c23982c11ffe08e401080290f4a459423e949f1e0a06ac8b48615099652dc2a584410b061b1c30f920910691e96005916b0f7e459c1608fff00421e9403a945d1e0a533ca449168a8bb002c8b587bf22ce011423982c1047203ec013945d27ed1e960228473006608e401094a50ab245a4a678f0501ba4a2441981ef0bde1612244d16b22ce11cc010819d03424a343d28f0522d2122403894ce89cb41ac01094ef00e211dc23a916522c252fca5187bf22ce3ffc2ad8045001645ac23982c1006608e401392890ea21dcc3fa84e5087710ec191861f0c46088489854a5808a00cca4994a521dd524e0709492a94b011401994a30eae17bc0f754a381ba035ca5147a5806608e40108029031206740d0928d215a3c148b491650f4a079ca49c5ff0ead5226005916b0f7e459c23982c11ffe03ec00d80270ab206ac78294830b0620b4a2ec777026608cc04053c98c1207c2992c45509f251ec8b280d71f111d9e21f84a9099a1d9c782528d833a06847829169244f03c4a2e4c99804252e47c487e789fe03ac06347bf8eea1c3498b47758c1a07c223cc4790687058499242c19ffe05240a391670e1a455a145c48329e502060a9815f2631015e2b6947322c5002e0058fff0052015c04091670ab615648b0916909025242040c01b2792326202bc7e700ae1c2c7ff913122ae0d0c1968ae680173ffca7a8f050102015c7ff80fb0036005408d800b019e014c06c80dd01a243bc8b28f89090a53cc03c916702a60b041459162858341ac3ba88370ada160a145c02103f313ec063400b9e0a020402b80fb1ffe536411c802928ce117c00584a903f211aca5a41f99ffe015c7828081001612a4a6c80fb0472519c22f802922ce52d4014846108d2524c8b1400ba9b203ec08d87730ec20294005807d00f642b47c4810920d653dc07d823928ce117c08d803300525224160916501534f6c8b14081a9b2015c3f391311ffe00cc11c80fb003600a47478e8d0e12459c0a4855b0aba15642a9916122d2120421f84a90996459406e846f25121d443aa80a90ee64b0c40a828b050e0464052832d064e01ec04091571f124a3487785ff0f82148c357851c80af1f9c8988fff00ae044c08b9227294a3c140c881ab215a45a4084906b29ee1efc02280330472009c014855b296e4584265844322ca187c06e846f0ea21e8c0fc94baa94b008400d80ed015a4f248b3855b0ab2458426a9168a793121ca725227805243bc0c4819d034242b47829169021241ac3df81e722ce3266387931683cf156ca5b84d522c1015e7ff8033047203ec0109227288e41ac09e805721de06240ce81a1215a3c148b494a50e12459c0f391630f4a3264237846b22ca458426593c8993304f40228033047200a4944883329be161a3d2c0cf01c21dc4268916483cf0114232856d052a1df43bf9289106e079c2c040579ffe489ca23906b00ae526ca7b80f522ca033c09e8045006608e42379289106617f42c340579ffe1f9c913944720d6531c78281ab22d204f40229131006608e407d802700da05840af916722ae0cb408e87730f4a015c64c94ba85831194a754057847200a404e928928e211bc8b091650996185402b8440856f0adc33982c0a98f04f4898823901f6008400d8027290603b490c815f11020a0c8ab826f065a04743b987a519325372a23c01b021242b40c4819121de3c140a99482a44f01c422f847b090a121c240916322ca459c8b081490f7e489c83547bf890e459c240916108f6458c20f848522ca117c03880210ada1efc3fd94af27cb139c27494c0a44f00cc11c8021021242b40c88f05280202b47c484a9298d1f9e7ff80330472008400d87e720d60424856944729aa43bc0a994f527ca489c0c881951e0a45a4a4180ed280202b426894d108f63e24254916522c2458ca63c0d71ad54f96014824f22c2156ca7b52279ffe)) (q (ReplayFast.packedGroup 6 0x17fc1608057258d0b060c794cf22d105d600d801502ba52aa000c28b000205d48b580290006047400290ef01c204148358107215a06e40138f890582458c0bb84e90ed21fc43d2844e85830a2c01b9161005211d421f828b006e458423a80fb0472000c08390ad020a41ac00290ef005204740058f05027e06e425484d522d2063c2fc843d0f410a2e0148003023a001487780e1020a41ac09f8107215a06e402282390e8a1d94145916305823e2494f84e708b90b0611c8003020a41ac00290ef0052047409f804501c21d1414591630a161172145c003020a41ac07d800521de04fc08390ad03721ddc3b287fb02ea45ac11c8029023a002c78280e10036005401382950f4a459c0ae81771f12039403c847f22c2107c9fc844e82ef020ca4641758052000c08e800521de0384082906b027e041c85681b9008a08e407d81770e8a1ddc0ba9163052a53da0bbc029006e00d48b0824f226105d623d80fb0472000c08390ad020a41ac00290ef005204740058f0501c204fc0dc801b004e1d943bb812f0466115498c84e72486522c0728f88823b117c145400b831601f401880e1027e06e4022874525121d443bb87810f3e4b0c097813102ee05d40f59461014a154497992b10b510016001801b0052056400291650016526ca418f05023a0a2e23181f988b2458a08ec107215a041483580e71f12071403e8031019e011411c81f922c613a4a46811d0ed245a43aa814322ce184c8fa41f9820e42b4082906b038a00c40228239005211e48b3814303df1d140f3c765087a4a7a08ec4b12805002e038800302b207dc005860d22cd002e22f807100060564082906b008a08e401481430016458c23a9161006e132c944883303de17bc30485870103155c8b4400b80060414835814308be01c40029165020e42b407d8021004e15b408e9161090245ac005800101021fec3bb8295038a3e243d280c709ce114a040c10520d6050c22f80808017000c0029165023a4584240916b020a41ac2b6814308be01c402282390042002c41693f71e0a533c8b485f10b090476082906b0ada117c0388021083e04743fd93e50899047601b810520d6050c040c0450472528c3a2400580060564082906b008a08e400d8015051603d4a66916700f245840a1845f090a11dc01b916b22c615b420f800b0fe61d140028557131a45a2005c0270ff61e942284005804210dc25480ad1e0a027c59a4003847203ec010801b002a3ffc019800b22d60b043df916708e6020408490ad069a079c0a9800322ca03d4a66807922c211dc2ad9163009235aca3384a9032252f2001c08103ce054c3df91671ffe000c2ad9161000a012402191631f1211d4073949a800b00847ff8081021242b40f387bf22ce000c2ad91610ab245a4a68834d001645ac23982c1006608e401487512586001403880ed296e3c1408cc4a9296100167ff80fb0042020408490ad03ce1efc8b380030ab645842ac916929a20b04005916b08e608e41a6803325121dcc08c83230ea24b0c01394cf1e0a01f40518283043a44c4196886b22ad000e0f3834d01020424856800b22d61efc8b3847305823ffc019823901f600840138003288e06440ca80711e0a45a4a649401299e12a47c4916100864a243a887730fea10ec08e40038102079c0a9834d001645ac3df916708e60b047ff823901f6008400d801528ce046c0248043000600143b991631f121d843fb80e700f211d48b094b32995079e1a68081021242b4005916b0f7e459c1608fff01f643bc0c481f922ca17fc0f392d522c1079e08490ad031211cc11c80fb03ce519c024804322c651cc7c441e78bfe00cc11c802103ce01c423a916327ca1b348f741e78ab245a42ff8109215a06242398033047200a4a5b81e709523c1403e80a50ebe1d8c914881722c6147421ec4e708a907e67ff8081021242b48778189069a002c8b587bf22ce11cc1608033047203ec01481f91e0a01f421e847d09ca1d44a3392c3088252da272c0290092010ca789162887b0d34005916b0f7e459c23982c11ffe08e407d802922c2156ca338049087a458a0fccfff0102042485690ef03120d34005916b0f7e459c23982c1047203ec01080f109ca45842ad94670092010c8b181f91f111396078882e869b033c040801b002a0d3403c815329f643ba1a6c34d294645921a6c07500420d3478280cf28823e2406990ef0c1e07ba1a6c0cf01a253b205fc47727b50206005916b0f7e459c23982c11ffe08e407d802920d6011405f808122c2156ca33834d0ada458c265d32508ee459406e80d71e0a3e2428593d0869b11cc0b14081817e41ac022800b22d61efc8b3847305823ffc019823901f60d3404090ef0996046ca49876d22ca1ddc64c8876899711cc272834d008a132a272c34d008a00cc11c847d22ca038427244cb8ab245a42398033047200a4a5b81e709963c148b280d909cb17fc244d289106616121a6c045006608e407d80290ada458c23a8455264a139c27c875528ce459440a857b296e12a428e4081817e002c8b587bf22ce11cc1608fff01f600840408f0501da533c8b4855902c50206040916308ea02fc8358045001645ac3df916708e60b047ff8033047203ec014834d22ae057ca4d80cf01ce1d44a338f89258612221a6d16308ea11cc019823901f6) (ReplayFast.packedGroup 6 0x6ca835c087015d3e267c4810706964f0c1a34f89a80e087c039825902460d1a747c6990dd13a36134831f04561f561ac82cf0f7a1f52730c4990d2e4dca6b5c2f50dd532e629c920e99331a6413982b8963f21049fe4ad78d2a1a8c641498d87420bdc43bc265261921ae344861b041e09941d688650f56479a42bc20f04ce2b2a423c26f0d3219ea422c699093e49e20bac6bb017205d439648418046009c0bf4835891e16d49a548338e2a1aec13483e3109e1f8441f83790df2165a417c0af01122b5a416cd1b091e3422400c7b511211fee29e92d08fef0c6c1cc936e8feb0c6c1cb940a82c705240b147f38b7e49d23f8c715273d1fa624791e08f7f01b49ef441f88ca107a272c47309c90b4637f82d08f4b040c963476d8e0632e22c3c31f0ed9128e0a18586869b01341a640a781b6029a14ac14305290476251811c8f431a64a1c479f8e724eb2309c0ef0c251e7627f93308aa7096c2a9479982b64fca3c1c6b5253519862e586608f0304f443b477984ba215a042c08529091dde0ac93de8edf03a4a3a447588ea50a2072c0e528b1115e23a84568edb099c1ef83708ed71cd472047678fc61d2c2cb476386064ee23b0c2a329511d7632893948ea7194437146b18e961652355d2b106ed193e2a3872c8c970974420461384ae0a9418b443984ae087220fc143083e15b421c45f990e61f441ac45f5887e4f8422145f181e202c221bc38f086d16ae23b84f908b5161e2b681030265160e03b8071061a1b0418b455d81d613fc99545538c660882272c24d029e1d5226ac6990dcd132e0778104890303a462b447b8ec221120fac61703e911e63378677057111860418b4d166e16f45aa4451812a024c33d444f81e2527a226c02b043d110627f80eb0a8510f635f849508771a5c33d443786365204a268332869b054c95e42f185ae0ba607491d485a3171c9af42c1891a12d2145c15903d908e6178867705d107e635882d083a350243cb889f23fd02a605484da82eb05d40e841ef8cfe50120f5c0e72655079e0a98177a7aa168a0bac795113905560ac93df0b450476012802902fa168a08cc0ed020b021c90c40838106169c2d685ab168103ee5a68e2f0b96398205fc0bf1672171c58f40bf8b9a172c6ef40a98d4a486426e408381062d742d88b38810716e42d98e3e8007055409a4001800641ac0008073026d000e000800322ce020c98b807300de1fa2041c0030e1a459a001c003000201dc014856d03f1002e14f867a8007000c8778001000b01cc03781ec80070114095800100de08e407d8021005204fc00190ad020e3ffc019800b22ca038408e92890e8a1df43fd887702660704a5c915f1f12315c17280c728f244fc98c84e722c6098400284528017000c85681071ffe04fc022800100de01dc07d80210052326494694490ef21df4961876f0236002c0419161087e12a42668f0501b2029403d94c0810700cc000806f00ee08e42ad855f22ce45a430892410a86134432a8f0522d60364040c46d2511002e09f8021251a1df464c8033008a000403b82390052139c27f8f8901a61d9c944916108d611b48b3870922d5000e0059165294e000a02bc62f0159001631e916a8007002c8b28045027e03ec0dc94490efa00140018f890ef24b0c0008077047200a4963805722c200dc94484610151015e2f7800100de01dc27f854309521334a588f048017011409f80fb037251243be80050ef24b0c0008077047200a407092c70bf245a4005916129223c1408c843e801700dc2349288800b00040378239004200a40c5818f1e0a45a416080ad22c2134401b916501c20012001c0fb037251243be813f008a00040378239004200a406980030316063c7829169058202b48b084d1006e4594002c11d2511000e069932909ce020c07d81b928921df43b587790fea4b0c09f800100ee00a43c192c7000611548b140038bde020c037807702ee45942a184a9014a3c1426684d122c245a420f84610b4e10da000c00300024594002916702ea182c8fa40058102001487780571f12034c000916500060414835813f020e42b40dc8045047200a40059163017e45a4a379161006e11ac0f740bf81a604fc0dc8029031e17d40f581e70f31002e00290ef00ae3e24069800122ca000c082906b027e041c85681b9008a08e407d829508ca1df494494710062458478280f10015020600290ef00ae3e24069800122ca000c082906b027e041c85681b9008a08e407d8477090611f48b1916722c20a54a38877c80af00048b2800301d6002c8b0817522ce015c782828b0ef21fd405f9163083e528423584a909a2020421b40bf805202fa145c00300024594075817522ce0414835800521de04fc08390ad037203ec0148295017e458a02bc003000245940ba916700164584082906b000a43bc09f8107215a06e4022823901f600a406c818b00ae07aca38877d052a537c8b14175803600540ae848300f1015e0059161006e000c082906b000a43bc09f804504721e743cf875528e2117c8b3815d2935002e000916500060414835800521de04fc08390ad03720084014946f08fa05d48b49167031e17d421f949f09523c1406c807d0eba0292000c00521de000c082906b020e42b411c80fb004200a4070811d00163c14145803722c20004072817522ce)))) (q (q (q (ReplayFast.packedGroup 6 0x5c49bf5573860655c634a9304aadf05c48adc5b722b555b6aa487e0a50b1afc9424cd98d76336285bcf1121f6062c85b556b84de0bb2ab4c6710cea1b929a9d3530fc5559ea5082ecaacb0a5c153867a99b31ae466c53d98a6e1baa169c61d27b20b4aab1c6ad0d722fd2ab0cfdf034e404a56cc27315b1557e139830caabb1b0c9db555b82e2305aaacc6990dc94a961b892a50e39555e33a82ecaaab19c42d155378cc205aca9b8884a80f0d2c0839406aaa705c42c947a184b211e43d0435984561f7c3e98358aaa3009c0be4333822e1d6c19947f18a9a1fc2942c527250945868b08828aa9f528415d554d8b960e7c32d554b893e211a93dc64524f50cce3e18332aa931c6413393e1891a4f82aa3c3b7070619cc56d55458d161d62a02c39d04ce1a14a0254c9810e5322428c20f277e214419b544d8636099c1078377289a0cda6b5c0a1086a1a2c97588070f62494c25f93f90c8a144c6b5554388a205f295fc565257e1642aa0c0b305e554fe28986ea8d7b124435e553d8cee0af2a9dc699057554e634c82bca4e31acc938553790724ec29dad1f3276954d692682ecaa5f2d7c0ed8c2aa8d30f34a3452b7a56e54bc58655338d460eec3915531886a4472a97c39516b954b6057906b0116168aa95c5f126561ba2a94c6950e41549e038843e9a9f099417b8d4eaa4b17245ae46f98df215a2a91c8930f555486878906d037e3e2aa8fd51f07520e9c5ae513f876e4e6c900937d227d4e1e17b9386aa3f326c1d58ab8a94b0f2ca52551da81e111c23e86e29a5f34bc67f83a51b794ade1d583931b790e461c892b6a99f1c648f494cea4631b04918551b8a8e4bdaa8cc1db02d24262697c395071e34ba93fc6c124fd211e3608846aa2f09441864391872a0e4464d550faa1e0dd2a8ac74b27615356a6a838aa99f533c439551385ee32d2a88c3cb06e9508e34b85272845543e95893b0aa1b3e7c84381bf2229542e2939509892a137aa83c47d088d541621a948498830bf417d8c40aa0705a484b550183523b1aa7fc3b926b153f63da8842a9f7169c98153b78d464edaa7cc47f088d53de34d863a8ecf099c1c883cb0ecd53d601f803d0c751db62a7876c8f3706243cd54f38a6e1a5c2e894f189321382a77c5c70b962ca2a76c4af1e3d53ae30e86b50922213aa74c6c107ed539e13282f727f153869ee80aea9bf171c2d88e00a9bb076c0d9465b863e1bfc32d54d988e61222a6ac27307855016a028376a9a305c42cb53918dfe1c4c2a69390a99f19a437b83708cb7153432d54cd82e605a45ab54cb8b624ec2a63c58b026948a62d89228a98316c42e58b56a97f11c43aa54bd83223bc2160c435058152ee08b8974a97318c435354b78aca15a42358488a96b123442746bd8d7a213aa3ad1f31072153c0b894748f5319e415d422d845a1ea43be4b9f970e0bdc5cf51dd8a9e4772a58c1db02d606c23cdc0ff028a1e6aa55c033006e15a2a53c1b5066e1f1c3c44403880606c2a25c06d289552960b9900f25620782a51c51309691f2e41087caa93f145c160549b8e320c7c8fe92f28d9310d4381861b091e16bc34192eb100e213c92986c9096952562ad9128880f0e4c13393f9072602849b284070365524e1e3937ea923049c7ff4ac5958a5212a46c393079209a4a44548b8c3a1ad4427548982e251ac9588374a90b16bc72954799072403aa3ac5970cd60dd2a39c66b06ed51be361849f0cf551ae0b8900ea88720e48f99442a8c31e3c0d8545da01e4e940da5459a2d24cac78f46ab8d56403aa24c2910366511e3c687b2a73f05c4610518d88fe10fa807c5af273d4036807900d231951062a785b323bb12442cb47678a9e05cc2d7848f0ece4772a1cc39307222b02a14c025005205f2a11c49509c1502e5ec83911711501637b884ea45f1a5c9175403a1ee3e340df906ea7f302843488290a7e701cc036830ca7cb407478f819d22114f86348884ea7b7097418640038212000a8c5c1a903564422807d18d0ab2157c8c5500da01a155c80753c382b64f7a5dbc3a3176d4f0613983b507114ee61da9358a75b0e9c5c4438784f20e1a811c55f2045135e80390b303223c32263c4c709ae19ea2fcc61d045617e29cfc54f22b54d7e85d910103163c52996d2eb100e4cb28adc48f0b2d3ff68ae915b0ab23ff28bfd3dd015910468bf9159082243f215fd46b010e0afa9a5c75b10954cae07780b0a58b11fc22152bd874e1d2293ad275257a068496253299f2e44240df907ea63f4c7c8775269804a49a2213c427087d4c9684981971dc14c7e782818b21594c6602c88170a394b460dc90f6a58f01c403a81eca58b4af40ca9092a2df45c4800855922dd479696291e50342069475852bd9f82063c7ec5275a1ee401c0c490b2a41349d49048ca8a53f404485d81911e294a6e07881049abb19dc33c8d5ca51b474c93cc0f303d949d617e82f719dd463e04a808709c146368c790110ab64632920c5c90b663802914c54f0b2d483e9e08d38a4130bec62151e7804a031a8f0c841071545ae1e78bc8a2cf459c1e783d11741459e5e383d51975126e26e84e1007e126a8b2c0e9062d458e31d9423043945869539270a2bf45ec803855b22e9455e247866d109e4aac41f88949b03360444b513f90823e22898c7e10fc61ec43c682910836) (ReplayFast.packedGroup 6 0xc6c1cd8330ac031ce470a55ff80e201bc32b55fd84ae087aafdc73916e1573e0f181e9155552eea5d88eca41f483c72554d5a9aa180c30091cca9ab44a42fe9124a5231ce472551b99a762dcc08b8e4c9f4f19cc33b86e494a703cc9ed4461ab9e020c23085bf1c6d1ee604c81b48f5b1eb43dc49c39cf61cf474549bba9aa0e124d8c739150d26ae39b892c934f25d439b8964934329c439b8a5293333ffc0d090ee932f0cf41b648c18ca6195403c45cf8d7e01440258495252115c602f80630b19061e4e181870e6e26aa0c3c60b0c0a061c2b889990b9e269c4d0899f132e26fc2e588c0932f267c028801f00c64ccc6b28721132e10fc4d88695086a26ec28b95fb2371173e0c3899f0b6623022b8c1870c0a178c4d3899f0b6216bc4df9339132d061e30686050af215c44cc85e31342269c2a88187022515c647d860b0c0a15c430680510096173c7d389a12bf7112c08945cf837e448427491248ae30144025804d211642342748f56830f006c00c804b009a178c47d8187134e270c89786b30b9e1cb43278899104e15c22e7c1c1037a412a23dc1ab0ab2029423d85ceabf3174429284dcabef0b5c8ea417587da05d2afac0ad01621a649ee5353873a02849a99363873a4d8aaf9d19d203a156c8d255f1a90208bc4c655a98b660e8c08b94b0859f1adc16743338e2e153c3838332ab4f1c1cad4557987463f72814c11720514cbe24895a7265e13ca9b3c19d1e2d166635b826926cd0de62a895790b320de444b95ef8cca1cb2af6c80921214d9e167841706b119761cc817126cd12fe0b885b3276112de25f865d096d57ae44692eb277d55161e587f6a1d31a2437e85b50e39424630d871904ce5512167c3db212208ac87482ceabd3096c10f55e784fa0e2aaf2cf13031643f2aefc48f2bbd4d569aa9392a0e33e4c88181bf20f53e3e7c781bf20e1578e2a885b90b25578641c88930b2a198c39655df8b6e16549d291d6a4b31ad492c55dd8142083c77c55db8e0e045c19b55d9a8a20e22aebc7c7275d4d060f88fdc84370ed49e0821b27864d026d9c3b51b65575635d83d70e59564eac98b1507563742ae9c03d00760d226d9c7b71b652dd617e8b74a337406c2af919aaba316fc9d955cf8b8a11826d9cdb32781364e05c8d932605570e30d95c28ec71a643b145398ba21264ae684e30a720412ae6c4990ba2136aae5c29b284d027e3a0809f0e8936ce6d993b883b3076404f81b2ab930f8c5d055c783b6475aae2c29301b60a3aae1c68b2441330635c86bb198156e613491fcaa6f06043b8827305794eae30485a2850f19ac143537381de1dc2972c91b0b62493a925c4351ea116ee2dd854d249549c62a784350b5e15a292ac69908f21ba2925c57b0ac147f638a86b9091a213c44d872c916f123c2d7854f0d1210d438a861b2b82219c3b6883f107a4bac403884f103a494c25e84b50d6615a4123847101ba052445b4ac5886a2b141905161a2c215da6e5c715063e47f492a4dc98c8e1e0a6e3c5c724a64b8c38e4dc18b6254da6dcc6c1245d36ce1c09373057e085c9354da18dba19ea6c9c83f10224eaa680c049008e49c2632c69724fd21b69f9924a8c9f193c4364bd580ea01cc32b87108227044c6e487311b952c3e32886ea936b083cae04113822626d4a948dc6936b1cd46e54287850e12f2089c1132b7236e24d9c867107e201c24784350d124b943b641138b4a36844da89b30bae174c5878d931b66153c433848f107e20f49758807103a2f546e08703086a1a243b695c124a652142b484b5048e11cc04f81130d9a22de45b864c97ab368443388430f1e2f540b59201071a076ca5881b3022e028468083bb18c957064338ac9064156fe046817cab7b03cc18b54ad890a52b23f4c5b70d2202843f455bb959a200aadcc7371b9556de32293beab6b0c6438388728f4f0f6458a400d8ef61e9c00641fd854607f2ad9c2a9099556c60ac8120ab5f02bc058906b265639a4010806d024a49d2ad6cee303563f6aad5d253086a2b128fbc0a10d2247daad4c3a327014d8613c9360ab4f154497b4e538b6e394aaa7c6c104de0c0caa755678d8209bc1819567057949862db9260aa9f553c17647a186121e82a73c3a729cd462e0ce918aa3c309f48f05439872a50e2190c7030641542e34b950aa4a71c0c92953bf8d164efa97fc68b277e083c97f55a58d2e1b92ad1cc3324062ee21acc31f06b2424224bc53709c213749f4849729b65052334c83d108621d4955866906ed5686ad085c90b8e2bd2ad0cae30b963452acfd59f0b96171c58d559f969217246fa559d96e616cc738559780ea565aacdc54f0a9a3942accc69b29e9565e0368544a6df0c7c1ee936eab2b444c0df8f9c9a5334a4649559387260e545b95591958654cc57b558f992a54cc6954d29aa6634a226ac30309a9563624f955cab170e4c1c78ae6ab1300a4091558787260e3c5755575872655d28f4c393071e2bd22ccd1e924da1662a19c6990d8250caac2c6c10dc94f8635f8510a77b1ae49f0449d8d7e12722ccd3bd0b3152d634694b4ab0719d4271558182d23072abfd57f035e069c773557fa22a068c792533fa67e1cb2a8dd51b23b555f60968c8aaaf74c54a9a42eb84de1b0418182eaaaf34aac44f87e30e96154439686630b3155de36082ecaaeb)) (q (ReplayFast.packedGroup 6 0x3c2c78786d50cf60dec14048138e6a1cc40f2894f15061aec1eb805b0d2e1a644f3893711ca539c3d592f512ca204a4afc5d70ba62752435c48f01421a44132861b10d61d644af88092a0926162eb8efa930310d4814483382e220ca4bec03b0072259c46a8a1313ba045c0508eaa92f710d405088c892df12c48b94965a5f229e2490c6970d322482493c319259124762d886ff0d1a493c433479b886a171c3cd490d8d2e016a465c54f2a351ede0f48fe08f374e4c97191e283cb518c398873503ca2a0c5368eff00b61a5c3db89e7086a24dc0328039007e239490180a112de574c486922b03b63ba20f2d4630e6a1cdc3db806700ca00ec01c803d007e56640f284e3243e1a845218a5913421c84391854f1dfe542c38185a5071a26ac4fb81f711a21ae424892f7107a1d2c3e3909113522b6c4b2820f022e3f5420c833883cb5664a3187350f6e00ec00a8013007e0794b348a6913c610d43cd89352cca5924a9986a311ba25b439081170ba629340c281711f911e6e3db94630e6a07944f1966900ca01a4141831711ba1966acc8a69086a00e401f92030b920e9c050874912da3c647938f09076e174c20482851372522452641e5ab32518c39b87b71dfe1a5439087230b4a0e340f289dd13ae248430d87030ba627542a7897b07a6546c4e391450c8a4aa44ad9417123a26520f2c6950e460e3439085a51dfe5664a3187370f6e019c032803b007200fc32c85d303ee23444c389a11356480c05083d3086a1a244d38eb31dd2505c0f2963f0f3626a49bf826722611966a3187370cb2232a48ec2671b95232e34a87210b4a3bfcacc87b728c626045188927145e28ac1e986890a9e546c46589f30142451432295aa8cb31a5477f95990f6e153432c89851256291c30d8703119e526c90189a515b6258a32cd4630d2a1c842d28eff2b321cd43db848f10ce20fc4038659117224744c488a38d224a5232cc7b710ce210c955883d0f8e20fc403848f0d2a1c8c1c68eff28c600bc1e9933f0cca1964951897d2cb2228c45bc703116d25f634a8723071a1c842d295990f6e25f456d89af12ce4e3446a49af8f6e518c38a8703252a598a4bec8bf252a26ba3dbd4632c82287c509966714363bfc492868b0c3625f4a3187150d2a1c84391838d0e6e283c90f8a170ba6272c4648a0b01423bdcb2f87b69def019c01c803d00d20c8c107836106da3bdab35c737141d287ea31803f2b324bbc50f872f143559a639b8a58accf1cd4a314a6d807e29b49778a82acb300f401f965925de18ec34f8934942f518c3598a168f6f257cb3387b6acb35964497542f863650ba271c6a1007200fc271566792be0edc4ce44e38932175427156659372592449a566380ce0194034806b11aa233c458861b086a153c43385af2b8220f440e8875064e15a2b30c2330471597e1339156a677011499d52c98c364b22b2ec06700ca00fc034806b21d21ce453992ef150d596677f8a68aca73f9c7778191214120d63468834ac9f0f2ca1c9102a1b7436c19790faa3d30e548f4539da1324e7482a563f83c6076c468542fa85e164aa5ecfe9297a428aa4ad11d292a3fa2b04c55b1ddd518e512964f2c7e52ecb2c893b2c12518c3518a870772596c527872111da5664538806700ca174c2ea8a6103ee07a4b29565b938223b4acc8a7100760054009803f0b1e05c40c28fc9086a27ac39e921f14c1596651294bb11da5664538897500ce019401d803d041e480c4f5921f14c207dc0f48fd4acaf0eb40b8944cac9f28940328039007e01a4b1f95992a6629c449d88ed2c9e2a1c18b873d05fa298490f89eb2cab10d40508f08ac9f54cc49d83a72b3229c43818991282e1a544e0872125e6099c2d287e11ad627ac999964f149d58fe5128a8d0dfe1ce4b1f8a8714e2582402d868707521a5c4f585c7086a1c7444692eb100e0c841438d6b11d9594e5438a6100ca00fc03589eb0a9610d428d9118aca30edc3db564f8a9e4bcc3f1874b0b2605c4476564d9d5e3f740c58fc4ac9742842ad8fbc937b26bcacc89bcac930ee4a31563f807e5664977963eac8f186c43287ab261953d634e94f4ac8b1ce454655f9807200fcafc5643886a478ab20c731143d518e13786a328c558fe4d88a8cac7b1a54b1dc5d30e41513e0188043289d58e61ec83cb199958de14d935688c31cc458a40fb88c2020c07d43798c1e07c2116c31f06f104be116812eac4b03a4b124b2b81fe519a418cb35167a112c595458188de14744188580a487098492156358e622d22b19c54d0ad158c63638656a437056490d562f82a64f52b16c1310efe20dc2c2562b89a217c2b14c15901da07dab13c07d01b6028a90bc0f50c1e485ab12c2dd18ad588e076922aac4303743a8561f82b249e2b0ec3d1078e2f6ab0dd14b0781573e2e58d60aa5f573ca97561981ce0a2aa66c37d077d3a0634086871d014e7ea66939f1555585e12a8232ac2b58541d883991ba158565b9839b16293a3635b83db1d19265e03a807706d917160ad89968b7b17145a18b730b7a2d7a2e2c5c51c82172c73d45c58b8a16fc72656138ada1222b08c33d286d583eb008e129b8f1c0c6e35291a5223932b06ccbd07a22e8a4e1c79f13855266a4c9218ac1724ec49e88c09b8f1a1c6e356099dfe24eab03c15f24f1581612a8230ac07) (ReplayFast.packedGroup 6 0x3c9425791ac802b1bfc2d8924f2451004e00a81e512a2004c49d82f70075004e00b80390d1a00540f28951002627041e4839504d2016c0338065007e01a4035936b14e61bf447685cd254a0c7c4c84039802a07944a88017007200f401f89eb00760bd417d82f7150e24ec49082bb0cf2137c29b92ec8077005c009801513820e540f289511322061453e4013802e1c4c02d801503ca019c032803b007200f401f806900d60d2c1c683b512a224ec476868f04ca004c52785b90b3227aca7a8a730c361bf438e888d0d7a280ca8589b08b33016c01d803d0696005447680170026293c1da893b03ca25441c694e70f622234b2e4013802e016c01d803d06960ed400a893b11da07944a8801313d6539c3d8888d0cc22892009c013002e00e401f950b2bf21e7a009c0151406004c03281e50192016c4a8803b007a0d2c1da893b05ee23b451c8067122607b40ed80b91edd138e79e8ff3059a4002255cec7086f3af40df8e96802f005c00a8a8c86b319e426f42f985f221da02dc01500b62a1c00b9644864b3e4416491428623070c0e5904e80b700544ba8017002a2a3400b8015144a0c4400a806900ce0194035803f25de29cc00b879b12761a6402d4311921a27aa167d49728cd0b161e38358850b06740c48eca83ef1c8435183bc830b09a41674017802a289400a959914e20a1452784e3002e0b140c28a6100ce019401d803f11da07dca5d87b6858b00540f28951007e54ccb28893b14720fc49f882f722d90a1600a818514c200e401f828513d60b14501950b0e7a2a1a162c717002a0614530959914e207944a894fb092220fc42195c3255624eca99937d12ea52044e042858a9e00540c28a612b3229c42d484350e06005441e881d0b7628fa0c2c015243e061434a87210ba60b144f58a4f050a45141884285850a487c00a89eb0d12061434a87210ba6293c47682c50e06019c03286452b56494c05088532c162084a9994bb24e10c4600a8a7d03ca25445018867107e28fc4c892a704564962162c0151449061600a8a25050a487c00a81e500ca01a44a889eb150e23b4162893b06220be40c242c5802a0b142e98a4f150e54cc9be94bb2cb50b1600a81e512a22a1c142921f13d6019403487210d4624ec18882f9030a23b2142d599002a019c032806900d629ca0c2c039007e5952017c71722ad005e00a89eb086a289200ac8130e6e079400b802f030a00544a4921f1285061600b88132b32268490f89dc805f005c409966b243e272a00ac02f0e0a204c00b83d709564df439b806700ca00ec00a8013050a23444eb81f71352045c27184371486061420c81711f790a160178813002e0f5c25586a30e460e3439085a526fa487c4af88c5132a153c0b8942e802f00bc40995990e6a0794032803b007e01a400b894d14d2237418a86590e0a24d450d937d086a045c4dc9003082e10da00bc737002e283c01788132b322684382806700ca07dc39b88d103ca252401d803f086a480c08b892d1fc24df420c84371351005e409802f2b320794033806500d201ac00b83d72602252c457894526fa480c48c401790261a5439085d30b4a4a641c6802f2b320794033806500d201ac00b894b115e25144a387052406045c48c927126fa2064a3a8940802f204c34a87210ba600bcacc81e5007600fc00b88cf148e282c08b843524064084495937d07e1005e35d88130d2a1c842d2802f0646566438a848f002e284c464861b0d1221ac492937d1066267200bc48f0d76204c34a87210ba64a641c684a9005e1c540f2803b002e00fc0348707050a4df451c8231064a045c3a684350b323fe416290028e9b079451c802f0646204cacc892f05ee25f22ccc48f0c361a2493888210eb10c9635d802f1026566438a88ab11aa099417b868b2c8d0a162a7802f0e0e123c35d881325320e34acc8715002a004c0c2828511aa22fc30d868904d20c6c3e04285802e01a40f282310a9e1c1c24786bb0e621c5401d8039007a00fc08b948d137a186c344843524e23f247598fef1ff2207c40c88230316213c3ad874d058a0c9420e402f90260a1401788650b3212aca99895b130a269a432c8130e6a24d4a99896c8b3300bc142881303ca1a543908599123226ac35d85d3124a4cfc495459990264a641c686950e4200bc2cc86890c361c540f2953326fa24fc4d388b512ae1aec2e9826922ae258a2ccc8132b32259ca99892e805f0a14409959903ca00e41418a3909561964017894b11aa259c17b85988957204c39a84ab13c6487cb3444ab83ca28e44098737007200fc34a87210b4a12ac4eb84e32a16283c52188cb13ed12ae2d28813243e257cab889cb0a9e546c4e3402f90260794033806500d201ac32c9299071a00bc25582f7115e1d244a244ab83ca0a0c51c8039007a00fc89a897b1de900be32c88130d2a1c84142802f09550a1640981e507ae4c04b28893e805f079440987350e6e00bc17b8285114a25242e98945116e251a32cc1e5050628e4409873511ba59a432c8a1a895707941418a391026019c032803900d201ac25588af127e1666050941707e23c1a255c81325320e34033806500d201ac25588b111b2505c45f8599117112ae13286bb10261a54345861b03ca0a0c51c87150072004c00b803f29ce02843d58f091e0e219425586230916))) (q (q (ReplayFast.packedGroup 6 0x299c46982fd074e0a3219ac035066a480439285d3148a4af44664335806200d41c6833509720c843a488550f6a0a3417e88da897312e46b2893a89730e3401a8037006616942e988cd134647dc1db881d0f8e258438386f9066d0cd61c68691006200d413382930f5e1eac3d987f923e6202419092f3066a35942e98982866b291453384b90de50196032921f2a524a642d285d3071a159ca9485d30b4a487c01a8037066a274c2a7893513b61c0c345862d266a52aa49ac50d138a27a44bc882187a6546a19ad299071a54a42e985a5006a00dc41088cd0e9247dc52287c7007e1944388898306760cd44b048218d2200c401b95bb2909159e0188035006e00cc4e488c714121a44729880b0f1e1ed40db841b05190196032856714321814a9445678e6a288a032c579243e00d401b8033126a1c0c345862d10a62024410856700ca15342a785a5139e28a4a9485e3146612e44f84935a43e24d42bc8035006e00cc4ed893b2a524a642d2838d00ca234c40e91f69277299c49bc73514dd24d62bc921f006200d401b80331aca48042d285d30c220e34032881f100e1ec414682f5161e0bf4018803713c2236c52589338d22394a498c60b0dd5242e34c92fd00264512315c515121618ac50e46298cfe18a2497c5c9006200dc72992e9124118ae545892f11364bac3158735150107be38181ee8c5700d401b850d0d7e29ac38183210c5627943229414925f262c56a8a8a921714544fe8a371216262a496d2790dd5242e50e890b1516244e1e991da921715342258899104e15dc096890a866b00d4019836106321c1c19a44b9806200dc24686830a2e12e2286c6510a19235e1af871091930fa446447cb86361f2a379c5e313f118a601a80370c8e18a228ac91314ee1bcc5248a7b0a2a295c2e995290e6a29d228ac8d70a2a16fc50a45158de629244898a770a2a4ccc4ef451594f6244c53b85150f1624b41c692990e6629d228ac91314ee00c401a803725d6201c25b85130a36145453a89fb0d2a1afc3718a150ca20c84532492d91ae00c401981e9036d1bce3798a150b66235a379c6f311ad1f2e2a7870729561f2c19b492b806a00dc382862c8de71bcc49583a7126124ae4898a770de654cc1d18968924b1e1c44b49058f12153c40e94aa8de7244c53b8905142a1c0c532869b0de2044c3838adb12d11bc637986f1006200cc0b881b528861e12482c031006624140da8789103a2854490c54f295524160b5890492331c049d749138e6229ea486d2650979230606d823d25a6589a009c01311811276009849c91db004c65c47fb80261fea1a6c0130699192e009864a91cb004c96d48dd8026418a46cc013258121be009886e91ab004c935402d802600b203cc01300f1233e3bb88ce91a3234446a9179095e45d246ac4b312dd23467868f0b095a3c22467d35d119e03cc07394e907ee0fcc1c0834b242a0bb2467d35d24560d1a465c05f03d923261158252918b57a438848bf812a129a37ec6fd248d094e92c926723b508d611a825304aa1c42439c61b0e0a0c6443948b98026120c9564581828615b42748580916b0ec49aa48af8e0a595a160c68905810a1e32f82868b4f169c4d948ab8dfe4b92452d4c12b3921de34c954e90d71a64ab345c18b7e1702432c3d32c39216e38192708ee71a2456244a1872e1dca033c4a100cd215e0ad815d0e2121463818d6a90671c64a02481388a248e224bc697092d1fd63398d5c8f9316dca2e47c18e2652d23dbc71527791e7e38292fe8f371c1c9c047738e0a51323adc68515951b2638b86c88e9b172c69646bd8d06527a243c013090e097c96041fd868207f232cd40b072a0ea45bd463f87660ebc57b4429875610a22e0c707275116ee39b8a5a8b5306ec7ab45998cde19c4288456b8386072c82d4519895e447205bc48d0a3202dc277456390ce2b24929454382ba163229dc50f0a0e19ea29ac34907850ba6912850f05d110ee98a80cb018e15242a1808f0d8210ea26fc013295910a61d283a9155d0a5607e8294859f17c405682ad27b909a654086a31265079631f885b09d5046e8d88f9f09d246d2061c2cb0592455204bcf8d1f0a0b1c7cf4081810239ec2e18b72810317042e68b5e80d7390c10787050d160c6c133839700d64efc428884b10aa47cc3da8377052606445a1406b872e099c721820f0d16191403595f119c202043e487b1051e215c17a8e4b0d2a5612040ce430e0a4ebc6b0406b872e099c18d8e43041e1c143458a271c9a025c9c9806b2c060cdc040824d028e0ddc3f092eb0f62478cae2829308da06ac167406b8d16289c04b93930b4a19141cb8267041e1f2497587b123c60a3c149842d05ea1b3c04c84b31c9637a403586eb10ba4f6429a86750a7651da040c68b1c9a289c04b9393072e099c18d820f0e0a288cb018337049a051c07f819502361dcc06187e125d61ec48f195c50101030e20287f4812f0e5c133831b041e1c14345888d1116221497587b10f8e47cc8f1828f2b8a0a4cb01833706ee11b41248191028e2caa035c39704ce083c34587c90f8e4bac3d8888b23c60a3c149939305ea12ccad28de880d3035406d8ea080cf09ec061809680cb15ac378856280b720e48f99204807f1a4c3288636807b55d4958915a807710a4a6b4039802601349704017a36a) (ReplayFast.packedGroup 6 0x26f483a834f20cd26f61a88357228d253e1a88357229104be4a7812e9373071c84b49af808a26ba4dbcf67037e410a4d9c2fb16e915ae7aa856b210526c602289b0825f4e740978f5b039640da4cdc145133526c6024804720c926be02380431e8d26ae02289aa91b7236c86f432ba1b60cac19690dc935b3e440e08f4a934b269485781cb207526960e481c520d9107e311841e930f26944c349ab80863d124d4d04903824322153c2a72971269e0a38145027a4142419c04b1065033e06789a1009601e24d2c9a5037606e479a49a59f5a071479c494f825e253c0e181c11e85268e78786cd1e1526864d089a5134526764ce8f7a934b037406b8e9893473bb40688f7a9343036407080d31d3d26762b591109337052c09f8fb0932b087c1a44993a1e61b3487c4975a0121b34802496b92ea25ac79a499184ae09741a4498b8e721cd4548441388264c5a4c4c6c70e6a270a4bdc14512f5261e79b8fbd037e3eaa13dc27b01220bb24c2cf6b130706fc823497d80863d4a4bdc149027a41724bcc13f029a3ee24bac1bf03863ed24b7c1c11eb125b60df81c3211125ae0e08f3e92d30b1c1658f3a92cf1b4c79749658da640c231ac69f0c69258e7778197214125864b0915d048644e24b0c245049244da4afd0eb047e44024aec24d297d1dce30384cf0ee5256e4ad8bbd07d22e4a4adc3ed07d632c243dc951034621ea4acc0a11ca5255e7b99097038a414a4aac193032e3a924a8d2fb2c99253e8209099037e3d92097c12f039206f40e38f44825f4e740dd81b91e9d00261648008801f003c5d781e91529003e0f181db15d9001e96a855b000e003c097494d85fa30fa4a5c707278925261dc8726845b05cc11644df82be03d426f42e183fe0872049c29905560b82046c08d01260bba4a3c03327c52516073947b0a16479a4a1c0f70dc212142a241638ada03f40b147f79ebe424c0df903a84ab095410147e58fca1fda4a0d13d230e0cb481248a99ce622a2444c54d111124fe5ac921f164524ee381870715dd24e67e39099033a3b4249bc117041e3fc249ad115204a0624865492f825644bc0dc81bf1ed912ce88c84b31dd924a60b88bd692474e7c5ed4921a3d6161a48fc19103163f7a419c0e900f11b2e3658aa12ab62f42365c6cb161a05ac6d846cb82d205cc5a6468581421a14133848f28d605c441f8843100e1ec495584bb27f21b2c419491183ba57440b5946110850b4e18c82d28d6305ac5c3456782e20e643588566915350dc5ea81288a5314bc2948078909b1c0c3838d348fe71fcc773910303523f7a3f9c8a9033e1fca117c22f1099241648286d30d9e4352482d0b10d9a42d2017c39d005d2406225932e80d73484643806b1b4d23ce1078bb487b723cc6df8d7707b633aa479c8f3198e0fa469f48f387c60f7c65a4213842608c2475c64511ad236e88b86232219234e87e90df065a3f7a466c8cd0c02180c8d948cda22617f488848c780ee01cc2c6402f84ce1a4401748c399fa0c6469e48bd8b22123c2c98b0702d62f2a459c2e3262a19ea457c117115d22a69b3901286eb328c39887350e6e328464f8375192d207e0f8909886e30c6c1c7837086eb4a641ba8c6315760edc62395290ba6323c63f880b17090dd61ba95290ba6325c39b8ca286eb323c55d8c7f19461cdc64b8375243e31ca1bac17107260f34807874b06e9202e2d983d92b5205acaf08784900b01b41b647f98c8e4efa3f9cfdf03463ac23e5c12d0fe51ece05081170b923ae23b9c07526e10c0612d82610691030606083012ad51d2618d92c880af4f7402b46f9828611942b6858481c71b4c07185228807050cb16412fa96612bc9f7400dab4e045c2014009847a00343b480bb000e002409746f387c64e82378c48f0b6e1642315c257068918a6ada88968acf05c41ba451582e24d8a1bac89d0fc60dd225bc3b90d7e149c942885d04be12dc1864375abde0dd225cc4850a9512de24a941f01d20cd6673851084d302bc0588021279507be043817c80cb09641b6403780ca00dc1d58268806f019401b82690b9607ba01bc065006e09a639888ea806f019401b81ef8e62288a01bc031006600dc0db81db0e62244201bc6ff006e00cc3c4881d2c661cc451e40658a2a18ac0328335096e1a8c34a81ef04d112de90f803100661c8439185d3071a12dc48f88a912521f240b588f2896f1c8c1c687210ba6169490f8035006654cc9be84b712c223344d1870706360cdc3e191f32a8a240225bc38d006a00cc25b88bd0f9622ca25bc38d006200d401b84b9132625543b98707135a24bc4908683103e26dc403803f0ca212dc151953e897300c401981710de224140da433580ca00c401a803312461a8ca99937d0e421c8c4ae899b0b4a174c1c6831b118e28240b886f1294d07be39a893880cb07bc03283a7118d019603281ef066a2864018803505fa0a343d787f90c5224da19ac1ef243e35942d285d30acd07be032921f006200d401b833513c20bf4379828d09721ebc4e987f90ba607bc6b289da8de7487c1d388c28973487c0188035006e0a343d787f9103a07bc4ed869b1aca169449088c30e0e1bc44ac8adb13250cd60188035006e1a4419a85af0ee65214402880b103a1ed4490870709720e34146829305fa099c4db83b712d512e601880352402)) (q (ReplayFast.packedGroup 6 0x3d724b4cf65059242a213fc9691fee0b2479f410b8216579c13f838a887703ac21d4c978392072c8254a5588ce11b48dd4a11a07a3d840df90948907120c0e081bf1f3d120e84381c31ead036606c90f701b63bc206cc0df01b23c32220c483088127665088a55086a2762647c2f10a2131fe3988dbc98e71cdc48b4c698a9e4afa631c731180d0c16182830700f1311e184830b00f11fde3fb841708364c2a620d493178930fe1e683d717212eee1ea960c970b19c433a86e896eb1cc471b4b4d8e6230a2252c675094a0cac91386e88987130c3744b2b8e6238fa56ac36900f12b2e0f083730fbe1f1c20c879a95930c7c18d8cf4958b172c33086fd06e92aee8f586f29563008caa84aaf9b8e0dd253ed31105ad0b5616a82df0cf5077e8e9955d03bd26964d28a7c947f106c51f4a8d8e7a1cd45af4a87950e3de482c81c521392a1e5438f69037e4112543c1bb03723d4a21bc189086d24561bd83f8920f245468089069507042472742899dda0a2487948a3834225aa0abc157025d0c562e488a284a3094418a422d87be08b2540c71729d50a9e36e82a692f30e8c9c64145828a25e2428c5c910a1079635a81e494fb3e2c7a481c71ebd0c46a9083111e9207047b74a7b8e7a1cd46154a79879e0f245dd4a03a5624d924e0c3d52c7125be4e0896d12dd24169ee89048f4f0f2c3d340498092280a53bd02b14ee433a399c6c724121ccc6204a7783223ca253ac7351c0d299675f81ab1f59298674c81ab1e71293e1a8834f20d1282e79e8f87065a3e02482c9052431259e5328bed0b92301a4b2ca0b12ca06ac4b34a378e6a2ca2069c0d301be3e3250fc3d7079a32fa50bc2af244601bc10f4a0fa7a25194a508085092a5572259ca610965066e50b8a0f03363fa40c68fd0833728dc0cd8fbc941f285c527819f141d285e50b8fdd146e407250bca4f2212062486141af942e287c0d74a7384ae29ba4a8c4cb134d146628c8ef090fb254443e8a731d8e06ac7de4a73833206547524a71920a4a6a537c347044929b67a08ea103223db2526c19514990cd624a93e9066a1372535d12b083645f2504c3c1077e0abc1a4441388262822534c8b323a907de0fb83be886f067421b4a6797422e4c2e38b9494cb17342e58bde9413282498b49fd93fa062c0c48eac943b274c369828493a7274c7e68a1d213d274e4e98a1d03163ad24e9c9d31fc9298625884ad1dd1296e20c84151f1d295e0119616949f06b451b8195212d284ea1c8ab107522c4a4c9c49926ed241635282a10cf50a1614290e48da3264c4828a1303121b4243ec87d12a2063c0d28ea2949b06ac0d68ece949706440ca81931e3d290e33795829307290c52581bb1305292e7b581b91ea9030e06190471ed6072c86340c39496030c7aa4a4b839207148414a09882a103c87642dd85ba48920d7ceed035e4412497d2750da624bc50449eb93e227ac88449a3831a062480f496793461b3c4b349758a0e57da4b2c9750d9e2592524c0ad056a4f72505ca4f149926de7bb89b7037606e47a849858fee295c5248a4b130924be4978a0b1fc92966154932a949f1b4c527454b8906152a497c92f1411295e36987f6949f1b348be4a4da2f21b3c8e84a4b837606e43698f5494931b4c52147f78fee29240dd81b91e9129267b781c5209d291e83792d12165290e82d8f7b038a427a368c9750da225924a8c95129792826869902f03124492497c1a1031e3f322d4ca09125e16a48974a13920a264c52181890d9e40c2061c1c71f35025e0618097142645c2522c38b0781290e8589005031243ca51fc40b0832456251ed02f1e5a06448694993a24e264a51cc1c103863d3251bc1a1034e063c7e24a33a0be072c7be4a31a222416c0e3909e942b28c451981a7142928ce77081af21ed28c68b490ef034a3c124f9c02713290a2614490e08013050400443598ce60d624f8c9f113e63c7c0c590c2945f066c0d78ec693e306340d389f0945748541a44a2587560e9c6344a1f834e069478d4a03808a422a4fbc9f7143e3f4a142ca03050a062c7554a1f833a3b7250ec189033a3b5a4e5c9cb1e81286e20090ee943310a456083a115e909fe13f802c942f44948d181a31e5928560d18f0c94270b348a04a0f8326428a505c195213d00261a98008862b0b6418a497d808a25f2504c92f20952556155930892a321f47e8818b1d7121ee43d895112aa54047de4a03850a3f024fececd033a3f0a4fdc39307562f624fcc1e903b62f424fbc18903163aea4f9c1a5031e3b3a4f8c1a31db527ae77881972145279e12b88328187030c04b49e586820aea4f1c12113760efa4f0c29b055a19ea4efc4af233902a605480ac93bb40640c490be93b7276c4ee819f034e40d24eed1a70342407a4edd10b1fd606b489549d78cde54f24d3c9db134e275c75281af1fd1276e4ed81a3033e069c75c49dba7ca06840d28eae93af06b48c58ef0934f3b948c58fdc9337266c4d349d59fd63bcc0c890a485630a7415849d383223bb24e7c6a509c1272e0ce81a11d4127260ff82228f5321945dd83cd1791002e159800a865719c43d4432986563f547ed83291fb9271e34d9162938b07040df8f9a92fb01244be49a7934e3eb40a08fda938700cc01a80311d4d27067bf90610396445a4dec9bd2306420c1a99150937b) (ReplayFast.packedGroup 6 0x440c85e8189202510a62148c4c93bb27748824f1d83163c7278dcf1b217e062c8824f7383263f62776c1971dd93dbe7b7818d033e3f327b7d09f03263f927b3c3a31ecd268e75889a28eaf11bc3ab44c981de58dc2644f6b83224072538c4c514e139f64fe8405123d2016037880491b7247c20482848c7b445c46d910f21ce18f473e4f6981e63bfa7b3c393075634127b2c19120651f5635b87d49ec3511c8eb47618ec200fa261c6c1276e0c0c2614f399e723632261c695098654a225fcf3f097d3ce66f48f39199d3d46a2891f08a3f118c28f47538d261d4a7a2cf51192918fe7a2863f0762313a770c7351be53b2e97783749c6b1cd471a418f9dc23d840d2818f1d953d86859818b1e193b8684990f703323b827aed35f1eba06940c78ecc9ebb3d7484a4f5f9ebe4044880819d1e293d7ead681a1034a3ab27aec1991dc53d66992818d03463b2a7abc52d0d2a1afcab8831386261b8a7aad451134d3d4e43e837d23c92b1e348861d04ca1adc5634f51814238027a6c54d0e991f5611583cf06320d843ea4e118e6a3842270c5370d2e13827a4c7391cdd19a633486f09e8f0e8c69d4f459a760eb46554f438d760f5c99f489584ce4fe43d5883923e62252334d4fd29cd00be247802f073a19a2342c5b30d092b1e56394e69e7f210c955878f107a1f1c1cc800c99db0f3467691da8acf0f342b34685873a1a12676ca25112d1bbe68d953318f519a63778668807b05c401e46f78e6a392237accf10e6a33b201ec3c7007908be133822f27f10d7618f937f25760d72334c6f50dee19a42cb4871abda0c5238cc71906361c1c9574573889621c21aac54d0896223444592a7104e4e443c1925906aa191499b85729e7b0f1caa64f3b8e6a39b279cc39907c51eb61e787ac9e6f55b4979432b86064acc17588472942485419545478a8e4bc26a7c41b2bbd325e328803f192e1c4225bc695096e4a623d6d4e70f5a353a79ac5d52a5128962a68a249e5f1cd471e4f1988960792334c7190cd13bd60fb87248bf323ac2fc42c5858a105c0c249fd93fa3bd2787c40508163bd2785c0b12432053c26484c70d2e022c26d4eff84f2557a77dc10723c93bde9e680b09d633ac40c681931fd53ac67e9819f2149268e86289a3221528963838a2499134494869818b1e592aee36083031d1d0f8e1f18879957621e20f0c3b91911003618d800d03c10e7e1cf86811ca71bfc38e472987721ca249cd5d52a46539a379c6f323d6394a48fc939123e3b9c0c48eb09deb3f6c771819121293bce20b93069ddf03bc1529498840709f4101400981aa0022524c6710cea1b8a4f2c9e5149202c24f2c4d91209278e4f189e514892e460a2897b1fcd29e653c8b91078e2e3a752c03300623aba64bc2590439152603a806d0a9128c67528a30838f071c7cf9087038a432a0e3cc971eda071c7ab49a99352428488981c720b9286e3008a1a9dbb096c5374ed183fe57f2767c47d084d3af698a86df0db20bc275dc9c10f513aae16a83f492ff25fc0968a06897303dc37084b8943717f484f43fb87f6440c50d90fa9d4b3a940de81b921053a9686381c1208d3a660dd81b91e9926a69c289a89593180c8684a339d3257ca461cac91185120e2418a332a193a8e7728199212d3a7ea348dbf17a20fac69f40bf817e3814a928e3e9d33466c2ab855920293a5e81191aa88cf11cc23391c89cef03dc74b414b8286052a0a7c0f11cee17c20a5c14f20a104fe0a5813f20ed3a5e16789e11cef4d5c3174e5387c648ca1f4d3df12a10f9e37683e707da0fa454b4d6b9a6a35aa1f3cb0507ce2aaa727cb730c7e2b0a6e5d6151a0e0e7c69d4db181e21dc26b5cbc5271e30ea69acbc507be34d26aed57d18b134d61f58bd69a03050482e4ceb9c36337c7158d5f11923912674c3e507d6350a65cd2cf07ca572265ac67305d9328e8cc8c9b834a440a63fd43516bd30a639a8b3e97a7417c890856d2251289618d838f299d1d2638c87488be70f2c6a2440d979a2f4c21a8bca81031c940408cf487231034a6a40818bce17cc040928b07222894a8f8c29196a4422614c5e70be602049458391144a1cc42de4a25aa3e39ec64d8c29110e2d741ec91030bd60e0421e906b23b238121c8c5e71972020604085f3144a0e448848c7f194632d6398952e810317cc63f8a250be6328c96f85e70be6289465185eb0d7e127c39880812a5e381cb2786970a4e0fd416a86e8994730a444383f32c9d289651285f30bce17ac65a849f193e211c2d1826302ce328c3988c2b138254bc8814ca39b7a39ec6148ce915765442512d2b70be7179c2f98ceb144a4a2c65185eb29aa149c8358d0095ab0dac56a4a2599d617cc6518a13942650e45124281a42a07fc11c82809a5b19541b4871099d71cdc2de45f38bce17cc65cc8450bd517ce2f98cea996b17acaa583f48be732e465a44118bf617cc889440d8bee17ec2f9912287fb041caa143fb881a0ff41fd90ec881b104420690f09a03105439b873b1de238545b980a1195533d64c48e7699d7328c65cc7372b2532d62f985fb220d328e8d28601221132863988dbe98ff31fc6df4c9f8d3249ca647c6bf0a4e323c42e42cda3ca272c1668c9e9397272c7be4c9f9e023fec0ce90ea92d3409486581911e490b2e70380a119390b1e4b482c70596))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f61f98f67025e3c6c61b8f651c2235ac8c842898bbe178c2ce86450afa0a2412f81d30bbe16749e081510b4a0e341a0863b22ca04044c187352c02145c39c8e248513177c2ce81d30bbe16749e082690b4a0e341a0863b02021cd4b00873903b632ac7128517051126169ad8dc68c7730dc6318e111f0a18ec339838b078a558c7c0457d8252049c0368021018e177c2cd859d02a219142d281d313760e341e183c507ee3e7c2be8c37130a318c7c2925d0d523e027cfc2ab05a92876a5080af0472008c119428582022874a508f9b0af9052e0a582849edf1e9c54cc3cd15312a5e1ec83d3152d0a162ef859d0bc60a1443d82a69ecb1cbc7b28984850b177c2cd859d0e160a14153cf6f2bf62dca142c9fd1f3e0d2414283c107e60a8c46d4285869227f49e08417050a0c3c15382d51cf93e7e1df83c3082e26ec14282ab12aa0b5436242af8e722dca0a5c14b055d2ede1d58bb693cb3d9c626414b9f1e177c339859d13ca3e7c0a54f8f855a4caa0a5d4a102963e3c2094fa19f0a38427cfc5df0b3a0e224f2c66f0ce619c4a508a591d922794057806f0046177c2ce823305da371a7c3cbf718262e845e388c91869371e1fb8a449b8b37146e38da69ed72fbc7c38c089ecb145c5fb4c0f8e5e303c602498597d61cbc5f642af8bbe166c15747f7ab162c22157d4a10bbe16744a882af0fee18ec309814b1f3626140808f6a829730dc7b7814b13ba1b4c7b24c37987a1ce461d47f78bbe1674a5086450fee30dc1aa8f6b1f3704dca2581389f1f50347b5c3f3025d30de33b83888fef177c2ce94a10c8a3daca70867b247a09bc1fa8355025e503420943559a663e12157c5df0bc625442ce94a10b4a0e3452c8ed10cee1aa43fb863b055e02c41e08a450e1601b409b83c506aa15f64c2810086ab318c7c08c15186e30f45fc8bc917160d542be4f818e5a225c3a388691f011fde52c85df0b3a16943fb46f78e621bda7c2cc631f0a3e1e6198dc718793e166078f818e6a30e2607cdc70e5e30ba3fbc6a90cee528432294312bfe1c2c0568021026a1fdc1c68bf3181d318e6318c08981f0e34504838b078a1cb460a8c09186e30cc61e8bc917f20d5437e4bf39136225c97592a70e8e3dfc9298c0f185a1e0c5f94f7f98021bf46034ed19d925382767c47904b608849e083f31efd2546708960e873f172c1cf44418c161102260c4c11d9d0a5e14b8ed0918300c4460458181ae1602488c9510335058e23281628fcb0f943f245ad8b5a24427bbc59d219934ce4fd8aa9072a2a6268fd22505ba0c0c5224d159a3e345421a8d329c231cc47084469967e2d8c21a8b24800f11a40034f6f8e6a1cc45b74f658e6230e244ac25b068907be1ce8894821304240f7451f81ae147a7b1c2a515a13d66360884729c13d4600d805f02453c5e07784c92be9326e07884d12be9287e241957f19363c5a13bc6c104ed0f2650f8cd50792365a7a5c02702452e7e61583cd17a1147e274851e936726cc5cf4f2d970a4f82178c5070d7e13fc17886e89b431b5c6d0454189fe150278ec0251ddb1a4c34b923f28761baa1fec6770ce60ff211bc18b1e01080610082369d833cc47b290d694c3544c62a434f94c20d441a78ec12072062c8264a6194c20d4c77e90e7031642a2766cf59263d3abe2cd89930bb13a5676690b694cb179c94085ea94c34154761818b2081286eaf290b89423284450d8f71038a414250dc1bb03723d2a04ac0950b4205fa4e5d02f03523cb24dcc9b923ca070c0e58a65090526e64e58e9514c106f675781bd1372414a13ac0230032008413a849c93ef008409341a3834646844fb8a1b0bfa3bb24b6c5d51ea10b1e7d0896d222d09fe43d859d134d0626163818904fd3b6681f81bf1ec506f60e081bd207d3abe881907b037242f2527ca4f23313506aaa8720994b32948944d01a4be350410e802b087d323e7c9907b038a42f2526ca4d1d5e06647e2414b82963dbc0c6819f1f81052e8778fff031242b209fc14b027e340487f4963820e07ba0d1cf1d12c6068c0c68ed8934b542c24a8ce7191d030e4d286d301850b8e171853a879f35841e78ce09ee70df41de4f2ba02642f40ca91989dab09cc9ab4eb7882e45a24f8d42b13e1067676a8fcb033a4272564ceb72ca527de30186011e56062c56449d593ee2752117c39d045d3db64e985fd0c06594a3eec6730fb90cb68009159065a44ca652c18b1e61310e6218c5b045632927b5c0ef099245fa788d29323313b8e094812700da530a527cf170356404a4a7c94f149e41e276fd00b1e2206ac8c04e95834a068474a405781e2015a004c00921753b367668edf1dc53b360c681a31d993b7e0cb9094828b090c124823d2259050e0a281429d533aa476f4ec985420ad433d4ead9e3e3dac8614ea399be1cc46704b91a39a40bc2ad91be8013412c7b690b3001242aa517d29f145e06640ca8eac945f3b340d58fc293e309bc7bf82ba93d727ac4f88a2f1d4525ee84c81951fbd11c623784632391050e4bd8b9102863eb2236c4711eee473c23691bc9d6f3b2475b818b1f9d3b260ce81891db13aa67648ea903163efa764c19d03123b227b7cf73212527767b789dc88e311bc2384f7fa42a08e20a5c14d02953c768838f1d21813dee03a812488e311a423891c29eef11ac23991c0989b) (ReplayFast.packedGroup 6 0x503c22389f30ce6009401587110dd6117c1c58d1f1b8e02bcb089249134225f416189d3159227540a18ea90482536497380590e8a21843b2864d08960674a368e9d03163de21aac12b054b30dc39a82a4825704ac0058703263a177c2f1859b0e7e18d455d83f51382247c7cd83548c6b284c1e0827f0c6a02bc9958f1d1eb11cfe0a887c10d322aec1fa812f29421cfc9ad80cb244a01b44f147c194260f041f981bc8f2302bc05880252a4d0c9e093812900520c9a381c5df0bc616740058425025617bc01b87910da21fac0e987532a3a22f4222940f088e27cc339802b0e221bac22f89230716347c924961115923aa44ea89a112fa261c0a187028f232aec9e08a568e0710dc120931b23be12240e293448aff0bc428843e195760fda095c00b025615fc0ed931d07c2373474583cd02d2237a1f0c5df0bc610940ed83e08aff04ac00581db0202177c21285e307c31cd470a8e5d1c4a145c88f844b1d1104ae00583e1263a1694212873903b60eac39892910afe384c6e7886902560f2c0b488850f22073a2bfc1db0e721cc46e78e5b02d24d1a1f0c73902010c9e03a843e8583070c83940b79f223e0c1a98f4e8017177c1f0800b0f821c542d285e30e622d0459388e716922aa459886b907b21cb444d8899102202dc16092ef16c90b0640e880725d612342a6861b0d121c0c21a925306420b0442788750ac212f4b198327048e11bc143857f128d1f065a585e316662aac5b98b4325de08a65b38b2911de16945828b6d025a10d430d848d0d1a1c4c37f854d0d6a112c44491611052209411492eb100e20443e0881b10e60c8492984bd016e58cc16882870c9205244a34985a3b64bc4596490d8d3236cca7493b88dcf1a4c37348a187564eb2438c16b0c7915f60ed95de87f30f6497843e180164bbc1fc83e1263a177c2f1859b0afa211c73f8871187a2fdc5f68c3117b22e8465c86892b7121c64388f67121921c64e083f50d3221c4a50935b244a1cfc15d8341123d21c61fa85230e8f3e6c097473fa9424d6c91295388afb177c2f1931d25de15cc1e08a1307e61d1c9668ac48ae7301c61e8bf717da30c45c48bd9091a1ae4438452387ea27040978151123d0f861fc800b0a46177c2ce859b108e0f8452b452380160fe41f086d088db3e1c61e43e18bbe178c2ce92ef0d8e17bc9e081d313e61fac01b85732c221c2c0a1846d0dd61b8c995867313a62b244ea8a451a3e0f141f089a1135e3aa4120875525ce4ae490988a1102a29f439f85231712476c24689a3113515ce1c692ef0b4a1c4432293eb0ae630f45fb8bed178e2fcc48945738fd64bbc45e8279124615f470a8de71bea35446eb8e0d0a9a15cc9cb457d8afa38ac72a8c8b03b626122bec1db0afa357409680a11aae360c2258eea973b076c50ec16b2bbd0fe61fc800a921b0efc31ac3f513822b121fcc5a50bbe16742f1859b0c6a0fe23a3c3f30e8d0fe697783f907561cc450e8bee8e8f0f6456243f9a5de24344238ebb07560fe46078b9d112e1d1c4348f7e973b1cb497886bb1739303e6048bc917b63cf460a43f99d760fe45628c110e62303a608d611281a0d52607c7110c8a54646e24bdd83b64262562c1bd02a23132486d2ef158a284c4864ac587e60f0450981bd02a23e6c43d46358bbe166c2f1859d0c6a1b444238a5694fb261c2ad89b694af0fdc4dd46d18bbe16741e181d28c6b4bbc9e081d313e618d4368838d0b4a1cc450ecdd91bee383c6a98e091bd222246aa86fc8c6b0e3497785a50c6a2436398890c9347201c18a490d8d1a30245c58c3317f22b140508435091a243231ac7eb25de22f413c89230e62076c4d18635143927ce0a88137281a04e403989f2943b358462d89851afd268e7168c8d1cae261605084351dd1248ea508f17015e1bac52b82ec917b0fdc6e389850fba04bc9f981368fd719dca74838a8da31cc45f746c58d324f0440993b88d4f05aca1f8595091e37da31ed09b213e12bc763463baaa622f231cc16b124518d6096857d9d7e416c257905688bb489419fc0e914f90a261e891ec82974bdc3788bdc80170a9c2be800b0296177c144859d0bc61c4442b961106d20cfc09181d30c7200a4013845d04660fcc6b5863d03b618ea2bec00b0296177c39a82d582a21674388961103a6564c1f981bd17922f6c60a8c091e7a30f2144c85702510a16058932b00de28720a5c00b0bbe178c15385df0b361674388814b281a0a141f982891ad60d5431d42898da20a244d18a5913a90a169e081d3067618e435382d50da20a1415242d5861e09e416a8a4486ab247ca50812e8297177c2ce814b06aa0efc7b38289054a15f490787ea8afb1bdc3988d371b9a38846768e5886ab052c2ef859d05120404152cc390e6230ea144c6cd0da2277452c89d28297177c2ce8eb1134627541df8a5907861b4431a810118722fac6078c3a8017052c15385df0e16166c2f1859d02a20a242be86c5068a48540058e95054a0fcc509834f1e3606f45e28f6517910a9674a81510c8a4daca1895ff0246008406383f3025e0d3c1aa8bbc80171c2c1a294a104d20a949b5800a8d8b0e340a8864507e60f049b594312bfe048c01080c7025e3e8461b400b842e002c76786c48afb0544094812700da008406380ad077e15f231dcc11178a30e4602954d17ad)) (q (ReplayFast.packedGroup 6 0x2fa438a883d267a2ef2070c54f282e164c3a5889d10160fe46884011836e4df4a0b85a50c9e1a142f79299071a00dc3cf80a1022e1f240b7816d24061c1c247854f0d8e219c3f48c69107e20f4421846f100e4a9c3e3878f0256241c103831d085a10bc008814d01c24bbc3a18817106e30b43b485210b0a19a435980bb12011e7e247871517662b1c5c686c1091e153c43387e9107e144c4038753062a2ec2342c54f16ee045c433883d103a252c42d842d1d95193e2a7937d282e05ac2c988430f1e193c0509299071a5372327c54f0b261d2c44e880b07f231220f9c7470ba6175c2d281f317be37741ec8bdf02d6378c359864f1bb507ce3a385d326fa505c2d281f317fa346c63d83d90d2a38cc1d6869101424bc449c889b19b6201c93f86c1091612ec2898d5b14921d4c18c83610c8a1e7c71841f38e8e4df42d281f30f22300c34293208f2315445fd46858e96227497883d3177d07ce247816b0b2a1d2c44e88430f1e4a641c681f307f232020dbc5d30bae505c2d281b716522d5c5a18af716da1c1c2a7871710ce20f499e8b04836f4df4a0b81b718122fbc5dc8b8b240630cc341c50d0bd906de0ed86831c7234ac7a287eb022e06dc3c487c712f235ba341c6830afa345cad4878510721a9a2bec16b03b6403c421878f23ae15f2341c7911bd10a463a382910d0a1a0c3a388bd0ba6175c4398735167e2c9458894a50ece2bcca998abe904b076c1c995028d071a142e985d70b4a237c41285a50ba6175c34288df0d06153c4948beb17ae00f45e249298e6a1a1246fc18107b2237c71a873503b637f46da839302d24d4c45f8d2891bf076c1ec816b11bd1a162eb85d30d0a2c545948aab16ae2d0ca5287672b211a162e985d703021a146cb8bef273e0f2c62546858b4a213c6108c0918762f6c31c868528d62e2c491cf3f2a662ee2427c5a503b6213c71c8db707264e7c1e593532b1e22fe18d811706e5213e0c085a50c72213ca9988bf0a9e403c421878f2b52341c01e8cf8917f076c6d383cb11bd213e0ed884f0a9e403c421878f23ae31ac01e8c5a909f076c6d38c870de30f2c9a9429185221d1c2eb86f1109e1cd4592484f8ba6213c45ec735154d213e42788738e6a2d4a427c3d9109e1d2c44e92f10e6a2da2427c86718511bc63a385d305224df43dc8aab15ee2d0c2e98b570bae2ca4433883d0fa62d2c277d35116090a463a382910bae174c27786f11c0113be2eb84ef0fdf1cd45f547b9876e2c7c3dc46f19bd22fbc37883b71a2e56a43c487c712f2354a378ce131bd22c7c900937d1c1231dc3dc82fd1a2e088c37887ee9053045cabc46f1a8a257641348129291e3b32148c2910e8e174c37884ef104b1cd460e481ba6c20fda3f5c3a3074e3112378c2910e8e1fac3a383b709de1a0c39a8bb50a9e1bc441e87c712f22f12406c06f04ae54da3dcd2010f711fae90085d326fa199c27786830e6a30bc5da9203170d1a0e39a8c0489df1cd408042918e8e175c2e985a509de308471c8e6f03b64df43418f45192a0e9c17e87c1076e34ac08b9203036e399c3c588070f620a441468205050e10b4a7b47c19dca4cac877457dab52313a277c5d30afa13ba3dccf89273515f6341937d0f22219c41f88070f621ee41c683b70afa2e2c5dc82fd0142480c4ac828d186610b410294f68f734df43c892010cce15f4ad18b8a8afb219c421878f2b5205ac2be8c4e8f2330245ce8c868e5705ac494402f805e1cac28a465b872a196a3aed269117d1d1e303800a8e7f3bfca0e4703977e2fec60188c917290b9e99882e7116513265a58b43160a2ccc55586bd16d908b6347868d18ed002e005822d0ba2132415346d195864e4c57b44c98d2e13242f646bd9112495c3c146ad83b6060446f46818f7254222c9c16b0b25199e0e98b1f1f1115fe02d8da6845b002c2e885ed045a1a5c264c85d0d7e13244d2422d801617442d2857f0cce1a041168f3a8d031ab473846678b4a1cc47a495930c72482c60786350e96223c33386811882373a333ce53252118d60b586348aff1694333857f0d7a1cd473846bd8e6a1ab672e8c3d1b1605ac0ed943f26f20a22333c7310e7213ba31ad4cb07bf50fc716422d87be1ab472c8c391b9a08b45e243df8c6a2f646098bc702e20f7c327463582d633a43278e2b1b5a359c2a786668aff040461c44ef820230ea1eec3dd2a990e7e447839e8453123435e851710062034277400b8b4a002c2ef82290afe178c7b7873116922d045548b310c6a2daa2bfcb4b15562d0c5b98b152b261e9c32d8b048453177c005857f0bc608a43988b4916822cc45b58aa907b218d68ed8899104e222458142298bbe16745a58b4316e62aac59982290fd61d4a2bfc00b054d15ce35f86730cf215fa26ac6730cee1b8a22fc7d326a10b56a508746805f05c4017419d8d821352095c0a11265002e0ce800b0256534c22f82a5157610b44fd83f50ae618d41df82d5187e279231acabb0eba29e4a07891f189a29643754573864e5044222940f0052215c091445fa9a60674139812b054a2aec1aac3f707150b565f78c3d182a30245dc868d1e990676a69812b00160d540ce83c105aa1e4443d42d58bbe178c1939411281e15cc39882d4833b0d5436394d30256002c2f785df084a1b442f181d3006e1fac3a9951d088a) (ReplayFast.packedGroup 6 0x37d4a94865a819b352c18c8df70c7637d431c8361019a363c9be8c6f0e6a0e846f995291bb637c42e98b1b0c3a0ccc6f540cd8c7637d46fb814b1baa1ae41c7864f1be60334a94414b9a9618e431d8df50cd2199c68585231bde4df46378df70e6a4aa40a58df28ccf4df456d83b70d361c942e986668a472c6c5f085230cd209e46fb863b1bea1a6ca378ddb101637aa334cd8f1bee18ec6fa86691a1654cc58d8c6f17c23fb43f1874b0d0654a477046838c7637d431c85a50ba637ac9d98dda8cd318ec6fa85230c720c8c3278df32ae604aa291cdf70a463b8232dcdf30c9f1cd46fb452399a218ec6fa86390d2a55c435f864f1b1e196ca948f57163654ac2e980f301d22f840c085228cb737dc31d8df50d2a1aeca998d0b071e0334390464f8c7637d4327937d18dd193e31d8df5282e342c31c8695228a191431c89ff0a1a37ba31dc7311bed18e66fb87371bd9033639b8ded0ba637ac9a48be081234d6c04880cc8bf30f2c0f1881e8b2b28fc2ca8405081243b22caca3f27ad164e1e98b78844710647ae40238446008c05745878dea1cc439c8cee8acf1cc466545218e622fe2276d39f162a18e46db44bf8fba0bb21e3c3c70cb512f638d82a6885f2c541e38b04881b181400643e5a2d658321f1c73115ed0dc60a8940d068d0b4e34c923c85230f4c1eb8cb2842b2aec42393152565082618c85f905a5081e0b986ff06360e6c38e8015110a19ac9da41f390e62d5a0dbc73515e505b6359933e829b0bec4a640e186360dca008c9790f9e4d42006c7470ba60a44008800d01c22a7c5858b5702da54cc575958707c60534556416d96160f9434a8ab703e62d4457e892125e103863a38291002200342eb85a502da0a0ca9981b701c205cc10382092762210c955883b071a4a62104c17316321fdc24793831075081e5948b43294a56420b6c69503e605b40dbcaab153a2a6c54c88670e9622749788aa482db03840b9816d10760f943f19515036d07ce1c68722836f2c6455a848f27064d920b6cb2916861d9c56140e1962a2c1c58487a7007b219c3a5889d02d900362e9800d007a30845e78bfd0e2a0384a998bad0e0e0c6c1e68c1b0c3a06dc3ef88750a9a302a0dbd2992a662eb434a83712902098c5cb8abb0d820c0c9db8c9b0ec255ec15d416f879a0c6c1cc8117159503862e98bcf01c22e02095c3bd253103862e985d717c62ff4133839d18362f042c382c50fc22e5c3d888510d824fe460c82f5295100f600685d30302175c01e80e12a6604ac0b483e503b642641fa814d8c0e2aea095cd9d19fa1c1c0898da911861fc469e40e18ba6175c006803d01c20f940b486ac81c30f640ed8d9118be028408983f31a7a1acc77387ad050a331201ec5a51b6e38e49cf803d050605bcac7403d9c023254017c1db0de100362eb85d30b4a03840a6802f2a6600f40958171001a12fc5d3400d82e254cca35883d10861d2c3e3878f255622741e68393291a00345c6957323b62ea2095c03d0a9e2e94095883d0c7504ae40e81f3129500f65e68bdf1756123c2b3402f836e00bc5e58b7d02e24ec41e68a02805f06dc2a7812b007a51ac42192ab005d00f601e8b78825706dc2a7812b107e18ea095cb7b100e04ac0f9c42d25de10320dbcbcd17be2dfc0b88d4f03dd05362d28bdb0c7230245f7900f1246302431c8bef201e210c955878f107e1ec45ed8407171503862d280e1029a05ac9d88843255608240b593b10e9622741ec816da5e2044a0a6c16b0bae174c2d2814d2a6605b42ca848b091e20b44238f3882db0f64421874b25562274978816d278e044a0b6c20919f505360b5814d1b1a31b47f6839d0fc61d2c2ca8663269105360b5848f0b2a210c3c792ab0412571c62e40e182d6175c2d280e1029a54cc0b68d971a2e05be1cc831b022e076c1e5837282db0534a9980e102d6174c0c085a5201e210c3c795a902d6403c42192ab0f1e20fc403848f1a0e076c1c9948d2a2252c48508caf0cbe156ca518aba829b05ac2eb85a5029a365c63b839d04ce54443f1874b0d4d05362e9884e81c3174c2eb884f1bd100463a382910bae174c2d2941726fa06dc00880e1153e2adc5758b37163a05345a88b4f07b2590c27692f081c34df4a0b80e102da2a6c54a8a9310ce20fc9759643029a2a8a0b6d37d01c2153ca0b816d15662b8c34a85ef029a24fc59083d925e2546c44d8b1725d656dc8a2416da6fa505c433883f0e964bac44e814d02da05bcb2183f916c105be1fc8abc82db0fe457840e1953a2ad4a0b8ae725320e340a68b3d16760f64382820f25e222643e393af15f500463a38291036e174c2eb937d282e07cc00880e11a1a045c3838be31a1a31c41d686831bf637e41ec92f1041e226c44c92eb0f8e4efc475833881c3174c2eb937d282e03845d68b81240630640a6c651007e325c3888215132e3402070c5a50ba6175c0db9299071a4df40708117029a480c3418e6307b2076c97889250639053664883d925e222643e3897918a50386a0b80e0829714b493d40e18d2a4a641c68d2707b2076c622869101424bc449c889b112e32b4403878724fe1b0418e848b29c2582425e401185221d1c0db81f3282e175c2d2854f002203845d38707282e2e9c9be8b7d0d2a05340a58591228a1434245864517ce4d844ff8b92829b))) (q (q (ReplayFast.packedGroup 6 0x7c03080630bde125c2e984a709ce14b48a28709019e274c564846f25cd1bc602f805d00c2018c37847478e6e0cca3a1c26f06061b04987471ba4da506a38cc7350e622a12383c73706291a9e0a086a68e071cf439a8a628de331cc18a430d80ba018477f86f106191bce96b8737152112fe36084be8de3013c02586c105e51a7634e94f0894b138437884a511d223c494c86f289eb1b0427a46f18de2006c00c921d114e1c0c02e806300be0184458804b009a22ec1b6836114211c0e37884a511d21bd61db83f28de31bc400d801909c205f4025804d025e229a378c6f1114d1bce39a88e08de31294474804b009a138409786f111c23ddca9446f1894a23a4a7f805d00be07b4363804b009a0184456831705fa0c422b9c051009601345434395a3d20e547b38b12872b0e541d28f6715c113d634c8abb2866211c7eb848509e911d623a8572863f0c7c37946cb8c121032356d2c7087d15ae1ec83cb1b2d09ee4ce89c50ad5019e9ee8066811f023c29d41bba1e23e2c0dd90ae8123024413d80c68cdb05a445f838e85130e4c0ed816926de4834144459b95422d142cd8b0d079619b45768aff26a21f44512838e8cdb166ca998ab915422c341e58aff25e64aac44f8b5f25e22d622cdc59b0cda2bb22cdcaa1168a179c2cd8b5f04f22bfc1e893510e6a1f4c5ad88990d2a51bc4c2466da82e31fa2cdcad30b360fdcaa3459ba6fa2ae417b826515fe2bb43ea8b58873b076c18aca7b185605be6138315169a2a8494c952926fa2e7c1c683bb0b4a30945e88baf0c3a0e3c0b786cb181a1534676871917e256345cc4315984e2d3418a8bd117062a84a94833b17ca176449c859b045a2e6219dd3330bd2125463284b6862b2d34a9485a506de2e7c5508b83073a099c1c7831526661b2ca878c16862b0e3c61286b306de4a641de8b9f03e21a545c1871515422f940508315091612345f886bf0e9e538419d8c232a3a10d47908ee91d56106c784433ba5de00fc1f9843f06760d04a148e7c862b1a4430e8aa1073a099c563866d0eb22e643da88090d824fe418a82f52952308a2a4c48500da13d49fa85490ee613f433d46a7847e0d4c99d463b8c76140ca3b468580423dea284c50927d510ee27f843a8c7713e422b4553849e00ac2a942758d3209d220ac3a5002908b634a927e83ab171c43441cf845a1a1405b85b11a2e34945dc8cf926460f441e3812d123a210c683838d075210543cb8c4f039e09cc0ea46358b520df4994422d8d0a16c405b86a70c762fbc1d286350ca214346ec88ab1c1e08b422594331b26335231ac3a50b62382437e8885107218d459446a78d0a0e9448e46858dfe1c4c05b94df2b363804695868d074a1c744458e6b267a35ba341ce390afe3022327c3a51155190e3988de68c730fdca7482ec8c6f183c37545f596861cc45a045239c9a4bc472244dba33a53b48d144c38836457a196c5a52a520c9628280b7892e130c29b8709028a02dc30c85d10bd902de24b84c30e1205143858651006e487c07684db002604ec0ac80b70bd9051634b84950d7e21749ee89e1284d02de73281d72802026432285370d2e1b1c2f784992b9a178c2e893ab08ae536c0b3918f023200ac08e828315760c94b0b83f726b24ee41c68a17065a11b405b814519750cb6291832d07ee17d42908703181117d605b81451965148e1fb80970dda06cc3c788910dfa2e6c05b8cb689b7125c07688ca865b1cc42e584c8864b1b5c4f0414587aa148c192832c816f25f44de83d1016e051405c84db22de0c9620b8324828b035c751916f028a0bfc903846f235d136e66b8e190c86346224bc4db0986194424b8537243e182400544db8986194426d458396062dcc5a48b3111922daa270c05f00ba07b226dc605092d002e0058618898718e49ec85371492130c27080ef0d2e136c37186c10c9e196c31b85f50b060c2446e87110cd3057c9a745838b06110c01294c48cb703bc7b145f58a6e4f6434b86e31492130c27084db0cb602ac15480250b0617d232dc6390a6e4f6452484c309c203bc91583448c9f4f6429b8a490986138434b84db00c6007c32786370885193e02f806100c63bba31cd3d90a6e292426184e10d2e136c30c858b0b1218e4030801f258a3bbc01f4639a7b214dc26186190b1616246238a4909c21a5c26d80ef11ba095c31b8443004a509a291ccf70e6233e2261c5d1250a17b2252c73111e10fb62ce85e6871f3904199cbff16721cd471e83332a522caa199cf2f07da17642ed85a51c5e05ac199838f1b3e129444b926d285a12dc70b43ed9e5e0fb43988f351c7d0fb61c78d9f0bd6127c79786bf108a377c63e80a1066633741f6838f1b3e07c40ed83a705ee1cc43e08e3f0d2a3b4433d837b1dcd12961998cdd07da4bc471d433386660e3c6cf82790ed638f4a9484a50bb210f42f444a58ed638f4a948695071e367c2cd927e871f3904398838f1a3a38fca998e3b18fa39043598b3923f22ffa1c7ce411e5e0c8c1b7833302560ccc191838f19ba50cc55d8485108e09bc18186c10d2a1c8426194a90bb21294a37924d087655aa1c7ce41079a0e3c43c43339c7e1cc4720414b85fa1cd463b40cd8296375431c863b1bea0ccc6ed8df70b4a174c6f5930310864aac0668d0b2a6631bc58d8be10f723fb46c743338c76) (ReplayFast.packedGroup 6 0x1b0c06040e19c0e2ca435195331a2e060c9be872117de0e8c08b8d970ad616942e981db273e03820c1c1830e6a37a217bc0eb14d1061605c86b708961e0c27884f30c8a144c33593890dd5060e6f486431bca060c6678de91bc61adc94c838d09c634241db83bb1b1a31b417b81851a91138e1eb8b1917be1f943968d8d11364df43d887bd18da4e1c4c687371ba63784286838e830737a40c18d091bb6378c5ef83d925e222643e993511a91060e5ef81831b1a35246ed82891631060e0c18de525b2379c34a9369045a167c9cd41839bd2060c6f294170c85060e2708ddb1bca36346f48731079a379c94c952916320e342d2818289c338e45ba84a7894e367471c8e33166e1acc5fe91f90fca1bba017c169005d137e3ee84971f4d129e2538e3889571cf41c744a797fa356c71a83eb094e346c7198e270d664d44965872c894f129c1db8b74894f1cc494c8e36894b19dc33980eb23a911d62528475155107861fb81e0894b2aac38384a50ba62a7c54e85d715362aac55286b3152e4cfa252caab2a5222f224ecaab0e0e2aac90f8a9b0e6a2a9ca949417154a174c54c8a9d0d664cfc54f44758e622aaa1acc43d0a4e051423a835889371b2c6b240198032243224bc01909bd121e00c8ad4860b0064182410b8032042a21bc019188d101e00c849a87670064294421d8032242a0c3c0191171049600c94e4819f006424340a98032490a009c019002501e600c849c80c70064476406180321fea02fc0190c95017600c948280a30064472404f80322362026c01910dd012e00c88d4805b0064016401f803201e200dc1451349006600c805f00ba0184031801b122d0076350963a8037006400e87351211006600c8703003a16ec5444019880e138402e801b0032007c031804f0096433404a859d0bc63594026860b1ea2110c05483b2809b359400e805d003e018c30c84430a8a1a840c3404b809e101c02884e1094a017c02e801b0032012c0268573092e4e6c9be812524320872027c40709c2017c02e801b003205f424b80cf0c32013c29280ad024610da067c4e1080e129400d801902fa125c02e801f0096013403185d7015a10fc7a889b7019e2b244c3855b133d125e25286051ea221f490f945a886f129400d801910fa0ecc0be4407803a125a10ec987159210dc2b6931a80a3014400e840713160146028804b09c2013410e85a90c0a181c252805d0032007c03185d30bae02b421f8f511592261c53e8437141a21c44e6421d80a2138400e805d00360064025804d00c605f4866859d0bc6120c1be84a7147608743938544894f007451a872f14810146028898b003a28d224bc98b080f1c6454443b3894a012c026830d90fa269c1be89b880a31694028821d243e1384252805f00ba006c00c80ad024621f210ec4e1003a129402e801b0032012c026817d219a178c4fa8a35243e02b44e8851704f60df40d7405180a2013a0c3c9490a71014625285e30a4a28b42db89d0809f007402e8063243e151200ec05d11960072020cfd1038a3eea00ec041009e129402f805d00a2006c00c804b00c2018c00e85cf140a05f48668917093229046328953017229fc22581db1ef1007602584a5009e433402f806100ba018c48b801d13de173402681870b3a120a0c3c05f00c201740318917094a013c866801b003205f400e89ef0b9a012c026818706fa24f41d9859d2651013e00e84a500be017400c804b009a0184031804f0082245c531812f061a02b44f781870b9a24f42d480a1043a29440b584aa861b010402780b714c50876026804b094a017400c801f00c618142e88f51087e02b44c389b7159210dc2ad897f2635061e3a183f6809f17bc96b801c80831cc400ec01d00821bcc52f4041803a129400d80190096013402089bf09c205f4487812f104a0f043a183ee8083017c02e81ed003a12940208167121e43340ed85e3140228ec54886b903a2263a020c01d121e0074252805f00ba012c026806100c601047a88a2110fa261ca4c8117278225c2020c04d0096181c3028983003a12940ed857300ba006400f804b009a018c7a88a21130e045c4b893c12432477c56484e914fa28042e7843e803b129402f805d0036006400f804b009a018c00e81ed02fa0104a94804f0bae3d44056843f043a23ec0c3899f14fa2b2210ec01f00c610fc00c84a500ba02b47a885a500be07b4067890311fe23f40b8854f22b6523441f884311ee1ec43c792ab0e86101c47a40cf8bde1294025804d0ae6261c4db81690c0e181421b89d30c7a4284b258f5b0b0240da027d529008217642e785e4808354a400c805d0baa006c00e817d00be07b400f8063087e174c025804d25de010418a89d9136d01062528f5100320174056805f03da15c4564801f00c610fc025804d0c024c6c378857314fa15b4503401da82e017c02e806100c60104866801d28b652642ea8728803b129402090cd003a017c00d812500ba07b4025804d29fe0c34027859d1371013e025804f0472017c00d84a5024a23e447a88ff11ee045c17b84e28083007402f801b094a049402e81ed0032078490c830d11b5007602f801b094a049402e81ed0d2a013c00c801d009a0184a94929926fa0df41bd9219043a3aa44e194e906da19ec4cd89fd047e3abca9486950d8e129402f80410032)) (q (ReplayFast.packedGroup 6 0x1a1c1d288ab18f1027e03f807d1c4a362c02d858f114a2dcc981809ba73220f203fc07d00b6153c30f884d006a186c38b93e700fe3a2c6558d8b06323a249a587f880ff1c5c30f805b109a153c03e803500fe16c49c9888b111a4bac04d83af041e575c6c2409b8ff24cf46c4407f8b6216ec33e93e70a9e1c5c62d807f124e222a03fcd730da101f669c80350e7a34c490f80a280d7016c035807d02e22ee418d839900fe1f0c3cd8361179101f601a8b710a520aba035c36f0b1e06040b9805b006a026c2d9809f1b9601f41df806b2186029408b859f1f89029669c80a38e7234ea04fc36f0b1e06040b981db0796487c1f9881e81370dbc2c7818102e6016c01a8af716e219fc04d83f3243e17e45af409b8b1e2dcc452820680ff20e48f99473022101f61b78dcb2ba216b43a5920f073e46e2035cd311cf239ec33f820680b700d42c7805b1b4e01ac5a18e4d02e206046048da707e6487c2fc838e80d72d0c02d8da71a420e6c343858f0b7235cc341888480b73024690858f066639345a186870b7235cc0b5888510720f7a01ac05b1812016c0c1858f006a369c1998e4d013e07ea02dc05b0b5e10d42a7803503f6163c0358b15129613b4a3c881880d7016c2d78435091e153c03581fb0e0a09cc04d883f107a1d2c975881d111e0c8403f8569065e43a403e8b728137219c02d407d87721a8c996405b83f6016c5948bef02d601f4a1f8df680fb210c3c795a880b716cc594403580b607ec03e86230136206401a8de9165201fe2a785b3129500d604d88191006016c03e862303f608343108035063601ac1418705091e02942a785af290a252c42d82110ac212d406e832f08e623bc3a892c328be028c03f86aa814b2d0c0b88c09014a551204dc10f03f6038404d410f83f62b3404dd1f3107237a4594865d0cd6044203ec07d0cd6026c41c810f1bd22ca4088c54f0b665342087c09b03f65704070c36f0b1e2d0c2db83990d05026e03e826b04da197c0fd831b00b61c1442587850f86026c316892b064210cc2188b43144e16dc0b8839918120cdc1988111021e09343a081d90e8901f60fd807d0a9e060c5a181710cba02963f1874b24c101f603e81fb1096026c1908b432ade4ac432e409b8f860c6c6f48b290732576a03ec1fb23e6197459481fb23e61974ae08b4280d7016c0fd87050c3e186c38b809b00d6153c07089ed13d231dc6cb868b041e0c6c1cb82670416029498695c5049601f408a86fb066d02962a780a480fb099c1cb820f0d16153c3aa875f00fa0a4c052c7490f5d01f6457807d0149082e3248e0e80fb0e5c03e84930675038630f809b00d607ec4da809b03f6187c03580e11585026e0fd870501362d0c5948ac3041e590c42a87cd07424ebc582409b80b619140fd858f013616dc0708c87066630240508e4d02d6076c45a40e18b6e480c2be8b8a81371c146f48c7717de153c2d98117075a083cad48789103a1f1c2b283390af2235a02dc1fb013637a45948bef00b631dc9df81cf10a5016e04d8b2917de37a42d9805b0cfe07ec070937d1c2a35cc44781cf8f1a56a2070cb2917de37a408b85b31b2e0e6410385ad01c2385204dc56303f6163c5a18c09013e3934199809a813f2d0c0b58705076220d202dc1fb0e0a016c0c18689013e39342da83a50e3a221441c8b430ae6302204fc05b030607ec2c783331686302404dcda7073205c42db831b0d12288c51387050afe076c1e5884b0f0a0dcc31286270366044408784330862082c106809b013d016e0fd85631c260ddc59485b317de073c70a95a907461e2c3c2805b25d6365c9df937d18ed073e2c781ce86ef158c70981fb1c0e163c2ec8b292a52045c70a8bef076216b2143d5eb272507ee68b81fb06ed08462a785af086a216c0a4856083f717bc3448d210b5e10d4247897312ee219c2b1876d2b8220fc41e824708e6201c40e84b5290a216c06e81490ea201643d1886103f61b249738a810c9907ee0fd828704210dde6988d210b4e345a19dc54f04ce0c6c25083770fc21f8c975874b23c6157c2cb4333a27e0a36146833b1c963014253873726fa0ccc641921f167e2e740c1445f8d960254517433baa52169494c937d0676129c30080b7071a190c5738475166a18f457d845f1131190e0c186430ae61e44990464390861d2c3c7889d0c864bc41e983d9177d190e6408c030142076c0b581b28c7b2cf41fc84748c031d1c19dc4a7168630240ed816b26fa321caef8de9016e0cea2f2c6cb2a5117469f99278851b4df414642bf84e60afc58f880d0441173e16f83f6851b0a342e78735190e174469083a105fa129c39e838f243e35946f48b430b4a30240ed816b23ae35843c6836107a21fb420e45d1876e480414685cf8e6a390a146c4a70e6a1cf41c78c870cce0bf469083a1041e487c0c18b430b6e0284604828d03b605ac7b045bb892a4d821acc3590bd1167e7399453001915ce0b592608ae31944373456785fa43d2271c16b2bc500f666684e3007a33042b38573199a330c2b8921f197e3334a9485d3267e33122b3c567199900f6666803d0bc615ca01ecccd09c633142f38cc3199a1cc4665921f007a32fa2b9c737198d15c639a8cc88a8b0a8431745398d461c82294d21f151913c649a929712f5064e84c81931fbd138e4e08c3e8183) (ReplayFast.packedGroup 6 0xfda109c75512ba118c108c23121b107a60f48099021a25a443e815f03da026443e80f30812135a0f4c099021a25a443e8a2f03d203cc20084d683d3043404c887d032228bc1a894552095016604c810d03d229b4068805883d3043404c8191014f21f4073800503da48ac0a98a2f20960d4c1a890ab12d20b941094059821a026443e824d00b218347604059821a02640c8824d0bde29b403d804310fa08f4053904b0c1e28f4108805909ad029e086809910fa00149638149032200cc0a9940d026a0d3493c8a2f005228f426b824929b207a43ab90d92586156c52e843f049e12a405390a6849b07c443e423d825a39948254211821a0264536804301ba06a4756887d032200cc0799279245607c409d815302c228bc2f7904b038e3b042378239091204b41084239847e091485590a705b20a8ca8b4211808600cca2792b90fb2045c1b3405981320434536846f01ba08440c880592156026408686d305ea21f40d48ead03e217bc289813d00662f1410686eb240e08c69168a7684230264086819110fa06a475681f10bde04f40198045025a1224106c87d0492090c51793d3214d038e086809910fa03d414a8a7709f211dc307863a80b3026408680d110fa04f420b8a2f059208f4019804503e248ac2f780f50c1a28f476086d308de016417f88170142038a105d22b00de057c1b640e589ee0392103c14f059e0a6c31741fb8db257d42628e7683f31b0416b86e483d30524019846f2c4107660ff829d2bd1073e74485c71c8d06f612d8633089a093a0ddc257009d0666078801e831b25ac7ef4189aac206840d69102820b264418b40db807a07c40c480db1dce258ca2893b90f7e04120c4c03d02a207c40c4804500620c5405a83ed031a48d40ed805521fa0504a4e9113033206d42449289025a1f64a28832306cd06d612281cf21bd066606880dd1eea1574888418d813255fc6514189a0aa036e1ce80b4807b07c401e409d827a00cc02284652c2500f601e80b517ba0c5201ec315016a00f40f8891f02a206340de81bb013a584487e409d862a07c405a803d123e054409781bb1dce066488a80db00aa06340de803120aa01140da816906be050404e90df048a1d5440a8595062a04bc0ec8a310312489417484e70a161fd4155851d071602846304189a2960b6c0c440db81b60374878911103b33af42a0879d09fe133c19f409da0aa05047738031025e02d448f83411ce626a40e781d901b6027487881fd05460d3c62a41d980aa0114244856d0252049c8878075005251ea0e7c249047e43c40fe90e6837706e40c58ec2831b065c0c68ee6836b0c540f880b5007a247c0a8812f01d249440378169036a073c1c582790375073e18a80b502d227e482a812d1b5506ee48f95e7070a08c42e2834f143506d669f838b04f209cc5304189869e34fa01ec315016a05a40f88315280206d405a812f09e2064ca0681370272313416a807300da009c01080ab2446264c26c890503760d2433b8233071608e401e8cff0312234a0dac1512c5204ba0c9c193031a067c7e341b187b20f446bb40b596be1cc405a4173862a07a423a411582261b1c153411382261c843658a8c82271a6c089848d022a1cd45b38b4b16da191c78c41158a2e044e39a8b328223003430c410f962e496459140e1966249645b540b58b362d72052c2a926ae1de49ed86c11e1500065b3800116ad028e0068050813f2d2c39a8b472c6a1cdc2f28b4481371854006407d8a4e1afc34b831310b901ae181826f2a7500062c7861f006a000405b835880b70eac7a340159ce6514c005400180b601f4000809f0e72163c02d8001114a01f404f806b0bde00542a7861f109a2a2c5478cf116e646e417d83a3187a05ac0ed94b107aa1e2c3c487850f1a1ef440e88390fda50fc2cb841d0cd60d8c1b281f9016a52da03fc7391ba101ae67a8001806a487c000806b00fa01fc00a805b0c3e2a3490f811703e254bc1fb937d11523aec7ef407f9b9e39e45b8920f04e60ee40f483a32bb24d02000c01500024824187807d00b6187c454807f022e07c4a978fd8800300d490f80a3002a01f402d858f114a026c08b863f061e48241e180012921026e3768b7116e6393c04d86d0814700d465480a3243e1ce465540a39716327403e805b1586045c1d185ac813f163c4528e8b16e21a1c6b9888f039e30ea04dc80105f101fe5468b70802b00d400a807f243e1a842dd858f0bd101fe2c784ed00d6373c01a80150d4201f402d861f109a01fc635809b1b361254361867b04c6083c1d0875b0f5e1f1c9d78d44813701ac01a805b00fa373c03f8c6b013620fca208b1481374bac3fc811280ff4f9c58a8d451b3616cc04d91dc802b01f4035805b0a9e00d403f8dcf1ba219fc2d8809f01461a9458a9615022e35cc3a6801517b616b4447842d092236fc3c68d9b0a4a1a02051cdd10b6231ac14386470225027e2c784ec80ff01f402d861f109a00d403f809f0d0e028c05282a70b621a1c6b9816b11164e645e440a58b62153c0528b33022e35cc1d8874d17f216b4445888f002a10b470f881d0f1a122c2b281b50362498c2bc809903ae003452140a589221052051c05b013e16c4343807f00fa187c42683a50e3a222c3e380a3041e02946ac83192bb62cca052c07d00b6027c343864e8147)))) (q (q (q (ReplayFast.packedGroup 6 0x46b2046c113039a1c8434a8d65045230bc30d8267022602341e681cd0e421a5433e822923fa084a114c3cd03b605a40f393530b9238a2109cc1d0bc62fd20f3c2891789073639a81130e4a0edc6ff81cd171631ac646828918b5073617e81cd02261c941c683b703ce06041f984ed042636dc6a285b710ca432a0f3c11301421c843388725071a0edc99c8dff07e6079c133821327f205a43d58bc923e64bca0f3cbdb1b5e35140ed8865025a4e9c0a8927703ce13c2109c267045e4fe45e487ab23e654420e6d339019a084c99c8dff02261c84339866f0e4a0e341db83f30e6a365c63b8bef1aa615ac0ed816925e604b43f1835d0f2a089caa081cc84274ce46ff814b02261c8434a8725076e0c3c1e487351b2e2fbc1fa81db02d243c48578d532c5e41b409680cc8227023439086950e4a0edc99c8dff1aca044c5928b1116c62afc58092f30fc2084c59782290bc62d4a114c1130e421a5439283b71bfe2afc5809339164a2c4497987e30e96219c59f421384ce186c3db8b708227023499c87351652044c10985e316ad084e392933916520c8cac883b7093a2c543b38b42826308a405a408d811a1bd4392408d8e421a5409882290e421a543928131076e023439e8d6a811b084c6ff933920d607c4046949d23c904c639283b7267237fc098408d8e4a0edc99c8dff011a04c605a81f104263a7c835813084532a347f1408d8e421a54339866f0e4a0edc99c8dff03e2084c1c8855d25420bbc0468ebb288a104488a42139a82179a046c725076e023439e817d9d3e00f2046c73d0e421a8c99c906b151a1c941db866f042602340f8817d1d3e3bea109d06b151a0f6c3998f070e6a0b2a108d40f2a0e1baa106c0cb0d7e4752103c42b0059040e0af810283fb181c2a441fb8d5e08a20f4c6f72521064e0c98c4c8313062478841c99ea6269a0c7c50f031d06e60048a6c835303bc103419781ee07ea033c45100cd028e36594e28137184404d40778b1201c403b80a2832312a4282418f81d225d20c5cec9068d011e02388c0828f120c0718475059a2e3a098c0db23c904368d891b7210e40948d6855b02c5040e0b08bd481c7253c08640ddab9e362a05ed3571e1502ee0c08093949a3ab2022c009218607247cb4009a8020024b0c8045001227ac049833d217610648514093801227dc3f380930c3202ea049ce7300110116004809313d6584402280bb8bd6179c28385a2808b051c3388045014f168c2f640458a16024c0a38f5d00120544053814109fe32242f184e7008a17bc0c58463017a15b465280e308323d744f58ef10062037428c93190176257a071c15d0ce619bc23f9589247502f62318093001205440538141020627ac05e83c5026206e40b58ef11ca228a406e86a701c602ec39a91ee8263118c60a8c0b02621df43fe94af08a610842118d8125e1062e890818b1e51051e0498f5d028e024c05e82dd1de5051e04989eb017a0b8c48a853a827b140445984a509ed04ce39595811b6902ee1228249017607f40c7410da2aa253c8438353230d02f605e80091e4a062cb0c911481c708dc87540bd812600244f584052c223d7205dd0e303163be2053cec50316417a049d6190011014e78081911ff50026004887d0176024c02980e703da48ac0f892c702c228bc760835112d2038c05e85e3014d038e09e887c817b21f407381ed02c23b040f8860f147a11bc9158a2f00a6002405d809306a225a42f780050206100c0b581691b520d8420b8d2309ae4f0441540a7882e0b7426b40939f7606447624053801221f4073945503da07c40b085ef1d82029c0c88ec500a63ca425192dd0df1014e43e80e700a625a400480a7149648ac51780050125029e43e80e703da058476092c728aa00247dd80a709460432053c0091d72065c756887d01ce014c4b494551f7648ac51781ed02c23b040f885ef000a1dfc41b86f914ee024e05e882b01260b72029c87d00a6057c2028a2e80a74ffc43e400990fa039c0f6887d03e204ec43e815320963f4476d800901fa051c099877f106e0584760815f145e06a47568053014e038a0a3c87d02c23b040a9904b00ea04f62b6810d928a29da053c0730492091485980a7214d014e2f780530b09038e09d887d02a6412c7e88edb001203f4099877d008a05847608031267651c4237846514ba434c53b84fb08ad02f620b84d6814f0a8c8b293f32a52586a004c10d0132064405380088177039ca2a4009821a026443e80090eea3b02004c1910012503482580bb0322043404c887d0012503482580fd02be06a47568863214e29b406880590f021df499390d9092e28f423785fd080502ee086809910fa29b402c80bb0ada02f453b84e7258e116a05dc13d0322043404c887d0012057c0d48ead10c6429c53680d1008601643b487650ef602ec76080e3147a11bc93c93f70486135a05dc10d013221f40d48ead032200cc0fa8a3d245603cc26b870f041a52fc86c4009832202640868a2f10fa07a40049455209629b402c81ed02c23b040a387690175051e0c8835321560344021805901320434019877b09ca0a54108400981320434517887d00b2064407980f509ae051c7328008828f043404c819103523ab40f4820d147a051c53680d10086016401980bb04261da205dc09914da01ec06880bb0586) (ReplayFast.packedGroup 6 0x26bc03291a90aae42148c291b3235e454c7ce8141095a08fc28f406587ce172c8b340198222006438586eb0dc61a6452940198e161afc2d280b72a5204442f6858f29d21aa433a835f046a075c37582f514a603cc06580190b46059c03b94c90516019203bc5c708da01dc03d8cf103a2338a03dc07b039e3a346e8407b82ea074418f8d9880ef362c6ab81751975019675d85ef0452019403b8bbd1a8e354c0ba8cb080ef01dc115821280ef1cc466a4065a2a23bf47fb91531f06035c03d847a804b194401f81bb0e22088c360802502222c3c0af8a53272a0192012c53f0a1a19440dd871104461b0405b92ef0a7a10fc01280c9090e169403b85c7019a153437f820b0e2654a4a7483e7031a2e9c5f48a6704122ef203bc5a52a5219440dd871104461b048b38076845308a40664223807e096497794a90ea603dc29e84c1283a121cab282e080ef14342f6865103761c4497785a52a5219d436094e90b4611b49a1818d08fa265c03b8b0f272a294a0c6c65103761c44a06803f25de02dc21f80290f32088c0af818d0ab208c6aca9084844700fc328871104b201840889279161d06ee05b92ef0a1a00fc2d295290b1616248c681bb0c1600a43a98b0f0d82095c32d8833298e53a411185c70b9211b41f3827b096208be74d8ec3037e3b9a111c0cd0446375c3988dd88447088c39894ee8453375c111ce151aa2334c4648e0c837700fc30b81bb161d087605b80cd08963834109c7311c1d082e2e685cb0305079e7b5873117ed051e2c4858b028e10dc0f7414783ce1814a94820b07ee051c9438a44828f082c38489310b161814a9483f726f602dc9959279293a12044dc89670e1a48440a3420b8b12162c10541e78b12162c0f3820b860a07be384893083cf1c240f386052a52162430586eb09aa17b41fb9145148a49a424084590b31079e2c5821d0bd905160a29422832b079c1f18af5243e06520f3cae9036e2bac2a881e715c604545798ae515ee0f8c57a95290b4a208456f41e7832a079c04d81b715d607bc57986bf07c62bd434a85d70dc62b9c57186450ac6143457741e783ce2bcc0f7c73515ed06560ca80b483cf0f8ca948af4836f2bdc0f383e315ea54a40db41e783ce0f8c57a41e795ee174c0e6c7370169006e34b801a83431cec05a41958e6e2bda0b8d11320aa15b48874149964e04545b741358d324c142f641338a72005a04cd00d082e457a00bc4a9005e005c04c841b2b5d026600b81d7026612a404c802f1aca10647af8add026a05240b8950729f20e4430c831482e305c41ba898116ed05c605087b31e4e10d45d8414996fe2eacaee8c00826b17240d081a516fe2eac600820f1d4d04ce099801703ae00bca1b8222806701cc03a8032826700bca28411d805e04747aa89ea823b00bc8358ee3033502660ed80168067195c42b4023805e39cc30c4017aa52005c2e485c3095216dc0118033071e138401780990c3217c42f19597025209fc43e8f730aba4f544dc8c050e6a302204cc0170b92170c254802300660e3c6b294f90132182c2594099895216dc2e4952d09c100ce01794531aca4b1c0f884a91cd2028422380330c1e02640ca8eb3095a3ad204cced3095a3b5a019c725005e3dcc9638d650952111c7349529251a00cc7908f07095a105c79192171e2500ce204840511a2485c7814023802e1724643873515ae1c8200bc4a9005e3594011809901420dd40198017258e54a4a298447229e320c39a8c86822742cc36990d2802f00cc0118043095202646b281f1258e111c392837d0c1e005ca94928d08122342058c291079d023620480168067008c05080430066023404c802f28a23fa40e480b107a23142058c11707b2313a046c02f16ee2dfc08b94511fd100ce0118099095200bc43e8327005e008c0508099001221f48fd85a91aca00cc1ba4043805e3bd2019d53116fd008e011802f06de3bd2011c4a9005e54a401180331de217c4ad786d3224900ce6b28e69251a00149638f0d0d9e195c7994023895200bc6b280330046010c778940120d602c405790a300da0084046811311e630ba089c1350b5102363588c92808700bc734928d1e1a082c20b8f148047008c7348005044a3be2011cef10046438a019c113095200cca968ef0806700bc6b28e69251a3c3408e800928a63a840348eb9008607c400292c7006617bc3068225088e3cc477c808d08d60524121855b25710476734928d1e1a1c941be84091e49044e0178d6518ce340c6e192031b4500be3928dff26720edc3908695022607340178c671b2a02845eb81db023a04cc6da81810b6e3b6c73490a2823b044c39086950e4a0edc01781cd17ae076c6ff8c67267236540508d651b8604742228da3086a1724046d11d1cd23c9a017c08d022600bc1e681710a2a4aac44f858f039a1c8434a8725076e4ce46ff818103ce4bc47054171805e0f34089808d02e2163c0e687210d2a1c941db93391bfe31d42db818107e6432a017c7210d2a37fc0e6802f1951079e0b880a10b6e07bc76d80b101da106c851408d839a1c8434a8dff011a32a4046802f839a044c39086952672384c7258c3b0b9200ba046c1cd02261c8434a9339011a03340f38bea811b0f340e681130e421a5439283b7267237fc1918d65011a34a41ba811d088a320c2e4843507e6)) (q (ReplayFast.packedGroup 6 0x1a7c15d92150c66137404c83f7011902661df83c304e6039c0f889f101820bb4a6685ed0cea4eaa046c1e90b0e25442e4809680f703d497e800680ef1c4436595291aca57fa034c429006f3b7c75b8417006d0196a788841080d014e3378cb4808b0cd421f403b8076388439a8e2480771ce43988e22807332a43988ca6806f3c140d58ffe806b00141b640258302178c0f54015806a3822003c00d0e2219542f68e6527d619443049529003202dc01b8015000e2e140aa85a31456233c0f584bf01c6025c65940158306503c30485ef002a00ec0128065299216840f58da111a201a401c94cd011900e6a9c822500722584214901d234a41fc04e919e804b060c1f9839503ee468c8ce8025233212bc631804529923c7a01dc7dd0ede03cc77f803b18c500de00687110ca202dca0786550bda1824a948019006e005402980650b4202647b48da080cb4a2c4dd83e10785014e1ca81f7146500ee1f9839503ee012201bc00d0e22194405b940f003218240038b850bda055404c40078d9600343888e6524f2056451583470ca20d240ec8da1007626c415195fd004e0e3407980b70dae57d409d940f006e191400c85ef0d8e54a41e0947f012a0e2c1e28053000e178c2fa80650e622dac5aa816d164d01965b38b290ac62d5a003c065000e2e4441891c6800f01dc7d48ea11e82001c7d2407780ee422c0e290ce80ef01dc4184053812a17bc22f8a3d037229dc23880d709d24b9c11f80530471019623a8a3d037229dc27481e68093466483f81cb1f2d003600680490a7e03cc0654049a4560036385800c80730f0c50c8025a03a469483f919f1466058a006c1110a7e14f424380250092097436c80390446019408886df001a02dc36c951d0a5a14f422d9529003202cc11283c300f6244450c40b3822214fc36c80b72bea1b7c2969433016609cc39f92370eb902ce006952900320efc1f789a707ce043203dd13b234e469483f919d233e28cc20f4065804a044429f853d001a012412e80390db2019400c80b70b5257d443e847480cb044436f852d08b90126088800d004a01242ae940d003200247d39569006e044405b85ef02860194059912921ee44ac82f824b01fa4b5488e821100f61a4c06c81f901c902ce00c80b3003202dc2f780b9083642ca05cc0ff28ae02e4847917d238a037c21287a50ada472a05cc473083641bc5239175080610942b6917680cb3fa420d90068093009401b940d001a0064535800d003201241258247048244dc90a9140809300640068143022202dc2f7806501a601ec2d5800d01a6050c2f7804914aa02cc26192b88167106c8bd407b8d8e109410880490c3e119c9094065828644a44d590f71efa11cc06a848925722f4c2129494804b0094088853f0a7a121ca1b402582b650dc385836900c224b200cc0190b4a54a40128e4d0b4a54a403285e3064901962d295290032009472280651c5602dc0c18e1b091a112c03d86450ca2503c9f5878303ca496c256889923121014291407b8b4a54a400c8025016e060c246871500f60194722861d0dd61c442c58589060a10dc66f8c852baa1a44910889a80f701942d29529003200947158e45016e060c289852d1c36123422586b51e3213ac322880f10221c44413925b113615e492c85230aea0d5c6af4065865a009400c85a52a5239342f18e1b1c8a1acc715844b00ca02dc0c1848d1abe33ac1e9891304a6226c113881109e602cc25f830704ba48ac0284065816e00640c1848d0b4a54a428984eb1022357c44d8912804b006405b820b0e622d0a00cc025016e0064a7c85890b1615e42d295290a0a567c032854d02820c140ba814700f61bb42f183d92742489405c41758e1202dc2d295290b161c342c48305086e14142f192250c1649e405b85a52a5201942828025149205dc2d193df068e29ccad08a5b065102e644c88270ade112439880b8828307bc00c410f8e1e24c205cc6ed16622dac5938b650172112c21a8fa281c3465c2ac901280331694a9480b70032178c28240198b4a54a405b959f00ca153400c85cb0b9235446eb8e15025a244c44c8827043a15da00cc0b70b4a54a403d8a97003101eea778b728033169400c807b2a5202dc0a0959f0d8205d4088815f258e48ac18280e70dd61f741768645044e13244c2889b254e03842e3810e82eb02dc2d29529003201ec012853f0a7a541c243943714660f0c385943282831b04a9480b7071a050430c853f0a7a57d4243876314310506307815f258e0c14065c70b0dd501ee05b85a52a521c44322959f00ca01ec2648a97004a01da03dc5cb0b9235446eb86bd1c1901de264898511364bac3988b2724a62d92032c96708e9006600c853d0a7e01dc24385a500ca009405b95070a5a54a4a06879d07ee01ec06580c912b62eea064c0c90aae08c2065cbef0e622fb203dc5a52a52171c23685c90b8e0fdc1f3807b19b203242ab85551a2a10d47488d7d0e2a18a48ff40c9a1023e640df910c80f7362c72e8e251d0633c409680b9249501de38880190a5a02dc4a1806507ee1652032c60f0033044400c80650e2219a437540658032044405b85a52a523994012940f002a1414acf85e307ee01949f591a90aae408a00cc111016e1694a948e65004a1b1c01b823500321c44a0783f70a0a567c2f18e5f27d6) (ReplayFast.packedGroup 6 0x11d42ce850b03a60fcc046809f135228c42ff81708047000400e81f10baa005c24f80232aba167402381d307e5011e142827f036e11d41b8812e8047000400e81f10baa0fdc040802300e201d409b80471d760f9c9c580ad005d011e023809c810300041fb9299003a07c42ea849f061e077c09b80810132027623a859d025d02660c993730fe5020600e80811d75008e00083f7003a07c42ea801700463aec1f3938b005e20bc05693b9001e20141fd402f800207c413f4023800200740f885d5004600bc023c1930ee21fca017c017036e121c1a34023800200740f885d501f216740c982d508e900760008017005e4ce40db81331a1e1cdc68b4017803a005c191849f00460fd4aae812a8047007424f80170d2a1afc33d8001013a07c4191952925321d3c2ce83bd12aa0a84141884725fa09c437285951d76581400980a900aa3b9c84c90f121ce04ec48f8046803b127c00b86950d7e19ec0008323045a2114a949299003a12dc2ce837b2a562724100802300870c540d8803c8047008c3768737197a33845d187cb19c9008e000809d03e21cdc0118ee721be439c621820f16ce0284704402387aa0f9200bc0230002027404c80170086396c0008e7907460c8c725920f0b7e1704411878f26fa4ccc654831d1c25010e01180171876000404c809d1b9e010c1e583a30b4a02cc72540178046005c69a8099000202740f880b107e6000484c8737062a05a46dd40b1802e167402140178132008c00080b10b3a1ca439b9333002e380a058c023093e00042d181010e0d026601180012775008e191849f000207c404e80990746008c058955d07ea3aec88181f7074600042d2873d0e6a29ec3368dbe81630c8c0118001077a026404e81f10e461b1c19180010d36034a011c0990746000404e81f10d8e0c8c24f937d004609e49b0869b0d420334058814b02661c7c069c8a9105212aa066c6a10d3600040f8832323a63e3c9a79313019a000404e81f106461c7caec8328819b0c8c2d18121039210147af40b18d420004877871f002e1cf453a4023a6fa02643638001013a07c419183f70162045c066896d004622a2066c3f70d8e0c3c7ec8fdf05fa050490440b18d8e0c3c0a680b121e102660008a8c810309cc35180010b3a17aca3781e080470c9c0938027138d007601f94a90ec207fc21c401581a641447b881cb21f9000690f80e70936005400081951642000400a921f01aa4df45598a37164a54a4302806928322be2000c6cb0046007400a80e70b1e126c00087350e421a8ca94801501ce007424d819516c626d455f402381ce005400e858f051a1fdc00a8b431852039c00e858f002a0a3404c8b0915f62cf416286ec802b179490f80e7003a126c04080150306008c40581468047487c3f7401d8d9654a400e84e1008604340f9401dac7a033400e80f50ba600bc06f811f023a04a401185e32b2d04762e9802f023a0ef4099873517d60f64a9681c8823f126c00e80f502c61cd423a8b63157e11a48f183d91096224c9788b6881bf126c00e80f502c61c542e9802f023e30a449d85e30e4a0e3406f8b63157e2d1c30d820f0a9a2b3c5e2411f805e047a0b1c01d0ba600bca9481950266051e39a8d1281eb174c29c40cd8ba614e424d85d3028e04cc00e8e090ba6051c099801d0bc603342e981331bb2174c0998c77005e345c70780f52c7a384a0a3c5d3028e4ce45944147ac7a2dc408ac5e30229050e1ec933e82830f642c9410daa523594017810d023f040c01a410d8bce00bca948d65115204cc90f810d0b6637f439a9240821b00bc099937d1aca487ca94810d03b62df45d38beb17ce0bf408b89372626401a086c02f0266359490f95291fd2045c6868d130e6a0052072c0e5292a446c2ac8fe0813b02740b981e3016903fe39a87391ce101fe39a807e81eb372442487f881d716e40b5924f287d039e365802e81cb52542ab855f1fcd037e08a8a3681b3087c7a58a6e81ab1b2c02140d3935a06fc16040cb8b8616fc0c140c190f613444ee40678d86019a059c169117d02760ed8172803f007c39b8d7e803f35c45e1809d1af6007c6bf409d8e6a35fa040c6cb0265007e00c80b71ac6353400f8d690aa24c843a5889d07f235e200fd63d0e6235f2005c01f00161bac384801f00161f7404e83888017007c00583890cee13543a982970e160d12005c0b3282e007ca4e800b010102ce1a5801f01660e2433b8753052d02ce1a3870d003e027608880818bce16740f8808080e74c54075927f041901862f3852d0bd9007e00f836b068e047c1a2806110ae007c1b58347023e1b54362406180e6215c36d86d50ca2087ca12881327f9007e04e8d2d00c202cc00f852b0bd502ce29885ea813b02743868346813b0574059809c8173098444a40b38166061a04ec70d068a4854384809d1f4e53a41fb95a508820bb204ed3b907064d343868709068a02747d340b384ba18aa04ec0f715a10266a94869501361c8c55d83bc811b3dbc217407b914211d203bc543123d01a60068710806b04a40f680e7258e001402e81f1006a49e403b86cb00f60fcc1fb808d0e4a01a2046c279056e275c56c953480f71c9403d842926b23d9a03dcedf080a293a03bd279006a4b1c0f8800503da017407380f50eea01dc1df83c304e61c449e4807b2bfe))) (q (q (ReplayFast.packedGroup 6 0x1ce43988039193a02dc6468c77190e0754445881d037601a42bc82d1085a10d476541bb8c8a194455741478e761cc469840cd87560e94066819507520e343988ac303a64d640a38234819b0eac04f401b8bce006c0d885eb007a127c1bd80cd087a010a066c11d0b45006e0a481f12782006c94380cd008653a491780cb2a5a04f200dc11d0bd6006c0214149839a06840b6409f813e02d412b8258813f027c05b8234813f095c0b68257032206ec04f82610292064c12281a30dda1874129426184ae064413085e303bd098604f81bb079a095c24785510e6a063400c85910a8e068a12ec52d1575095e0dd873104ae027a12cc73702d9013e006870f06d216240fa804f0dd5094e24686b9079a476c44d954903b22aeca1985130c8a3c640d141bb88c206ea113d17103863e320cec0a10219024612993430715015e360869904de2aec02b806a80472c1418186c10d32008c175956b05ee3a3a011c699060609cc0ce92150122008ca9d419d833a4f9c599923116ae2164936816d12362d0a0cec85f0fae21643e2830302da0cac1e2819d044e48543dd8c99076a06520cec86b10ee0e341da820512320652048cb6d16661ad40ce809105d5067618186c10d3209cc11392150c8254ec32280570339024618186c10d3255ac17b943d0121095e5828b4302da1ce41e38b710032083a127c0f327d9051e467800a80c30184088413d8012093c43e407780ee04f2095c12b1c0e1cc40a3412b8e761cdc095419988f20adc92a87a12ab212140cc425384f24d6a127c1510b5101fe1f98c6507ed0006000807e849b000450c403b800200ea01cc0010071092e000895080f7000403d40dd800203720a4c001029109260008394848f000423642458002160a121c0010b0d090600092b4847f00047b5423d80022eda02dc00100b508e60008c6283d300040f4423780020a9211ac001054d08c60008d32845b0004214422b80023d9a05fc001017d08a60008a08844b000452242238002284a10fc0011a5d087600089888427000432c4211800214d2107c0010b7903ee00080fa8417000466c40838002020a104c0010a090806000888683ff000447141fd80020f020fcc0011a8507de0008d6c83e700046b341ef8002304a0f6c0011c39079e0008bf683cb00045d041e380022f1a0f0c0011a09077e0008b5483b3000456041cf80022c0a0dfc001169106ee0008b12836f00045a041a380022daa0c9c001166106460008b26831b00045b741878002239a0bec0010bb505de0008c1e82eb00046ba4173800230f20b6c00116e5058e0008d5682b700046c54157800236f20a6c00117b1052e0008c34828f00047024141800230e209ec0011cb904ee0008e58826700046c3413180023882095c0011c2904a60008e8a824f0004736412380023a12090c0010785047e0008d3a823b00042f0411580022fb2086c0011aa104060008b8881ff000461840f980022d9207ac0011c91039e0008da481bf00042ef40d98002177206ac001077d034e06980d5235a156481040d58ab6155c81240d39d2e46da066d287071502ae83e919503963e52051c0010145022600080ab0552022452240c58002172408a81908183000426e88d112a102ce000801903d102c63ee80892b9502b631a8482813b00242d440998aba07ac30c408f800203fa046c00118b61cc462c4077800230f40968d8a808f000418a873b0e6e30f2021c00119e9003e09e82e68003003c00085e6804709d421e87db01590076060819a801f003c00085ea802f21943d483d90be5003e00e859d003a003c38f85d5002e127c01180470086026403b937b011a00048fa81f1013a152c0978a31011e03149b088650ad6146c5e2409d80021d3c17881570b19026624f801d001e1c7c0238023000207c423a937b025e0bc40984077803a003c011849f0e3e011c021800123ea07c42ea809914f61cdc61d86bf0e9e57d403b4099800207c49bd82d5025e247c0c796110b29010e00083150362000401e4023803a003c38f8001093e011c0218023093e0074007871f008e00040f88017005e05cc04c808d8f520edc0464099919a13e439b81711829023639b8bb8808f206c1f9402f935204bc2fe84ff1461008e00e800f0e3e00040f8849f281a04dc011936107720fdc9f985948047007409b806d0baa04e401080ad281a054400081f100463c3c0464023803a003c00083f3026e01b42ea8139004202b4a06871102a207c400b891f119a06dc27f84b903fa0eec1408348801f008c00081f1002e127c94c802f001e5144094943703be074c1f983fa805f00742ce93cd253200740118151000207c42ea82690132056c1b4812327361c8c01383f30cde19cc119802f025e0bcc23a89b3061e3b32017c001003a4e6c011929907e605f42ea8269005e07c42a081a3008d026694c80230132048c9008032813300bc013834524022312017c0230002057438683452a66480446380d88047008c00e85d5000200bc8fa8ef6805f00bc00b81b7068e1c34011c001003a07c42ea80232532026423a93cd000202d4950809d0e6e2d0c5618b7103c615ec2b3409d968e1cd45a540998046000400e81f10baa09fc27e962b279e1a8c02b4081a79e015a011c00103e2008c507827f0046000400e81f1002e06dc05a804786e2) (ReplayFast.packedGroup 6 0x1a0eec00103d205a486190c10ab23f120abc1f10492027c36583f5006a3aec0ac8f2a81cf500404f8013045606ec8fd819b0d96051c84b8169007e1cec0f0882901cd00fe01f8156828f027c00981dd040200fe650809f043e051c18d8731043a099c3ef92ab0f8e22441c7820f04ca1bf4102803f1ce9099eaa280128103066c43e8545056a0202132c3b12bb50046abb801081131b1c0444037806e0042030c061002106660cc801080af015c008407f80fe0042027c04f0021008e011801084bb097400840c18d8e0302058c0b10021098e26f801080330064008403b8d8e00ea125c6c70495098631c8010801b00340084007800e0042005c00b002101a6034801080e701cc0084145828a0042106c20d002100ce3638032826b04d40084259a9e600420cbc19700210416363810484af1b1c9464253aa7600420c2c185002109462b8801080d701ac008424f85a60042126c4f5002102de05b8010848f3cb400842438d8e090a10ac2150021091655d801083d31b1c0f442358d8e08d211fceed002108f6178801084734fd400842379b420042118ca650021086e3ee8010817b02f400842179b720042109d2830021082e64f801084071b1c12841f58d8e56f20f7cb0f0021079e2868010807f00fc00841e5a9d200420f1d285002101e603c801083ab0bac00841d1a4fe00420e0d423002106ae9178010833b3984008418f908e00420c6c845002105de21e801082eb1b1c3094173a95200420b7d41d0021053692280108297194400841418dc2004209dc6dd002104ce36d801082631b5c008412d8daa0042094c6c10021049e35f8010824b1a6400841238d2e004208ac30b0021040e181801081ef14dc00840f58a5a0042075c3090021032e3748010817f1bac00840a5819602fa024d19920fe01240e081eb221102664b782c68113093c9f680f7022101764208220800f001c088405983560162029c0ef0149011ead980888027004c023404d845a0932008c1150022392a021d4510715004608a823701ea396c0088e6f008634e425e95a9274a138a021c0f5046e00447378e5b097a03d406685b10dfe05ac6e080eb241600e432f8e812a22086c6e7401180861b2c021812300222dc411b81db01ea03342e58125076a4ee413993c104364424a038777000a4b1c30681030bc6085c1a3804d0132017411983f700a60af2092c0f500862dc411b80390cc2222c4138e5b178a178c71188891d0d00465b88d39046e396c0088bc4824708dc72d80f51b9e2dc41ee8bc4822b1cc407ac133028204a40c6813b03b6010c07a812702d6049207ac3eb01ea476c08a40f5827603d42a6812d1132209c2bb85e3027604c42258122824b50240e887930cc61c6a08ac5e30261043e0df812d039d0406105872c81ff27aca288910819f007c06787370e6a0f640b740cf808e0f440ad804707a21cec6bb401f80260f441ec84090816007c5e280bb8e72056a00fc019016e02ec0b383d107b22eec582815b1aa60854360868d007202848eb94490f161e3c3358807112212ec37e85130ea6007a05dc3d9002e2eec1c38279042a0892059c73702e901f62fd85f7222101ee0c7845c8027004c11b4075833a023201bc159006e01d404980b7265501d601b82f500f614b42f180750d7e0604934814504f248ec0ac8161146602cc0c191a313be516201bc15902be2174734803680f714b42f1815900da01d435f85d100fa2e14734809324d2315c22c8510809719e4aab401380f602ec31b80bb0c1a01ec0258013017619540fe8699260a1944322838d016e0fcc1958e5f048e001a05dc07b0032095c129840d048901ee009838d009602dc00c807b00d2162c3028589086e0c141f78a791d2605dc0ea85e302e604540a6810103c6079c1058f3680f701ec009804b0ca61b84088858b086e07f203dc013009603cc14580bb001a07f406a82a30691004e03d80ff002601a405dc58b24f1004e03d80ff01e6012c05b86d70dc2033c00995f502b211d411886cb000e178c05d40ff80f603fc03486e1022103fe03d804b0032162c3028589086e0c14109910908160fd48cc407b80f6104c087800c80f718dc025801904a608c40f7404b83ca094c32a865101fe02dca07807b02961b8408880f300263bfc23a81591b420e241c18347047a049476e926f040608e402580df1465049618183f680f7079412986550ca603fc209807b0d3209cc15e9305024a183c003407b83ca094c07f801900f607be3659169082e46020f2c0ff00d2052c37581f50e1a104a0a5c5890c0a162c07f8437029605de2c58589060a02dc11c8177019a07520bbc173022a07947a1817682974a2c23a927907d103fe05b81ef047e05cc08a871501fe01a42c58589047210dc182810103ca1a441eb86bb04ca4cfc0bb85e303ce12348ed889b2916052a11fc1ef071a02dc39881d500d21914328823e83ab02dc3988bef0d1a305417a80190af2162c2c48239086e0c1437f81d50a9a00e45d1888d111609943d8881d051e15841028435007e30ca0f7c25701ff1944322838d016e08e411f873101fe04540f7814b24a6212c41c87ff10ce1e0c0bb85e303cd091e29680b704ee091c398823e84af24c403442538e1e0032122cef32202106c8ae41e78a42079a0ddc9571d323b6201cc0cd0e76)) (q (ReplayFast.packedGroup 6 0x50c0db4033846a008c0ef8033032606fc2a8951b078a0ffc06740338032020a018c01904e6049436585e3002648dc00a8129000e4d0c2c48343290e02b2011c731034208d4018809f00664ee401183f68067004c066806b0d1e2c1402a8b4b0066178c599803f0e3a222c4138b4311122db201fc6ff168500ce11a80b716522d5c48e8b428063004c0ca8701019a08d40d080b700322d2c594868d0e3a222c3e984ee805b15e40344015802a0bd4001855d0c16183c365809f0062018400c80690b4205e4099812d005a0744409827d0dda581404b40158006027c00980150aba182c30786cb006201840348179028204cc09690f71026089a018c0030469005602a800380064d74001860f0112005442b93de802b182c30780030112041c04a8015005a1214018803f01720fdc021817f0bda019c29783b3015200cc3188344808702e408380950bc649f4385834508b658c410c8633040d00fe307800301120054aec403187e6000a016c23900d100561c083fc8007004c2ae860b0c1e1b2c00180150312269c6d884cd015603da00ac60f0aba000c0098151007e4f0c20780148007004c2ae860b0c1e1b2c2f7800302a248d400a802d080a00c2016cdb114e24a6c4b186772772010a001c55d0c16183c0658db1008e29c4043844f098a03c407b85250a6619dc2f680e102f2000c3888509085600b405080f500c5000e00980030e160c44367809881c300dc243822881970e3430786cb019e4792055c1e901ca28cc0d381c301c1022630586cb01564d744d381a9032e0b7c04440aba6ba004c2ae860b0d96269c6d880b70156276c38886cf0006032a055c6cb134e4a6c0558db109a60ae4305825b00c61c2c07ad27702c9034636580eb01a2032606480be81d71b2c06bd49d0c31034606886cb00261864a4380cb0d9e1c244ed40d18d9650042ae8a150da606ba064c7090c31030e01b838106fa17b40bb80c3045a04940f382be818700dc1c08177024e03d4365837d24d2030c09a906b019256c43ba814d047e28cc10484db0305032601b838102ee03d4061813520d61b2c1e281c928420442061c6cb006e0df405980c3022a03ac02840c38996028c07f40b38166035401b934d26b21742059c0f324560a2c1a3927902c207c4079828b000a4b1ca2a922b006e0e0436587110166030c1018049046a07a4519811719ce407480d8fb31fea405c2e5856d03e60d4c80540c3806e02dc092814b00ae0afa059c7110d96183c079828b2c4a07d408c926f003208dc75285032302468c7cb907f203a46948a6919f08de035c07e856d0d4d01d609089a68097009c02594c92c5e1ddc2f181eb00ae1824306860f00ea004a050c25b04a901d6050824b007607a411a842d08ae145c2e489cb03f642348d181cb06fa046a025c0270eee178c02b86090c1a183c05094290d59009e963807500ae1824306860f0026178c0028e65014205649fd81552c3249e401380c307ee08cc02540a1849600ec0f4851701232e44048902d0abe46f2048c5590aae409a03ac4272755015e2f1860d0c1e001a01cc991060202fa008c091001e02440088039019a004c02b8019016e1cc45828d5303b602843658075143a35ba03ac0752a5a02360048013027a3b6c7508e65038a3b1203ad06b1e3e4d740678f2480af004439d87311aed00460ad80b30026073c0ed815b07b2024406481630d720344396889b112e201c3c3800f011a0e9c8fc81f904f2085c0868075091a1a4400c81b30976059c28980070d9618349bd809c801f049413780570206091410a800f242a0042068c5ed0193004c0e781db0122097404685e303ee05acaef80b70219024639c873502b501ce0ce906a80df4e8c131406b8072076202ac235003100c609789b9246a005409f8483045e01ac01881a509f2115c7ba80551356444c0da80c901a24ae2035c015027e25f4241822f006226e40d281b51eea0154889817101a2122202ec37d076a049413980732802024433a806b041a12049a1806f04a2094c109805c80d7040c03581d504a24932065c0cb2805039e94795cd0bd903860cf8f40812309cc105818f01210356b03927902b20d1a065c999034e06b47ec40ab84e60a7c4b1834b006d012639c8735023d00fe8388a3902ad00de1f98037007e56c404f80d5045600d43ba815303e217bc96394290302004c2ce860f0bc6009405584550092033c7c99197232641ec07084e90ada16042e681ec807f00dc0c0809f01aa0fcc01f822b0196514408440cb8bc6087201fc037007e049c094934307e6035404f801304563aec08491fb20e100fe01f809f02d200dc0c083f301aa004c115814701ce440c13f89c1010e5004441942b01e2032a01fc169006e06042d0859d07e6035404f80130456051c88189c1031e00fc4884169806e06042d0859d07e6035404f85e304560424a1083fd01ce05bc30c410983021674009827f03120424a0080491146055ea09905281cf027c11583f301aa00dc00991fb020e0ff4adf82ef1d7641c201fd451006f035401b8249013e004c0ab81dd212e05a4365803f01ce21ec8fd8e730376468421d86850fcd039e01b80e683bb055c365814682af00dc124809f002627ac0cd91fb280206ea01bc0d503e2092404f801302ae00d40ac86cb0c1e18340ee8245006e) (q (ReplayFast.packedGroup 6 0xd2001c6cb00050046009801703fa287a001c0090022000c07540118012000400880b70032004c93b801d061a120c835800f801e0fda00ec009000250044d3805d0006048408880390b12162c41980c88037004c016830c802300241f98017000606248f2803b0049002600480212782000400d801900261b2c0088e6507e60152008c01b0d96002401093c100220072010c02f006e008400883548043000400480370042009c732800f07ee042a010c01b00020024092802f005200ac010860d0c1e01e400340218036004c36581390066027200ec0271d760fc4278401b80020024092802f046100460008009004e04a4126808104890026009801d024207f400d801d005e089400480270002006436583f710fa39940108010801300740178001007a08940f280bd00da03bc09b803f00321034004403f803a07f40308120807b000473480b703e100ee00080468043004c013808d03720164020401d805e0e24013801d10f607c4111803a803b00bc000801d1cd25314045802126da02140098389044601fc00b8c8e803b009c0cd840d003a05f201dc6cb012500be01380010cee00ec01e803f005e21ea01fc03d0cee0004017803b004e0e3401e81fd06f6033c48f403d807619e433b8001049e063c01e82a1004e0fc475d891e807b000433c8677049e00dc01d802710f60a6c14f818b06d6066201dc0270cf219dc3398001007a093c01b803b007e010c9d18346808700041318346807f000433c8677049e00dc158829904c60d2201ec6790cee19cc01f803b007a07f433b800104fa09e49ba886d02e6098c4ca403f8cee19cc000803704f217440a681f0807b19e433b8673000200ec0378346807700040a6804f0c1a010a017c14f0161009e01386cb005d00d600085ed02ee0362017c027000207c40a88013006a04bc01d802f28fa0574384811d0b1a00840f18071018d00be009802f0bd500ee01a80130362036a01ac00100260fcc1fb800f00a6074a013c0352436009a01ac0010476004c0a88019013900ce0008018804f000401381c10bd6000412c85ec804f009c052802702a2004c0f8809c804f0544009800100320274b0f80098002004c04e80550012183c05f821b00ae17b4123922d04c1009601b8229068d000610e80130d9600f40008151004a009c04e80670439009e10e803d0d960004012801327f60564014927924365864963804509ba009c104808f02d6044a012c77701ad000610e86cb00020094019803510f900ce0128001043a1b2c01e803b033600cc497403b8d9600d68f8804a806703bc1548105024100960f48001043a004c365803d011e05ac2d98fd10226434c08b86cd0092436412f802501de05d4028922b06910096000821d0d9607a404785b3002605ac7e88edb0e6a016405d4001843a059c019818115620fcc00b85e30b4200d401d8025000100ee10e927700261b2c01e91e5280200fa01ac21d0d9600f401a91e50482062201ac0370d964b1cb03825701e6012c1a380e1139d00ce10e86cb007a00cc01a80ef09960ab4154829b0ee2039c26385cf26b100d6019821d24ee004c365803d006a04444d3830d0b12162c94e85070a1e279c074805f12aa084201ac03303d20874365803d0c1a4b1c12b8735006a0e341be82ab00f6016c01d8045888610fc022869d0bd9016e014926900ca012a01ac0b301aa016a019c1e9043a49dc365803d006a0df406887350066259438583470092016c08b8fff0da601da019c60d07020df436580870066588c08c94c905661c441a3855301cd00d60f4821d24ee004c365803d006a5004043803f01da046439a922b1daa4ee41c180492446045c03b86d320023ebc0e58a0a807f0c44369827a806b0874365803d12ca1c2401e821d0d9625940f4927702221cd401a815f00d600fc024811700ee1b4c8008faf1ffa401c1a880dc807f4ee401f40779f6e40bc2e5807680d703043698090806b1b2c01a93b90e160d1c1a4838d037a00ee00f80d28003075c009800507e6000401d83932cc20d6c121403d843a183c10e809b000601ac01e887d0102053a01ec675007901ae0a8821d0006004c04d809d00cf07a42d980c5011e47c4125403d89fa029a00ec11d033600f400e406380c6004c05189a701f65004541932880c705f40cd40618036004a02ac009038d014e090801b03f900f601e81f10a2608742ce849900a6048c009937b00f60152029c709017d00f60f8821d0b3a004c24c80530a26048c011803d1eda02c4118403d802606c401e849900fd014e0a8805300ab01fc0974053824608f42f540478e16014c05f40438e220d240a58297046d00fe0de8348806703b4440402da4ee0e2a011c02302da004c1ec803f004605b401685e3039900b601181bf007e027c009816d0066076411a819323b6226c44c87bd10224a9c41393870dda04a413c81ab0322043c0d1823508961e0c43f85750c8a00b405a403f804605b411a81df029200640df8551007e546c021819303ce03e2021c02303be08d40a480b7032205b400c81bf0aa24c843a5889d03fe061c3968665116e06da01fc01300460f640b64033813e008c11a8033031a064c0b681bf0026003c1ec86ed0202226c3de8811254e06140d14033804605b401181df04e608d4019817703461acc01181910026) (ReplayFast.packedGroup 4 0x230016000c004800506fa00340008777068d0006007800903e21dd400085e3002a001a007c0010012001406181f0800b07c400880f3001a003c004962f0006000400c80b724f2001496381611dfe01a41c18237026204ec1c684270096037c8f0961700f60bcc07185d1003e4ee415180d3128233ca008c00d06f2003c0018009000202fc0f881ef00264ee41a480112bd1004e004800103e202dca64837903de001410d800307060e340908125057600c48f082208023015c420400d8eea000400681f0801f1ddc0044003801e0004004800300ae0602007c1f10017002c1f9800b0012003c08395bf07fa258c0a8800300024c740098010801f002c004800300024c740078017031247940fe82a100270494118400f87e6002e0008013001e0004004801306fa002ca2880010012004c1be800b009a0794004837d078a000c00080a300c601cc0e440138026028c00440138036004c0048003000217ac2f3814502f6063405780748037004ca28800880270074004800100160dfc1c693b90026000c93b8231024641ac01080ad0036033c09585c301b500860048001000608c4091906b071a157401080cf23ca01f406d4021819e47948da91150c06036a00ec0090002002c1bf80030b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30801 : (runProg 6 (evenMask 217) (s30801,get4 s30801 0) p30801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h111 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30801 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7109,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4548,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1611 32),(R (R Z5015 u79 79) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2473 64),(R Z5686 u127 127),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3866,Z7257,(R u1 Z182 1)⟩,⟨Z1070,Z4713,Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R (R Z5152 u106 106) u115 115),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z5859 u127 127),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4089 u79 79),Z7440,(R u1 Z395 1)⟩,⟨Z1211,(R (R Z4809 u78 78) u91 91),Z1211,Z1211⟩,⟨Z2013,(R Z5335 u115 115),Z2013,Z2013⟩,⟨(R u57 Z2953 57),Z6814,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4334 u91 91) u107 107),Z7693,(R (R Z648 u78 78) u79 79)⟩,⟨Z1487,(R Z4913 u79 79),Z1487,Z1487⟩,⟨Z2264,(R (R Z5499 u91 91) u115 115),Z2264,Z2264⟩,⟨Z3441,Z6947,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7137,(R u65 Z28 65)⟩,⟨Z914,(R Z4584 u106 106),Z914,Z914⟩,⟨(R u1 Z1672 1),(R (R Z5035 u79 79) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2573,Z5748,Z2573,Z2573⟩⟩,⟨⟨Z248,Z3889,Z7302,Z248⟩,⟨Z1110,(R (R Z4744 u78 78) u79 79),Z1110,Z1110⟩,⟨(R u117 Z1913 117),Z5181,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z6727,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4142,Z7470,(R Z487 u78 78)⟩,⟨Z1256,(R Z4843 u78 78),Z1256,Z1256⟩,⟨Z2055,(R (R Z5381 u106 106) u127 127),Z2055,Z2055⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z6848,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z665,(R Z4388 u107 107),Z7754,Z665⟩,⟨(R u32 Z1511 32),(R Z4935 u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2336 111),(R (R Z5546 u106 106) u115 115),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3475,Z7007,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7179,Z88⟩,⟨(R u4 Z980 4),(R (R Z4620 u107 107) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,Z5066,Z1761,Z1761⟩,⟨(R Z2635 u59 59),(R (R Z5773 u106 106) u127 127),(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨Z317,(R Z3996 u78 78),Z7357,Z317⟩,⟨Z1128,(R Z4766 u78 78),Z1128,Z1128⟩,⟨Z1951,Z5224,Z1951,Z1951⟩,⟨(R u117 Z2836 117),Z6751,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4198,Z7574,(R u4 Z554 4)⟩,⟨Z1331,(R (R Z4866 u78 78) u106 106),Z1331,Z1331⟩,⟨Z2077,(R Z5427 u91 91),Z2077,Z2077⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩,⟨⟨Z711,(R Z4418 u127 127),Z7806,Z711⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4958 u79 79) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2362,(R Z5572 u115 115),Z2362,Z2362⟩,⟨Z3555,Z7056,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,Z7200,(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R Z4670 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5108,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z5821,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4036 u78 78),Z7405,(R u4 Z352 4)⟩,⟨Z1165,(R Z4785 u78 78),Z1165,Z1165⟩,⟨Z1974,(R (R Z5276 u106 106) u127 127),Z1974,Z1974⟩,⟨Z2904,Z6781,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z590 68),Z4281,Z7644,(R u68 Z590 68)⟩,⟨(R u32 Z1395 32),(R (R Z4889 u78 78) u115 115),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2157,(R (R (R Z5472 u91 91) u106 106) u127 127),Z2157,Z2157⟩,⟨Z3376,Z6921,Z3376,Z3376⟩⟩,⟨⟨(R u32 Z766 32),Z4497,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1567,(R (R Z4993 u79 79) u107 107),Z1567,Z1567⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5666 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3594,Z7074,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z7116,(R u1 Z13 1)⟩,⟨Z871,(R Z4557 u106 106),Z871,Z871⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R (R Z5020 u79 79) u106 106) u127 127),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2484 111),(R Z5697 u127 127),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,Z7263,(R u65 Z207 65)⟩,⟨Z1088,(R Z4720 u127 127),Z1088,Z1088⟩,⟨Z1865,(R Z5161 u107 107),Z1865,Z1865⟩,⟨(R u53 Z2759 53),(R (R Z5868 u115 115) u127 127),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4108 u79 79),Z7449,(R u65 Z424 65)⟩,⟨Z1221,(R (R Z4816 u78 78) u106 106),Z1221,Z1221⟩,⟨(R u111 Z2020 111),(R Z5353 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u124 (R u123 Z3086 123) 124),Z6821,(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨Z653,(R Z4346 u91 91),Z7705,Z653⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z4919 u79 79),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u124 Z2285 124),(R (R Z5505 u91 91) u127 127),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,Z7148,(R u65 Z32 65)⟩,⟨Z926,(R Z4589 u107 107),Z926,Z926⟩,⟨(R u65 Z1698 65),(R Z5040 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,(R (R Z5757 u106 106) u107 107),Z2583,Z2583⟩⟩,⟨⟨Z254,(R Z3977 u78 78),Z7323,Z254⟩,⟨Z1116,(R (R Z4749 u78 78) u79 79),Z1116,Z1116⟩,⟨Z1924,(R Z5189 u127 127),Z1924,Z1924⟩,⟨Z2806,Z6735,Z2806,Z2806⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4157,Z7479,(R (R Z492 u78 78) u106 106)⟩,⟨Z1299,(R (R Z4848 u78 78) u127 127),Z1299,Z1299⟩,⟨Z2061,Z5393,Z2061,Z2061⟩,⟨(R (R Z3209 u122 122) u125 125),Z6865,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z669,Z4394,Z7769,Z669⟩,⟨(R u32 Z1515 32),(R Z4941 u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2350,(R Z5551 u107 107),Z2350,Z2350⟩,⟨Z3503,Z7027,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,Z7183,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R Z4629 u115 115),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,(R Z5083 u115 115),Z1765,Z1765⟩,⟨Z2669,(R Z5784 u106 106),Z2669,Z2669⟩⟩,⟨⟨Z330,(R (R Z4010 u78 78) u106 106),Z7365,Z330⟩,⟨Z1135,(R Z4770 u78 78),Z1135,Z1135⟩,⟨Z1959,Z5231,Z1959,Z1959⟩,⟨Z2865,Z6766,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z561 4),Z4226,Z7584,(R u4 Z561 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z4874 u78 78) u107 107),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2081,(R (R Z5444 u91 91) u106 106),Z2081,Z2081⟩,⟨Z3333,Z6905,Z3333,Z3333⟩⟩,⟨⟨Z719,(R Z4473 u106 106),Z7823,Z719⟩,⟨(R u32 Z1555 32),(R (R (R Z4965 u79 79) u91 91) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2366,(R Z5579 u115 115),Z2366,Z2366⟩,⟨Z3568,Z7060,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,Z7223,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),Z4678,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5113,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z5828 u115 115),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4044 u78 78),Z7415,(R u68 Z366 68)⟩,⟨Z1176,(R (R Z4790 u78 78) u107 107),Z1176,Z1176⟩,⟨Z1984,Z5296,Z1984,Z1984⟩,⟨(R Z2909 u128 128),Z6785,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z602,(R Z4293 u115 115),Z7648,Z602⟩,⟨(R u124 Z1435 124),(R (R Z4894 u78 78) u115 115),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2161,(R Z5482 u91 91),Z2161,Z2161⟩,⟨Z3385,Z6925,Z3385,Z3385⟩⟩,⟨⟨(R u32 Z774 32),(R Z4509 u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1571,(R (R Z4997 u79 79) u115 115),Z1571,Z1571⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u127 127),(R (R Z5671 u106 106) u127 127),(R (R u111 (R Z2451 u79 79) 111) u127 127),(R (R u111 (R Z2451 u79 79) 111) u127 127)⟩,⟨Z3614,Z7078,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7124,(R u1 Z18 1)⟩,⟨Z885,(R Z4564 u106 106),Z885,Z885⟩,⟨(R u32 Z1620 32),(R (R Z5025 u79 79) u107 107),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2491,Z5703,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z214 65),Z3879,Z7294,(R u65 Z214 65)⟩,⟨Z1100,(R Z4732 u127 127),Z1100,Z1100⟩,⟨(R u53 Z1885 53),(R Z5167 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6581,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z452,(R (R Z4117 u79 79) u127 127),Z7455,Z452⟩,⟨Z1231,(R Z4822 u78 78),Z1231,Z1231⟩,⟨Z2026,(R Z5358 u115 115),Z2026,Z2026⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z6829,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4366 u91 91) u127 127),Z7733,Z657⟩,⟨(R u32 Z1502 32),(R Z4923 u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2316 u47 47),Z5524,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3460,Z6983,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7161,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z966 u115 115),(R Z4598 u107 107),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1718,(R Z5045 u79 79),Z1718,Z1718⟩,⟨Z2599,(R Z5762 u106 106),Z2599,Z2599⟩⟩,⟨⟨(R Z280 u78 78),(R Z3984 u78 78),Z7337,(R Z280 u78 78)⟩,⟨Z1120,(R Z4754 u78 78),Z1120,Z1120⟩,⟨Z1939,(R Z5210 u91 91),Z1939,Z1939⟩,⟨(R u53 Z2810 53),Z6739,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z515,(R Z4169 u115 115),Z7502,Z515⟩,⟨Z1310,(R Z4857 u78 78),Z1310,Z1310⟩,⟨Z2066,(R Z5402 u127 127),Z2066,Z2066⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6874,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z675,Z4400,Z7778,Z675⟩,⟨Z1519,(R Z4946 u79 79),Z1519,Z1519⟩,⟨Z2354,Z5559,Z2354,Z2354⟩,⟨Z3531,Z7042,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,Z7191,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4648 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,(R (R Z5092 u91 91) u106 106),Z1789,Z1789⟩,⟨(R u124 Z2703 124),(R (R Z5795 u107 107) u127 127),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4022 u78 78),Z7383,(R u4 Z335 4)⟩,⟨Z1153,(R Z4776 u78 78),Z1153,Z1153⟩,⟨Z1965,(R Z5249 u107 107),Z1965,Z1965⟩,⟨Z2878,Z6770,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R Z4250 u127 127),Z7599,(R u68 Z574 68)⟩,⟨Z1347,(R (R Z4878 u78 78) u115 115),Z1347,Z1347⟩,⟨(R u57 Z2095 57),(R Z5452 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨(R Z729 u47 47),(R Z4480 u107 107),Z7838,(R Z729 u47 47)⟩,⟨(R u32 Z1559 32),(R Z4972 u79 79),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2376,(R Z5586 u127 127),Z2376,Z2376⟩,⟨Z3574,Z7064,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,Z7238,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z4690 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z5130,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z5837 u127 127),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4048 u78 78) u127 127),Z7425,(R u68 Z373 68)⟩,⟨Z1180,(R (R Z4794 u78 78) u115 115),Z1180,Z1180⟩,⟨(R Z2002 u47 47),(R Z5312 u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2917 57),Z6789,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z609,Z4308,Z7656,Z609⟩,⟨Z1469,(R (R Z4900 u78 78) u127 127),Z1469,Z1469⟩,⟨(R (R Z2212 u47 47) u59 59),(R Z5488 u91 91),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨Z3415,Z6935,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4517 u107 107),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5005 u79 79),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2465,(R (R Z5675 u107 107) u115 115),Z2465,Z2465⟩,⟨Z3620,Z7091,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7131,(R u65 Z24 65)⟩,⟨Z899,(R Z4573 u106 106),Z899,Z899⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5030 u79 79),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R Z2506 u128 128),(R (R Z5712 u106 106) u115 115),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z228,Z3883,Z7298,Z228⟩,⟨Z1104,(R (R Z4737 u78 78) u79 79),Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z5174,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),Z6716,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z461,Z4122,Z7462,Z461⟩,⟨(R u57 Z1239 57),(R (R Z4839 u78 78) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2034,(R Z5363 u106 106),Z2034,Z2034⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6840,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z661,Z4380,Z7737,Z661⟩,⟨Z1506,(R Z4930 u79 79),Z1506,Z1506⟩,⟨(R Z2321 u47 47),(R Z5533 u107 107),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3469,Z7001,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7175,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4614 u107 107),Z970,Z970⟩,⟨Z1736,(R Z5052 u79 79),Z1736,Z1736⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R Z5767 u106 106) u127 127),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨Z301,(R (R Z3990 u78 78) u91 91),Z7344,Z301⟩,⟨Z1124,(R Z4761 u78 78),Z1124,Z1124⟩,⟨Z1947,(R Z5218 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2820 53),Z6744,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4185 u127 127),Z7518,(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1314,(R (R Z4861 u78 78) u106 106),Z1314,Z1314⟩,⟨Z2071,(R Z5414 u127 127),Z2071,Z2071⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6886,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨Z706,Z4406,Z7797,Z706⟩,⟨Z1535,(R (R Z4951 u79 79) u127 127),Z1535,Z1535⟩,⟨Z2358,(R Z5567 u115 115),Z2358,Z2358⟩,⟨Z3538,Z7048,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,Z7195,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4658,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5100 u91 91),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u53 Z2721 53),(R Z5812 u107 107),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4030 u78 78) u115 115),Z7393,(R u4 Z345 4)⟩,⟨Z1160,(R Z4780 u78 78),Z1160,Z1160⟩,⟨Z1970,Z5266,Z1970,Z1970⟩,⟨Z2895,Z6774,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),Z4265,Z7634,(R u68 Z583 68)⟩,⟨(R Z1363 u59 59),(R (R Z4884 u78 78) u115 115),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2149,(R (R Z5463 u91 91) u127 127),Z2149,Z2149⟩,⟨Z3357,Z6915,Z3357,Z3357⟩⟩,⟨⟨Z760,Z4488,Z760,Z760⟩,⟨(R u32 Z1563 32),(R Z4977 u79 79),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5662 u127 127),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3585,Z7070,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3840,Z7244,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R Z4702 u115 115),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R Z5147 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z5849 u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,(R Z4060 u79 79),Z7432,Z384⟩,⟨Z1186,(R (R Z4801 u78 78) u91 91),Z1186,Z1186⟩,⟨(R u111 Z2008 111),(R (R Z5326 u91 91) u127 127),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2928 57),Z6802,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z644,(R Z4321 u91 91),Z7674,Z644⟩,⟨Z1473,(R (R Z4906 u79 79) u91 91),Z1473,Z1473⟩,⟨Z2242,(R (R Z5494 u91 91) u115 115),Z2242,Z2242⟩,⟨Z3424,Z6939,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z4529,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5011 u79 79) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2469,Z5681,Z2469,Z2469⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,Z7110,(R u1 Z8 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4550 u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u32 Z1612 32),(R (R (R Z5016 u79 79) u106 106) u115 115),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2474 64),Z5689,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,Z7259,(R u1 Z186 1)⟩,⟨Z1076,Z4714,Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R Z5153 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z5862 u127 127),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4092 u79 79),Z7444,(R u1 Z398 1)⟩,⟨Z1212,(R (R Z4811 u78 78) u91 91),Z1212,Z1212⟩,⟨(R u111 Z2014 111),Z5336,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2954 57),Z6818,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4337 u91 91),Z7699,(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z4914 u79 79),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2266 u60 60),(R (R Z5501 u91 91) u115 115),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3445,Z6962,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z7140,(R u65 Z29 65)⟩,⟨Z915,(R (R Z4585 u106 106) u127 127),Z915,Z915⟩,⟨(R u1 Z1674 1),(R Z5036 u79 79),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,(R Z5749 u127 127),Z2576,Z2576⟩⟩,⟨⟨Z249,Z3903,Z7303,Z249⟩,⟨Z1113,(R (R Z4745 u78 78) u79 79),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z5182 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z6732,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4149 u106 106),Z7474,(R (R Z488 u78 78) u106 106)⟩,⟨Z1288,(R (R Z4844 u78 78) u115 115),Z1288,Z1288⟩,⟨Z2056,(R Z5382 u107 107),Z2056,Z2056⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z6850,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z666,Z4389,Z7755,Z666⟩,⟨(R u32 Z1512 32),(R (R Z4936 u79 79) u127 127),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z5547 u106 106),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,Z7180,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4622,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),(R Z5072 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2639 u59 59),(R (R Z5778 u106 106) u127 127),(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z323,(R Z4001 u78 78),Z7358,Z323⟩,⟨Z1129,(R (R Z4767 u78 78) u127 127),Z1129,Z1129⟩,⟨Z1952,(R Z5225 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2848 117),Z6755,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4206,Z7579,(R u4 Z555 4)⟩,⟨(R Z1335 u89 89),(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2078,(R Z5429 u91 91),Z2078,Z2078⟩,⟨Z3321,Z6901,Z3321,Z3321⟩⟩,⟨⟨Z713,(R Z4420 u127 127),Z7810,Z713⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z4960 u79 79) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2363,Z5573,Z2363,Z2363⟩,⟨Z3563,Z7057,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,Z7204,(R u68 Z163 68)⟩,⟨Z1023,(R Z4672 u127 127),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5109,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z5823 u115 115),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4041 u78 78),Z7407,(R u4 Z353 4)⟩,⟨Z1169,(R Z4787 u78 78),Z1169,Z1169⟩,⟨Z1975,(R Z5283 u107 107),Z1975,Z1975⟩,⟨(R Z2906 u128 128),Z6782,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4282,Z7645,(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),(R Z4890 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2158,(R (R Z5475 u91 91) u107 107),Z2158,Z2158⟩,⟨Z3380,Z6922,Z3380,Z3380⟩⟩,⟨⟨(R u32 Z768 32),Z4498,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1568,(R Z4994 u79 79),Z1568,Z1568⟩,⟨(R u111 Z2429 111),(R (R Z5667 u106 106) u115 115),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3595,Z7075,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,Z7118,(R u1 Z14 1)⟩,⟨Z873,(R Z4558 u106 106),Z873,Z873⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5021 u79 79) u107 107),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2485 111),(R Z5698 u115 115),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,Z7274,(R u65 Z208 65)⟩,⟨Z1095,(R Z4729 u127 127),Z1095,Z1095⟩,⟨Z1871,(R Z5163 u107 107),Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z5871 u127 127),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4113 u79 79),Z7451,(R (R Z436 u89 89) u105 105)⟩,⟨Z1224,(R Z4818 u78 78),Z1224,Z1224⟩,⟨(R u111 Z2021 111),(R Z5354 u107 107),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u124 (R u123 Z3087 123) 124),Z6823,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨Z654,(R Z4361 u91 91),Z7707,Z654⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z4920 u79 79) u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u124 Z2287 124),(R (R Z5508 u91 91) u127 127),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3455,Z6973,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,Z7154,(R u65 Z33 65)⟩,⟨Z935,(R Z4590 u107 107),Z935,Z935⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5041 u79 79) u127 127),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2584,(R (R Z5759 u106 106) u107 107),Z2584,Z2584⟩⟩,⟨⟨(R Z275 u78 78),(R Z3978 u78 78),Z7328,(R Z275 u78 78)⟩,⟨Z1117,(R (R (R Z4750 u78 78) u79 79) u127 127),Z1117,Z1117⟩,⟨Z1925,(R Z5192 u127 127),Z1925,Z1925⟩,⟨(R u53 Z2807 53),Z6736,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,Z4158,Z7484,Z493⟩,⟨Z1300,(R (R Z4849 u78 78) u106 106),Z1300,Z1300⟩,⟨Z2062,(R Z5396 u127 127),Z2062,Z2062⟩,⟨(R u64 Z3220 64),Z6869,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z670,Z4396,Z7771,Z670⟩,⟨(R u32 Z1516 32),(R (R Z4942 u79 79) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2351,(R Z5552 u107 107),Z2351,Z2351⟩,⟨Z3527,Z7037,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,Z7184,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4633,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z5084,Z1782,Z1782⟩,⟨(R Z2690 u60 60),(R (R Z5785 u106 106) u127 127),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4014 u78 78) u107 107),Z7366,(R Z332 u79 79)⟩,⟨Z1137,(R Z4772 u78 78),Z1137,Z1137⟩,⟨Z1961,Z5233,Z1961,Z1961⟩,⟨Z2869,Z6767,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z563 4),Z4230,Z7586,(R u4 Z563 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R Z4875 u78 78) u107 107) u127 127),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2082,(R (R Z5445 u91 91) u107 107),Z2082,Z2082⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z4474 u106 106),Z7828,Z722⟩,⟨(R u32 Z1556 32),(R Z4967 u79 79),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2367,(R (R Z5580 u115 115) u127 127),Z2367,Z2367⟩,⟨Z3569,Z7061,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,Z7228,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),Z4685,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),(R Z5114 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R Z5831 u115 115) u127 127),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4045 u78 78) u127 127),Z7419,(R u68 Z367 68)⟩,⟨Z1177,(R Z4791 u78 78),Z1177,Z1177⟩,⟨(R Z1998 u47 47),(R Z5297 u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2910 u128 128),Z6786,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z603,Z4297,Z7650,Z603⟩,⟨(R u124 Z1436 124),(R (R Z4896 u78 78) u115 115),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2162,(R Z5484 u91 91),Z2162,Z2162⟩,⟨Z3386,Z6926,Z3386,Z3386⟩⟩,⟨⟨Z780,(R Z4510 u127 127),Z780,Z780⟩,⟨Z1572,(R Z4998 u79 79),Z1572,Z1572⟩,⟨(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u127 127),(R Z5672 u107 107),(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u127 127),(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u127 127)⟩,⟨Z3615,Z7080,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,Z7128,(R u65 Z20 65)⟩,⟨Z888,(R Z4566 u106 106),Z888,Z888⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5027 u79 79) u107 107),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2493,(R Z5704 u127 127),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z218 65),Z3880,Z7295,(R u65 Z218 65)⟩,⟨Z1101,(R (R Z4733 u78 78) u79 79),Z1101,Z1101⟩,⟨(R u53 Z1891 53),Z5168,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),Z6585,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z453,(R (R Z4118 u79 79) u127 127),Z7456,Z453⟩,⟨(R Z1232 u96 96),(R Z4824 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2030,Z5359,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6830,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z658,Z4373,Z7734,Z658⟩,⟨(R u32 Z1503 32),(R Z4925 u79 79),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2318 u47 47),(R Z5527 u115 115),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3462,Z6992,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,Z7163,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z4605 u107 107),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1724,(R (R Z5046 u79 79) u127 127),Z1724,Z1724⟩,⟨Z2602,(R (R Z5763 u106 106) u115 115),Z2602,Z2602⟩⟩,⟨⟨Z281,(R Z3985 u78 78),Z7339,Z281⟩,⟨Z1121,(R Z4756 u78 78),Z1121,Z1121⟩,⟨Z1942,(R (R Z5212 u91 91) u106 106),Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z6740,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z517,Z4173,Z7503,Z517⟩,⟨Z1311,(R (R Z4858 u78 78) u127 127),Z1311,Z1311⟩,⟨Z2067,Z5406,Z2067,Z2067⟩,⟨(R u64 Z3272 64),Z6879,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z676,(R Z4401 u115 115),Z7782,Z676⟩,⟨Z1520,(R (R Z4947 u79 79) u115 115),Z1520,Z1520⟩,⟨Z2355,(R Z5561 u115 115),Z2355,Z2355⟩,⟨Z3533,Z7043,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,Z7192,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4650,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1790,(R Z5094 u91 91),Z1790,Z1790⟩,⟨(R u124 Z2709 124),(R Z5803 u107 107),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4025 u78 78),Z7384,(R u4 Z339 4)⟩,⟨Z1154,(R Z4777 u78 78),Z1154,Z1154⟩,⟨Z1966,Z5256,Z1966,Z1966⟩,⟨(R u64 Z2879 64),Z6771,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4252 u127 127),Z7600,(R u68 Z577 68)⟩,⟨Z1349,(R Z4879 u78 78),Z1349,Z1349⟩,⟨Z2140,(R (R Z5453 u91 91) u127 127),Z2140,Z2140⟩,⟨Z3352,Z6910,Z3352,Z3352⟩⟩,⟨⟨(R Z730 u47 47),Z4481,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1560 32),(R Z4973 u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2377,(R Z5653 u106 106),Z2377,Z2377⟩,⟨Z3575,Z7066,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,Z7239,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4692 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z5132,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z5839,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4049 u79 79),Z7428,(R u68 Z377 68)⟩,⟨Z1181,(R Z4795 u78 78),Z1181,Z1181⟩,⟨(R Z2003 u47 47),(R (R Z5317 u91 91) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),Z6791,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z615,(R Z4309 u127 127),Z7661,Z615⟩,⟨Z1470,(R (R Z4903 u78 78) u127 127),Z1470,Z1470⟩,⟨(R Z2213 u59 59),(R Z5490 u91 91),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3417,Z6936,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4518 u107 107),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R Z5006 u79 79),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,⟨(R u64 Z2466 64),(R Z5676 u107 107),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3632,Z7095,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7132,(R u65 Z25 65)⟩,⟨Z908,(R Z4574 u106 106),Z908,Z908⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5031 u79 79) u115 115),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5715 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z237,Z3884,Z7299,Z237⟩,⟨Z1105,(R (R Z4739 u78 78) u79 79),Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z5176,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z6722,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z462,Z4126,Z7463,Z462⟩,⟨(R u57 Z1242 57),(R (R Z4840 u78 78) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R Z5374 u106 106),Z2044,Z2044⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨Z662,(R Z4381 u106 106),Z7743,Z662⟩,⟨Z1507,(R Z4931 u79 79),Z1507,Z1507⟩,⟨(R u111 Z2323 111),(R Z5541 u127 127),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z7176,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z4616 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1738,(R (R Z5053 u79 79) u127 127),Z1738,Z1738⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z5769 u106 106) u115 115),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨Z302,(R (R Z3992 u78 78) u91 91),Z7349,Z302⟩,⟨Z1125,(R Z4762 u78 78),Z1125,Z1125⟩,⟨Z1948,(R Z5220 u91 91),Z1948,Z1948⟩,⟨(R u53 Z2821 53),Z6746,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,(R Z4186 u127 127),Z7527,Z546⟩,⟨Z1325,(R (R Z4862 u78 78) u106 106),Z1325,Z1325⟩,⟨Z2072,(R Z5417 u127 127),Z2072,Z2072⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6888,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z707,Z4408,Z7799,Z707⟩,⟨Z1544,(R (R Z4952 u79 79) u91 91),Z1544,Z1544⟩,⟨Z2359,Z5568,Z2359,Z2359⟩,⟨Z3539,Z7049,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,Z7196,(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),Z4660,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5101 u91 91) u127 127),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u53 Z2722 53),(R (R Z5813 u107 107) u127 127),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4033 u78 78),Z7400,(R u4 Z346 4)⟩,⟨Z1161,(R Z4782 u78 78),Z1161,Z1161⟩,⟨Z1971,(R Z5269 u106 106),Z1971,Z1971⟩,⟨Z2897,Z6775,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z586 68),Z4266,Z7638,(R u68 Z586 68)⟩,⟨(R Z1364 u59 59),(R Z4885 u78 78),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2151,(R (R Z5465 u91 91) u106 106),Z2151,Z2151⟩,⟨Z3359,Z6917,Z3359,Z3359⟩⟩,⟨⟨(R u32 Z761 32),Z4489,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1564,(R (R Z4978 u79 79) u127 127),Z1564,Z1564⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5663 u106 106) u107 107),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3589,Z7071,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,Z7248,(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R (R Z4705 u115 115) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z5149 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z5852 u127 127),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z387,(R Z4068 u79 79),Z7434,Z387⟩,⟨(R u32 Z1191 32),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,(R Z5330 u106 106),Z2010,Z2010⟩,⟨(R (R u57 Z2929 57) u59 59),Z6806,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨Z645,(R Z4322 u91 91),Z7678,Z645⟩,⟨Z1475,(R Z4907 u79 79),Z1475,Z1475⟩,⟨Z2243,(R Z5495 u91 91),Z2243,Z2243⟩,⟨Z3425,Z6940,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),(R Z4533 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1607 32),(R (R (R Z5012 u79 79) u106 106) u107 107),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u64 Z2470 64),(R Z5682 u115 115),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3642,Z7103,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3674,Z7112,(R u1 Z11 1)⟩,⟨Z864,(R Z4552 u127 127),Z864,Z864⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5017 u79 79) u106 106),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2481 111),Z5691,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3873,Z7260,(R u65 Z202 65)⟩,⟨Z1077,Z4716,Z1077,Z1077⟩,⟨(R u68 Z1863 68),(R Z5155 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R Z5864 u115 115),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4101 u79 79) u115 115),Z7447,(R u65 Z415 65)⟩,⟨Z1215,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1215,Z1215⟩,⟨Z2016,Z5338,Z2016,Z2016⟩,⟨(R u57 Z2955 57),Z6819,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4338 u91 91),Z7700,(R Z650 u78 78)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z4915 u79 79),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2267 u60 60),(R (R (R Z5502 u91 91) u115 115) u127 127),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3451,Z6967,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7141,(R u65 Z30 65)⟩,⟨Z916,(R (R Z4586 u106 106) u127 127),Z916,Z916⟩,⟨(R u65 Z1689 65),(R (R Z5037 u79 79) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z5752 u127 127),Z2581,Z2581⟩⟩,⟨⟨Z250,Z3907,Z7305,Z250⟩,⟨Z1114,(R (R (R Z4746 u78 78) u79 79) u115 115),Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R (R Z5186 u115 115) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z6733,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4150 u106 106),Z7475,(R Z490 u106 106)⟩,⟨Z1290,(R Z4845 u78 78),Z1290,Z1290⟩,⟨Z2058,(R (R Z5389 u107 107) u127 127),Z2058,Z2058⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z6852,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z667,Z4390,Z7759,Z667⟩,⟨(R u32 Z1513 32),(R Z4938 u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2348,(R Z5549 u106 106),Z2348,Z2348⟩,⟨Z3493,Z7012,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3746,Z7181,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4625,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1763 u106 106),Z5080,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R (R Z5781 u106 106) u115 115),Z2666,Z2666⟩⟩,⟨⟨(R Z328 u79 79),(R Z4002 u78 78),Z7360,(R Z328 u79 79)⟩,⟨Z1130,(R Z4768 u78 78),Z1130,Z1130⟩,⟨Z1954,Z5227,Z1954,Z1954⟩,⟨(R (R Z2857 u115 115) u127 127),Z6760,(R (R Z2857 u115 115) u127 127),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4214 u106 106),Z7580,(R u4 Z557 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z4869 u78 78) u107 107),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2079,(R (R Z5430 u91 91) u127 127),Z2079,Z2079⟩,⟨Z3327,Z6902,Z3327,Z3327⟩⟩,⟨⟨Z716,Z4469,Z7813,Z716⟩,⟨Z1553,(R (R Z4962 u79 79) u91 91),Z1553,Z1553⟩,⟨Z2364,(R Z5576 u127 127),Z2364,Z2364⟩,⟨Z3564,Z7058,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,Z7220,(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4673 u115 115),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z5110 u115 115),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z5824,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4042 u78 78),Z7411,(R u68 Z361 68)⟩,⟨Z1172,(R Z4788 u78 78),Z1172,Z1172⟩,⟨Z1976,(R (R Z5284 u107 107) u127 127),Z1976,Z1976⟩,⟨(R Z2907 u128 128),Z6783,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z595,Z4286,Z7646,Z595⟩,⟨(R u32 Z1406 32),(R Z4892 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2159,(R (R Z5477 u91 91) u107 107),Z2159,Z2159⟩,⟨Z3382,Z6923,Z3382,Z3382⟩⟩,⟨⟨(R u32 Z772 32),Z4505,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1569,(R Z4995 u79 79),Z1569,Z1569⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),(R Z5668 u106 106),(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨Z3596,Z7076,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,Z7120,(R u1 Z15 1)⟩,⟨Z879,(R Z4560 u106 106),Z879,Z879⟩,⟨(R u32 Z1617 32),(R (R Z5022 u79 79) u107 107),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2487 111),(R Z5700 u115 115),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,Z7279,(R u65 Z212 65)⟩,⟨Z1097,(R Z4730 u127 127),Z1097,Z1097⟩,⟨(R u53 Z1874 53),(R (R Z5164 u107 107) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),Z6453,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,(R Z4114 u79 79),Z7453,Z440⟩,⟨(R Z1229 u96 96),(R Z4819 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2022,Z5355,Z2022,Z2022⟩,⟨(R u124 (R u123 Z3088 123) 124),Z6825,(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨Z655,(R Z4362 u91 91),Z7708,Z655⟩,⟨Z1500,(R Z4921 u79 79),Z1500,Z1500⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z5522 u106 106),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3456,Z6978,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7158,(R u65 Z34 65)⟩,⟨Z938,(R Z4592 u107 107),Z938,Z938⟩,⟨Z1712,(R (R Z5042 u79 79) u115 115),Z1712,Z1712⟩,⟨Z2585,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2585,Z2585⟩⟩,⟨⟨(R Z276 u78 78),(R Z3980 u78 78),Z7333,(R Z276 u78 78)⟩,⟨Z1118,(R Z4751 u78 78),Z1118,Z1118⟩,⟨Z1935,Z5200,Z1935,Z1935⟩,⟨(R u53 Z2808 53),Z6737,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z512,Z4162,Z7490,Z512⟩,⟨Z1302,(R (R Z4854 u78 78) u115 115),Z1302,Z1302⟩,⟨Z2064,Z5399,Z2064,Z2064⟩,⟨(R (R Z3237 u47 47) u59 59),Z6870,(R (R Z3237 u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨Z671,Z4397,Z7772,Z671⟩,⟨Z1517,(R Z4944 u79 79),Z1517,Z1517⟩,⟨Z2352,(R Z5557 u107 107),Z2352,Z2352⟩,⟨Z3528,Z7038,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,Z7189,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4634,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,Z5086,Z1787,Z1787⟩,⟨(R Z2691 u60 60),(R (R Z5788 u106 106) u127 127),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4017 u78 78),Z7373,(R Z333 u79 79)⟩,⟨Z1146,(R (R Z4774 u78 78) u106 106),Z1146,Z1146⟩,⟨Z1963,(R Z5234 u127 127),Z1963,Z1963⟩,⟨(R u64 Z2876 64),Z6768,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4238,Z7593,(R u4 Z564 4)⟩,⟨Z1344,(R Z4876 u78 78),Z1344,Z1344⟩,⟨(R u57 Z2086 57),(R Z5448 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,Z6907,Z3339,Z3339⟩⟩,⟨⟨Z726,(R Z4476 u106 106),Z7833,Z726⟩,⟨(R u32 Z1557 32),(R (R Z4969 u79 79) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2368,Z5582,Z2368,Z2368⟩,⟨Z3570,Z7062,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7229,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),Z4686,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R Z5128 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z5833,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4046 u78 78) u127 127),Z7423,(R u68 Z371 68)⟩,⟨Z1178,(R Z4792 u78 78),Z1178,Z1178⟩,⟨Z2000,Z5308,Z2000,Z2000⟩,⟨(R Z2911 u128 128),Z6787,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z606,Z4298,Z7652,Z606⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4897 u78 78) u115 115) u127 127),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2198,(R Z5486 u91 91),Z2198,Z2198⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4511 u127 127),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1573,(R Z5000 u79 79),Z1573,Z1573⟩,⟨(R (R u111 (R (R Z2453 u79 79) u107 107) 111) u127 127),(R Z5673 u107 107),(R (R u111 (R (R Z2453 u79 79) u107 107) 111) u127 127),(R (R u111 (R (R Z2453 u79 79) u107 107) 111) u127 127)⟩,⟨Z3618,Z7085,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7129,(R u65 Z21 65)⟩,⟨Z894,(R (R Z4569 u106 106) u115 115),Z894,Z894⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R (R Z5028 u79 79) u107 107) u127 127),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2495,(R Z5707 u127 127),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z219 65),Z3881,Z7296,(R u65 Z219 65)⟩,⟨Z1102,(R (R Z4735 u78 78) u79 79),Z1102,Z1102⟩,⟨(R u117 Z1900 117),(R Z5171 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),Z6713,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z456,(R (R Z4119 u79 79) u127 127),Z7457,Z456⟩,⟨(R Z1233 u96 96),(R (R Z4825 u78 78) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2032,Z5361,Z2032,Z2032⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6835,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z659,Z4374,Z7735,Z659⟩,⟨(R u32 Z1504 32),(R (R Z4927 u79 79) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2319 u47 47),Z5528,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3465,Z6995,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,Z7168,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z4608 u107 107),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1729,(R (R Z5049 u79 79) u115 115),Z1729,Z1729⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z5764 u106 106),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨Z289,(R Z3986 u78 78),Z7341,Z289⟩,⟨Z1122,(R (R Z4758 u78 78) u106 106),Z1122,Z1122⟩,⟨Z1945,(R Z5215 u91 91),Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z6742,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4174,Z7504,(R (R Z540 u79 79) u91 91)⟩,⟨Z1312,(R (R (R Z4859 u78 78) u106 106) u107 107),Z1312,Z1312⟩,⟨Z2068,(R Z5407 u127 127),Z2068,Z2068⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6884,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨Z677,(R Z4403 u115 115),Z7783,Z677⟩,⟨Z1531,(R Z4948 u79 79),Z1531,Z1531⟩,⟨Z2356,Z5562,Z2356,Z2356⟩,⟨Z3534,Z7044,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3783,Z7193,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4652,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1813 u107 107),(R Z5095 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u124 Z2710 124),(R Z5805 u107 107),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4026 u78 78),Z7386,(R u4 Z340 4)⟩,⟨Z1157,(R Z4778 u78 78),Z1157,Z1157⟩,⟨Z1968,(R Z5257 u127 127),Z1968,Z1968⟩,⟨Z2891,Z6772,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z580 68),Z4257,Z7601,(R u68 Z580 68)⟩,⟨Z1355,(R Z4881 u78 78),Z1355,Z1355⟩,⟨Z2141,(R Z5460 u91 91),Z2141,Z2141⟩,⟨Z3353,Z6911,Z3353,Z3353⟩⟩,⟨⟨(R Z731 u47 47),Z4482,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u32 Z1561 32),(R (R Z4974 u79 79) u115 115),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2382,(R Z5654 u107 107),Z2382,Z2382⟩,⟨Z3577,Z7068,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,Z7242,(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z4693 u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),Z5134,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z5842 u127 127),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4052 u79 79),Z7429,(R u68 Z378 68)⟩,⟨Z1182,(R Z4797 u78 78),Z1182,Z1182⟩,⟨(R u111 Z2005 111),(R Z5319 u91 91),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2926 57),Z6794,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z620,(R Z4310 u127 127),Z7663,Z620⟩,⟨Z1471,(R Z4904 u79 79),Z1471,Z1471⟩,⟨(R (R Z2214 u47 47) u59 59),(R Z5492 u91 91),(R (R Z2214 u47 47) u59 59),(R (R Z2214 u47 47) u59 59)⟩,⟨Z3420,Z6937,Z3420,Z3420⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4520 u107 107),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5008 u79 79),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2467,(R Z5678 u107 107),Z2467,Z2467⟩,⟨Z3633,Z7097,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7133,(R u65 Z26 65)⟩,⟨Z911,(R Z4581 u106 106),Z911,Z911⟩,⟨(R u32 Z1627 32),(R Z5032 u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5723 u107 107),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z242,Z3885,Z7300,Z242⟩,⟨Z1107,(R (R (R Z4741 u78 78) u79 79) u106 106),Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R Z5177 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),Z6724,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z464,(R Z4130 u91 91),Z7464,Z464⟩,⟨(R u57 Z1244 57),(R Z4841 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,(R Z5375 u106 106),Z2052,Z2052⟩,⟨Z3183,Z6843,Z3183,Z3183⟩⟩,⟨⟨Z663,(R Z4382 u106 106),Z7744,Z663⟩,⟨Z1508,(R (R Z4932 u79 79) u115 115),Z1508,Z1508⟩,⟨(R u111 Z2325 111),(R Z5543 u106 106),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3471,Z7004,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,Z7177,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4617 u107 107) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1744,(R (R Z5056 u79 79) u127 127),Z1744,Z1744⟩,⟨Z2623,(R Z5770 u106 106),Z2623,Z2623⟩⟩,⟨⟨Z303,(R Z3993 u78 78),Z7353,Z303⟩,⟨Z1126,(R (R Z4763 u78 78) u115 115),Z1126,Z1126⟩,⟨Z1949,(R (R Z5221 u91 91) u127 127),Z1949,Z1949⟩,⟨(R u53 Z2822 53),Z6748,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4188 u127 127),Z7535,(R u4 Z548 4)⟩,⟨Z1326,(R (R (R Z4863 u78 78) u106 106) u115 115),Z1326,Z1326⟩,⟨Z2073,(R Z5423 u91 91),Z2073,Z2073⟩,⟨(R u64 (R u32 Z3284 32) 64),Z6889,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨Z708,Z4414,Z7803,Z708⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4954 u79 79) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2360,Z5570,Z2360,Z2360⟩,⟨Z3540,Z7053,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,Z7197,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z4666,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5105 u106 106),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u53 Z2724 53),(R (R Z5816 u107 107) u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4034 u78 78),Z7401,(R u4 Z347 4)⟩,⟨Z1163,(R (R Z4783 u78 78) u127 127),Z1163,Z1163⟩,⟨Z1972,(R Z5270 u106 106),Z1972,Z1972⟩,⟨Z2898,Z6777,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z587 68),(R Z4273 u106 106),Z7639,(R u68 Z587 68)⟩,⟨(R Z1367 u59 59),(R Z4887 u78 78),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2152,(R (R Z5469 u91 91) u106 106),Z2152,Z2152⟩,⟨Z3373,Z6919,Z3373,Z3373⟩⟩,⟨⟨Z762,Z4490,Z762,Z762⟩,⟨Z1565,(R Z4991 u79 79),Z1565,Z1565⟩,⟨(R Z2398 u78 78),(R Z5664 u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3591,Z7072,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3854,Z7251,(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R Z4706 u115 115) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R Z5150 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R Z5853 u115 115),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R Z4076 u79 79),Z7435,(R u1 Z389 1)⟩,⟨(R u32 Z1197 32),(R (R Z4805 u78 78) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2011 111),Z5332,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2951 57),Z6809,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4330 u91 91) u106 106),Z7683,(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,(R Z4909 u79 79),Z1476,Z1476⟩,⟨Z2244,(R Z5497 u91 91),Z2244,Z2244⟩,⟨Z3427,Z6942,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),Z4545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),(R (R Z5013 u79 79) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2471 64),Z5683,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3645,Z7107,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,Z7114,(R u1 Z12 1)⟩,⟨Z869,(R (R Z4556 u106 106) u107 107),Z869,Z869⟩,⟨(R u32 Z1614 32),(R (R Z5019 u79 79) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2482 111),(R Z5692 u127 127),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3874,Z7261,(R u65 Z206 65)⟩,⟨Z1082,(R Z4718 u127 127),Z1082,Z1082⟩,⟨(R u68 Z1864 68),(R (R Z5156 u106 106) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R (R Z5865 u115 115) u127 127),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4103 u79 79) u115 115),Z7448,(R u65 Z418 65)⟩,⟨Z1218,(R Z4814 u78 78),Z1218,Z1218⟩,⟨(R u111 Z2018 111),(R Z5339 u127 127),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2956 57),Z6820,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4342 u91 91),Z7701,(R Z651 u79 79)⟩,⟨(R Z1497 u125 125),(R Z4917 u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2268 u60 60),(R Z5504 u91 91),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3452,Z6971,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7146,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4587 u106 106) u127 127),Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5038 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R (R Z5753 u106 106) u107 107),Z2582,Z2582⟩⟩,⟨⟨Z251,(R (R Z3976 u78 78) u79 79),Z7316,Z251⟩,⟨Z1115,(R (R Z4747 u78 78) u79 79),Z1115,Z1115⟩,⟨Z1919,Z5188,Z1919,Z1919⟩,⟨Z2805,Z6734,Z2805,Z2805⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4154 u107 107),Z7477,(R (R Z491 u78 78) u106 106)⟩,⟨Z1296,(R Z4847 u78 78),Z1296,Z1296⟩,⟨Z2059,(R Z5392 u115 115),Z2059,Z2059⟩,⟨(R (R Z3208 u125 125) u128 128),Z6859,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z668,Z4392,Z7764,Z668⟩,⟨(R u32 Z1514 32),(R Z4940 u79 79),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2349,(R (R Z5550 u106 106) u127 127),Z2349,Z2349⟩,⟨Z3501,Z7018,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7182,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4626,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1764 u106 106),Z5082,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,(R (R (R Z5782 u106 106) u115 115) u127 127),Z2667,Z2667⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4009 u78 78) u106 106),Z7364,(R Z329 u79 79)⟩,⟨Z1134,(R (R Z4769 u78 78) u91 91),Z1134,Z1134⟩,⟨Z1957,Z5228,Z1957,Z1957⟩,⟨Z2859,Z6764,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z4222,Z7582,(R u4 Z560 4)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z4872 u78 78) u107 107),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2080,(R Z5443 u91 91),Z2080,Z2080⟩,⟨Z3331,Z6904,Z3331,Z3331⟩⟩,⟨⟨Z717,Z4470,Z7819,Z717⟩,⟨(R u32 Z1554 32),(R (R Z4964 u79 79) u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2365,(R Z5577 u115 115),Z2365,Z2365⟩,⟨Z3566,Z7059,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,Z7221,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),Z4677,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z5111,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z5827 u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4043 u78 78),Z7414,(R u68 Z365 68)⟩,⟨Z1175,(R (R Z4789 u78 78) u106 106),Z1175,Z1175⟩,⟨Z1977,Z5294,Z1977,Z1977⟩,⟨Z2908,Z6784,Z2908,Z2908⟩⟩,⟨⟨Z599,Z4290,Z7647,Z599⟩,⟨(R Z1418 u60 60),(R (R Z4893 u78 78) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2160,(R (R Z5479 u91 91) u107 107),Z2160,Z2160⟩,⟨Z3384,Z6924,Z3384,Z3384⟩⟩,⟨⟨Z773,Z4506,Z773,Z773⟩,⟨Z1570,(R Z4996 u79 79),Z1570,Z1570⟩,⟨(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u127 127),(R Z5670 u106 106),(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u127 127),(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u127 127)⟩,⟨Z3613,Z7077,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,Z7123,(R u1 Z16 1)⟩,⟨Z882,(R Z4562 u106 106),Z882,Z882⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5023 u79 79) u107 107),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u111 Z2489 111),(R (R Z5701 u115 115) u127 127),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,Z7288,(R u65 Z213 65)⟩,⟨Z1098,(R Z4731 u127 127),Z1098,Z1098⟩,⟨(R u53 Z1879 53),Z5166,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6455,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z446,(R Z4116 u79 79),Z7454,Z446⟩,⟨(R Z1230 u96 96),(R (R Z4821 u78 78) u115 115),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2023 111),Z5356,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u124 Z3098 124),Z6827,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z656,(R Z4364 u91 91),Z7723,Z656⟩,⟨(R u32 Z1501 32),(R (R Z4922 u79 79) u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2295,(R Z5523 u107 107),Z2295,Z2295⟩,⟨Z3458,Z6982,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z7159,Z35⟩,⟨(R Z964 u91 91),(R Z4594 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1717,(R Z5043 u79 79),Z1717,Z1717⟩,⟨Z2598,(R Z5761 u106 106),Z2598,Z2598⟩⟩,⟨⟨(R Z279 u78 78),(R Z3982 u78 78),Z7334,(R Z279 u78 78)⟩,⟨Z1119,(R Z4752 u78 78),Z1119,Z1119⟩,⟨Z1937,(R Z5207 u127 127),Z1937,Z1937⟩,⟨(R u53 Z2809 53),Z6738,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z514,Z4166,Z7492,Z514⟩,⟨Z1305,(R Z4855 u78 78),Z1305,Z1305⟩,⟨Z2065,Z5401,Z2065,Z2065⟩,⟨(R u64 Z3266 64),Z6872,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z672,Z4398,Z7777,Z672⟩,⟨Z1518,(R Z4945 u79 79),Z1518,Z1518⟩,⟨Z2353,(R (R Z5558 u107 107) u127 127),Z2353,Z2353⟩,⟨Z3530,Z7041,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,Z7190,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4646 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,(R Z5087 u127 127),Z1788,Z1788⟩,⟨(R Z2692 u60 60),(R Z5792 u107 107),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z334,(R Z4018 u78 78),Z7379,Z334⟩,⟨Z1151,(R (R Z4775 u78 78) u107 107),Z1151,Z1151⟩,⟨Z1964,(R Z5248 u106 106),Z1964,Z1964⟩,⟨(R u64 Z2877 64),Z6769,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4246,Z7597,(R u4 Z566 4)⟩,⟨Z1346,(R Z4877 u78 78),Z1346,Z1346⟩,⟨(R u57 Z2089 57),(R Z5450 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z6908,Z3341,Z3341⟩⟩,⟨⟨(R Z728 u47 47),(R Z4477 u107 107),Z7835,(R Z728 u47 47)⟩,⟨(R u32 Z1558 32),(R Z4971 u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2370,(R Z5583 u127 127),Z2370,Z2370⟩,⟨Z3572,Z7063,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,Z7234,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R Z4689 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R Z5129 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z5834 u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4047 u78 78) u127 127),Z7424,(R u68 Z372 68)⟩,⟨Z1179,(R Z4793 u78 78),Z1179,Z1179⟩,⟨(R Z2001 u47 47),(R Z5309 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2916 57),Z6788,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z608,Z4306,Z7655,Z608⟩,⟨Z1447,(R Z4899 u78 78),Z1447,Z1447⟩,⟨(R (R Z2210 u47 47) u59 59),(R (R Z5487 u91 91) u127 127),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨Z3413,Z6934,Z3413,Z3413⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4512 u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5001 u79 79) u127 127),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2454,(R Z5674 u107 107),Z2454,Z2454⟩,⟨Z3619,Z7087,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7130,(R u65 Z22 65)⟩,⟨Z895,(R (R Z4570 u106 106) u115 115),Z895,Z895⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5029 u79 79),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2498,(R Z5710 u106 106),Z2498,Z2498⟩⟩,⟨⟨Z225,Z3882,Z7297,Z225⟩,⟨Z1103,(R (R (R Z4736 u78 78) u79 79) u91 91),Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z5172,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),Z6715,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z459,(R (R Z4120 u79 79) u127 127),Z7459,Z459⟩,⟨(R Z1234 u96 96),(R Z4838 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2033,(R Z5362 u127 127),Z2033,Z2033⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6839,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z660,Z4376,Z7736,Z660⟩,⟨Z1505,(R Z4929 u79 79),Z1505,Z1505⟩,⟨Z2320,(R Z5531 u127 127),Z2320,Z2320⟩,⟨Z3467,Z6997,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,Z7173,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z4613 u107 107),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1734,(R (R (R Z5050 u79 79) u115 115) u127 127),Z1734,Z1734⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z5766 u106 106),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨Z290,(R Z3988 u78 78),Z7343,Z290⟩,⟨Z1123,(R Z4760 u78 78),Z1123,Z1123⟩,⟨Z1946,(R Z5216 u91 91),Z1946,Z1946⟩,⟨(R u53 Z2819 53),Z6743,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z4182,Z7508,(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1313,(R (R Z4860 u78 78) u106 106),Z1313,Z1313⟩,⟨Z2070,Z5413,Z2070,Z2070⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6885,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z678,Z4405,Z7787,Z678⟩,⟨Z1533,(R Z4950 u79 79),Z1533,Z1533⟩,⟨Z2357,(R Z5565 u127 127),Z2357,Z2357⟩,⟨Z3536,Z7047,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,Z7194,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z4653 u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1814 u115 115),(R Z5098 u91 91),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2715 u115 115),(R (R Z5806 u107 107) u127 127),(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4029 u78 78) u115 115),Z7388,(R u4 Z341 4)⟩,⟨Z1158,(R (R Z4779 u78 78) u115 115),Z1158,Z1158⟩,⟨Z1969,(R Z5258 u106 106),Z1969,Z1969⟩,⟨Z2892,Z6773,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z581 68),Z4258,Z7633,(R u68 Z581 68)⟩,⟨Z1358,(R (R Z4882 u78 78) u127 127),Z1358,Z1358⟩,⟨Z2147,(R Z5462 u91 91),Z2147,Z2147⟩,⟨Z3355,Z6913,Z3355,Z3355⟩⟩,⟨⟨Z758,Z4486,Z758,Z758⟩,⟨(R u32 Z1562 32),(R Z4975 u79 79),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2388,Z5661,Z2388,Z2388⟩,⟨Z3579,Z7069,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3839,Z7243,(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4701 u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),(R Z5137 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z5848,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4056 u79 79),Z7430,(R u68 Z379 68)⟩,⟨(R u32 Z1184 32),(R (R Z4798 u78 78) u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2007,(R Z5325 u91 91),Z2007,Z2007⟩,⟨(R u57 Z2927 57),Z6795,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z621,(R Z4311 u127 127),Z7669,Z621⟩,⟨Z1472,(R Z4905 u79 79),Z1472,Z1472⟩,⟨(R (R Z2215 u47 47) u59 59),(R (R Z5493 u91 91) u127 127),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨Z3422,Z6938,Z3422,Z3422⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4526,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R Z5010 u79 79),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩,⟨(R u64 Z2468 64),(R (R Z5679 u107 107) u127 127),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3637,Z7098,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,Z7135,(R u65 Z27 65)⟩,⟨Z913,(R Z4582 u106 106),Z913,Z913⟩,⟨(R u1 Z1663 1),(R Z5034 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z5737 u127 127),Z2560,Z2560⟩⟩,⟨⟨Z243,Z3886,Z7301,Z243⟩,⟨Z1108,(R (R Z4743 u78 78) u79 79),Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z5179,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),Z6725,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z469,Z4141,Z7468,Z469⟩,⟨(R u57 Z1248 57),(R Z4842 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,(R Z5380 u106 106),Z2053,Z2053⟩,⟨Z3204,Z6844,Z3204,Z3204⟩⟩,⟨⟨Z664,(R Z4384 u106 106),Z7750,Z664⟩,⟨Z1510,(R Z4933 u79 79),Z1510,Z1510⟩,⟨Z2330,(R Z5544 u106 106),Z2330,Z2330⟩,⟨Z3472,Z7005,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z7178,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4618 u107 107) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),(R Z5063 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2634 u59 59),(R Z5772 u106 106),(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨Z304,(R Z3994 u78 78),Z7356,Z304⟩,⟨Z1127,(R Z4764 u78 78),Z1127,Z1127⟩,⟨Z1950,Z5223,Z1950,Z1950⟩,⟨(R u117 Z2835 117),Z6749,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4190,Z7568,(R u4 Z551 4)⟩,⟨Z1328,(R (R Z4864 u78 78) u106 106),Z1328,Z1328⟩,⟨Z2076,(R Z5424 u91 91),Z2076,Z2076⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6892,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨Z710,Z4416,Z7804,Z710⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z4956 u79 79) u91 91) u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2361,(R Z5571 u127 127),Z2361,Z2361⟩,⟨Z3550,Z7055,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,Z7198,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z4668,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5107,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z5819,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4035 u78 78),Z7402,(R u4 Z351 4)⟩,⟨Z1164,(R (R Z4784 u78 78) u91 91),Z1164,Z1164⟩,⟨Z1973,(R Z5275 u106 106),Z1973,Z1973⟩,⟨Z2901,Z6780,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),(R Z4274 u106 106),Z7643,(R u68 Z589 68)⟩,⟨Z1394,(R (R Z4888 u78 78) u127 127),Z1394,Z1394⟩,⟨Z2154,(R (R Z5471 u91 91) u106 106),Z2154,Z2154⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R u32 Z764 32),(R Z4493 u115 115),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1566,(R (R Z4992 u79 79) u106 106),Z1566,Z1566⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5665 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3593,Z7073,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3861,Z7253,(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R (R Z4708 u115 115) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R Z5151 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z5855 u115 115),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4084 u79 79) u106 106),Z7439,(R u1 Z392 1)⟩,⟨Z1205,(R (R Z4806 u78 78) u91 91),Z1205,Z1205⟩,⟨(R u111 Z2012 111),Z5333,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2952 57),Z6810,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4332 u91 91) u106 106),Z7688,(R (R Z647 u78 78) u79 79)⟩,⟨Z1481,(R (R Z4911 u79 79) u106 106),Z1481,Z1481⟩,⟨Z2246,(R (R Z5498 u91 91) u127 127),Z2246,Z2246⟩,⟨Z3430,Z6944,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1610 32) 64),(R (R Z5014 u79 79) u106 106),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2472,Z5685,Z2472,Z2472⟩,⟨Z3647,Z7108,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30801 ok30801)
