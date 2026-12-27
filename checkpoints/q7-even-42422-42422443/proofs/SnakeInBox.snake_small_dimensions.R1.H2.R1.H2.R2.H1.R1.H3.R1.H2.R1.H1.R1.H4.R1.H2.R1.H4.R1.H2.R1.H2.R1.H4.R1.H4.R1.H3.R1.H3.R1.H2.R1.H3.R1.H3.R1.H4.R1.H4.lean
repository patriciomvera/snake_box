import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s27298 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 9150548926545760272430) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 124804905271322) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 8560118000500578123808) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 1116987274514333740) (lf 1646737) (lf 1646737)) (node (lf 1062944631225090188) (lf 8855401027962940342330) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 124809065988156) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 936853181466918972) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 139646903238734) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 9372062999808240975958) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510305367) (lf 7010438366023221690382) (lf 6510305367) (lf 6510305367)) (lf 9445854497302812229816)) (node (node (lf 10805747853) (lf 6862999537914772619308) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705583) (lf 1022425976460066828) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 1153029266679037972) (lf 131407277777095) (lf 131407277777095)) (lf 3178773))) (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 9298276001523035996206) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 140752723378208) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 1116988374160179246) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904807) (lf 9371972912422530613306) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973401623) (lf 140752723689542) (lf 5973401623) (lf 5973401623)) (node (lf 8389599349) (lf 1153035866567475262) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086067363844) (lf 1135026961791287386) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12013854871) (lf 9298239996915272777818) (lf 12013854871) (lf 12013854871)) (node (lf 8523538511) (lf 1153009475066789902) (lf 8523538511) (lf 8523538511)) (lf 14020088513050138345532)) (node (node (lf 516129) (lf 9297996777246626889772) (lf 516129) (lf 516129)) (node (lf 17248542881) (lf 1022424877082640398) (lf 17248542881) (lf 17248542881)) (node (lf 66527500754985) (lf 1153012774138593302) (lf 66527500754985) (lf 66527500754985)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1144013269854961716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465227) (lf 124805710315558) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 1153022670682914852) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 1116991672560844852) (lf 3154255887) (lf 3154255887)) (node (lf 11879702701) (lf 1026940568519524430) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 1152999579327774732) (lf 66526963769431) (lf 66526963769431)) (lf 8121147495)) (node (node (lf 1253401) (lf 1035953267681312868) (lf 1253401) (lf 1253401)) (node (lf 1405189058262794264) (lf 9298276029010826690656) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 141302345441489) (lf 936826793993306126) (lf 141302345441489) (lf 141302345441489)) (lf 17249067261)) (node (node (lf 15100813465) (lf 9371927868729675431980) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 1022421578950361108) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 1153030366324899862) (lf 136904835899593) (lf 136904835899593)) (lf 3424565))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 33538124898341) (lf 8855464075059188760628) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206729) (lf 124806381666352) (lf 15101206729) (lf 15101206729)) (node (lf 141303419117745) (lf 8560118009296671146032) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1135043453861691470) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 1153025967607234572) (lf 16711950553) (lf 16711950553)) (lf 66527500640313)) (node (node (lf 12416393365) (lf 1144046255204073479) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 9372081023002843512934) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 7674566191972782178324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 8264952088618760306734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1022425977131155478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 1153035864151556122) (lf 1958125) (lf 1958125)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 9371927869829187059758) (lf 11745435815) (lf 11745435815)) (node (lf 14564270279) (lf 1022408385615937568) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 972865486348320800) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379454317793767374980) (lf 1144008871808172039) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 8486484160886587736122) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449541) (lf 17181925436) (lf 16443449541) (lf 16443449541)) (node (lf 2056439) (lf 140750642249788) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 1008923973201428566) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 8855446081551400173658) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510272591) (lf 5903651735997144842254) (lf 6510272591) (lf 6510272591)) (lf 1024123)) (node (node (lf 10738679948) (lf 8264952087519248678956) (lf 10738679948) (lf 10738679948)) (node (lf 12819325103) (lf 1044959917515800588) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 7969687076654419230742) (lf 131407143297191) (lf 131407143297191)) (lf 3293461))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 7896044232040197341236) (lf 7046832169) (lf 7046832169)) (node (lf 14027415693) (lf 1022418281489170468) (lf 14027415693) (lf 14027415693)) (node (lf 7584210991) (lf 1153040262600785952) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 837768495663366196) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959783715651750) (lf 9298276008120105762874) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415303) (lf 1044959922079203408) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 1153049060707205182) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220755) (lf 1035951068658057312) (lf 1220755) (lf 1220755)) (node (lf 16577257623) (lf 9372081016405773746266) (lf 16577257623) (lf 16577257623)) (node (lf 1843297) (lf 792711603769704462) (lf 1843297) (lf 1843297)) (lf 140754468946164)) (node (node (lf 4228079631) (lf 1116987273641574444) (lf 4228079631) (lf 4228079631)) (node (lf 17248428193) (lf 124804099964942) (lf 17248428193) (lf 17248428193)) (node (lf 66528037642281) (lf 1153022669743390742) (lf 66528037642281) (lf 66528037642281)) (lf 3227943))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 8265123228703135580212) (lf 3959808043) (lf 3959808043)) (node (lf 5302181903) (lf 1022435873809694758) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510795824) (lf 1153025969217847332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 96216999387275) (lf 1144013270325116980) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 1144034160575987790) (lf 16174686383) (lf 16174686383)) (node (lf 12691900403601495359512) (lf 1153003977374351372) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 7986798679)) (node (node (lf 5972893719) (lf 1117018059967332359) (lf 5972893719) (lf 5972893719)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 123709555343520) (lf 1153040261392826382) (lf 123709555343520) (lf 123709555343520)) (lf 17249067249)) (node (node (lf 15100813457) (lf 9150593961442522431532) (lf 15100813457) (lf 15100813457)) (node (lf 13490495683) (lf 1022435872601735188) (lf 13490495683) (lf 13490495683)) (node (lf 9150666052579048063176) (lf 1153049058022850582) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227961))) (node (node (node (lf 79791760605869320014184452) (lf 810742494416699397) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 9150620987438333214772) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353737) (lf 124806918275128) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 891809487940714544) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9731956877) (lf 117656804573262) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 8855419057754612645974) (lf 1466515) (lf 1466515)) (node (lf 136904298930329) (lf 5534689832924518449166) (lf 136904298930329) (lf 136904298930329)) (lf 136905775456473)) (node (node (lf 14564139161) (lf 1144050653720461432) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 9372081032898448162936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644037) (lf 7010501419716539875348) (lf 134705812644037) (lf 134705812644037)) (lf 3293449)) (node (node (lf 125905692565667) (lf 9371756733043346669614) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 1044959918186889238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 7674584212968361459744) (lf 1941675) (lf 1941675)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 9298167915131978907694) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 124805307662368) (lf 15638012101) (lf 15638012101)) (node (lf 1974509) (lf 7674701306558673305632) (lf 1974509) (lf 1974509))) (node (node (lf 1812062219) (lf 837765197128482862) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 9371927876426256826426) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154915823812) (lf 1022435875420307518) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056419) (lf 140751447654460) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1144031962022789206) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 8486529214475047567450) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794703) (lf 6125039686479826386958) (lf 794703) (lf 794703)) (lf 2072827)) (node (node (lf 2214813711) (lf 9297969755648862617644) (lf 2214813711) (lf 2214813711)) (node (lf 17114325167) (lf 1022401787338113038) (lf 17114325167) (lf 17114325167)) (node (lf 8781695141208057757862) (lf 720658407778156566) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 9297996781644673400884) (lf 12416524455) (lf 12416524455)) (node (lf 15906513037) (lf 1022425978070679588) (lf 15906513037) (lf 15906513037)) (node (lf 8523735087) (lf 1153012775078117412) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988683) (lf 981883683739484212) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 1008923970718318670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 1044959922616074328) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040053) (lf 1153049061915164752) (lf 2040053) (lf 2040053))) (node (node (lf 12147957909) (lf 1117015861816655968) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675349635222) (lf 9298185957018279116896) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288977) (lf 140747018305550) (lf 6510288977) (lf 6510288977)) (lf 14093884496544902529086)) (node (node (lf 188431) (lf 9150548925446248644652) (lf 188431) (lf 188431)) (node (lf 140750240481440) (lf 1022399588717477908) (lf 140750240481440) (lf 140750240481440)) (node (lf 136904835916005) (lf 936831191234347030) (lf 136904835916005) (lf 136904835916005)) (lf 3457325))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 9371927873127721943092) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434513) (lf 140754334040102) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363505) (lf 1153018272770555942) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95667109314694) (lf 981886982408585274) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030833297) (lf 1144037459110920270) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384969) (lf 1153011673955860492) (lf 14564384969) (lf 14564384969)) (lf 2040055)) (node (node (lf 3825475609) (lf 1080990361923141639) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 9372026978707803340900) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 6789077440436839301140) (lf 827491) (lf 827491)) (lf 17249018097)) (node (node (lf 11476967587) (lf 9371972904725949218860) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 1022401787874983958) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052579047833768) (lf 1153009475872096282) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359035))) (node (node (node (lf 1384583) (lf 837764097616855084) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 9372062981116543303732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761491) (lf 1022435875017654328) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 1044931877553012784) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 123154362794062) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 9150593984532266614870) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278171) (lf 8559955861018387841038) (lf 51133398278171) (lf 51133398278171)) (lf 136905641238745)) (node (node (lf 14698111123) (lf 1144052852743716988) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 1022401787203895308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229092) (lf 1153018271562596372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244301)) (node (node (lf 125906229469349) (lf 9371783754641110941742) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1022407285701640218) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 6789194540624220913696) (lf 1958059) (lf 1958059)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 9150620984139798331438) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022431475360464928) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 7674728328156437577760) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403045515) (lf 1026916381478387758) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 9150593969139103825978) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154513055892) (lf 1022431477910601798) (lf 134154513055892) (lf 134154513055892)) (node (lf 1859763) (lf 140753058463804) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1035947770123173978) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 8855473103149164445786) (lf 12819308695) (lf 12819308695)) (node (lf 745559) (lf 7010483402019495477262) (lf 745559) (lf 745559)) (lf 2072701)) (node (node (lf 4228128791) (lf 8043618180232095678508) (lf 4228128791) (lf 4228128791)) (node (lf 12819308705) (lf 1022413881966198798) (lf 12819308705) (lf 12819308705)) (node (lf 66527500755045) (lf 1153009475603660822) (lf 66527500755045) (lf 66527500755045)) (lf 3326241))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1026919677798498356) (lf 15637749925) (lf 15637749925)) (node (lf 1062963874826322060) (lf 1044959919126413348) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175194287) (lf 8560081973902582349860) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 1026919677798285319) (lf 1187981) (lf 1187981)) (node (lf 62125695688721) (lf 1117010363385823310) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076770979996205891734) (lf 17181728860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007269)) (node (node (lf 118207768879251) (lf 1144037459580928096) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119913) (lf 9371981940512506298464) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555800609) (lf 1153025967741452302) (lf 53332555800609) (lf 53332555800609)) (lf 9445881521099734106302)) (node (node (lf 6509830169) (lf 8412697176895033917484) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 1022408384810631188) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 140747555176470) (lf 132506789404841) (lf 132506789404841)) (lf 3244337))) (node (node (node (lf 335879) (lf 3539325) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 9150593965840568942644) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226540187664) (lf 1022421580829409328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057660081) (lf 1153030367398641702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473615) (lf 1035930177937129530) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1144040757645852750) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1153018271025725452) (lf 136904298930391) (lf 136904298930391)) (lf 16577781975)) (node (node (lf 10805780631) (lf 1144040758250029158) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 9298240003512342544486) (lf 16711622825) (lf 16711622825)) (node (lf 1859779) (lf 6051252713483388846100) (lf 1859779) (lf 1859779)) (lf 3162371)) (node (node (lf 1351717) (lf 9372026947921477763116) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1022413882503069718) (lf 56630151028807) (lf 56630151028807)) (node (lf 892971) (lf 855768595756974106) (lf 892971) (lf 892971)) (lf 3506491))) (node (node (node (lf 1384581) (lf 1008900883591462956) (lf 1384581) (lf 1384581)) (node (lf 792728653582860428) (lf 1035930175722340410) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 124807320944700) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1044936275599523896) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 136348368306254) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 9150621006130030886998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 137453651968154) (lf 6124994650483552600078) (lf 137453651968154) (lf 137453651968154)) (lf 141303956054201)) (node (node (lf 981886983751221386) (lf 8264925065921484406828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 1022413881831981068) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 855765297222090772) (lf 1892455) (lf 1892455)) (lf 3162383)) (node (node (lf 8412526037914533249156) (lf 1035923578652573742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 1022424877887946778) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 8560081971703559094304) (lf 2056363) (lf 2056363)) (lf 3293521))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 9371909855430677545006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 1044959918455324698) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 1153022670414479392) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 1135001673023848492) (lf 1384601) (lf 1384601)) (node (lf 1062946280693858444) (lf 9150548933142830039098) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564352197) (lf 15234465852) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 972881979022753852) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 139647037456462) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 9372081014206750490710) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510305359) (lf 7674521152677973508110) (lf 6510305359) (lf 6510305359)) (lf 9187586568371679461560)) (node (node (lf 87971266199692) (lf 810742496161595436) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341883) (lf 1022431474018287628) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 5903651740395191353366) (lf 131407277777063) (lf 131407277777063)) (lf 3195157))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 9372062977818008420398) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 140754333990944) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 1153030366995988512) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 1135002772535476270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 9371981919621785370682) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106488855) (lf 140754334302278) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 972881979291402302) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268876947) (lf 1144034161046044762) (lf 10268876947) (lf 10268876947)) (node (lf 12819161239) (lf 9372026973210245202010) (lf 12819161239) (lf 12819161239)) (node (lf 712783) (lf 738668408241160206) (lf 712783) (lf 712783)) (lf 114852565098911132447113276)) (node (node (lf 1812127759) (lf 9371783753541599313964) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 1022425976594284558) (lf 12416589985) (lf 12416589985)) (node (lf 66528037642341) (lf 792716001816215574) (lf 66528037642341) (lf 66528037642341)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 9150548929844295155764) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1022421580158320678) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 855774093315112996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301739535) (lf 1116991671687872519) (lf 5301739535) (lf 5301739535)) (node (lf 132503030849709) (lf 1080983764853276750) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 6493920523659648335884) (lf 66526963769417) (lf 66526963769417)) (lf 8121147479)) (node (node (lf 1677910037) (lf 1080989263820882020) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 9372063005305799114848) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622460577) (lf 8560226076996030562318) (lf 123709622460577) (lf 123709622460577)) (lf 141304358969585)) (node (node (lf 1319057) (lf 8412724198492798189612) (lf 1319057) (lf 1319057)) (node (lf 1459205866317692932) (lf 1022424877485293588) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136904835899561) (lf 1153035863883120662) (lf 136904835899561) (lf 136904835899561)) (lf 3473717))) (node (node (node (lf 335897) (lf 3473791) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 9150611980239078457396) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 1044959919931719728) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107210014928) (lf 1153022671488221232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3288604689) (lf 1144016568860000314) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1144050653250650190) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 1153030365653811212) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164312)) (node (node (lf 14563877013) (lf 1144046255808168048) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 9298276037806919712880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 8560009907512451268628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211529)) (node (node (lf 88255274414891845003001860) (lf 8412526041208705155118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497987) (lf 1022431474689376278) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 1153049058291286042) (lf 1941731) (lf 1941731)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3195229) (lf 155659) (lf 155659)) (node (lf 15503532199) (lf 8486511175887282241582) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1022413883174158368) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 87967104729120) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 1144008872412823596) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 8855419042361449857082) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564237461) (lf 1022424880303865918) (lf 14564237461) (lf 14564237461)) (node (lf 2023651) (lf 140750776483900) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1008923973335646294) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 9150593986731289870426) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523620439) (lf 693632411967373326) (lf 8523620439) (lf 8523620439)) (lf 1040507)) (node (node (lf 10335977612) (lf 8486313016404165951532) (lf 10335977612) (lf 10335977612)) (node (lf 17114325179) (lf 140752723214348) (lf 17114325179) (lf 17114325179)) (node (lf 135805189808295) (lf 1153006177068728342) (lf 135805189808295) (lf 135805189808295)) (lf 3326229))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 8043618184630142189620) (lf 7046897705) (lf 7046897705)) (node (lf 13624713357) (lf 124805576097828) (lf 13624713357) (lf 13624713357)) (node (lf 8523735143) (lf 140748226527264) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206988890263601156) (lf 98964972617780) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781442908838841073806) (lf 9372062984415078187066) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 140752723771472) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1153030369411907652) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147925139) (lf 1080987064797626464) (lf 12147925139) (lf 12147925139)) (node (lf 855785096216887446) (lf 8486529217773582450784) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321753) (lf 1153018271159943182) (lf 6510321753) (lf 6510321753)) (lf 140754468946156)) (node (node (lf 221199) (lf 1135001672419491884) (lf 221199) (lf 221199)) (node (lf 104465954111648) (lf 1044959917650018318) (lf 104465954111648) (lf 104465954111648)) (node (lf 108807751456828358694338600) (lf 855766396733718550) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309863))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8855419039062914973748) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 124805710577702) (lf 1712209) (lf 1712209)) (node (lf 13577312605488242360368) (lf 6789194543922755797030) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 783705509597364358) (lf 1144013270459334708) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686313) (lf 1080987063388209230) (lf 11879686313) (lf 11879686313)) (node (lf 103972048137830297584074776) (lf 7674566187574735667212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114800375)) (node (node (lf 2214797333) (lf 1135032459349426276) (lf 2214797333) (lf 2214797333)) (node (lf 1515689) (lf 9298194966416557129828) (lf 1515689) (lf 1515689)) (node (lf 140752589619360) (lf 140747018567694) (lf 140752589619360) (lf 140752589619360)) (lf 17249067233)) (node (node (lf 1335331) (lf 9298167914032467279916) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 124804502618132) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 720660606801412122) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277113))) (node (node (node (lf 1106053) (lf 810742499852582956) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 9371981916323250487348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 1022421581366280248) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 936845484885508144) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805715087) (lf 119855693643854) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 9150566962934502342742) (lf 12550824099) (lf 12550824099)) (node (lf 9150593986187843141784) (lf 5903624714399380570126) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905775456441)) (node (node (lf 1269787) (lf 1144050653250650119) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1022395190134030348) (lf 102816351084699) (lf 102816351084699)) (node (lf 134705812644005) (lf 1153011674492731412) (lf 134705812644005) (lf 134705812644005)) (lf 3326217)) (node (node (lf 125906229436579) (lf 837765193437495342) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 140752723296278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 1153011675298037792) (lf 1958115) (lf 1958115)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 9371954891426951331886) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1022421579755667488) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 7969849211738563002400) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 95666437734446) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 8412724206189379584058) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118761350267028) (lf 1044959920871243838) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056403) (lf 118753430536252) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1144031962157006934) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 8855464095949909688410) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1040481) (lf 6493974567954688507918) (lf 1040481) (lf 1040481)) (lf 2089211)) (node (node (lf 4228128795) (lf 9371756731943835041836) (lf 4228128795) (lf 4228128795)) (node (lf 17114325179) (lf 1022405085873045518) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 7010483406417541988374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 9371783757939645825076) (lf 15637749927) (lf 15637749927)) (node (lf 15906414733) (lf 1022431475628900388) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 6789194542823244169252) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155211) (lf 1008905279020367877) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1026938369496236110) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 140752723837016) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712114357) (lf 140751984623704) (lf 16712114357) (lf 16712114357))) (node (node (lf 1482901) (lf 1117015861950873696) (lf 1482901) (lf 1482901)) (node (lf 1107989974287171734) (lf 9371972933313251541088) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288929) (lf 7674701296663068655630) (lf 6510288929) (lf 6510288929)) (lf 141304358953151)) (node (node (lf 516119) (lf 9298122878036193493036) (lf 516119) (lf 516119)) (node (lf 140749837828256) (lf 1022401787740766228) (lf 140749837828256) (lf 140749837828256)) (node (lf 128108608659657) (lf 972859988790181910) (lf 128108608659657) (lf 128108608659657)) (lf 3522861))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 8412724202890844700724) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 1022418282294476848) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 8560118003799113007142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 1008908577555300357) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 1117018059967332430) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 1153012773467504652) (lf 16711885015) (lf 16711885015)) (lf 17114783975)) (node (node (lf 5972959257) (lf 1135033558861054054) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 9298276031209849946212) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 675621311992741908) (lf 843875) (lf 843875)) (lf 17249018081)) (node (node (lf 12013838499) (lf 8855473077860397006892) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 1022405086409916438) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052578913616040) (lf 792718200839471130) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391803))) (node (node (node (lf 1646727) (lf 94566926106668) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 9372080995515052818484) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 124806918537272) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 140749300006960) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 126452897726542) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 9298167937122211463254) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584816600607743361050) (lf 1153002877996924942) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136905641107641)) (node (node (lf 12550627467) (lf 1144052852273938439) (lf 12550627467) (lf 12550627467)) (node (lf 1126002723126591642) (lf 1022405085738827788) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8707908163813707907236) (lf 7010591491709087449108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260685)) (node (node (lf 125906229502117) (lf 963865983540903982) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 1022413882771505178) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 792721499374354464) (lf 1859787) (lf 1859787)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 9371981913024715604014) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1022435873407041568) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 8560172043696106668064) (lf 2072813) (lf 2072813))) (node (node (lf 11476787339) (lf 1035923580867362862) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 9298167921729048674362) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154915709076) (lf 1022435875957178438) (lf 134154915709076) (lf 134154915709076)) (node (lf 1728691) (lf 1153030369009254462) (lf 1728691) (lf 1728691))) (node (node (lf 1243006692703223812) (lf 1080983764853276679) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416508055) (lf 9150621008329054142554) (lf 12416508055) (lf 12416508055)) (node (lf 8523571279) (lf 7674566188674247294990) (lf 8523571279) (lf 8523571279)) (lf 14020088513050675347548)) (node (node (lf 270359) (lf 8264979109117012951084) (lf 270359) (lf 270359)) (node (lf 17248542905) (lf 1022418280012775438) (lf 17248542905) (lf 17248542905)) (node (lf 57731273498697) (lf 738672806287671318) (lf 57731273498697) (lf 57731273498697)) (lf 3178789))) (node (node (node (lf 565253) (lf 3473779) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1035926877187457076) (lf 12416589993) (lf 12416589993)) (node (lf 129756332376204) (lf 140752723410980) (lf 129756332376204) (lf 129756332376204)) (node (lf 17114718439) (lf 1153018272636338212) (lf 17114718439) (lf 17114718439))) (node (node (lf 11611021453) (lf 1026919680147488820) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 1135024762163740750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270018969750) (lf 140753059471464) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16443547829)) (node (node (lf 14429659287) (lf 1144037459110920199) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423310975000) (lf 9150666047623862812768) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332555735073) (lf 1153029266276384782) (lf 53332555735073) (lf 53332555735073)) (lf 1153061709118619838)) (node (node (lf 6509830161) (lf 8855419034664868462636) (lf 6509830161) (lf 6509830161)) (node (lf 13624729795) (lf 1022413882368851988) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803301) (lf 7969849206241004863510) (lf 136905372803301) (lf 136905372803301)) (lf 3260721))) (node (node (node (lf 598023) (lf 3359103) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 9298167918430513791028) (lf 12550758539) (lf 12550758539)) (node (lf 12396716473473078771728) (lf 1022425978875985968) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419314385) (lf 1153035864956862502) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435957263) (lf 1080966174076698682) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 1117024657037197390) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043081) (lf 1153022669072302092) (lf 136903762043081) (lf 136903762043081)) (lf 2023655)) (node (node (lf 12416393367) (lf 1135039056419192944) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 9372026979807314968678) (lf 16711622809) (lf 16711622809)) (node (lf 1859747) (lf 6493974571253223391252) (lf 1859747) (lf 1859747)) (lf 3416479)) (node (node (lf 29140078370853) (lf 9298276000423524368428) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 1022418280549646358) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 140747823611930) (lf 909355) (lf 909355)) (lf 3522875))) (node (node (node (lf 1646725) (lf 1026915281966759980) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907620) (lf 1116994970222968890) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 124807723647036) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 140749836877880) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 136348502523982) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 9298239994716249522262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020317460381850) (lf 6493929531958414721038) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 136904835801273)) (node (node (lf 10805797013) (lf 9150368781461153497132) (lf 10805797013) (lf 10805797013)) (node (lf 68723570810925) (lf 1022418279878557708) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 1044916484390223892) (lf 57731273252903) (lf 57731273252903)) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 1116988373153202222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 1022425977399590938) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1153018272367902752) (lf 1663147) (lf 1663147)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 8855419035764380090414) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 140752723329050) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 855771894291857440) (lf 7584194605) (lf 7584194605))) (node (node (lf 1646745) (lf 1144008871808172037) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 9298122885732774887482) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 127558583386172) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 1044939574134423612) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 981902375437156438) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8412724223781565628506) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620443) (lf 7969669057857863204878) (lf 8523620443) (lf 8523620443)) (lf 9445854497302006923448)) (node (node (lf 87971266199692) (lf 7896017206044386557996) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341871) (lf 1022435872064864268) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288199) (lf 693636810013884438) (lf 135805324288199) (lf 135805324288199)) (lf 3227925))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 9372080992216517935150) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1022408385884373028) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 8560226086891635212320) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 1144009971790233646) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 9298239979323086733370) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839052823) (lf 1022435876628267088) (lf 5839052823) (lf 5839052823)) (node (lf 8121131061) (lf 1153040264614051902) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876947) (lf 1144034161180262490) (lf 10268876947) (lf 10268876947)) (node (lf 16577454247) (lf 9298276025712291807322) (lf 16577454247) (lf 16577454247)) (node (lf 1040471) (lf 1153011674090078222) (lf 1040471) (lf 1040471)) (lf 1153060609606975724)) (node (node (lf 4228079639) (lf 981879282807193644) (lf 4228079639) (lf 4228079639)) (node (lf 17248493745) (lf 1022431474152505358) (lf 17248493745) (lf 17248493745)) (node (lf 66527500738601) (lf 1153018271696814102) (lf 66527500738601) (lf 66527500738601)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 9298122882434240004148) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1022425978204897318) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 90166127984676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301985295) (lf 1135006071070359604) (lf 5301985295) (lf 5301985295)) (node (lf 11879702697) (lf 1117012562409111630) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769369) (lf 1153002877862707212) (lf 66526963769369) (lf 66526963769369)) (lf 8523800679)) (node (node (lf 2214797335) (lf 1080989262411497479) (lf 2214797335) (lf 2214797335)) (node (lf 1515701) (lf 9372081019704308629600) (lf 1515701) (lf 1515701)) (node (lf 141302345441441) (lf 1153035863346249742) (lf 141302345441441) (lf 141302345441441)) (lf 141304358969569)) (node (node (lf 15100813457) (lf 8486511174787770613804) (lf 15100813457) (lf 15100813457)) (node (lf 11953940559313576148996) (lf 1022425976996937748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 1153040261929697302) (lf 136905372803273) (lf 136905372803273)) (lf 3178809))) (node (node (node (lf 598041) (lf 139647037456389) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 9371972909123995729972) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 140752723509296) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014896) (lf 855780690384879664) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5436088337) (lf 1144016568994218042) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 1144052852273938510) (lf 1532083) (lf 1532083)) (node (lf 16711885001) (lf 1153035863212032012) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164280)) (node (node (lf 12416458905) (lf 1135043454465704056) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 9372063014101892137072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 1153009475469443092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227913)) (node (node (lf 88255274414894044227608580) (lf 9150395804158429397038) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 1022435872735952918) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 6789140497428692369440) (lf 2056429) (lf 2056429)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 8855446057362144362542) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 1130500274231050272) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 1044923081459990560) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 810743599364210734) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 9150566947541339553850) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443449493) (lf 1022425979815510078) (lf 16443449493) (lf 16443449493)) (node (lf 2023635) (lf 972891874627551292) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1035945571099918422) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 9298167939321234718810) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794711) (lf 7010456380421731205134) (lf 794711) (lf 794711)) (lf 1007707)) (node (node (lf 10738630796) (lf 8855247897879028072492) (lf 10738630796) (lf 10738630796)) (node (lf 1564847) (lf 1022398488803180558) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266394310) (lf 6493974572352735019030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 8264979113515059462196) (lf 11342766245) (lf 11342766245)) (node (lf 15906513093) (lf 1022421580024102948) (lf 15906513093) (lf 15906513093)) (node (lf 7449927759) (lf 1153049058693939232) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206988890464952324) (lf 98965106835508) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8781505959783715651726) (lf 9372080998813587701818) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 140754334384208) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 1153035867104346182) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147957909) (lf 1080987063388209159) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287270054) (lf 8855464099248444571744) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510321745) (lf 1153022669206519822) (lf 6510321745) (lf 6510321745)) (lf 139105000128748)) (node (node (lf 516123) (lf 1144008871808450604) (lf 516123) (lf 516123)) (node (lf 140750240546992) (lf 140752723230734) (lf 140750240546992) (lf 140750240546992)) (node (lf 108807751488355205487591464) (lf 882787994900594710) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375405))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 9150566944242804670516) (lf 11611234467) (lf 11611234467)) (node (lf 62127843434569) (lf 1044959919260631078) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 792724797909237798) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 79174434898054) (lf 102263641718842) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879686289) (lf 1117015860944044110) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 1153009474932572172) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 16712130791)) (node (node (lf 3825410069) (lf 1144039658604183652) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 9371981942711529554020) (lf 1515673) (lf 1515673)) (node (lf 140752589553824) (lf 1153049057485979662) (lf 140752589553824) (lf 140752589553824)) (lf 17249050873)) (node (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1044959918052671508) (lf 15369543875) (lf 15369543875)) (node (lf 8855486620552901755048) (lf 7010483408616565243930) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309881))) (node (node (node (lf 1187975) (lf 810742494416699399) (lf 1187975) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 9150666023434607001652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069898621072) (lf 1022425979412856888) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818463007429755056) (lf 972874282441343024) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11879456911) (lf 119855827861582) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 9371927891819419615318) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7010429358823966933006) (lf 1794139) (lf 1794139)) (lf 136905775325369)) (node (node (lf 6107389979) (lf 1144050653854679160) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078634) (lf 1022398488668962828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108474179749) (lf 1153012774004375572) (lf 128108474179749) (lf 128108474179749)) (lf 3178765)) (node (node (lf 99517413531813) (lf 8043618181331607306286) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 140754333909014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 7674593220167616217120) (lf 2056431) (lf 2056431)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 9150611976940543574062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1022424878290599968) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 855771896305139744) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 95666571952174) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510375) (lf 8486511182484352008250) (lf 97318524510375) (lf 97318524510375)) (node (lf 134154915823764) (lf 124807723843652) (lf 134154915823764) (lf 134154915823764)) (node (lf 2056371) (lf 140751984590908) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 1008926172224684122) (lf 14161240211) (lf 14161240211)) (node (lf 12416606359) (lf 9150612001129799385178) (lf 12416606359) (lf 12416606359)) (node (lf 6107619407) (lf 6789122473134578204686) (lf 6107619407) (lf 6107619407)) (lf 2056411)) (node (node (lf 270363) (lf 837764093925867564) (lf 270363) (lf 270363)) (node (lf 17114325167) (lf 1022407284896333838) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 7674566193072293806102) (lf 1908841) (lf 1908841)) (lf 3244321))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 981883680853704756) (lf 11879653541) (lf 11879653541)) (node (lf 129756332376260) (lf 1022435873675477028) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175194343) (lf 792723698397610020) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 1008905281637974068) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 1035945568885194830) (lf 62125695688749) (lf 62125695688749)) (node (lf 972895731106496662) (lf 140754334449752) (lf 972895731106496662) (lf 972895731106496662)) (lf 16980549861)) (node (node (lf 1237015) (lf 1135030259721961477) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 8855473106447699329120) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510223393) (lf 7969849201842958352398) (lf 6510223393) (lf 6510223393)) (lf 141304358887615)) (node (node (lf 516111) (lf 9371909854331165917228) (lf 516111) (lf 516111)) (node (lf 4765294659) (lf 1022405086275698708) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803303) (lf 82469546590230) (lf 136905372803303) (lf 136905372803303)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 8486511179185817124916) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078771784) (lf 124806381404208) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057856689) (lf 1153022670817132582) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140973581) (lf 1008908580172857402) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 1135032458745249870) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 792710504258076684) (lf 14564384921) (lf 14564384921)) (lf 17114783959)) (node (node (lf 5973155865) (lf 1135033558995271782) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 9372063007504822370404) (lf 16711622837) (lf 16711622837)) (node (lf 1876195) (lf 7010438369321756573716) (lf 1876195) (lf 1876195)) (lf 17248952545)) (node (node (lf 12013887651) (lf 9298194935630231552044) (lf 12013887651) (lf 12013887651)) (node (lf 1876165) (lf 1022407285433204758) (lf 1876165) (lf 1876165)) (node (lf 909421) (lf 1153018271965249562) (lf 909421) (lf 909421)) (lf 3440955))) (node (node (node (lf 1187973) (lf 981879285692973100) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 981886979388588090) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1044959920468590648) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 1153025970023153712) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 131950321729614) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 9371954913417183887446) (lf 31339638464533) (lf 31339638464533)) (node (lf 137453652033738) (lf 5682272792713718054926) (lf 137453652033738) (lf 137453652033738)) (lf 141303956185305)) (node (node (lf 14698111115) (lf 1144052852877934716) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 1022407284762116108) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003056068993060733092) (lf 8560117993903508357140) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293453)) (node (node (lf 6641602578041397330052) (lf 981880382318821422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 1022418280818081818) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 7010555469509138186272) (lf 1859755) (lf 1859755)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 9298239972726016966702) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 124805307924512) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 1153029267484344352) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 1080959577006932014) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 9371954898024021098554) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 124807858061382) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 7969930293024530235454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 1117012563281772634) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577405079) (lf 9371981937213971415130) (lf 16577405079) (lf 16577405079)) (node (lf 745551) (lf 7969714093854136991758) (lf 745551) (lf 745551)) (lf 14020088513050675347516)) (node (node (lf 4228128783) (lf 8855274919476792344620) (lf 4228128783) (lf 4228128783)) (node (lf 12819243169) (lf 124804099702798) (lf 12819243169) (lf 12819243169)) (node (lf 57731273498665) (lf 1153011674626949142) (lf 57731273498665) (lf 57731273498665)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 1116991671688085556) (lf 15637815465) (lf 15637815465)) (node (lf 129755929673868) (lf 1022413883576811558) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040911023) (lf 7010591500505180471332) (lf 16040911023) (lf 16040911023))) (node (node (lf 1417357) (lf 1035926879402246196) (lf 1417357) (lf 1417357)) (node (lf 11216124826914795094032) (lf 1144031961552699470) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108003719927611542) (lf 5903597691702104670220) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2007221)) (node (node (lf 14429642899) (lf 1144037459715145824) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058262892584) (lf 9298240000213807661152) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 53332287299617) (lf 1153030365788028942) (lf 53332287299617) (lf 53332287299617)) (lf 1153061709118554302)) (node (node (lf 1297089471455625232) (lf 9150566939844758159404) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 1022418280415428628) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 1153025968278323222) (lf 132506789388489) (lf 132506789388489)) (lf 3309873))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 6862972516324592599178) (lf 9371954894725486215220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298454544) (lf 1022431476434206768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419314353) (lf 1153049059096592422) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214731789) (lf 1080966174210916410) (lf 2214731789) (lf 2214731789)) (node (lf 1482931) (lf 1135039055815114830) (lf 1482931) (lf 1482931)) (node (lf 136903762043033) (lf 855760899175579660) (lf 136903762043033) (lf 136903762043033)) (lf 2023639)) (node (node (lf 14563877015) (lf 1144046255204073477) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9298276032309361573990) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 6789122476433113088020) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 55528894341157) (lf 9372062976718496792620) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 124804636573718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 7969849208440028119066) (lf 614443) (lf 614443)) (lf 3350935))) (node (node (node (lf 1253521) (lf 1080958477495304236) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1135009369000886330) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 124807857881148) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 1153025970560024632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 138547391594574) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 9372026971011221946454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725987057755) (lf 6789077437138304417806) (lf 68725987057755) (lf 68725987057755)) (lf 9445854497302812360920)) (node (node (lf 10805797005) (lf 9297942734051098345516) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 124803965485068) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 140747420958740) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244303)) (node (node (lf 8412526040113757855876) (lf 1135002771931119662) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028805) (lf 1022431474957811738) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 828750296393383968) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178841))))) (node (node (node (node (node (lf 286727) (lf 3359067) (lf 286727) (lf 286727)) (node (lf 10847144907794660253702) (lf 9150566940944269787182) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399367) (lf 1022407286104293408) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 936836688792485920) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 1144008872278605868) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 8265123232001670463546) (lf 26941189316623) (lf 26941189316623)) (node (lf 14161584277) (lf 17181728828) (lf 14161584277) (lf 14161584277)) (node (lf 2007219) (lf 140750239547452) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 981902375571374166) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 8486511200076538052698) (lf 134702322458773) (lf 134702322458773)) (node (lf 794715) (lf 1153003977508569102) (lf 794715) (lf 794715)) (lf 9445854496202495295672)) (node (node (lf 10738679956) (lf 8043591158634331406380) (lf 10738679956) (lf 10738679956)) (node (lf 1564859) (lf 124803965747212) (lf 1564859) (lf 1564859)) (node (lf 128108608413863) (lf 7010456384819777716246) (lf 128108608413863) (lf 128108608413863)) (lf 3277077))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 837768491972378676) (lf 3825606697) (lf 3825606697)) (node (lf 14027415749) (lf 1022413883442593828) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 1153035864554209312) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 1144009971924451374) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 9372026955618059157562) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 124808529150032) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 140750239793214) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 1026943869403299936) (lf 12147925139) (lf 12147925139)) (node (lf 16577454231) (lf 9372063002007264231514) (lf 16577454231) (lf 16577454231)) (node (lf 1040463) (lf 1153012773601722382) (lf 1040463) (lf 1040463)) (lf 1153060609606975724)) (node (node (lf 221207) (lf 1026915279751987244) (lf 221207) (lf 221207)) (node (lf 17248493729) (lf 1022435872199081998) (lf 17248493729) (lf 17248493729)) (node (lf 66528037642313) (lf 828744798835245078) (lf 66528037642313) (lf 66528037642313)) (lf 3211559))) (node (node (node (lf 122887) (lf 3473785) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 9371909858729212428340) (lf 3959791659) (lf 3959791659)) (node (lf 5436465167) (lf 1022431475763118118) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510992432) (lf 140748494700580) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370723237347941498886) (lf 1135006071204577332) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 1135026961187029070) (lf 11879702673) (lf 11879702673)) (node (lf 12691792317210438467608) (lf 675616913946230796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8523800663)) (node (node (lf 3825410071) (lf 1117018060839911524) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 8855473108646722584676) (lf 12416622745) (lf 12416622745)) (node (lf 141302345375905) (lf 972855591012335630) (lf 141302345375905) (lf 141302345375905)) (lf 17249067257)) (node (node (lf 1843361) (lf 8855446056262632734764) (lf 1843361) (lf 1843361)) (node (lf 1459221259681832964) (lf 1022431474555158548) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136905372803241) (lf 140747555438614) (lf 136905372803241) (lf 136905372803241)) (lf 3211577))) (node (node (node (lf 598057) (lf 783720902088310828) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 8855473082258443518004) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948497) (lf 140754334122032) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 882802288551755824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 117656670355534) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 8265123247394833252438) (lf 1466531) (lf 1466531)) (node (lf 16711884953) (lf 1153040261258608652) (lf 16711884953) (lf 16711884953)) (lf 13872496543863466033208)) (node (node (lf 14563942553) (lf 1144050653250650117) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 9372081028500401651824) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132901) (lf 6493992585651732906004) (lf 130307766132901) (lf 130307766132901)) (lf 3260681)) (node (node (lf 99517413499043) (lf 9297969756748374245422) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 124804636835862) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 738678303845810208) (lf 1941707) (lf 1941707)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 127005338427555) (lf 9150593962542034059310) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 1022418281220735008) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 140748226265120) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 810743599498428462) (lf 1812045835) (lf 1812045835)) (node (lf 91277957880799342247591950) (lf 9298140900131284402234) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16443285653) (lf 1022431477373730878) (lf 16443285653) (lf 16443285653)) (node (lf 2023603) (lf 114355383959612) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1080981567239487574) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 9371954915616207143002) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523620431) (lf 1153006176531857422) (lf 8523620431) (lf 8523620431)) (lf 1007675)) (node (node (lf 2214813719) (lf 9150395803058917769260) (lf 2214813719) (lf 2214813719)) (node (lf 2089151) (lf 1022399588314824718) (lf 2089151) (lf 2089151)) (node (lf 9076870068535266394278) (lf 6789122477532624715798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 8855274923874838855732) (lf 11879653543) (lf 11879653543)) (node (lf 14027366541) (lf 1022424878559035428) (lf 14027366541) (lf 14027366541)) (node (lf 8523735119) (lf 747687702123823140) (lf 8523735119) (lf 8523735119))) (node (node (lf 95117487743115) (lf 963869285364187188) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 981902372551442510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 124809066020952) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 1153049061244076102) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253525) (lf 1080987064931844192) (lf 1253525) (lf 1253525)) (node (lf 1107989974287270038) (lf 9150612004428334268512) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510321697) (lf 855761998687207438) (lf 6510321697) (lf 6510321697)) (lf 2089087)) (node (node (lf 4228046863) (lf 8412679162496524402732) (lf 4228046863) (lf 4228046863)) (node (lf 140750240546976) (lf 140754333843470) (lf 140750240546976) (lf 140750240546976)) (node (lf 132506789404901) (lf 891795194289553430) (lf 132506789404901) (lf 132506789404901)) (lf 3440941))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 9298140896832749518900) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192783) (lf 140752723427366) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363537) (lf 8560081975002093977638) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 95667176464518) (lf 963872583899070522) (lf 95667176464518) (lf 95667176464518)) (node (lf 16174686381) (lf 1135030259721961550) (lf 16174686381) (lf 16174686381)) (node (lf 15101272279) (lf 7010501415318493364236) (lf 15101272279) (lf 15101272279)) (lf 16712130775)) (node (node (lf 5972893717) (lf 1144039658738401380) (lf 5972893717) (lf 5972893717)) (node (lf 2039993) (lf 9298240002412830916708) (lf 2039993) (lf 2039993)) (node (lf 1153045214162190496) (lf 5903633724897170210836) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 17249050865)) (node (node (lf 11208532131) (lf 8855464070661142249516) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 140752723279892) (lf 1646789) (lf 1646789)) (node (lf 9150634525732254580904) (lf 7969714100451206758426) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326265))) (node (node (node (lf 1253511) (lf 810742499986800684) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 9372026952319524274228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 96763197751344) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 123154228576334) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 8855446079352376918102) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 7231790287708884205582) (lf 6241869851) (lf 6241869851)) (lf 141303956283625)) (node (node (lf 12550627475) (lf 1144052852273938437) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 1022399588180606988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041039229124) (lf 792714902304587796) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195149)) (node (node (lf 125905692598437) (lf 8855274920576303972398) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1022405086678351898) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1153012774809681952) (lf 1958091) (lf 1958091)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9371972905825460846638) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022425977802244128) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 1153025968949411872) (lf 1941733) (lf 1941733))) (node (node (lf 11476770955) (lf 963865986829303854) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 8855446063959214129210) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098997070428668052) (lf 140752723673156) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859795) (lf 17180622908) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1008926172358901850) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 9371972930014716657754) (lf 12819308711) (lf 12819308711)) (node (lf 8523571287) (lf 720654009731645454) (lf 8523571287) (lf 8523571287)) (lf 2056379)) (node (node (lf 2214780943) (lf 7896044227642150830124) (lf 2214780943) (lf 2214780943)) (node (lf 12819308721) (lf 1022408384407977998) (lf 12819308721) (lf 12819308721)) (node (lf 62129454243941) (lf 7969714098252183502870) (lf 62129454243941) (lf 62129454243941)) (lf 3277089))) (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 1008905279020580916) (lf 12416524453) (lf 12416524453)) (node (lf 114362766885004) (lf 124805576359972) (lf 114362766885004) (lf 114362766885004)) (node (lf 17114734831) (lf 7010555471708161441828) (lf 17114734831) (lf 17114734831))) (node (node (lf 11611021453) (lf 1026919680013271092) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688745) (lf 1080981565829988430) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108004270019068054) (lf 127558583386204) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072821)) (node (node (lf 10256777027746147745798) (lf 1135030260326170720) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 9150621011627589025888) (lf 1515577) (lf 1515577)) (node (lf 53332555800657) (lf 855762000700489742) (lf 53332555800657) (lf 53332555800657)) (lf 1153061709118619886)) (node (node (lf 1318945) (lf 8265123224305089069100) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1022407285298987028) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 1044917583901851670) (lf 132506789404873) (lf 132506789404873)) (lf 3211569))) (node (node (node (lf 204807) (lf 3506557) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 8855446060660679245876) (lf 11745452171) (lf 11745452171)) (node (lf 12396644407632502259728) (lf 138000520937520) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419347121) (lf 140748628918310) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214731791) (lf 1026922978548154426) (lf 2214731791) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 1144039658134208590) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709622509769) (lf 7010555458514021908492) (lf 123709622509769) (lf 123709622509769)) (lf 2089207)) (node (node (lf 10268893333) (lf 1144040758115811430) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 9372081021903331885156) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892579) (lf 1153003977911222292) (lf 1892579) (lf 1892579)) (lf 9482770506747171700960)) (node (node (lf 8338730055520019054755) (lf 9371981911925203976236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1022408384944848918) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1153022670011826202) (lf 893003) (lf 893003)) (lf 3473723))) (node (node (node (lf 1253509) (lf 1008900880973791237) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 1008908577555464250) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 140752723574840) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 855785088431390776) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 131950455947342) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 9150611998930776129622) (lf 33538661720085) (lf 33538661720085)) (node (lf 137453652033690) (lf 5903633721598635327502) (lf 137453652033690) (lf 137453652033690)) (lf 141303956185273)) (node (node (lf 14698373275) (lf 6641611587432091074604) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1022408384273760268) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074083391570215076) (lf 1153022669609173012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326221)) (node (node (lf 8412490009117514285188) (lf 1026916379263615022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 124804905009178) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 7969786161343779700768) (lf 2056395) (lf 2056395)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 9372026949020989390894) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 1044959918857977888) (lf 1794251) (lf 1794251)) (node (lf 1941677) (lf 7674737335355692335136) (lf 1941677) (lf 1941677))) (node (node (lf 11476885643) (lf 1080959577141149742) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 9298185936127558189114) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973401671) (lf 1044959921408114758) (lf 5973401671) (lf 5973401671)) (node (lf 2007157) (lf 936853182272372798) (lf 2007157) (lf 2007157))) (node (node (lf 1243022085866012676) (lf 1117012562409111559) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819259543) (lf 9150666044325327929434) (lf 12819259543) (lf 12819259543)) (node (lf 1040475) (lf 720654011879129102) (lf 1040475) (lf 1040475)) (lf 14020088513050675216444)) (node (node (lf 270351) (lf 9150422824656682041388) (lf 270351) (lf 270351)) (node (lf 17248542897) (lf 1022421578547707918) (lf 17248542897) (lf 17248542897)) (node (lf 66528037642343) (lf 747680005542428694) (lf 66528037642343) (lf 66528037642343)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 1135006070466002996) (lf 15637881001) (lf 15637881001)) (node (lf 129756332327052) (lf 1022418281623388198) (lf 129756332327052) (lf 129756332327052)) (node (lf 17114718383) (lf 8560118002699601379364) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 1080962875541815348) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1008926169741606990) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 963853893275631750) (lf 1035953267547095140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 9372026976508780085344) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12986944727638820388896) (lf 7969930266636251168782) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 1148555360443678910)) (node (node (lf 1319065) (lf 9298140892434703007788) (lf 1319065) (lf 1319065)) (node (lf 8338874188302428700867) (lf 124804502355988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388457) (lf 1153029266813255702) (lf 132506789388457) (lf 132506789388457)) (lf 3375413))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078722576) (lf 1022435874480783408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132506789224625) (lf 828759092486406192) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 1116994971229945914) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1144046255204073550) (lf 12550840499) (lf 12550840499)) (node (lf 15101272265) (lf 140746884087820) (lf 15101272265) (lf 15101272265)) (lf 2039929)) (node (node (lf 10805780629) (lf 1144046255673950320) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399003) (lf 9372063008604333998182) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 720657308266528788) (lf 57731139018789) (lf 57731139018789)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 9372080991117006307372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 137998776107030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 1153025968546758682) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 1384593) (lf 1080958476085460999) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907596) (lf 1144016568389845050) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 124808529051708) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 891817184522125372) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 138547525812302) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 9298276023513268551766) (lf 101716973740197) (lf 101716973740197)) (node (lf 1567320846489067610) (lf 675618013457858574) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445854497302812360888)) (node (node (lf 10403094669) (lf 9371729710346070769708) (lf 10403094669) (lf 10403094669)) (node (lf 4228341807) (lf 1022421578413490188) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 1153025968144105492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293455)) (node (node (lf 1368103) (lf 1144009971320078382) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1022435873004388378) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7674674284960909033504) (lf 1941613) (lf 1941613)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p27298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f441bf83609a47228c03a803d002e01ac020839d070e238414180cb11060dd47178e35050e348a7d9c2cf05051ebe3d782c9071a0ec27d8c03f00820d527d7c2f9102f205c41a87c29f5b00f402082c3049609f23d7c03f0082228c7d38fa9008615bc4a58f870b2a0d3c1d986ab0aa20acc16788830c1209142b18815108a1ebc1358375075e0e1c4704fab902a21143d74fa7807e01047d38fa9918a0d561aa83089f4f010c2b7894b03ba16ec4414f9d87fe3e4a7cdc1dd18553e5e10c8c4c9f273e740344f878d62319a7c1c0691f3a02b27c0c34f070e0cb27bbc6370e7132d62318662995b18d42c74ca38c720b2433245bb859e16ea633c34f0da21bfa2b7c5550add16ee01e8041050515be35785bb0add13a6274803d008617de2fb843c917b20d440b4765907a1d94034445d88ba1a267bb80688bf3205442288528bdb056c04444e99f0617e445e85ed0cd23e04344868105aa3dc4772870109ba13a47cb4299853208523c6c8490f1923660b28f86917b013c02a8f9b0df622f446c8cad194611145d748d98d26014402a8689097223a465a84a3194522f60288bec8bf33e0c7c084670bf1225e46c8377117917e634486811f261c0432f85f91dc91d9e3b380688bf332d463386930d1217e42f68051009e014c02a8bed175e31441558ca309720a1c25188969f4b1ffc3c1c84b0f053e8e1bb899a9f43264c7cfc37713453e767c587629003200441e8f998f2a06f27c9c4670df6171c7cc8f9b1f253e667cc8f9b80a60144344869506613e6604484dd1f2f1c4c7cb8af595ea1404281850515792bd67cc8ad10a2a2bd27ccc5170a362ac27cbc7150e263e5c5878ae7957e14845734f978e2a1c4c3b78f9595da1424564476f8a16143c55744f789ee1dba7c9c4e908d711ac0444f9180a2014c19a48398d56211441c867c9f1f20f4400477990921de27c6c34f0e013e2e425876e9f13059c7c3c0f701113e161bc837710d53e0e3408689069e1bfa7c0c6890bda1a042e2866308261bf27bfc0f901113df60c0827e9ef702dc13f47678ece046c41587869e2301a478888029eef3ddc3b24f7987fe054c29e84cd08be20047bbc83d0fed1e7e41e879e9eeb03bc0444f7382d202227b8c2d505a602227b7c24706f20d9275dc7111d75126e19a832d021a056c09f449389261a1424d4f6d9ebe13ec2fe848108fe09447b5c24d00650bb617682eb1e753da638986d30c761ce2792c7111e490db61b687389ecf11cc27a4f2181f602223edc7df0fb5207641a881c90b73c84538473190b61f4433bc70b0e6219dc1b04f6587060d827b1cee110993d8632382b305513d7e2f9869709f53d761ed857c9e7b0f2c0194eb981da0332393c60f0e9e1c9a75bc41101110dce38b8eb706e63ae417582ed1e793d6e78880689d6f1c5c2fd825904b63ada7acc7950f9320f43e44f57847217423e6c80d0f993d562c385ce86db1a3c1b648298c7219a22efc8290bbd3d4e31b87369ea318e4154484f8daa1cda3adc75b109d1d7e3af884d0e393d3e12a85fc9e9b0f5421a4ecb8c3e3b2a7a5c24f1d95201e42e8806901f0e1c38b82e506dd1d763ae880e86e31c5c1b84f49866e0acc1d544bb88ea11dc01944b589761a3425a4f478e161b1431587309e8b08cc11685709e87155c2ad8214904f1d7c41385de9e83177c426885d104d20263ae88089e7f1c5c1b94f398e2e3ce279ec425084600ca79dc421083a00ca793c61f1e4d3ce60b783729037206c430472b8ab2156c019461b8c361caa79bc6471e6b213c428882e9e671c2c3984f31817a09f2797cf1d10b53cae1728f2a9037211440d428d848a0ad41464f2d8be217b41b64f2b8be217b41c3836c9e530b3c13d4f27817a0a02792c6b70e493c8e2f885e11d953c862938a3c9e3f11e425e4f1d90ba21323dac8350f693c6e3da883510c53c6606880cf004e01f409f4f178da23c561a787029e270d0403487cb1e2320ac3b34f0f85d21a74088832e9e1b0edc1f5429d80a6160c14e82148627010411681cf03f10c261848687062513de4258792821711e427b41098216042434e4f0b85be0db2784c6dd027d3c1e16e832e9d6b1b6c75a4e019c0237c41158df89c03089c1148e009e0b00fc0b080889e07073c0fb4f01861a0c2435986bb0472173a77fc6bd06193bf602a8efc9c3708bc116827a9c33386470d83f91c493bf61dd83e89c3310041fe8e189df7101420384349df3014c11880889def089c19d4ef582fe357a000c00d0002088c0ef4eed84420034000826303be3bb415d4ef380aa102c0444ef187360e5c6fd4eef882a1bdc32d85d09ddb1edc3cec84b0f391fb642487ec9dd71c4c3658ee69dd311840444ee78c7e0e4439c4ee586b20d6c0444ee3882a0222770c85d0fa13b3e2a886ab0c123b3a76fc5550add3b7636e869c9db711cc766c7151d991ca60b683688d5b1ab4388874d0e513b661e680329daf07b40444ed58d52182c1bd871c9da7217c3e9c8510fa53b4616d83608e5b1c443964ecf83ba1592766c41f09f53b2e05e827e9d831c447604ec985ca3b1e38b836c9d8b10442e84ec38e22186c75d4ec18c361cb275fc70d02da0d9275ec85d10b53aee35b872c9d7313ec34d83729d6f13ec23f848100653ad62ab863d0426164a2e5c6d70e7d17262e480870b95) (q (ReplayFast.packedGroup 6 0xc2a7f1c09901953f8635884e50e013f7e3ad88409fbb08fc2e64fdb849e3cfa7ecc09901a13dbe30b8f6e9faf38b471486e11c053f563b487bd05793f4e0f9830a9fa309547634fcf88e60f542484fcd8d660c327e5c1370f1a1d827e1c4791f853f261ea8471099e1ae42484f4d8c2e3d327e3c09901993f1616382c501113f0e20f84f49f830e4431f873c9f670b6c1b44f798c2e3de27d8c0ef019d3e9e69081991a0d3e4611a81fc9f0708f42e64f81859a0b2c0444f798d723dbe1ea8ede9edb1da43de82be9ebb0f5435c85769e3311e427a4ef589821b8a778c24906d1348e0cb8e2291b303b4067485d876e0fb2428c5990dc5212e01a8f8290931c547b6409d809e027224dcf91093521160728f788d931b247ae436d8e260db2394c70f0e5118ae2a9862a8b771c542dd48438e1e348a41ec6131f650a660298298907708ec46c483585ca3e02419c70f1edd0a36314828c9057014478c482582fa3bd2410c3991de10d9638783648ac315442b0457d8aa615f20f0c03903c1078e01c81e283bf00e40ef43c380760f0a1e2c03b078902ae01a80aa814f00d405340a9806a02a2056c035015904de0248136823b00dc08e40c7808e031a101c04b0405081602582048403012c1004121806e04821e3c03b078d079601c81e4840f012c103411f806e047a08dc03702350f7e02683de87c301341f043dd809a0f722bfc5530afd204e42888129033217440c47e790561f9a3d0c82b0f411dce41587728f7720ac3dd47f1907a20823f2c83d0fc91ea641e87a88f0b20f43c247df907a1fc23d9c7df0f65177e41a85de904720d44194815908a210a3e0c8450f811fae42288148fbb1f743f5480d8fba2092402c7dd10091fee3ee87fa8fe71f743f9480b901a208a3dec80d0f791eae40687aa8f4720343d147e39096202a3d2c84b0fc5005642480148ed721243d2467d907619f2034c76b00d11da63b480688ec71d8c03447618ec201a21b0c70f06c10da6387836886c71c3c1b143678e1e0d9a38dc7090e351c8e38487228e431c2439044f38e1a13ca2b1c5510ac515962a885649eef01547d84f4b8e263dda75cc04f1d7132b62ab8cac9c5f187c7a547278c2238ba388c7110e4d3d4e3898f52909f1c4c4274f0980a23c2214ec22f05393d162aa8f449e1b0154786461b8e22186a085c71502153c2e38b8f0a9e0708b47814eef847e3bba773c7131dcd0856029821487db01541f643eb80aa0faa1f4c05507d11cee389873a8e731c4c39c473d8e261cf239bc7130e6d1cfe389873e8b971c4c2e541f7808207da27cc71509f113d638a84f489f71c5427d4f678e2a3d9a0ebc55b03ad0efe2ac83be81a3013c06845938aae164a09fc051027d033e02780ce8197013c06540cd809e03322b8c5550ae115d62aa85748b23155c2c8458f8aae163a2c6c5570b1907d602081f483fb01040fe41f9808207e20fdc04103f50dbe38b836e9dab1c2476a45738aaa15ca2bbc5550aed1c9638887249ebf013c7d34f1d8e123c722dac0410b6915be306856e9e871c547af4cd180a63d0a3acc26704c6334200ac75900293efe35886fe813b032c04d809d0bf93ef61f68559077a1a727ddc69d022e3ed27dcc5f504b6096434e847b88f611f40194fb79c1e3a4429e8e949f6b17d42f980a30e5518ae315857e9f4f03bc7d34fb187760faa7d6c6830d161bf27d3c09d01993e1e027805305553c76386870f151d3bae293852515752bce30481dd04d5238e02a84b491af1ac4273870091332264287850b15752266567852115e51c1e36786b109a61c02382c7050cfe1c1a3afc15d02b61c022ddc6b108e61a722dac071004607e2274c6b109ca1bf21aac7090ebd007600e82c900d70d3c1c683ac803b00fc020835509d216ec00e80430ade3bac2da8f1d00d6223445b88a91192181c448c6a710cf0924438406b89d216d478e85bb003a3bac021856f0d5201ac30588671132235c4a6824510e30e047d3486789d216ec00e8eeb0b6a01ac0ee8f1d10ce224445283831f0d219e2748f1d10ce0dfc1c288e290cf01040ee8e4880d700f40208867003a01ac1bf88708b6b16ec00e8eeb0b693e162f7843c90cf3ecc4334871807a01047d988709dd700f40208fb31f0a22a41bd88708b6b0df400e80430ade16d43058eeb111a22dc45482450d4e0e3c4648fa78c621cc638487309dd70d3c77545b5807a01042da8fb310d516d61be806b803a00f40208fb30d521c24021856f10ce21c443d8d230c0e1d7a00ec06b00f2006c03d801d0b693e1e0208e489ecb1a9c303871d8e121c722dac6d1069e0b941c38f81065e3d0c10a85b50c6a1c142c684ab07d13c763658f768f871f0c3d8c8350f613bae01f80411da3391c6be82f51cf538be01e804308c610fa38fc7090e3d348e1248ed092a7077472347d184563c4a398c71d1e3a1cc23afc75f0fa116ee7c385b512a61654021856f129600fc02085bb0c723eb444182c91dd625c46918fa90c561b1438586090aa21aac2b1881110ba1f4440c838d0afe07fc154824304aa238416d83751ec9348e01f804103ba3ea23d7c5fb087916ee3d785bb1f6223122ddc34f0da2228c03c806b1f0e16d400d82151f4e1654021856f129615443558d23065a0b6417288e10e1e09242dd88830c120dd42b1881110ba) (ReplayFast.packedGroup 6 0x25228a7c40b0b9d453635c86b112921b8469d88c3091e452e17a8cf2a143012c6938bad175e013469e86bd21420c8425750a18d7a012c693804d1a7a2ebc5d6914b229a056c0ae90a11a5a35242c386e11a99452e177800500ae4534098914b19e61ffc3c1811ca29b1af40258d27175e2eb4191832906363c3c09f514b80ae016c0ac815d1a42352429984cc9eab08cc7aa49498dc2157c4a451498fce200a258c2f50abe22e2257c4af09621a72850c08507da0ef419490a0a28f3c248505145839e07d280cc2e50db60cba175c2eb2031450e2bb82391dbd450630b83cd0aed446e30f8280a0971a8c88d46cd8d9a412c34e513f81e603ec21c513d875e19841d5513b81d63f8a82bc6590ca617f2336c5570db211c482b466b8cda17843354cb58c2232d2364c5530d9144e60d78d16a26f056409f51358e363f7c371513390aa208c3224f998eca3e6282cc6d10e2e4162898c861102a1b8a897c21506591ede06f82bb014e3e2c3db512d8dc620642be512b8dca205441851298b5e18d433146378c6e213a33ec5df0cf9449e11c81fca24b1c4c36b82dd0d39448e1238360a24316541598646a23f16547bc511d8db61a727f2c86310c222f440a85630dca07647f2510fa21e218a417c1f30c3209ea409c813105d42068408860a237168c2b0511985c6049c18651178c2e10d421e8edf01ea170c2e08088a22b0a0c13f81e704a200ca889c473203944460998308a21f208c323510d8d520ddc38e510b82ee3b6a884c3d5093140c630c9030a20f171c00e8088a20b043c08886e98de21ba434e510385ea077a880c6fb0dda0c6c2c750ff8222043c34e47df81b602a43b887df088a0f7287ec63d055143ee8758760a1530574854443f81fe047221bc43f0bce10da87cc2eb04b23cfa87bc11d21eb0cec879c7cd0f1143361f883b5023643341e150f18af6080a877c6190ae143b600180a8a1d71dac1008285019543a62c083ea8953161425483eca1cf037401a804901fe1d9a872c5e90bf610ea871c16501d63ada400c06700c6017c40084c6a1c3185c30890c0a1bf0ed41e150dd8c761cfa86dc3c321b31f743bb50d7810613aa86ac07d09d5434e07a846ca1a319fc3468494a19f17842f7843aa19b1f743c550cb82ce13aa864c08700fe11b2863c3f70ec9431636d863d0426163a861c5e70bf609ea218c429086217f2199c05302ae0824044432b86661a3c19550c1847e105c37d85d28f47053c07f84a3026d0cfe02e805f0dc20cfa0f1c1cd00ba017c3d587cd0f46081419f859903c542fe27586b10d9a1a7285ec48309121a7285dc25f03e942e6089869ca16f03fc08d50b58dd2174c2e786d908c613aa859c1d303f10c1e11c802d02120c1c858c56b03f142be2b685d2a15b0194030806703be1e8c3c487752157047400580a6a13b0194030800d00224272854c4ab027d429e2c285cea14b1e7c3b880aca1470c7418a869ca1430c8434e509f8f461dd284ec0a72137419c08d50998202046a84bc06100ce0a1c0468203014e3e2c3d350958f06046a849c5690d62118c2e9479b840a1dac3cd5091811a031a847cf8b0151423604980e9019919de75e8ee10ced19e634c868b066119d638786750bbe1f5c43186768ceb19d433c908b9e663b4e7698360a11309fc1409087846a07e2842c6bd0266420e1868311046e07da75bc0431d6d11761ff853d01ca1172840c8150dc941fe2fc856088b7039406d8d1288ab1154030845aa0fb0ffc65444598432116283dcc9b189215ec658485d880a217283cc1cd03bd41de13a81f6a0eb2f3417b8c38a0e7010c01e8438a0e31c5c1728edca0df03ac067506d823a1e0c3c7506b83463462834c2e5065d419e3b98786a0cb3d6c40184c8a0c73ee4763506185ca3f4282fc21306694176086813e9f9b0914815434986923f3282dc6d707261ce275fc2491d7d4166172869ca0af1af434e505585ca0e1c763505383ba1aac2b15021870e4082828c345209f0b7477f504d86ee210a7e6c2dd1f99412e377858ca0430d3c1d7436d8e820e2c810836d0e4941261738214a08f0d1416e9036a08b0dfc1248728a0870d3c383504185ba0d24185503f849609fa81ec0dd015940ee0b683669f1b1ac47c6503983e60c4281bc1331dfd40d62ae83c49fa71aec7e94f2d8d763b7a39ec38b0e761cf43478f2ca067024c01950158c7e4052816c389205940c60f98570a05f096c1b8502d84aa3c2a815c0c50c660a42814c0bd0c3e092c160827ea04f063c0c98dbaa04b070c04450238bf609fa1b6c5e10bd20db2810c67f0d0e3cb439c501f83aa00ca80ec6bd0266125280dc3cb0921406612c8ec6a02f0b7c186501587221cfa809c1f3202318642bb500f883e400a806c1771d99402e12382db06cd1a261278ec688b31a2422c50098c0e1a9c38d40d181360342803c25904b612ea802c13309253d9e20f8f669edf16c47b74fd187123f42801c61f017a10ea800c47309213cbe797871c9fff15841e0849086e705dc1b94ffd81de0ab27fdc4650a9d3fe61db83e89e7b04cc1708f3d09313fde38e8f6306c53fd631d86d30812105c2c64ff388e212427f8c18f1b79032612b80c905593fbe0868f089fdb0f0c3ee80689033206441f4feb9c52388c2518d989fd3071c2a74fe78c2e0f4476f4fe5866e))) (q (q (ReplayFast.packedGroup 6 0xb8c85e86e90f471b6c2e74791828603f401687a30f1e1e0c3c88e670ada07e4177811c8f231e8c3c7878302861e4421f855d05de07e2194d1e51cbe08ac73882231c6a087472683291b46315462b90b1020e0c1c6e98325034a3992903c1a31a511e461da87a30f220f12902c167236542c68f290b105c63bfa858c021003200b401384bb23ca397c1158e71044638d410b81f9216215b424c511d805a0854174911c8b07160c10a86390ba1425626490950ffd480e2b685cea403066c6f951e58652368c8f28df3033239cc1cd8e64a3ff1bdc73951fb804e47ea8fec169082e472e8e584eaa3c7009c0cc81af23c637ca8face6b080e0fa28ecc1f522a207e22b5c40b07d10ca610b8c5518ae0ca472f831b063a393410f82191ce247cc71a4329a3b2315462b821d044608ac7268e351ce20ca42b590fe8de71bcc87f51d9820a47640878efea3b3476473891f5042e315462b831b0db639348f982191c6947660868dd30456397c8ec91f7a3ca37ca8fad1f51ce2087c1158e4d0636397a8fac2ef020a35bc0338063042e03f462a8c5723ee43fc35d86b323ea173a8fdd1ef23f3033469451f785de04146b7810d1ba6043c10b8021003219fc186815b23ee02248ec81c31be547de033806301fa47d620584111cd2399c08e87870fce437a8f9c111005a43fc18290b0a3e334a48f7c1970322368c0868dd2a3d31b848f451ed81c202a28f5c08f015147a68f28e5ea3cf39941d08e72a3cb0e9c73951e39a52478607580cca3bf3f1c69451dda11a34a28edd0ff027d47660c781931b460c6473251d782d23be28eac7930379473e082813ea397133c8e591cf1be5474e11c8ef2a3a30fa473451cf832a066c6d191b71ba5473636b873aa397151473951c98826150c27551c7809a431a8e2c0190042022200bc017003e0222182c30505fe1a72855cf8b2155470e0a682f31dee43ce87981208f3f01341da8fec83c3019c132909d03c21e7c3d087710f0e029c005811aa383052c84c51bf806e06f43c987950f0600163b280050235451611691448ecf00dc3b351bd806e053c1ff8766a3770ed42bd83dea373023405342d18c260b428dbc15d20b946d623884bca36700f407880888fdf0f0c3d287eea3630404866509f8156427c83c51af810602142c385d0a35b102c2c38f76a15f1044857456b8ad60c4a8d5c76923531f3419d51a780960fdc2bd8769234b1eac1024fa5829e046c7d284c6a347088c19d51a1847e08dc2b8519f88e2134c3588496a33b11b48cdc61108790a5e04d8297019546662028ff89dc703ec77151978536085401480caa32b00ec1fd8f5aa327386c14c832ea323026439551898bea46228c7c05100a619e25dfcbbf185231a417b8bbca31b035c5d2518b8e9a1c928c4c281210e09fa8c3c6431831461630e91838d061cb28b9c0e10159298e179814d023929862aa855714be298c2cf8a609f2f45cc7cb8c38a3030bdc83c4bc982a6052c5e4516781d2459a8bfc041007a0a028bbc5f50d3215542ad868304fe09ec3e79176a2fb3d6c370917b8f960d0a843c5550ab6421a8bcc0e701b22e928bbc30d03f129b65368a68977f45dc5df82f1176d45de17982f5185545d663f853d190145ce112821f184930be01d8039185d45b68b68762a2e303740728b82a2df1d943b1877121571e0c855516d8f0604828b5c3031e2145a60258047172d459e04980caa2cb458c631821b1899458e114821f187945862ef87d706cd457e1438baa94db165c5364f118aaa156c788515d98e61b84657515ba2b62cac2d18b34a2b716642cf8b2c8f7f3b843df51598abe30523c8c7e70f21455e026804917c14556607853918e5453e34586970aae15641f584b8a29b32ec65986e118ed452e8a5853d0a7632ba8a5cca70a723292880c5550ab608e40fc42d185a219a2405c80b0ed11f3e01f87cea1cf165c850cc39179a0bd463a503180d21f741e34fbd8aaa155c03980710b9924be2aa85571252249c2cb892e9eab0c4c1544ab18a4e2ac2788c23703f12b9e0a5821f21cd230e3978af515cd22e66078c0705ea2ed2406c22f04291f3e08380950e55162e20a865f0b1303ec23644b182ea05c401944af8c4a1afc79943218d7640c202dc40b1ea9015e02480571a0d016678884c680af01340258d3d1a4e12bc2c385890b1622e402b86fd22021bfa02bcbad175e012c693804d1a7a12bc2c588b90b0e428425880571a920c8410590bd1dbe15d430c914480af12c42ae804b1a4e0c6c696804d1a7a12bc2c38d4d0af2015c02d80590dc216ac40687cf068112c6850804b1a4e0c6c696804d1a7a12bc2c38d4d062634942588d490dc2230c4a4c2f11a6112c60258d2721420c4c6928bad175e013469e84af0b1622e42c38d4d06421a7485e8485096122e60268d3d0096349c25785871a9a162c8508baf175a1a1c35c831b062634b4692914d1a9242f424684b19a7612c467944afa142012c693804d1a7a01445d78bad06520c8418d8d2d117212ac25787071a921ae41898fbd1a4a45346a648b99a5a012c693804d1a7a217469d89490d621ae41898d251f7a35348a6855f1a9222e4246914a9f7b08cc8a74949809a34f442e8d2d0096349c5d78fbd010e10242058fe11a9225248a9c313228a454630c8ede9293353469d8d250aea) (ReplayFast.packedGroup 6 0x368c00c818f1be5016e20480888033004c0af8019238a041c6e981051b4603ac9034019802604146d18081020e374c01381a323f1004e1e3813902b204d40098e71022239b4201805b1ade0ca407e802100321d9c08d804d008e00243c38e691a521f9c0758089080a0f0c7334139826a004c73881111cda100c02d8d6f065237cc09c8e6b0a7a46fa09cc3c7021a060c6b78135002639c40888e6d0806016c19480fd004e03d4374413581a60f1c0108019026a02240ac8df301ae03741ee4135802639c40888e6d0806016c6b780fd026a39ac0728df31cde14dc08d878b100a47a42664135881a399c6b7805b022239b40098e71026a39a41da80fd005a046c20187870f121f9c3e683c50aba157c71a81f905de0cfc1a28e5e826b034c1e3802708fa04e48e284071cd6033409a447d81a6004c73881111cda100c6b7802f08fa37cc3c891f488fb0f1c069815908fa47121e3c0131ce20444736840300b635bc19480fd005e368c0248767078e12742518e6907d211f62038e6b01c2036c1eed1dd19a90f1e08d878b100a100c84a84c70dc206ec8fb8e5e826b036c6944111822237cc09a8e69081200bc1f484ab0336368a09ac1111be604d4735802723de3c04694413580b6004c7388d6f065204446f980e507ee013409a42078af6081a088c05b1ade008400c8167022239a481280fd081e4334733413581fa1d9a088c1111b46059c01080190812022407581b11a5104460b38021003200bc62a8c570222043c09a8e69081212ac04483ed038a42fa09ac10d1ba6004c738816700b635bc01b83290042006409a8e67081e46cc0448cd501a6023c8e383578ee202a2182cf9323d904d608691b11ba5016e6b7814100ca052c0a1814f029a37cc6d18e6d1cbe04346e9805b19aa023c1828e67026a39a41da80c31cd6104c1ab413598aa315c20484ab026a1bcc8e54305821e315462b840f217a04d637684ad2395030e86d91ec80b735bc0a18da3029a397c0a78e6d029637cc0328141002639c4013802101e246cc204840f082639a47338e6b076a016c3f791bb0636393202dc44523f1004e6b780210186004c0a5814f1be60a0c7364013818604d471a8d6f004200640098e6d082e0a0c6f9805b011203a48f8405b82d2397c17a80fd1cbe0ca487b4013860a030c6b7832901fa046c3c087870ed61f9c1ee8e6707f6437c1e383c31cd21574009840b00b6173c726857904090f7607e811b0f1620143368329004210bc7378e6b237a0ffc29b80d301ca131c75b8df3093a05646d184a3233239a2182c1350dbe47fc07e8d6f02361e243e68e350652397c17a83428187030c18286ef1ce50c166b7866d19aa030c1828e6d029e0f7407e8329005e11f437890a70ece0fd48e843dd865203f41f7841507ba1d9a378c49d19aa03f46b780c3060a39b40a7811b0f021e3423e91c5027204dc6d1447d81fa053c08d87870cda0ca406991bd232a39ac733856908ce174a182c66d065203f40108019082e1bc42448e670fbe368c0a183050112034c3b383f908f91f7e20b866d065203f4010801902ba022406987df0ece0fc473484ab23951f7e0868dd3011e006420b802102ba0224032814b029a37cc72f835701d647f47358d29093a12ac73483b50fbd030e6b78c5518ae030c0a1814f029a368c7368e5f220a42c487f40c399aa030c06990a781aa34a401380cc818733546b7866d01fa0ca43b383ef02361e1c3b98027005e315462b80a9001e023c0468dd31a52043408a81131b461a740618e6d095239a41f98e6b1e0303bc06640c381fa0ca43b383ef023600dc01780c31cd216162c283ea8cdb01248538da28acf1e243e683428507105c90240c387ea030a13cc2790bd20a0a09acd6f026a368c8ef90a70cda37cc0ac8567065203f400c8f010ece399c0698ef3219a39a28efcc5518ae053c0a68e6d1cbe44148f990b1895a47f2853c02f009a012c7348e4d027a102c2c383ec9e0304d46d1866d1be605642b38d6f065203f40108c5518ae1bac75b8e6901a601343b3479181ca052c19480fd004e1ba63b3804723f119b609a8da3021a06546e94567826a368c0178c5518ae0fbc3748e690dd6399c1fd8e6d09560fa209acc5518ae19b4734840b0dd6399c09a83fb07f239b423ece6b24020d5e0b380f923890c160b39200826b35bc0a18049065203f4013802d026a159c18281f506ae1d9c05e8cd504fe035412580cb1a510d5e0a18049065203f40698766860b04d42ae8d6f18ae31543368e690dd6399c0a182ef087e1e1c3f383c6826b19b4734840b1ade050c0248135006e0ca401681f905de0b8c21f87810f0e1dac7ad80d3060a3c0418685790b0e1a147268117040e03048ef43058032034c779802d03f2102c0178c5518ae0d5c2e78585060a11f41f446eb8816009c0108019005a15b425d81f905c61af477f869d0dd6429a1eec0e11cd5030e25180490652009c3c087870fda3d6c1ee80d3018647e2336c66d0dd30fd41f88e6d2162399a336cd6f0286012401b83290f2239b420b90b11cce0ed437480690fba40d4016866d03f11ba601380210032034c04481671be6035c8fc466d9ade1e4473682e3082e009c0108019005a315462b84bb0d7a1ba418691fd0cda173a858c417004e008400c802d18aa315c2b684bb03f2)) (q (ReplayFast.packedGroup 6 0x3c326d7c0411e051bae17186ea85db3cec1768f38909302f42aa841f109210f42fe817102ea0f347b547438d961d0a6d6cee106c1369e35d81f31e4e4504128824d00660b8c09383109b471d3c79245d58baa17648454d9f8db6164a6cdc23b1ee5354e11a81f4998f105432f823d0ba52f7e0a483b509460f148a484c88aeb1ae42ba448f8822480a243c487091e1a7241dc04902921d923d3c1f51e5a07da3bbc6af0ae116e632a827705ad162e033805f015a43641e24585801e031a108c053042200ca2c0c0ef1f8d13de2b681f888ab08ac19fc1550ec9078678191450d763f9a050c1550dc21332004c03b0fca1d9400483c2813b03b47f14097812e36b41fd8db307f236c404e80971b5a0fc46d783fb1b660ff46db83f91b620fbc05081e11aa600fc0b1833f012e36b41fc8db51b610cfe02a808908da46742dc8f7683c3025c6d683f11b5e0ff46db83f91b6207840208239067e36d4779433f812e36b41fd8db309aa01f405083f11b5e0fe46d883ef1dfa46720f0cd9b012e36b41fe8db707f236c40f0858b1b4507860508cc7012e36b41fd8db307fa36dc032806100ce09940f0909d215a157417a80ad1b4e1dd486087bd052f190415f428385ea0482050c0971b5a0fe46d880f507fa02846db41cb9f160ca2084c4f7037902861f781cb08d902762a08db8812f025c6d783f71b6e0fcc6d883f51b66122c6a980a11b36027411f8233047a369c6cf8da305ea073422a8108813b0f5404e41cb8cb636e204ec0971b5e0fd46d983f71b6e0fcc6d883ef0139028604b8daf07ee36dc1f98db107ea36cc1f7856d047202766dc865b0dea174a04bc09700ca01840508d85013a36dc2018db3085e331c04780a90ee21e1484c848b1aa5027604b810907de3c342c38d9f0af202740e58029076e025c21690e90b02366c5ef8bdd067e17f412682530952368c132909719fe03bc065409d812e0274084c42f198d02761f783b7012e10b487480a11b0a16046cd804300c2019c5ef8bdd011e0cfc2fe82830152354c3b887a91e1a15e42c38d9f039a080c14281091b461ddc67f80ef013904267fc8f0d0db20edc02a8043047a12a42c58251212604240194139847a3b8a050c139052e354a04fc0a1013e17f214bc3ef076e025c5ee8bdf091636cc2018db7085a43a408380550086109c2fe809f0066075424784870b0a1a7209cc139198e0a5c6db84031b6639342c08d9b00aa010c032806100ce0fbc72f8d9102ce399c3d38e6b0ee21e1408d812100220bd46d3883b1df2368c6cf826503c2166c84b820319fe0a147f14e6b865202a467f808b0199399e032806107de3e2c3c1811b0242002c17a80a71b4e099441d8da29cbf39340cf8fc719fd393604b8db581f203bc6c88cad833e33fa14bc13902320cfc66380970b02366c1db805500860fbc5ef8bdd21d20a5c21685fd013e00cc0e5824d04a612a46d18265215a0bd46d38e67047e3adc0b2818c895303ec11e865f05ad0cfe2138096852f0fbc1db809721d204e466385811b36010c5ef8bdd005a0a0c213842d0bf90a0e02a806500c239343c38773065202b467f826501de0a5c6d14139885e025e1db83ef1b620ffc6d984011b6e122425485811b3601540218bdf17ba04e42158433091642f404b80fd067e32b41418186995b354c0328067047e369c17a90f68eef019c1f78287040615e41f5409780aa1ddc04b901e8eef43a42fe46eb85c200ca09cc581198e36c42008db707fe36cc6cd83b700aa010c1f7848b07aa354c375843b07d246b426a84d31b3e073409c823f047a369c6d182f508ab099485641399b6a14b466385d31d6e19046568cff011a04e422387770ff61152656c0eb03191bae2008db707fe36cc032806107de18448708da705ea04843c38773065202b467f82651b4603b411e8ef309ce174a2c0c3b700aa010c1f78bdf17ba397c2c08db107fe10046d98db70ada08e425490bd0916074c37590cf21ca07dc79d861f0bf916061f78ff91e1a1b6473583b7085a01540218bdf17ba109c1ea85811b6e100c6d984cf217a074c01982e3062642cc65690c88b030edc02a8043047216042fe81d1006607e409586ea9cd70fbc2168e5f17be2f740148ff91e1a39ac128827f01f608d400b84d51b66100c6db84270b0217f2735c04307de3fe478684710db212dc26783d503ee3c0c8648239195939a61ea91269ccf03e40c64e5f9cbe10bc6d84e5f876e015402183ef17be2f741ff84011b6636dc245856d047212a437590bd03a607dc05a80329c9b426408d8d8501fa027c0194df38c2217f26e9c1591efd35be36a8f4a8e871d0c7a94cd582e605bc3954c5781da0272576c2dd06151fbe2ac85570d2e1a2c25987df880e0faa3c8c791157a147457647918a46146456446f3846e09e2157c08121a90a9e15785f1054d1bc631482908ddf154c31188268b6316c4862468985ca0e1c34444cb85ca0e1c26546ed81d63f1a374c3451e0d19b6343832e89970d3c197447d8c0644321eec143216d0f1e3a48f4a826b3d6c40184ca802704d46d1810d1ba6004c03f8027019a06ac694433f822a42e2194c08d0271081e2e482018c2e3d7209ac1351be6478c8f3415f8516081a09cc0d5015104d6009807f23f504460e68200803300ec1fc8f5a8027004c08381051ba6) (ReplayFast.packedGroup 6 0x187630e8ebaa49716bc7bc524982961d9a923c239061149161ba89de8c2b18548d04849a0721c5442452438b5e15ca920c627089e191291fc6230c8948f61248360a2a31ae48a8523b889e192291cc6250c8948de1ea90988f5f0b3c05e83d50f5e3b2a917c6bd092212541e7922ea46b0fdc7cc5233839e13da918c70f048e18142ef50e1881e126265ac61108c6105c20790e119693dee7c08f7aa45f04c4044522d849609ea915c24b0c720b0c154522988e2133c80e5227896e1b646d846358b3e1b222dbc4630a9d09de0e383b084e709cc13b85fc8b23071c1d9458d8c6a16421f2c5b70db218d41f2858ca44b118c2a64fcd856a3f32911c0b3084210ea910c6171e76488401951f18c4647c2910c3cd0869487e2ea846a84db091415a826c9e471d0430d48499e462122858c5a3216141ce3089072a43b43742c950cf8bc2433a38dc6030e35433e867843d081a11b290dc23b1e09486603e82d6a40f481c257420f84a6083a90bc37b08d53db606c8f6ca42b167c2be484386fe210a909c5570b9232ea7d5c601056a414c7d58af2902f0774829881705f948461c28f328f7f0b6c12381dd06ce1efc17e520f8706412a414c2c91051483616d86bf21170e0431882492115482e1b388119dc220426d1c2dd068a0cb2307c60f1b4546fe8df85ef1e3148260cf8d2ea40f217c3e9904aa257106c895520385920a9a900c5f104fd47fe3068edea3fb083419651fb8d36177421184faa13b40a44cd447f88fe427427a51f982ea109427d51f78a4e29da309c61304fd1aee2a986baa3eb1664829487186f2091c3058870a37b0e048de51f3a0c20bac10a4b2b8b462caa104c24b0c7e0b0415682a9211a0824106827f04f218640fc51f18b3e43947a48646a3df0dfc0628d34a183092c16090c0a3db18042ef51e9830e063404a81789ea708bc7a951e786fe418a8f2c0f723c708bc16b51df8d0615546d7830aa3bb091c1bf82b52055474636b838f078d3afe1bf8ebe8bbb0b9c2ee484f9e3217bc42751cf9d2a3a643708e7aa3971b5434e51c9808200fc18851bf8daa1cfa8dec6311e6546ee11682149563149455851b188ce3be255fd1b10a4e147c55f51b1961e147456851ad9a62067c7074f4f8e2618fc7a751a99a6206c46dc507380f6010c01e8075233a41ca4e9c24b1d95273e4e7859913a5469e87b843c868f0b7409683470619468602180410aed465e36a84b29c1b1b8470641f3856607ca8c4c41f0875429e36d832c9edf1b747b74135880604d20ebc2e703ae08340e885ef1d71083e10790a6a303185c21c51778abe0f128b0c4010ec90a4e0258047052545263d48204a25718cc2ef512980a601542c95127839e0cc2891c1cf042915fe311859f0d8215fa890c44b200544760bb810aa1cb167c36086e4a16f0e4c85b5041a0be0faa359c6b320813f4e05e90e51d95353e23c869c8d7718b441341f38d7636cc19081f31a9e3f4c8d0841104f202dc78251178062443e1e690b48bbb0ba4019436589e617741b2510784260cb2859d0c521663ad2881c3170559204e4098644a1fb18ec369858ea1ef179c2fd8280a1e342340c45039808200f413c4ed982f2041c0c643958c7e0e542e5402f805e05e26a7c6bb2071345668b81b11b2132b60cd8cac99fb33f46c781b11a2933f60cd819f19f933ae05e818c96c7353c0d88cea96b31aec76c4b4f96c62d3c2cc8b5896bb168c5ae50e9885610cc2fe50e38bc243862f78434a1bf18a43234ed98c2e3b7c76c8570a1bb01541f38032a1b708c410a50d98b2e2d8286ac15d027d430610990fca0bf1b6c82f50bf8b3e2d3257ecadf1646145457e4eb985523ae415850b98056033285bcec90be2172a7a2c6c10c46167c2bf88190dc93b167a285711d8a15da76cc1eb1db142d62bb914303e942ce11f840b0ba542c645e88230ac6098c32350af8426424419a832d005e056c09f50a78c7a0aa4890858e83af094c10681d6a13f181c3538562890311fc2588ecd09f2120484ec425006511fe23f842309e9426620f80bd0c3e10f27edc2df1fb53ba62328ee8a103420425750978e1e458284ac6250c0212bc2d1910e9ec318f486282130b2a3d826d6c63904960b0c30982a9062609ea2edc84d0bb636b2849c24f1d91424675a856b2189422630f9088a0f344ac323507786f6091415a8ed515e63cbe3d9885888d73cbc799446988d211aa831d10d1ec64132825c2db06ea448a812c14b237d407e2e29106a0271abc88b4ff98e2e418a7e7c22323511e7e1f8879e9f73086484f4f8d843e469a366c5570d993dfe2f191769eef053487b4f73881e42d222ec15308b93dbe38b8fb897bf0fd45ef4455880611520afc21f02bd3dae668911c866700fc19945b9847a16e20f0c04103c1028620180a0850705341414dd380a2374a576c34515d91bce11d86f28b0708cc2c14f5d843246027a9c0ed232d3d2e0a5811a9e7308fc8714f2d843e43c2792c22322053c363688f8c891f08e424744f7847213da781c16723913c060ab91ce9dc708e48574e71843241e2737c601209539b62f191888d9318b43644e6b8c1a44a2733c0d52121397e11a907688b7039c22d4e4d8d5e3dba6dbc6b91f9d18ae362862a853308bc14c48358da220d202bc04700ad36d636990dc9b671aec8094db1880a)))) (q (q (ReplayFast.packedGroup 6 0x1c0420b8f829b4f04348c84d298dfe1cc4626c5991975205e34585550aae1a0c2e482330e02105c2e64349836e31342aa868b0bea1a642f185570d0641546948aa70e62369c359881706920c2c0f685cd082e1c041d48f7c902f44045378e6d03022efa359c5950aaa2d442ad89d9079a18243598a6f0d562efc16d83750232205a6d3c1b7189a34a439885f520aa2a9c2aa8b510d161a6434186ff0e9a0e841d48b67065a369c4ec8daf23be0de461581dd14dd369e2fa85550bc6156c13d827f1c3607e40c083489a5317d482a8aa70aaa2d442ab8b5b0d161a642f186830dbe16642e48c851a52461439289d907420dd419691df14dd34a65b383771a47411c5374c4d8aaa2d442ab8b5b0bea178c1a783450b921cc47888a6f0b3230e460f81dd07462d9613d89d89687457c6264b41882611b2578c55515e12cee1228faa966f17d482a4b2f882a07ca58fca7114ca16645354b0b856a275a578c4710d7241c254cc4131ee91bf626986fc91ab177476e484f932a149c427874b1345213e291851d0a4e265c4cc884f134523462e285c70111233e54c88d5099e23344678f670a2a234256dcd4508923ab254cca991ece2342566c6d508f223d254cc50311992146360885094b3348c6e046d38c761b4c8944a0f8082474a4e4c75118cd23d6028805509791fce47b88f5006516ee36885ba80b7015402d47318e62144456d415b82b64172398cf67163e147c398458582a23e621efc0690eca1fcc3be858507bd1cc63748b65071e1cc2499c379048e0e04498c6310641219e30592168e6f1b5c39b47318e5e1b5c398481b81963f8c81747af8e964732398cb650e961cea315cf47103618aa374cf7b1ece2c2a337c66f0c362d02337c0d11ef62c2c566884f0a462bc2319c55123d917fe059843c86ab15443038f411ec90b0e1aa836683e7155c2aa85ce81a3034430589c90c0e2cbc2ff81f30f5e2cea068c2c301a24a2c54c42c3968634a4161456590aa22f482942c396861ba40f98b3b1686034454c83210492091c50789c90586213475e8f47166d0b0e0688a99048e27241248a0f221a0b0a0f9cb4303e615944e443218e620c843398ed28acb034454c856510be1d6c23e92888acb034454c8379048e18943018d2906433ccc337873083e72d0c30180d1153207cc52c847d06ee1aa442688671d7a18cc50741f396861894301893305ba24c442a88230aca1864190859503e6191a2b2cb2f0d4e180c4988855117a1af457681d90aca0f0484c8abe9263034454c8931165e4a2c7b24931926624c46d34ec99ed2085259bd0c1166d34a6068838315312a56301871c858729641618f65165d1ba63178acc8c67430459b83831e8d0eee2c9858f077615aa068c0d1101d0f3611c81f681a303440bb8b0a86e70b9435e8a9486db34bc70281971b550bb66dc81971a61034628f8b4306da2d041c58933126205bc0b982eb01a200ca12ac3cd0879034617582ed126624c425d83cb01a21264099825481a31af435c80d084ab445c068cb2f05d6034417689c914b207ec1bd81dd1c8503461be89331262034452c86bd05be3c2c8168a0f070a2d0c36b83451ede1ba4780901681a30dcc56680d106fa3b22068cfdb16820bb44e4837b06fa090c2f8825501a2283c31980c505ca1b5c8e8905b16760ad476a88550f6a0a3c0ff832d074a34a2946c23306553f6e1b68373968641841c28a0e85db0dcc597893312620bb27bdc51d15990dce7bd855d049e02f484482eb251a24c449983730a3e2c2a7bdc61f126624c47ed817302de0b7c35e824f213e04cc18881e703da00cc25d8499203a0f240b48f7b01114a3e04a8032a51b0e2c5a14d4f8e2a353a2edc38d05523f1409d834d065517562ea921f0bb61c72945c3772513411c52c52718d7a010401f830e9f2b2bd47ca523d8b2649c42c74f639ec648f2943c38f0dd14a1668e81af1b2d1e6e0e6879b1ce1469e22590f7087144b630f91a69e63187c798483386f220cc7b18f6487b71b0c1ed862d22593bd63618ef4a50718442319281883e10d293fc5fb086949f62888ac8a25b1664896427184e2037c135527b8eaa16da7acc151037a3d6419d52798f760aea895c249225519ae3aa866aa0db03fc0a1906ca4ef1e843e5454d838e153293ad029136149ce0bf843a8de3091415a86f08d93165c364523f8b2e48fa908c631242149c620582390ba5441e343867f220d195632a85fca4df104c2c4526d81d6032a935c6270c5227fa5a9c59f0b2e2d4a934c4e10d621c02405c80b0b592a2620483ec94f329e47b38a88a4cf0b3c7654a9582660c42309c2cf0c2529e653c8507152949960869259813205e2551c12f092529e692c874b14f22a8a931c3cf092549861158f98a4bf10bc249525da11a34c292dc6b907aa10dc8a18ee8a4b329e45519257871e473253cc52714f149562078043009e03b46cd5253883e41ca176c61f049e3c9c05e83d503d20bb421e509f82661af480b45f9a13e17e480452518782493e08c8498905f03fc3b342c384960b0c41751f58c1247d2909c5552425477e34c91dea2ef0ff48bb51178c2e445a839c72720e543061c690c0a0a718248294f39809e3ce287dc04b21f53f963518fe49e7b1a1c79e524786a2491a916c2c124593ebe304905303ba3eba926c6110cc9) (q (ReplayFast.packedGroup 6 0x10c24b42fb8b2a0d2434189c905f5125e20684671dc90bee3e18b610aae15545a68b550d821a842ca85e3069217ac33383370d2e17d42ad868306960d140fc8b1f20aa09ec55089d106ee0b6c76a8c2b18aa214c13287c1102a2df417d86e7085e046425f84968f870cdc5b083490aaa155c1598cd5068a0e941678b1f166e1f0c4e8837b190d1f0e75d859914f21f0c4eb4ebb93ba2aac3e1c37b0f8533562ca83490d062722633ccd51e7d2d861a486830b2a15545ab855716c216644e48b68902f1a2c34c85570ab60cbc14c86788e4b456460344d7830205ec7da43498aaa155c34183491e2e135c2ca8f3318ce1d3486c8b5689af1c942aa855b09ae0bbc40b8c751d7646140fd90429d771c9440b8c7509ae0bbc34586990aaa3aec1968313208730e41788c849d773c5c1c38aad1e2e25c4392881718ea135c177918f0d161a642aa855b0ab2321417982f106ea2f3461c89df062639b419880b11e95205e26b82ef0e4a3c5c34585f50d3215542f185570b92440440b832d106a2efc8c98ebb073e2ab413d8eada0f2277c4aec3751855205e17791010e4a155c2aa85c9231e205c37a91cd177d135e392868b0d3215542ab868309ae17244ae9043047a3e0c20b8701073e0cb475691dea0871c94817d18f0d3249c42fa85550bc6156c341830b22320f343958f7f816209fa4aec5570aaa172478b85e30d06462c53944d78e4a463c78b868b0d32155c2ad86831f5e25c4539830d0616410c0f68f7f05822574166821502ae0224196839f1e02319c5b4902f09ae45327bfcf170bea41545568971190a1c948c7868b0d32178c2ab855b18c609fc7bf8c0306be324c1c68215144a0cc45a1810501261caa821c6830e4a1a641858f1706921a2c2aa855b13be477c0fb832d046a0e3463182b514491c9678b83490aaa178c2ab8683069e0d1478885c91e6630e48218a73230a264c642872504c60e9463150438aae15541a785c906923ccc1a28f1118723c5c2fa85e30d064154642907520861cb483ccb5703ba277a821cc850bea178c8c2827b050225d455683970f9e324c1af8c029e2f0d242fa85550bc6155c3018f17066e0d3c1a28f110b923ccc82186a920aa32141bb837b14f22aac4d186230d8209ec1599078a0873ccc2ab85550b923c4419b86030bea178c5328a6b14e21a9c311921321ca0e944238c8504f642c44c94f178692463c78b90bf2086439c8af8c75179a053490b90a11872088c19d8f770f8e03f40808f8b0e56300c04a809917120ca45d552178bea15542ad9268a2bf0d2478b90bf0bea15542ad915f242e49a68438ecb03f5457e2aa855722bd485e78b8bbea3a705440718f12a1cf15542ab8041119225348738956a087474c82151ed85ea3dda821c68b0aae15542e486830e02416c34b9043236e3b343c851d38aae15542e48f170d2e1a0c8c1c6f5092942fe34c868306193ffe1cf832c9e2f3c5c7ff8555208e29948c783490c061a2c34c85570b92464c37a91cd065a20d41be838d217d3ffe01f918f0692180c34586990aaa178c2ab81290e563c5c2ca85c923261bd47ff91cd065a0e348c186450896488a8e6cf75025e1a5c34182331d6e12428c9d05b0aae15542e490431e01405e3a992689e2f00fc8c781290e561c6480b8c751e2e40bc29481c7183e054404580b3171203748c8c10901513c5e01f918f02521cac3418f17091617fe2f985e30bfd461e59c84fd1639405e01f918f02521cac2f985e3202e122c2ff4f418ab615647a051838c52188c50d515f94ca165c5355129868a1a2c2fa86990bc6155c2ad832f0cf20e348ef8e1b042942fe50b90631541416e3458699065e19e41c68f7aa05f1d5c909501786921a0c2ca8f171e653ffe41887eb0d2e1a0c3538ffe9fb703a404442f985b60ddc17c4faf8bc6460a7d5cc3b18ca09945c54f7d987631dc17a8bce9ef708cc6684f758aaa155c040807f0b993d2e08280329e67155c7994f4189623d0a799cf330b46165c5af4f338aaa155c85f8b549def190c632495d8d1617d434c85e30aae156c4ae4ed38d161a6414f829b0659370611a81f69a53307c8c38c0a96cb07744ec495da32619e23e1c2db0d56091c0ee8af30f860be2359c00b1e950d262aa8b510aae2d6c2fa85e30ab60d2482a8aa70d6634a44ae834b068a3b4c0fc8b6492bb15545a8895d12c2155c5ad8dc118d2304462a8c850456054407185990b363c4a6e0cdc114de0dd41bb89d9230a2d9a6e0c3b30aaa2d444b1895f0aae2d6c2fa85e30d0637042cc87310e9a2d9c1bc89d904fe3b7688c80b10e55370634182ef0bc6307c63a8c6302a2089c0718ef70f961eec15f83790e5a2d9a694c6b30aaa2d442ab8b5b0d161a0c76e8dc1072e0e7c6944edd8bea4154553855516a2155c5ad86990ab61a0c16282c103ee2764769830b14de0dd47cd4dc18bea4154553855516a2155c5ad868b0d32156c6e089d91da62036406832c9da70cdc1a783450e6229bc351859906ea0b6c7d74dc18d6617d482a8aa70aaa2d442ab8b5b0d161a648c282cb16ce33441968da3069e29bc39883770b323212359c5f520aa2a9c1a4868b0d3215542ab85c9069e1acc6e0832d075608cc756c2c119a137062ab85550b920d241a78dc10bea415455386b3073e3b2a6e0c5570aaa172434586830766) (ReplayFast.packedGroup 6 0x12c10f8762969b00340534b398d321a0c1869086963b05ec0828b1c966f17cc2f18434963f08f432e85cc963b01447da4ad984d239c2414d04318e9135e06b80e31731131601f84d680d717ac2f184c500d63dec332406b80d6178c651882904662cba035c2c90ea201aa4e4c5990b2e1cc24b3c967031e06445c749738bd617d40278053056125be3238f351529259e5e981a31725257601f855b0ab2026408380328f731ee4556924514e5255e34c92710d063b7242bc7c319311d7e3af8c16906720cc2018401194920ce83e8cb090230fdc1fa8cb08f8732a42bd8c468ebf30242bd8c1e8e2332ec627857b194119e665d8c970abe30ea2e2c725183d11765a88b6514dd0d262fa869918cd02be1a480af0d061c42140d0531022412a13dc23f165d03462aa855b1b8102be05780d1047e0d2432085eb0bea15542f18557069e0d142e78b2f0bf23c44040840b082e30bc3e1905504f61ee46158c7f190231f40268281105219a47bd83a31882304410c845d088a033c5ce42819e2230ac3e185550eaa0e9c6089175166629740ee89cc84f702bc1a28a731e220d242fa85550f8641542e240d1815e0344140827b068a19e4642427b815e03442fa827b068a321482a87b884f702bc1a485f50bc60d141678f1104f50a0605780d1069217d434c8555190a1d7c7888c39050205fc79f87c30f7241e453947b98f723e823e1c5f50bc63ca23dcc37b06f228ca140c0d1015e3c4461c8c850bea178c5c4828104d2277c4c990551f3d1d7e1a280ae8cf33c4483a8a728bf315542ab823f0822173a2cdcb731816099460342d197a22e440cb8bee83db08cc10a40af86920b442cd81ed015e17d434c85550bc61a0c185905504f629cc2e2cead1559166e3458699098a0e7419641ed85a202bc8c780d106921a2c34b85f50d3215542ab8683037e070c0f6832f065a17e43a8830b20aa166c33c8a3306f2321411985c50b9d166e2f185f504f61a0c34c830b0aaa264c4d189d1110e2efc1bb8607020a06046158c6918aa479c3958b7d0446022c3db41ed85a202bc2fa86990aaa178c341837d07420e341c3830b04f607b434186990616166c33ccbbf06f606046158c5504ca2df22fcc5eb0aaa178c2ab86690cca105407c8233203e173a2e3c223044e309a262c5570ab60b4c164821485a302bc8c780d106921a5c2fa86990d060c2c82a84c5102e0b4c16782d505a2277c443899313462efc1bb8157190a3dc42e2ceb7082e1242168c6990d160d2426282c905a63344196839f06fa0b3c2fa9055015e0b4434180af0d320c2c539859b94660de464344c58bea415434180af0d320c2c8c785550bc609ec1d5837d071a07b41688a7314ca28cc419816d14a223247a042d18aaa0b44556907912b90b462aa8ed506f621346158ee103ba412c55041ed93a2277c4c9897f1346181c83140afa31e03441a486410d1617ac34c85550bc6156c2ac8041015e421c0fc81fb0626440410b825f065a0cc463a866518c60e847368c85183e0afc0a887b90f920cec17980b11e962f32057c3490aaa156c3e186990d060c340578041231e03441a486410bd617d42f1902f18ea19943338c63190a1d5433c822702ae041439582d10b8a25bc4b98b4516d2171c12f827f03da166c04983ef19622eac2628f6c8b8f034434586990aaa36bc4ef832d04ce0e345c48a2501262d0a2e2c041231e1a64341830d0bc60d242f586650cf204143958c7518c6089c17781d90d1615542fc85c51b5e0cb41d08c1f01c614bc7ac45c58bea178c7bf42d18bea41542aa85e316ae2a841bc8f7f13a102be345868305a21c0c88080af0d060d1a057c3490d161a0c16887010e0619742aa855b079a17148808041231e1a641868127015d0b4642b83490d062724020918f0d1617ac2aa85e30ab61a0c2e285c7079a1bd4168866901121d7c40b48578082463c1a4868312ae215c07c816711a227224abc68b0d061c0c32d870090af0d2434189c90ea21d7632f83b28b37104c34c8683061a058c0f642bf844e038c15f40d186921a0c2ca89c901a107b602085f50bc609fc0f680f5011114fe64e853b19310bee2ab855909560fb2068c2fb01a20d242ca85e30bd619941a487550aaa2ccc2888ad685f715540688b55129a0bec2ca859b0691034617d85950692155c29f80d10eba2d7c2cdc68b0d320b4c164859b19a23ffc8a647c3846a0b3c0fb475d85f603445b0859906921a2c34c85550aae156c34182d305920b3c0fb8cd1166e0cb41c38aab06160de47cd8b1e8b37205c0ae918f0d1617ac34c85e305a60b247b88cd108260cb41cf866281a30bec5b08595069217ac2f186650eaa03443e1453f92ae16644b440d18d2e1a0c0688043007e1262068c4bf0b2a178c1a485eb0cce112c8c78ad90b3216742cd896712d60344657900918e6318442b875d23a614fa56cc5f30d2e155c59c84f5163a140c56c47c3869216542f185eb0cca1d54333918f0f86010c2178b4d0b3245742ab8f41230d2d362ab8b5f12ce25ac068859d0b362d34657c4fd1e822c9a5a6cc73170e32bc630815501be3c4a3e1c6970d061242057c72b0bc6156488a80af1dad19e62aa867922520c4a17dcb610f860bec66a85e30bea15542ab855b06960d140fc8b1f04f62cdc1bd8f9a966f27742cc89d6892f))) (q (q (ReplayFast.packedGroup 6 0x1a0c7da8129092a0bec7dd428986be230c3f1817d03562fea0afcdb1193101ae1af845702be01ac19f8289055b06043f1428980d60cfc1eb85eb017e17d42ab8349191e0a241568857188e0ac414589f8855b0c6c0d78be28513323c5e3803719520fdc2f580bf008e17d42aa8c6f0456053427f8c5d055a45e414483df1faa165c4fb44ff98de2f1c65480430d161a642aa85570d062ce4619830f05ea28ec51c88ad0f8616641178a3d0e06103c7c44349874232aa19fc6970d06103427f83290ee21db43c287791cce0d2419f8495098a197c3be839d074231923becc59178231ac59c82831859131607c85430d160df41c280af078e11b219fc34909fe0ca43b687791cce1a2c2f5833f06fa0e140d480af0e7205ec1d48bf2867f0d2419f84c50cbf0e8c1cc8c58898b314c1ce8c6a867f122c40884ff0aaa1034194876d0ef2399c1428f8b0ee2035401a80470086156c2628dd319a204cc0fc8f970ec60cfc0a38be4898b011c05f8071042e1d8c19f814717ca0414262434989fe0ca43b687791cce0a143b887851f16035401a8047017e155c2ad8289050e0d245a18215046208b410b8c7518720cfc1418cb109162f321a4c2b3081a10bc02185f50d3215542f185570ab61a0c1fb82290ec6197c08c877b029a3b0413f908506922f5c86d8bda8693156c2aa81fb00a2374c1a4834b177e260c634465f885e010c3be877f00a23ed4082865e8eff10bc021877f091604a47da8053189205245eb477d8efa05ec3bfc5570ab62ee45d882150462051c5de477d82f6197e5dc8323178113fe206842f008e010c5c483f709fe2de406c82290cbe1df46e9877f02f62db23bfc34b16fa470c5bd477d885e2dbc0bd8b6d0ef7050c417465f881a10bc0218b710cbe068c5b7465f96e2024411480d907ee03e402380bf00a2374c0ac8fb501fa04145b68767029a2dec77c823716ee2dd414381cd018e3cb43d5877e89ff10bc1d48b8a80d7104403580d501b2197c217845516f101ae2aa84110d2e17d42f1855b0d0601ac3b8877d0652197c217845516f213fc063809116e205ec24a827f16fa2cbc1e68bbf1dda2dd227fc285050e3dec5bb406b8f0a155434b85f50bc6156c34189a500d6002c04680910cbe10bc5b8817b092a2db413f8b2f023e0f345df406b934a13fc02380c70efe1dec3de8f8b0152197c2178b79146a196c32082bd00d6086c5bb4a358f0a155420885570b9a3f7410b823916f62dd401c8283067e2db42458b84944f1a2c2aa85570d06151c23185430b923f74380465f970617cc2fa86990aaa156c341900302fa3ebc0c083cd0cbd26962aa84110be617d434c855b0d0611543f1900302fa3ebc0c08e5f0cbf3cfc1888c7f178e269461944ff850a3dec27f8c47050e0a2c62e839d191d13fe1428f7b082210bc22a84ff006a2ddc1438b7888ab15542ab845489ff13fc1428f7b0f0a011c61e828918860e6461f8227067e31242458bb9050642fc8808c2489ff1e140238287051613fc32f8c59144e0e646294a278f0a15542fa855b043a0cfc62f848b17760a0c93383cd184d0cfe1fa833e89ff1554208868b0aae1a0c2e685c91fba3e0c11c8c5918a6309c1418bbb09160e84380415f8aaa155c60c840d085e2dcc01a808d01aa02a43b8876d0ef2031c142815f1ef630241438c0b08ab197c7c1415f8f0a011c60f83f702be306c2458bb507ba2f4c22a8c0f029a08ac3b244558636302414583191825057e1fb87a9008e1a5c34184bf08aa1254607916b180e089441d8bd306320c6c609815f1811115e22b8c1d08ae13fa391c3790e4513fe22587e30be617d434c85550ab61a0c0be8faf03023cfc6418bcb2006420c2aa855b03f6269461b44578be6112c1af85f50d3215542ad845709fe1f8c0be8faf03023cfc5fb8bb3200642140fd8bf1134b0bdc4c1ca27147e0de44c147f58252131227fcbef09fe112c3f1c5f30bc610ea27fcc2f03622f4a22bc5f308961a5c0b584fb08ae13fc27e9003134a155456085f50d32156c79f908514ea28d40fd83791f3513fe34b85f302d613ec2f1868309fe1cb456344ff82d605b42fa86991f5e3cfc53e44578d2e17cc0b584fb08960fcc06d80430bea1a642f1855b0ab21a0c22b87f50fc606a463c8f3f0e5a13fc64388cd14ee488c0e380330252061a643c16d06f2400c4d244ff89fe05b453e4c79982231e41d08c869187155c6d8476f815e1a2c34b85571b6212f457a85318ede230a250ccab0a6232ca24fcc97093e12845f04c97993612945f24c9582b24172617c051021a328a60ac6f50b912fe634b868309292e86223844919310d7e1af8c1517422fe4617816b03120d7e0e3835e99172c343744919923224a427e895498f7060421e4bd1809e40ca5e1c163082613aa586c5550aae456a4abc1050e550d7e2f985e3087a32545d08bf909de17cc34b84f517a22f0c2fa86990bc61a0c0c08c1518f63cfc396852f122e2a1c586837706be0de45248c8b192e26dc1cd895697432f445e1895d174205ec0cf8c1492bb013c4ae4ca38ab6156401e928e990b08bc14d8cd09903023c06f80a698cf00dc13280a7215621b400690ad0ec531563c987830505313e11491c698830a7c7f14c2fa11a06445d04c2b85ee04725e8c11916cb1a5c3418498965f08fc37d8b2e96c3) (ReplayFast.packedGroup 6 0x173460b8c0f18160a2410b804d07ea0554262400d809e047c20680ef001a053c90d848b1836155c6d8800d190a1d7c27f8c07183e1a2c2aa8683181e1c0c37080a1169207740998a68829f047c0068661081a03bc34b8683092a1504236400d885e13fc60386970d06166c0a7800d0929053e2178b731816037c27f859b183e155c6d8840d01de301c1128043091625740508bef181e023c0b080a91df21dc4604875f0f52073410182851f61047e60f84ff180e089401c804f00863064200811f0916306c0a78c0b1a52039c296883b17a6041439585e3244514b6073848b18361fdc60e853708bd053e08f8c19009e010c2ad8559029e03845b98093006604141d28816829f13fc6038c8518120734076811f0916306c4ae8c1f183210041128039009e010c2ad8559029e2dcc0498033020a2f4c0a490fa829f30240258bef183e30642008c07044a00e4047814f211e1d8a0a7c48b183605541d28c0e823f307c60c8401176a047c5b980e10a5a197c0a6814f181e495460d465f89fe301c6428c09039a012c60f822500721d8c7c5865f23d62fba32fcc85181203b404c90fa8a5b306408f8b7301c22ed460f840109fe301c112804f008617ac2fa85e31a52199c2cd827d10fe06146d38bd30286212a08fcbb51832013c02185eb0bc6156c2ac80e9012600cc07e865f029a053c6078c1b081e495460e8c0b1a52199c296811e8cbf013c2ac855b0086024c0198c19183e13fc60382250cbe039c6058c07190a30240e680fd012603a45da90eb18221e04615465f983e13fc60382251832100432f804f0ab2156c0218093006603f43b38bb48cbf1a5c341804d0092305c5e9840505f6125227fcc1f009e010c2f585f30aaa178c2ab855b0ab213fc60c84010cbe303c115876d176a2ce401b814d181634a4333843b01ce03a4049803301fa1df460d87390dbe1d9c4a889c912891ce62078c191816039c6948c1f0802010c2ab873909a6139c42e8089182e08b4026875f10151df66078c1f0d161a0c25f86e10e061ce23b6c65f181e307c27f868b0aaa156c341848b12ba306c38186e10e72397c0c447398bd6178c69486670e61197e60f84ff0aaa156c11b81f70be6400a2d6c04f008617cc2f1840f02d23f6c21d44ff809e010c34b840d01de13fc11b8f11011205a491744ff885e2dcc27f825f01a2302c1338c1089ff303c11585571b62305c1fb804d085e2dcc050848b176a2ce40a68c0b098b037c42540a1885e2dcc60e86970d06306c24a895d17de023c05587711f1e14ac05040af80d602bc610449f8ee6200a006c48b176a2dcc021849f0f0e1dcc3d080ad0156037c0068c0b1e4a4954607449f976a013c1ee8bd31b4e06121efc23f1e090cfe217840d08aa0a245b98c0b01be122c5978bb5181e053405687710f0a0484177910111710a262aa855b04be0f342cd411f9832307c20085f30aaa155c073822908be1fdc3c287f1023e046c1ee8141029a2f4c0448c0f05f608c411b875f180e2d1c2d681dd2006273a078cef7197502be1af80af01e2150c21780f90512103c2458043067e11b2078c5f30bc610ec0788bad01260332144c289165e122c2078455085e010c34586970bea1a642aa85e30aae1a0c24f8f030b9e123c0388217061e09f41ef8db1097a369c0c5449f965e122c2078455085e03e430d81670aaa155c269885d093e173411c84c5236e062a262cbeb0bea178c13e86990d060c3c6508fab1efa12944c2449f8bc6463c80f40af86be02bc063849f1e722eb224fc55508221a5c341849508aa03e434585570e02173c03887f5075a0e3406740af815e127a250c55714da2982063c5f30d2e178c34180c6893f071c2f185eb0cc63eb465d84a11915031e0638494815f3eb41af80af0d2e15542ab8683092a36c43f78f01093e2acc55a8c4d15710f7e5c68b6b17362e645ca814d05060bd406f906718cd0cfe2f585e3067e19921a4c557009e014c5d18bab17522e5c2bd8918867f059c27f8f71073a13141ef42898bc617cc21d908d175902be0e38bad01d61a2c7e380cf1dce02bc7a1833e818f060421d406b86be01ac063835f05120d22262c68b0bd60e741d4873888af086c13382870f6d0d262ab8db117410a261af828906910f7e26280ae86931a5c34184950692103407c854308da10bc1ef80f90d2e1a0c24a854308da1a2c22b83c7015e13fc262c97300e217d434c85550bc6156c341872d1d8e233c18681f91cda2efc26244ff8bd6178c59783a707461992262c88f10de231c45d860906f2224222bc5eb0bea1a642aa85e30ab61a0c1d08399073a493413f830d1f0e0f345df80c5111d0f7e34b8683092a059c02180890d1617ac34c85e31ee20d2c82d832f074219921a4c40d01f2150c236842f0086156c2ac8051031612c48e880af067f143c55f428986be10bc05f8043163a0d7c24585571b621a5c34584b9081a02fc24f82890a8e289c3fa80530e222432144c49f0be61a5c27a868b097202fc3fa890b0a06241a063c5571b62112460b406b86be155c03580c71b62305a063c35f0512103421788c31702035404683290eda1de406387710f0a02fc34b8683067e2f8402887f5178a12542628c8d073231b463e814d05e6048219fc3290ee21e140d183dd17f605ec5e242b180aa1a2c34b86990d22)) (q (ReplayFast.packedGroup 6 0x1a0c24a812f203a44042f185f308760474064800d08aa0d240928557229e0a2442e80c717ca30d413280ad0eea1ef408f8c71057e0aec3208197031e0a147ba8ba71fc62ffa08fc5571dde32ca08ec4550aaa155c10b85c70442086c2e68c2923623092063d157023a099461b8bd5186214e4063411da2ae212c05683f51f1632743c985390379032600680930bc617cc21d8697203a2e145c385390191031e1fa80c681930d7c208845516f244045ba8221024a00340a9835f082211541a485571b622e0402683f51f31024e006835f00861a5c3418093081a10bc24a812f023e0144064811d01a6038c06e808916d62de411d8ed31f6104761af8043012610bc34b8683092a04a408f85590ab60144019808b001a155c08e806302a6080c5c2916b063636c40548c35189241ec3b881cd229104761af8043012610bc34b8683092a04bc094811f019215642ad80510066022c006811d039625745d58ba717522dac78084030a7202a424e849f098d072e1af804300a2103434b8683092a10bc34585eb0bea1a647da80ef01123ec4199832d04760aa208ec05106be1034094842f008617ac2fa8319064604747da8f010bb63ec208ec95d17562e9c5b58b9b22d2100c01a86e10fa103261af8093081a1a5c3418495025215642ad8043023e01440198555025e4074217800d0aae39b40fd8f01093a032408e8db10561047609280d7008e072c19487710eca054c1018319033a3242064c0510bd6085c7cb811d01120c8c07d80c8839704945c48b85170e2dd40a985390941047e1af80930d2e1a0c24a8129025e40742aa842f0bea156c08f81cb211207ea0e5c00d01ae155c1af840d229e2174158828922ae10bc09281cb17122e145c38b6f17022dd429c84a30943089402c41cb86be10bc092800d01ae156420680430bd6156c19487710eca085c7cb811d00a600cc04480fb0192065c2e3831717b5047e2ab835f012610348a7885d0d2e1a0c24a8129025e4074217800d0aaa156c0e5895d023e39b40fd41cb801a0d7c217840d0d2e1a0c24a8557229e217415884a1008615540e5811f0b6a3ed20e5c00d01ba00d42ab835f081a453c42e91570ab210bc021855b009e03bc01980890116085c0e544a196d62dbc4ae814e8693038c06e8b7883970a240e542b19022326c2018c9e8513054c0a28be483971d8c7c580a916de053e0c78b70823f04948ab8bab174e2ea45ca8b6b171e2e8c20181530a72089406e80c789460162049c00d06be452c41982ad05120ac4065834901262e9c5ca81cb029d024e006835f0086178c2ad85590126054c5e4814517ca041402892230065024e1a4800d036e031c2a7835f055a0a2415880cb012620cc08f84a1044a08a41d28c2689430d7c15682890942011c006914b1f31128601c80af024a05fc5f84349801a0ac40498bab032e06745f483191925031e00682b101960d7c15682891066452c0638349175632c461c8c63008e054c01c82211f310d262f585e3018e199c1af800d229624bc035414f82a600e40a740c7812600348a585eb0bc60e94063433f809a012c62242b18be6178c846843a818f3eb43378663161a32ea049c35f055a0a2404980c6855b01c403542898be615542ad900303ed031e00680cb040620cc8a5835f018e2eac5cd8b95045600e47cc81cb808a01aa063cbf9001a032c1018833023e031c0e5828917e20bc45fb42899066003410180cb17f2452c08f81cb018e011c0bf8829024a49820e5c04718ea2fd4614822502fe00e43b181cb16f5080e0a9815118e1031e5fc800d019620cc2f985e3023e49cc063414f844a3e62092c039006a2dd208fc1910019047610b8cd11f2d031e0238c0317ea031c5f8822b00723d6c8bd40cb81ca4632057c03700722eda049c35f009e01ae02186970bc61a0c24a922302521caa006c35f0aae02bc006806b1b62024c06583a1038e010c0278f410d1617ac34b873f09663c043b740cb97f2024e075848b0126033204ccbe907ee2f82049c0930132062a063cbff18061b845fa40a18aae298425089c90b46299a035c0a1001a02bc035835f018e1a5c34180cb0a8a1252065c0c71756032c5d48b8d0bea15542f1855b0d060ea41d390bf173a1cb45cc8ecb173607ec1798b9504c626444c384fd1311032e02185e30aae156c2ac86831e8612c40bb8b9d0e5a014c02a8b97174615ec1d390bf112e2552063c0430bc61a0c156817b1e86060420685470e5a1fd415883488143003405780a1018e0ab43fa865b1f79031e1af806b015e02845fc8411023a2e6408f8b9b09162e348e18b9c814302bc1af8411023a00342f585f30bea178c02780eb024a031c0b3843b1d6e024c11980a10195031e00680c7024b003407580af06be10442a380e98cb611b2050c3a105510036057806b06be1a5c3418b93001a028408f80e9067e125208fc6f70bf104762aa8557163d03a61af80af00d62e4c050800d08221a5c34180e9230607ca074cc0f176a05342ac804f008617cc2f1855b0472301c45c843b012600cc07e811d1f9e1e22050c559001a013c02185f30bc6156c2458c1b0142306421d83ff01d2024c0198105024a04ac5e98eb72202052410b8233047a301c6048c0b0072073407390fa81431554006848b183610442ab842f0cb636c4777845516e6) (ReplayFast.packedGroup 6 0x1be4655855706be01ac269885d0bc61be427081690bd6000c05086670be610ec207804301e22cd405c8ef90e210286035835f01421bec2fc40a180c60d7c035840f0aaa155c05785c90b9a134c10b823910ba0284006800b029606f4812879307e61e0c05f40a1801631bc6198c55014102be031800d0016052c01b800306be01ac20785eb0aaa178c2ab86690dea123c2e78217046636c419f80af0f0a1d9405f83f318de0a0c61940bf801630c41418c6c815f1e54050c063001a0266005814b0379018e001800d01ca038c62e400b86be155c6d8835f00d6122c00680031776038c5e2800b178e0fcc5e5853b0132117c3fd87990ff21ef42f185f3087606f40318145057a2ec41428c2f176606448b38b8c8133000c1af806b09162eec2aa85570c82190c5e78c151799002e006800306be01ac2458bbb01c615542ad842f16da002c5e68b2f177a054404c81bd0f263e2c056825f04ca0f345db409986be01ac24580c9081e14a40748bce80170d7c035848b085e2db401a800d009a000c5dd80e3081e010c2f585f50aae08a41fb8099177a05a4063800b177203bc232857b05562e3419482870ee2282c0dc87648133000c1af806b09162eec114842f16da00d400680e302a2471c3b8832923d62e342c08bb280170fdc001835f00d6122c5dd8229085e2db4006804d01c606dc021816900162e340278a99046e2edc132884b030a05146d38bb080170d7c035848b081e05a40218ef9177215ec5b68003177617ac2fa8557017e0ca414382ab0ee2226c3d480891e5a08dc0e68bb680070d7c035848b081e010c2f985e3015e10ec07d845500062f3415f8bc5001608ac10f8bbd23ae2ee2005c00d00060d7c035848b00162ef40a880af16da037401a840f0bc617cc21d8455179a032c026923480170034057835f00d6122c0018b6d01ba00d420785e30be610ec22a8bcd01f6010c92a8d9b171a0144022805506522ec45e28771028a431a001c0cb06be01ac20785e3091617cc057843b08aa003434c85570d06000c06e80d717122dac6d88c8524aa2e045bb8b39061e2dec2bd8b7505ea295423184e10141000e00181090019000e1af80af0aae0c4413e80031b622e02001c31104fa0344006814b06be01ac20785e30be602bc21d845500860ab4054808b0006002c3b3819b0132014417d872b021a2fea04cc5571b620262188c35f00d6103c2f185f3015e10ec22a800d17120ab41948c030b022eaa15dc19b17d109f6026800d029600dc2f1835f00d617cc057843b01f6103c02183f701a21dec3b187670f06002c09080a905de2dbc843805116ea366c1418b7a81a3178c1af806b0be602bc21d80fb081e010c1158225043e03445bd91d716ed03461af806b081e178c2f980af087611540068329207a097c0688f97190a2e52084c14b0212032e057800d0196080c5c380dd057e327415d827d18010afe461835e857700341af806b015e080c5c380dd081e178c2f9843b08aa32dc065814b006e0fdc15d8ba906521dc47c58785238e2d841ee822b18962f9c18d8c7285770d7c035840f0bc617cc057843b08aa080c65b8b8701960034021804f190a369c6258ae717cd0ab606e827da382419c8f542038a5e0032065c5290bc60d7c035848b0be602bc21d80fb081e2f3c330846c815f03cc2ad85551cbe0d7c217806b081e122c00680430d321a0c18880af04fa49546cd80cb00a2015415682bb04062f845c78bd517ba111417b88ac840700340a5820307b90aee15d800c855b0154029804500a20034065853f055a0aee5d2819717c50ab6006853b07e630dc5f38c4b04321dea13ec00d04fa14d415642b187e63d6a156c00d015e052c2ad85551cbe0d7c035848b177e04843c487cd085e31bc8d18c32852f0fdc7ad4289853e459a13ec35f00d602bc006814b0ab6155472f848b177e04843c487cd085e09f402f80e5067631ba13ec35f00d602bc006814b0ab6155472f848b177e08c609082038f064752057c35f00d6122c2ad85551cbe02bc079842f081e00340218bcb178e14ec072820300a2057417d8d9b01122f145de8217009a0fcc2c2420386be01ac2458bb1102e00341af806b091649540cb8b8c839715542ad91651cbe3e5a092c0ed1881047e19f831b22ad047608087668193119c7ba40c78bd617d42ab855b0462085477c831701f63ff2049c05112ad01ae006835f00861a5c2aa85570d06024c2088495203a04bc88080c7085e05fc05c82ad00d607cc2e68ef300a2013c02280530dbe190414480cb0192329461a8c9b174e31241f98039088a1162064c84517fa063c5f140c781261a5c1af901d0d061254208800d0be6178c21d84550192031c62f8c6102a614e4880835f0822178c2aa85f30876115461385f504fa155c08e8fdd052e118c49388b503ba21e208ec35f0822178c2ac85f30876115400683490252010c2ad918f0066022c8c840c781920034049835f0822178c2ac85f3087611541a48697203a44043418495025204bc021855b023a031c0288033011602a43b887751f161f243de8793052e080c880811f024a072c32d826518750a5e20885550aae3f7424b85f883970a5c092c5550aae172436f81b7037a0d048aa411f8aaa155c61a8265023e31c415f83410c821b7c2e440c786be010c04984110d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0e3845880370074190801b06ea238401f803d030605dc28f892080371284320801d00ee006c020804300f2045c30788c50506125c4a589650c1a127c2b986bf0d4a15dc10a85950cfe1a1c21c88e1070e0cb419b86e5046e20fa21cc2db21150a0e00e860f022e23142508321048a18c4385860903ba10e414144c5870a38da21cc419007a01040218e471c6a198432b8438894301dc00e8ec3114502be17880ae88ab0104021857486e70ddc15dc3810575007614c801d0c82115200ec01d06e60c86250887324a60c82250c03d008243dc8394373822e007445f887d008208044a186070aa21282190c51b10e90aee1248930803b045c00e418586f20c8200ec01d098a01dc0c2889d06e61cc442686bf046f3af4908418589ae1c9c39782bb09fe14840c28fc3046d13fe35f8ed5109a3af403b92111125135e2628077111a21c445488ab0a36442c45844c58d421aa4460401d807e010c00e919f0da20d3c48790170a1624aa24fc60d093d128603b889d0c621c2c01e80430d12187c46d8249070241343eb85df083210f21b9c077113a01044388ed511b60dcc45f449f8082010c921401d8e321d4400e42ab8d5e0aaa00ec61100390afe312864681e3010402182be80ef01e403b807500f603c224bc043129615bc4ad448f80921dea14cc03f007a0a62233c94b0b46256a22fc0491f950aee03a803d008601ec47c851b0576247222cc9370a1e23f222ac07b00ea0ab601e804305590f3603b803f007a010c03d86b70c36124c24c843708e21504275435f9aea0bdc73c43498082010c35c860d0aed0cfe2a888388667180c3904317834e33da188cde505ee37f2187c69b09310bee33f868d09310ba66e6906b1b250aee20f82ba857f1abc80842bba33a10da156c46d086d0aae30b91a08533071c0c642838aa2209c3d68af2846f08dc48a850f11d508de282851b11dd06164888043046e239c482850f25062422078c18501e202241ca8fc30506149c29189108507240429288e684fb1b7435e82dd1a9d06161ca80f10112061428f851d120108de28f85191221080e35a8614830b0e54491852711d5057e1c182db06ee487a08bc6bd05ba4722078c395022e240c1ca80f1022f045c0a7c5250a4e23a208bc05500a21b7425e84790213147c29388ec81e30154028851d0a46249448986dd1e3d03a607691e281c708cc20585870b99036632184011fa90346117839d0655032e242848d0d3903261748116815f0bd46bd4099871e1cea006c003078217cc2f18435000a026405f8181019205fc057855b0aaa397c00183c10302002c2e2869902fe17d479f8c110bc61a0c3968557190a0284006875f024e29e452f83771695032604c80bf000a060460580d9172604a405040bf80060f045b240af92ce2fba050c03d0ab615645e8409980060f0402fc5f30bc610f2002c0dd01ae017c8b88b6b000a2dbc2c0814e800b037402f800522e2002c5c480d716d632145bb800d170215ec050804f1b4e0262050c0030aaa155c020893f0abe2dd204cc0dd00be2dc402f80dd000a035c5b591710132064c5bf4099853e3ec202fc05f00d7000c1e08b3680bf156c00280d70aae423402f8299173e01ac6178193172101ae5cf8199171d017e06b908d00be00345d18003000a002c5d5855b0aaa397c5ca855f172e15ec03583a5175901ae5d38bab0d1615542ab86830e062e6c3708b4880bf035c846800d1746000c002800b1756156c2aa8e5f172a157c01e80d30aae104c02f8099172e15ec4a0806a80bf104c00180d7211a00345d183b5000a002c5d5855b0aaa397c5ca803d01a601440ae8089045e2e5c2bd805f0fd245da02fc1cd00be469204cc05300d7366c40b400d8aae15643ef400b882a1152002c349211a135a001c00506be00340058003170e0ab4600804300d62f9c0288da7033e2ea2035c19b0019000e1af842f000600340028535194d00161018003801a002c0a5803700060d7c002842f069201ac15f80990f261e540318b79189e2e0204cc00d06be0014217800306920262035c00d06be001421780030692002c0a5806b0142475400680030692002c0a5878300c604845bd82ef05ea44045ba40a1801a0d7c002842f00060d24005814b014101ae006835f00d6001421780030692002c0a58b2f01432e248ea80639f161e0c35980a8800b000c2f985e30876018c0508005017e32a463180af044e31d205fc0050006032405f822b0452314a064c35f0aae10041fb815e817f018c0059025001900162f180a100c617cc21d80bf01960014057c0c9009a0fcc05740cb800601ac1af85eb0bea155c2ad821722ca16b48818214815f0034005814b023a1dec6018c2f17d1001605f80af07e6013403581690bc6000c050806306be17cc21d800d0016052c207804301723be40e5811d0ef600145f98c2f17b102be05f80af00d605a42f585e300060284333806306be17cc21d800d0016052c20780430aae032405c8ef91916458c00284cf10ba316a064c35f00d6103c0068c9f05f60aea002c0370802190c22f87f70f0a001205fc0af00d605a42f585e300060284333835f0be610ec20780430aae3174654822901723be4623804b017e0fdc64c885d099e322a05fc00d00c6178c2f9843b0016052c08e877b17fa30bc5f140af80d6) (q (ReplayFast.packedGroup 6 0xe4136472f81be086c7c98c808e5b3d7417b87a10f0e10fa395c21b018f0bcc7bb401b8036031a049c01b01251c9e00d8a988e47006c468405b8036016a38dc01b11a91c6600d925a8e1b006c90e470b803648822eec01b0bb911fe00d847e8dfb006c8fd46eb80363dba373c01b21b91ade00d8b588d6b006c774448180361202234c01b08d1084600d82108d67006c37546ad8036366a258c01b096104e600d81388d57006c80346778036404a337c01b1ff111ee00d847a8cbf006c79e464b80363f1230ec01b1f01185600d8f888c13006c7b845f980363cea25dc01b097517d600d872a8bdb006c77c4033803600ca044c01b0111177e66f82651c8d176e38991ca8baf18fc31d82148b9b3f0476445c78036104c79045c59f4e06bc0ce8d9885630134158406381ba018a1aac70906a916b62948f9487b71a8c1ed459b8e1a44aa04cc6d5013116163058722877717bc1dd457584321e6a250c375094110fe0a1843e8ae7040453140e9853603a2088c219022115be36b92868a8f189493543478d7a0d1a29fc6bd15d914b635e91188a171af489243c588e20f1227fc6bd1fc908261c8820889e7185c42444d78bde433a262c6db215d128635587be893f1afc840449780761e7a233c01b082e08f47c442b181ca0ac222cc4591c2e06d469044598342067c69c43618eb61f4c16d910d0bb20d8222ac6190d720f5410081d903d20bf492780b580360f5423b84bb1e7602d421e44419b8e352c0cb8e2a846f11c42698236887303fc0a190cc879b19fc34284b882133d9c08443c580aa014426986cf09710d7e0a981510dcd0426084893d124a140c48143498c3625d2190c31f0d390c361338c80819b006c772409b9ebe033c066846d013618e46f9430b829a0bd419d42f9876a0fc41e242ad806a03543b042ab8eca1dc419442998dba12ca03fc08100fe1742138c32b20920cba11bc6b10929080e1348fb8823b1b3c35886fc822f181412282b504d503c61ba824705b60774355860910aa214c42688bd0f621f047708ecf04d609c417c82fd06ce0ff4113814d023902be35e830a80f71f643ed880910b213cc2eb872080f309e413f81d103f101de00d80510bd901d600d81330d7a0c3488c869b1e79006e08b801a80873534020cea90516397201fc5e11f09006e00d807500f60a64156403d8d521c6a00ec60323cd006e00d801d23a2232200ed1d1007a010441e801b110e006c00e897106f60d244a681dd003a006c4b880410e4e494c49c8e4509fa248a00ec61b0e82080c00d894d0c361d344b486a30e9e257c2d1860100ee2294314807900f6174c01f811711920074443903905660e9432388310fd6158c057835e803b01dc03a804100f2097c15a81dd05ae38e200dc01d0c3a0074078801b0d5a220200dc4a10036045c11b82ab003a03c402182b503ba1cc43a684fe855722fc15a886a846f006c00e811701e201d403b807905ae00f40208237118221ac3a682839c76125c66c423780ea006c03b807905ae03c400e803f008208dc440874d1c7635c417b8e72846f128400d801d022e03c4021807500ee01e416b803f0082077471d8d671c6a0bcc719839b0989010e03a807700f20b5c1018041128621ec4a388b7056a1d3471d80431ce503c600e86df0799010e01f803d04d20bdc661401d822e007446282ab046e006c397807700ea010403c80f100860b5c71d82990ead010e00e80f112ca0aac00d895b094218c401e80410086115423384af1296218c30c88230ae616548d3864a81e308dc01f804101e210e41418d6a81e3128403a801b00ee01e419082d708aa00744ad80f11296180415586310d12238412486750cee20b4324844111f9115600e845888730bcc141834f093d0c861558237007e01046b38e3505e60d3c71942ab803a006c4ad82ab094108de00e801b12b6128411b82ab85660c8211bc439003a00fc0208fa9003a12841558883046e092422a4237803a006c4ad84390556220c078894b0c0208dc01f804309ae20b415f855f1b020bdc74444d7846e1284318801d069e1a2447083810cee0bc424f42ab887200740ee82ab129510e611b801d007a259421c8cd92072220c24bc2691ce510e600e801b12b6128403b807500f20b5c21c8467129510e603a801b00ee01e416b86bf003a256c2508041008618646d985770ae6231434f85950d1210e211bc01d0036256c250807700ea00fc020804300f208dc15982d7074a0c24462828312ca1afc3528467129618642b9917f0b2a093c21cc8e1070210e4178908088cf007484a84598702115634488e0846f007400d895b094208dc190c2b508a908de00e84a10506259435f8321046e20b2190c459003a006c4ad84a10c62191c190846688b3007400d895b0c0a115681c88828643191c2ca8454850700743a984588037135c00e801b022e2314190864100820a0c24b875112a50a0e26b801d022e2314190828303ba0d244a54283803a135c250801b022e23144b286bf087223840208387070a390a00dc01d09ae006c19084a104c6099c141801d007a01041ba88e1070e0e1466744d780360c8401e874f09ae142c1328cde8a170c8400d874f09ff135c0208e4689af00f402087588037183c00d449f807e010472082f71aed006e00e801b0507045c462401b803a) (ReplayFast.packedGroup 6 0x2d2a187c30f056a1eac2d1898e861f278c2d189e484bb0f04001848902ba1c4c399832110e5088621e90d3086906ee3548a94812f105c7ab403f8a7634da007c00f012e06ec01f41e3968210da01fc03f0b9506ee1cd874b037507560548878837719041c781bb24de0eaa017c02b005d06ee007818d0243122c21b409789160632007c74b03761904219817f05f6003c1cd81e321c61cfa007c1bb086605fc17d874b0c82003c1d5873f01e617842f78b4108690256343830e801f06ec219817f05f6405404a87130e6a0e2c25e84990d06003c21880bd1ece22ac12e400f8c821d2c7918747073e0e44007843302fe06ec823838b097a126435c80bd012a3d9c0bc802d03f619043a58f230e8e0e7c1c8845b19fa04843b282210c86089c27584170ba608cc2158535012d048667e845b02fe411c5b18d15110604844548983044e113445b400f801e067c4484097812e07540cf8cee89d7067c6788897012d12f623b847323d110ce25e839b086512f625e838f075512f61cf8433a11a0ba21eec5e924fd09c636b827085d30ba418b41e38826434a090c17f03c5025e0de87930f060f7404b81208857012446042a3833e33d2150c0e508023e620eac03b01ca1de20ddc40f09061d1c0dd8169071e12f43a584ea83771d2c24581d50eca3d9c1e58433085602cc21780b9017a0f541e080030912103c24187470c820a8427580830ba60e3c6da908d10920eac16b8f4f23d203f408d87830f2606ec0de819f112d06ee07280d7037621746a142a18782000c15041d58e960f2c05983c10006122424181d505431b542ed88f50bb907561e580b3017202f41ea8489081e120c2458747208e1904275808300de05040b485d303fa07541d5839505ad078e188882483ab0e7c1c58e010782000c38987350e6643a434e81d504ba0a8401982a303c620cc07e855f1176116c3b3409785e6025c81244bd8daa36d425e47658296223a25ecdb1097908860cf88b8801f36540d88d1a80130024461800e815308a41108227106238fa007c03b0eca1dc4054800f1fd9230e3b890ec90f321e4418c21722a620c243cc223045638e23bcc3f91f31157e6ad86431ac5123e179887885eb00e42af83fd20610ab615687791ccd078e8cc842f1c3e36546b08dff1c4a37a46f683f707ba123c17a81e30f112306025804719f122fe029822f011122ee2258e1908020fcc8cc8e2086230c4417982f51bcd20964128d5d05e235621c8c39122cd22e60cd8cfa8b8b171469c8e17032e36f245bc48f116e011c67b40e181c203546a248b7806e45b242bc22b10ad22d66c481991bb9217642e86e8916300a4455c02d02f1221e0728886915305340a581431b1d005e00b81788fd333948dc8d44894f013c3f442e985d2129c0ce819919e922960e1846c9147228c45280e101b632f2452cccb01aa346a451c0dd01ca035c65f489d9ba234840d18d98912f14d444848939a8a065c6e148918336340a447c151028a3542446c713027e21cc36b8f0e910f035c6a2485990b2359242ec59f1655212642e884919d1220e68981b11b1907160e081c50111220630186a112dd21fe37383be90fb3d94353907e90f7051c6ab48759bc221d47134879829a43cc1a14875831e370a439c713027e1ccc87f487189463e92437c0ff026d0ef68cc83e9077a1262435cdc9032e353242ec197033a355242ccd57032e33ca14bd25f0319013602682968463052c1184857880645f2424c19919d90e461d583b307221d5a422c14d21ea048241fc6190d5e3b7a204c40909560574275483d8a261c5438988398a0e49f2061c3f9076a030a419c04b008e3442418c831106608a410d8e52906720c4725821f1cc120c610e822b044e393a417ce550436398a416c2f305ee38f2414c15d00b5209e11591608dd70b9437547599c2634d40cb8dba8bbf1b6425c42818b460a02253cd871b9a065c68642e985d206a40c981a519ed0ba61748191031e3402190c4a70641111e0ca8317888e06ac18b44479a1206c46c14443888e110c69e428385061d642ef4817879600ca408c24b0aaa18642fe4185848e0612078c855117a03c482948098836189c1aa48038c1624ca393c04f0e4d1fee0e881f48ff31a1c34d84908fef100c0a9853300b11fd601b916e853b03ac85c83e884e7073c14e80530ada36bc2fc82728fe343fc89b47ef810648623f4c0ed01111f8e2739105027d1f7e028805306551f6e029823301111f660e981fa8fa303b41d847c38102021c16b47bf8a22143455e45ad8a262ac2298caf50a6216b458747bd86fe27a23dbc25921091eb67218e7705ea35e23d5c7ad13721eac28f89d08f5b1eac4e88fc30a4a26ba212c423084a00ca170c2e103ed1eae92b87ab0e96270a3d5c511134d1ea634e84910782000a2cbc59720a51e7e4c3837914550cfe16d833e8f3702c40c54799a1c212523c2d09f07363c2a3bfc4d3099e1ba2080c10123d91df607f8a628eef00d406f8f5a86c30ddc1b0467b8c321dda06cc22901b10d8e33d83628ef71d2c04c477587fe1dbe0aa91aa8edb08b4891474d856a437a3a2c0bd21ee400a355d0590d564152391c8b306ee234a380c1c3037e1c8a136c60504d91b2e35884e10e8a1b2c38047419992339c2518ce28e7703cc16b47398ea61384786426d806a))) (q (q (ReplayFast.packedGroup 6 0x11c425c48118cfe1a1425b41358dc204d203fc8110b0e01fa47ccdf70dc237e2448ce831cee1b84742482d89ba136c04447d9905a35a41788d7283a71f640e9889091eb08e40fa40798c3e01e235dc2470e1e1aea190c595064123be7bc87aa907f18241d646af8d5e17047f347038d5e170441f840f0e05158e300856291d723ac28d8517156d23ae561852115d10fb601883ec90331a843548a428dc71ac438143219ef20c8233ac6a114e21aa45b4426f8c0a0ad4122826e8aff2064872457d84920e0433a432186422d3a228c6a10dc50f6630186a10b3e1b0454a888110aa214c40e8823102a15fc2be864521ca1b8c10d83d908a2055402c40b58c3e02d21b2c59b146d0d8e1b1836491cf185c1ea86b9216923862d190528bcf3d9438e860b0f5510d62f384348cef0f5433b42ad8a2a2b2a023c0470559179e2f385ef0cc51a3e35e8eff0d1e1bfa22bc08d08ad236e10e82271ca1235632180d51a41204620591af0fb501f6042807c8f531ea46e78e13034a365a2dfc81104963d522dec5bf0b7a0222048c08f0122330245ad1991dfa466a0cec19d2509199e2f485f10ccd1ea681388b48d231a6434186970d221a2c3d444ff8b4613fa2bbc6190aed079e1a281e722210ec61d583b1069e1d5a265c6d10995234e46a88d306f63e8a46aca5b145a0de44c448d393960dd454d42c38d520b6c161407d80fa11b20fec27503f9234611591c6919323246a348cf8cc21622464cd410a7a347a463cf670a612316346849091870e0477848178c3e0e4c765843d04a2093440b48c1881a10f245cc99d06f628ba43ec213065521e643e8878915722e445585370a7238420cec199033a341242bc15510ad22ee2068407077d22e64558e9d0a76384a3aec65b0eb922de1a6834b011122ae7518e9f0a7a3852449c3f323550cfe387833e8a67224c455452f8a5e14ca455ce931c1614f474748a983a208d43d34893912614e429d8e8c913b093401945339c5614cc75948978d62406a449ce090a6e381a297c52b0a5e38a2334c5e70bde19a217ac00305ea125c618487d870621f2448c61721690bf600183c1017a017a077cecf24a20bf204dc0ef0135197e30892230cbd223e305824705851cce2078732911b000c1fe83f1193d005e00b82a29107141c2888ac290fb0e144f74879954e0dfc50f48738e222502199c6031e6e0cca437c6410b11111e0d58d18835f06cc0da8d068353111c0d781a50352341a0d7cd0f035e362a223cd391b7a068c6ef43e1876a0fc41f043178c824322151c447062e066c15146fda3f21bf2412c2b513452026412880890d732b468a444782d6111a41cc60710f91efe28987be8e9b18143a6430b84460c2a068c34b01a11c360a1886e844b170c11241d5845a075232fc69b0cbd036607380d882bf1aa40af46d98db21c32418ce75035a3752409cdef1b42065c69345058a0a2afa33dcabf0a2620e22fbcdf1029a356a287c5e50bed02a641880a88a0b19ec287850513e919ee504850313fd16ae20085aa8ac7204c2b142a98d724422120c5e10bd20aa20f7c1ef048107f611a81fc884b109427c422583de19ea0fec22503f91cd639a8dd1034e366242ec0ef1fc51cd60ca8734909305fc0c84833801e495a412c19f0336341a221c44315b515de0f48576901336640d88d208ef334ac0da8e748ecb088c10e8e308e6b066c6c54733882610da176c2ed1c1d1cae4358e2c8c87035c06e8cc089d73da494684ea8baf224c71342e99e020ba22e9c143029a36a2090cbc302410b464b382d08abf187c13f4545869e0e3c2754535853e23620c9c1931ba236640d28e1689d73f0413841938326377c0cc8d8a8327064c7f84191913a064468781971b1506460c8818f1a0d12f60cc819d19fd126607f872a861308047a69145077508961128efe85c317e440b844c844b0b8418441d5839e175a054c1d5015238cc1128e608913021c86b439b82a2125a1c9c5e7204509762f092008443091c84b40a383a207ea007c00f074e003c05181810916151432081c303c5081e12383791011028e110800f014613441d08db5040e062c36a80b30656014c19785dd07960252103c3a10daa081c8df802f0daa0fac8da4017a38a005a120c6b921dd08863a3800f0a8a0e84865840f1e06028c1108181086d0886865840f012a0bec1974207872641a2051c713001e15143a38409074209740e184ad202a033c39f85f10bde17ac0518db500a2059c26880890c8211b41d482210736081a051c47100a21234245817b03020efc051871a84430974256873f0bde178426881670c820904244822084831cfc2f585ef08e21c4c82390ff0932176c8a3824120060f543ec448393b60ddc4cf445b85e6211212ed0cb226e021c36b85cb005a043c2eb832c801f09740078713062a1b5c18c85cb0be217bc2f580cb030e04340ad8f1920aa47a2226c03309760efa219cf01030d10c68ec86b903f10e6e37a809684bb0e3c12e800f0c821d2c1cd84d1095a1cfc2f085ef04410e6e007839b02524352188c3111ab235741788d5e87371d2c12e82fb0e7e17bc2f0800f0c820e6c2688220885718741d5439ba36e061a1c8c37706f6265212ec00f04ba0f0400184890906122c0ae8713111a12b48df90ff20e247a21c5c603226606ea190cb5316ba) (ReplayFast.packedGroup 6 0xfc41fa8d3b09163522004c133026e129402980511a4e08746838147066e015469e88af06561b7423884b9091634ec1f8830d1982002406f80a1073a093a186c0510302212209bc337004601c417789491a4a07d409b82751a620bcc6798181076504de09b857319e504de66084a500a2341c0a385bf1a4205ec6988d0f020604dc3c78f8b061a0694127839d1a7116fe03882ef0046252469281f5004216d400f81b703121a2491b81788b0f063c687457385e634c2252c0511a0e01542528d3c82971f1c19d4063a0da1c3201dc21700c6086c696824f082a03ec01d406387ea087402b80a11a42052c01a80630ec50bde17b843e849f1aac6fd824f1b4a15cc0d38dd48ae71aac6fd85730d5637ec35d86ab1bf61bb4695817b1ae21aac6fd824f1b4a050c375456785e6159c3be43ed863e032a0f6c40b03da161c1f64573849e369408180ff0dea3752127c6ff0df235c40db88211cc639cc2df8dd50ae61e243e6824e8dff20c42dfc17d19b21be46b886ed1a5639cc19487710f9216fc731824f829a093a2dfc6ed06321de2127c33705e60eb4127833a84bb09e412e83930b7d1be60bd86f9071a070c37f80cf1a551bfe0d58dd48dfb035401a8f9d06511be61d6817b1baa0c640d68e748deb05ec6b846eba1360ca235dc17d19b11aae355819b1b491aae0cf8195034234ac6ea8e75036e17f618c85fc849f0c8c41740e181c245cc3f441c1849e3c9c7178235017a1aac0e081c50d6a1ab61e784368d57093c7938e2f046a02f4675812f0d6a10dc1e7861c8d3b187440b469980a2064234bc417248e0222348c09f02f11a2e59e84c10e61137e27184df0c111a0e08691e88cfb0ddc1bc89768cf3411c4c7466591ae3f8430446558caa1e7c1bd83771331195654789bf06ea293a135c60b0caa3cbc13546638d7a1bac82a462d80a2238a2c2cf0120a113fe3bf84f187aa3fca110c62d0aa6106c387860b048e088435d867d109a13c42c244dd8d7e13fc25743eb8d9e1ac423883ea89b71d4426d84dd107d19861a2891c8cab182c38e442d84a22272213c42d084e111a2ffc6a1226917f61d78125076517162e287348beb1a1c19642c38f220b0c28f87908be7148456145eb8a4e2b0a2f1c51d13fd176e23891968b8b3f8c40441f38a4a07ca161c5270585000e00186548b77000c8ed457f80061fc2139c00304e515f600187e28ab7000c355409b8006026a2acc0032145155e00185da8197000c065427d800609f22aac0030b751516001871a813f000c04f44878006121a285c00318ad13be0019056892f000c285430780060c1a23ac003217911960019070888f000c2fe43eb80061a721cdc2491f650c2e2f485f10cc50bf60018fef23b50bd693b830a85a306847a342c38a4a2aba11dc57f0d8208ea13dc1530292366211dc623242908468628a7883f70f9c1084193832214d40c941f38a4e2ae20e9c6bf0dc9072e0e581ad034206d468441cb8396111c6e641cb832a067c68641b986ee0b0a0c2c6310af9047e34d86fc82031a1c0e940bf866e21ea050c0a511a901ae23a889680bf00d4397401b8c2e1c62006c7470a89002e3058184800b088c0804003800a000c1e085f30bc631ec05f40058016000c1e085550aae156c00d807100a601540f980050ebe307c4a0872505fa07da002c01b00a2003400581f300aa014c0228071000a000c1e085550bc6155c2ad806b1232017c17e81cb0f4e06e417a406b8016006c0f98051009e2fa40cb8baa8037000c1e085ff0bea04a405f40058016000c1e0801b00a601540f9806b0d22150405f805f1842072c002916b0141006e348806b0a82308400d806b0d2207ec2f985e30aae15641f5846500060f0402f85410be61a5c27a84130aaa155c05f84e30f9e1ad410b800522d617b43888c050cf2047a00dc01b00d50016002800319420e6c63b41fb8d2201ac2a08cb8823f13bc58840a980da01cc236401b801615542ab801b0b91024e07d84130d59006e13d875c801717cc00183c10bc610f40058181017d002e34880930016006c03580fb0cc22d02049c7530017006c345868301261bfc005806a8143000c1e085550aae19e443940938bc61a4437c801b047605a400183c10be644fc59b84130e4e00ee03b83970b89006e34c801b00763bfc0578003078215542ad82fd0bfe049c0fb80710be900ee2aa855b0142000c1e080bf0d22006c341803b0dea02a42ff8093122a003400185570ab2134c24b8a89193e455c17a40a185fa07ea01dc3b300371a440b480030782017c00d817f09a604a405082d080371a4437d85e30df217ac332800307822cdc02f841321a61a4437d816900060f0459b84130036459437c85570ab214a426c8a89023e2234610803b179d0b4609f82d08077000c01d800502963e6248ecf0722220cac36d91ba92331ba44938599125107ce039807103e5245648a8c0f028e2f4a48ac14502a22f6a32ac64d0ca924460a381511b31236e25d8494905f236c417490f8656406410a490d9d2e3a5429b8e90866b0d2c36b83348b9b056408743358b9a0cd2484c6dd06610fae77d83ea821f04fc016810f225d013610f804c90f7174c43d49058c8623546664901937a0ad45034825904a27c2148c63105210fee1fa83fb1d551b8e36784d30dc507b62c381ec91fb)) (q (ReplayFast.packedGroup 6 0x1192004c14f002e00247b389248013005c010800d120600242a0805500a212d428a89128043002401087510045008600b8009001a01b4039802112b211b402a80530cb61632010c01712da24f400480210e9e25d400680090cb6005c7bc8903129e009425f84c10c5a244a012c5990c0e1a8436083db0bfe114448984fd108e21042388925117a1d6c80685611eca23941e083792132222a010c0170012007e7618756802f002400f874b001300840048f67038e01b4038873d00de013c0288073002d00260128009009e01444044009809e0024010800d00a2150c0d88dc4804b00840068463004212fc0068051038e010413d80248083013c004805500a2035c06a8feb199a244c1e6842f1fe50096006844b12c600841a4904711961aa429481c7008225b40218603097e219402a8053008a014401286c31fd63e642d483390dca211c41186450c42188c6cf8958804b258c0108529038e01044b68043097e2194022807100e6009402c85790b3e20042e88e2c8087013c004805500a20fd452c4041804212fc0068529038e013c004805500a21b7c1e289131fd6054c06b81bd0f261e547c58f8f065213343a0842f07f50086010800d00da01cc8e8846c804702a40064021801a01b4039846d1206013c00480c5114e0e340bc400d801a04240108051009e071c404400d84ae008401188f7009e002436988f300a6014403880731f8200341c788950ba223ec2cf80408047008412b802300aa013c004838f0561008e1be8043004601443ef82e50669010e3698055009e01c40398fc105d21b7c2e88043113e226c2cf80091d5e3ac42228894808701c4369807305d21b7c2e8804f05ee010c004828b04310bde1bf88dc85d33f04369805100e20ba400688a085d30dfc46f86d300a201c400640438da6010c2cf88f280870df4029804f00850ac675084451d35095e010854d00aa013c22188f10a1a23a431b81088433013c004805500a639642228e5a82f3014c0279202804b01540288959122611c42ef4021804a1d2c012801f8432095c00f90b71199007e028804f054623c4010801f06ba05e4566850d11d1095e1d083a70fbd086601282190a22245c566852312150866012805500a2140c28a890b0daa46d2012c1091d86095c01282b10432146c48942b19d86095c28a802484af095c31684cf0211095e76180251ece24942908906804b008400f8023004a240c47f825711e20ac447682e90eaa1fca174cfc311d21b1c31290471db622b40bb815f11990ac64818517043223a212bc52902110866267862c841f189c91d42038d7e44c4257418785d2061a09ec13d24ae216a0fbd00f2132103405e90c90b1213cc03c413d827a3d9c52685070dd104f67b3813d149905162718aa2827b28f43a5851b14e104de25a881108e2489c7f94103864e0fb2070c1ad034e36aa056ce03032a375a050c2270456191a048c315096d018e7b1871c80bf03c4886404d8dba3d841098eb50c7a083c12b83e70db2177409e905e80770c0424340158cfe2312004cd310076348400a817d001234b402883990351005601d8d2100aa34f40298d2700a2341c011807100ae330401a804d02f6343c048810300be34ec1f883b500c60f0c3f087e5002a1dc40e680ab21763492031ccc100763484026817b1a1e02440048d2d00a6349c17783030406349202fc0511a0e00ec690804d02f6343c66080091a5a015469e80531a4e015c050848b1a9205241d1824f04ce017a026ccc1007634840048d2d00a6349c0288d07004601c4679814300c6349402680ad03ea16d412f80e1026d02b60288d0700a6349c67980631a4a00ec69080091a5a008c03882ef087e1e1c3b9814503ee097c05680e181be03820a2ccf300a2341c177843f0f0e014c69380631a4a002469681430076348402a8d3d00ae15b46a6821f07ee1ddc070c3a3049d01360268d3a80c709a4396403b80aa34f40288d07004601c40a2803b00c634940fa85b504be15740708cc10c8604dc69d83b50b16015469e8d3b07e2097c0288d07028a015c425413780aa34f40298d2700ae15b46a6821f07ee212a070c03b00c634940388023017a07d2031c0511a0e051402a8d3d00a6349c01c821900c634ec070813719e60bdc3c3842f0562351209bc0511a0e05fc2c340e180c634ec0298d27043200e40288d07028a015469e80571982190c134872d19e602842458d4b1a92128c29c805880c7014c693821900a2341c0a280551a7a015c1f880631982190c134884a80c7013409b8cf2809b01446838055087234f201dc0551a7a0144683806319e600ec3218887085e10e469d403b85de0144683806319e610fc3c387e70ee61e0c01b8145036e002469680551a7a014c693802300ae01346a6830d1a4a0bfc1f987630436093c2528d3b076a40d40298d270436093c0048d2d00aa34f4011807103ee397c12f8cc101c200ec66386fb1a9112962b68e5f03190fce02a8d3d00de01c45d783f107e60fd469d8d451a9215b47b98474861b0bbc0288d0700c633cc21f87870f4200dc0a280551a7a014c693805704322b641588f5b198235141f8842f1a75018e17780091a5a014c69383031a4a018c09b8cc104d2429456c413780a206dc4244063836e190c0bf86988013014468384a5026e00240318cf28143) (ReplayFast.packedGroup 6 0x1a14349869b0d1a11c42bf832e82cb1db418981cf07a616cc21841498fb21eb20a1c67f0be9046e0da81ad1a1503860708dd903663612085c1b3036a33fa075c3d51e9a185c8a1815281b30e3c2e540cd817a09e43a2912d081a0162061c0bd07e5026e24584b481170a6c46c407f882e1f6a034c0690292011e03480471b7201fc69880d503460c6466f407f8dda42340d3818a80d301a402382ed00d234c40238db9034e35f407f81430236068c3c38ddb0ee60ca40e84069800614a40cd8e95191201a41f783ff01363a42034c003033601fc74580691d223edc075819b1d2a011c6dc84a3034e35f48f0906f211a022c66f80c3019a036410b827302ca010a06cc03710760d5a066c285008e36e40d38d7d01fe050c01b804908223a6406c8e73074609cc22f406983363a540238db90a523224846809b19be103420a806880ff000c2948c8900fe101c04d407f8006066c48640038006011c6dc81a71afa03fc0a1811b0f021e34386400383363a540238db9034e35f407f8143009212742518e8b02361e1c0019195050d000e0238db9034e35f407f814302361e2c402819b1d2a128c745849d1912019c26686df0216383c0668e7b239e089c10e840b1ce6395c77e81ed00fe0a5400140cd842e033474c822905f103360b280471b72069c6be80ff0286102c14e80cd0435042e0db80471b720bb40c781991bb63a1c0858fd8833706940cd41d182fa337a0d2c1c700ab011c6dc81a71afa03fc0a18055034a074489d817d043734c43758cde83a3069402a804703a106960238db91bb606940c78e0e834b376c02a80471b72068c8378d3080ab0f8474880471b72069c6be80ff0286012410d829f1bb6068c0d28d311d0e0e741cc82a5049e39ec41780e70ece046c42283ef00aa1e1a14fc47504370f84748804705da011c6dc81a71afa383c072828501fe050c024811b0f0e1e0c0cc87bb0f263a1c0de829f054a093c72b821b2492114c15e41d19fb20bb202ac2ef008e36e40d38d7d028600dc0248e7b1da2015412780e7044e3d6c00c84011d12074474c43e1882611246ed80471b7232241f04449889211d602386ed235111262c091ac821714d4152810b049d069e0cd817b008e36e40d38dda87c3068c279431982fa376a143d1991d11066e0238db90336383a0a4c1491c1d011e0238e0f235a06840ca8e870bfa376a023c1c707c2011c74a92571d2e14ac7e18abe8217086c72b4047838e0f84023817d24ae042c33d404799be12fc0c584bf1afa0f842558e8b095a32243768d31089206d47438319063e0c8c1ce8e7b1cae093c417814d050e011c1f884751d1112fe644810302f63a1c0d68dda87c3056409f8c951bb6009c8f081ab1a610be61d18e728187030c74442739cf6088c1398e468293037406b925d19bd01a60a484a31d123a641fb80350092145473984bf05f22f7c3f087dd0fda0f842bc857b0b42395c28b8068897f012474c8e890946052428a8e73097e0fdc01a85370fda1ff426491cf0b4a1d8406e83a31c1d14de28a8e7307ee00d41f085790af616642ce8e5720ca145e7a980d51a6114561fb803501be08a43b1876120ca1e943f682f90b320f8227bc051230109ce73d8c89043a089c1158e571ce609cc74c44f3813634c2139d2330a5a09ca17bcf8b103d0ba608290a880ab08d402a403b8822444401d82390ada1b443d141d1881e0ba427b8e690472074417b855e89bf36ac0d88d2e85fb40b417e44db999233040cb8ccc8977168c0ee856288c7118c3354025804a34fc29d8d1c896f0cac7f7832c86e3096c0b9837089631aa435084a5a08e04f2240c153250246241e8847f8172010a23dc9eb1ece14744f6446d8cfe19b2234c279218605f427d44679db20622004c64100110f8e342867f07c612ca232cd9f0b9d11561a28da306561b74780444d8d8a057a005c3830015110e0df80cc87db104420584371d6a02cc2e481eb04f5075629f844303aa1cfa17ec6bd0e2e4154407838707da0d1c12c82fd0cc111162c2856e88871b5c6d14439870617521f3c6a50d7e219a1b7c36f099640840ac8835069e0e1c34481c320c20eb43e188be86df4084265834f070e0b941b78c9507ce0c34382442d82ba0c020e2c755038a16da0fbc2490371002600481f6809b0024026442b80121a5a0e0c00903811096004866487f7002426f43f380121a721f6c0090cc50f9e00484da87bf002421640938012024a1edc00911b50f66004882c879b002433b43c5801216f21e1c009116d0ed600488168693002432f411f8012047a19cc00908490cd6004844c85c300241704315801210aa0e2c00903890c360048700860700242ad40b5801202d2180c0090b8d0bfe004845480eb002403a42f780124812174c00908cd0ac600483de851700242a2401b8012006a13dc0090e15095e00485dc8433002423f417980121ada0a9c0090d69053e004848082730024234410980121aca066c009236502a600484b08113002409c407380123ada038c0090cdd01be004847a80db002432540598012187202ac0090c29014e004860880a300242fc404f801212ea022c0091e0900ce004803280870024044404180120332012c5390a6e346a011c62707b1005e0cd8d188013005c00440218c0248fa00bc05500a21b748da400d88e2)))) (q (q (q (ReplayFast.packedGroup 6 0x11e63a5873c83af38140d98d90829f05d423c814f03ae13d21e2c051087907be0df81c3007a0f140f78042816f02dc30944619ece29d21a3c1c7017a33ac09781290186118435641278c2e41441a3853f024e07ac0f8815304f7488c13d42ad874201a2139c8831612147456541218386071c09041e384e62c241568aee8243123c0c081210302122c3a181e2891f05ec118cedb0a61019e03382f3091e130c11840178362005a0d1c611026640dc03a8695034602cc327809f03150c060b183008b7b105c0b4804288d30014234422f9d8608ba2dacec30d1516b676186548b4b3b0c33a45a19d863baa190cec306410ec676183b08b3f3b0c46944839d86120a2cecec31305164e76187b88b1b3b0c78e458b9d862cc22c4cec316ad161e76189e68aff3b0c53e457d9d862aea2b9cec3147d15be76189da8ad73b0c57045639d862bfa2b0cec31551156e7618b3c8aaf3b0c54245559d8628c22a2cec31649150e7618a8e8a833b0c52d45399d862d1229bcec3153514ae7618a208a2f3b0c5b445159d862b3a284cec31421140676189fc89ff3b0c55644f39d862bea277cec315b913ae7618a1c89d33b0c57244e79d862d9a266cec313bd13267618aa4898f3b0c56344bf9d862ca225acec3164112b67618a7289473b0c52244a19d86293a246cec313211216761897c89033b0c4df44759d8626ca22fcec31355114e76189ca88933b0c4d044419d86275221acec315a910c67618a9e835b381429e8e80832b06540d081ad1b95065670281951bb110a687881ca884b1e6c02743f385ce449a1f6c63f0c7628621f0c74b00d1086e35c821a84cb3b0c1328b450a1a2c0a132cec31131098e13283e119ae098c66743e184d2099c71b42659c8639941328cdc87a701240a391aa879b147c52440419f7e13a402043b582d63b6a082c38f0e260d3c3688f0d1f7e0414275411f823e15521adc35906b6054a1d7c1dd117a1ec482981170b2a431423d425784ae155210dc201222e086a108c5950b320842077c1dd0fd61f040774295852a37f21d4c5950b3e0ea21d6c5950b3e43144c543a9842211ea1d1c12f02a50be61a282f8873b09d439d4357817a06240c58005025206921a4c03300de21fa03dc71f0e4219c433985d900f60d9a0c3d0f1030d0ce620b84150a910cb61e58436863306d40d08d12861b1f1c1a1430384ea08d4214873b09de196421788a885f30e34047411982321282176c2db11c2091c1ba920a85c70de403442bd9fe6231a153c35306a2010a152d047116601a430d89350e460dec34488768547065c692429f85ce47f2048c69b01210a7684682a684ff0e9c034425d849609fc2f2825c8333371c715844103320494753429b8c22103c20b8434852b3834704405385aa014c1438f010592086600285c480a70a1c780860f00a60b4c1678005074a0e7c10c813310d6011c469421985a60b2402982870e92195c328839f074a3c04242848d0c1e0b3c002883d0432011c1958f6b0d220a8a10ccf011db6041c10c82eb026616b43dc886a80a7058c029875519690a1e26a84d100a509ce1398ac30a022ada139c5090a062ba2117c75700d108a67bc83d50c2e3d3421e841521a5009601288c88437451410d410188e21ae41ea82010202155a113c41f079a139c6db421b8b2615ac2c742178a4a149c4f9421586ee01a20f6c34f011d079e3a8834f0da202ac1d9830d1f7d078607f80c683a30df4047403b8076413a0dbc617090106a635c84fe834b02f41da41a385c60d2201ec6b900790596116816483371a8c428408f811e0eb209ac15502690416269857c81ef1ac418140d189ca139c02140ab8da21d441a78424811f0ebc002c3a924ae0e8c002839d08da034407b81bf0086066c055839d0752001408280f7011d04161d4839d074600140d2832a815705ec3cc408f819e06a2023c2eb20c2243a01ec3d3078a47fa002c15901ee0e8c1ce803d000a14b429f904f226e08d422a8043008e0b5c1f2876c808f056407b83a3000a14fc11a8043073a413c22a803d03c20e7400283a3209e1154164853f007a36bc0ac80f7046a010c29680890b820fb2002c03d000a0ea402381a3036e074201ec15900b20e8c01e852d0a7e079c13a821a807b056402c82cf05960b0400281ed0752011c0d181b707460e74159803d0a26023c0558ddf020a05b476d8a50820b02ac6ef8e7d06ee0bcc178816d1afe3924594810502ca0ce478482e7065902ae10b8214811f2ab427e8edb152100f6753808f042a21e410b8aad0c0600f442a8823041e29fa002c1c70752011c0d181b7208e0014469408f834e3a9a002c1c7034606dc0f682c1059e00148238228800b056402c82c104be0ea40db83a3073a00140c08f01093a0fbc0d384d11cfa377c6708ea5011e055426387ff1f1602aa002c2c107460e741d4818b04ea069c00241ed82b20e8c1ce81ed044e0162114ca13168a297459f801d1539089e0ac8fef021a05f4113821b049a073c88d4227865a0b9c10dc61f00a22304801421786fe0ddc51242158f7a28ca0f6c3a9008e068c0db81c702f6414446981d18a261ee20dbc15901ee0e8c1ce82eb101e418484982e5192a3fbc196822f117e47941f28214834f0e0c1c2847a800b35fc73e8e49000a377a0d2c29b0351068e1d4861a8337) (ReplayFast.packedGroup 6 0x1a43b281470462116c6b5414782ae0332003c15100720bc419d87c70f3a077c73880072356035c06e80e39a4e0a2466940d584be02b41cf8069072e00146118deb05e2088c06a831f06460c9c6f78245019639c4714879d02aa052a06ac0ad073e00146cc81471bd6088c03482f10072097c19d88450f8e35943ce81e51ce215746f78193024a0e7c0028d2100ae038c06a817f1999038e16780ad073e0e5c00291ab07de01640b18e2900aa0fd40718e2280230e7c034800502a2093c178822306761f1c3ce81df00223ddc42c424f85463672118c2f106761f1c3c1879d046109166f58def1aca0c4417a8e708463077c738801114c635b2110c005244902b61cb839f000a380c056819f024a34b20e0c235073904861228d2081f30f7c2af40df8c82007a05fc8cf011d02567ec842880ff2cd4565855b138e2c2452b86c10d420b6c11040559c0638a442b8e2c8083071c463807f0082071c02d8055219501fe02d80410242103c7fa808705f601fc31f85cd04e101fe0208121081e0bec39f40558e8e023a020c1c700820e3c1184041838e05f407c86df00fe32540e3817d0742070c090800500b620bc1278055012a037c1338041017e355c6d485d305e642ac18640bf849e015404a882f017e395422b8d2d13a63f8a05fc26701be02fc2b38d6d08ae33cc1a08fe30f960a1493c409599a63314664849919b5010609081c3012a070402d8c950da20fcc47a80408383071c1d08055000a04840e1809502fa0e1c13c82830b3e14340b3c475132e0ddc4c241658aae11d41ba84a280ff070c0b3807f064a01040e3816480830e840e1804082cb05f407cc733219503268858530812b016c0b383a108561a3a02dc1c700b6104c07c83c280b70e641d382a101920704170834502ce015424482af00b60754865840f02420b8c298847308d20bec04a8ecd02ca126a170c35905c107061a782a1074e432c20790e30e6d03261d38fc102ce0e9c150812103820e6402a834f055e432c244805b081e0be483080c905c50bde289859e85c7167c28985928193001412e915102fa02c414e831306360834861842501920cd2170c1c301a10b660d385928543070c26883c2838308fc0e185bc8353145c81489dd06f201a4077c5170eaa1cc40778aab208e04f40d4801d144506a60778aab0a2e1d543989047027a11f4426837705b612c4301870912d640a44ee824701e2223c5aa81c10dde2d7c36d863d0a5206a410d41c182d6106427c8b2708362b8a077c80f02de05cc1508389205a3f44175868705b21a6c0e0813d0a2e277476a885306f600cc2d280ef222e2d52150c7550e6202940e089dc851f04e42a7426f86f2223a135c47f0035096611b86b1099e3fcc37b84111ff60ac2122cd490a7a351210ac35f054107de10e8f5883e715044f08a2d14ba200c4c4403f9a3200fc69941dd850a47bc4158fd920de1ea20cdcf651fbe066a05dc0bb0085076e35c83d50aee02d424841bb856638bc0dcc0a5037206ec48041d5a0aa203c12d825902de0b820ddc51d135106e6052856f12f6442c4cf801d0cf1061610e83d2822f0dec1ba8560814b045c0dc8629056a18140c28517208e04f41bd81bb23ce215455587b110464154407826f0c92096c12c816f014a112c1968032830b07cc30281d503b615840c2813d04fa151428e856a830b0dd428f81850a8a106478c41dba216076628f854483ab0e14823813d06f6091431482b50c0a3b54354907710aa11ac13587b10f6a208c36281db04de0a443a682150c9106e608b81b91445045e302838f0f5e1ba408b852b03aa04f41bd81bb10aa208c4fd92410b2a22f406c83ed0b2e3de450a41d58dae075208bc6d7071e045c0ec83451b4644446da876c83b304f41ba837b05c5045e1228629056a18140ec8579208e04f408b81dd03b607dc0dd88550f621ed4411826f0e9a19242ca85ab21fa207c0ff8f8b06520a3a0fbd047027a07dc171421586520bdc2d54117871e1ebc823813d056a1ba430281170f621ecc42a88371daa083c2b541d9842a076415a838f0f5e1ba4302813d05c606ec42a8823041e42dc53d42e3a16e15820ecc38f0f5e1ba43208215027a07641bf904b0fae208c190874c83b3091415a860508fa1aa483b885504d6208c0ec820f04022b4a10ac6d7071e368c3b6853e83ef0dfc82587d70f6a47742b541b98a4e27ea0cac563032a07dc58085bf1506002c0fb8b010c5e2ae20cac9b103ee2c042e085bf1506158c0dc816b208e0b8c39886030576280410a838d003e071c0ca42e38b7e2a0c0fb8b010ac604f440c85c105c62bdc30382bb14020e346d642e383ee2c042df8a8305c60e048148a0085c716fc54181f71602158c16d85c10baa1b149258af8837326c482385c10b7e2a0c2b1813d10320b6c17181b906ce181c3ea8af70f820bfa171c5bf150607dc5808563027a0b6c40c85c10bb20e0c7fb41f78b7e2a0c2b182e302d608543a487310c0611148239275027a07dc50044458ac608543a487310c060b8c0b585bf1506091c0dc8445027917062df8a830ac60ddc25242e39db62bac1718503157108562df8a830ac6411c10a813c85c716fc54185630dd21d2c1718357136116fe2df90b7160116fe28986e908f207cc58044f5871e1eba261c51d09dd123e12d86e705c1)) (q (ReplayFast.packedGroup 6 0xe9401b8045026e0c7403b840508160244249830b02fe3b1c451859f000501160028025050e00d41d2852e806f101c0228296806b00ec0008025006e0a1c00c82cf0592001489e804702ee00d4000808f0cba001416780ab0dd2167c14a804983424822023c0010076009401b867a80770094143800524f500de3a48d6e806b22ac16c85328053009414384710531009600c802923a20fec16782c9000a009401a8037013a0b8c4354037800a00042144035a36e10ca012c2d30002009402391b7101d00a61698001000a00a409791d1118e1d541474029892643441e783c7038a231a012c2d305aa0e942de80930616415200cc019074a068a00cc2d50002023c153801901261034802401985aa000404782a70536000416a808f054e04cc931401191860da41238484800f045c06a40018a6a00040038235073e0e5c0028011071a0064012842d02ba0e1c18f81031dfe00a48db803509a2016201ac39f00d20e3c2c9854d05ed00a6000839f071e00140c181c104423b6c33d4025815a00141cf8025000e0c8c6f7821d00d200440d58dd10052116c6b240299c52055402b8f0102ae05fc24e8905199a14bc01a86fd026a389c0448e2c804b067c0084019833e308a008c38d000a0e7c0008d21175e004402580ad000e0c8c693821d02a2015c11a80690032040c216803b19e6351469e803705e6224a00cc0051a422ebc025821d02a2015c11a8d4908b633cc0ab8025198200d401480fb09520b5c02180191a9a19041f78d3d0af60122014cd491a42015c6a2812107fe3e62012c0051a422ebc0258057046a03cc0148043004a153c1f782a51f31012e4828029110d00ee25590a90b0a00b46a94011815a0e7c0028d2102a2015c0038001046a01a412f82cd04ea241466080350646349c10e80111a7a20a46a4801919e60bcc03387f48033015c7808157093a283c3fb8d4c802302b41cf8001000e0c8c693821d04ea33040028905059e097c690815100d2004467982f321561f1c02b87f506860fdc1f886df1a9a3b8c69d4011873e000413a8cc1006a0014482825f015a34840a88baf00ae001c08181570646352469383f5043a00447cc8d4d01120482008c03511a23e343b88b4c800f0e7c0028007059a0b042e24007871a2364056839f002200646d0821d009600146cc80071992037401a89111a0e00ec15540498dc2202a01dc011071a00041cf83970076370c2548dc90092100c6e240498076370c11a83010092413c3fd403b97da10041fc8dc91b7e00ec734404997da08d407d84a905ae3724329842707fa36fa00cc39f000a022c4044011871a0004056839f000a004400c822b00921db46d7818f1012049407485af1bc501260568019043a0e7c0028813073e02b400c821d071a08ac72e8c51000208d407682d70b7219342854019873e02b400080191f220bbc008838d046a065c024805305ad012600280d301da03ec7ac80550bad00660088049071a001c002839f015a2444000823500a61fbc3e182d7094e034c07d819709b6175c01a8019037a015629d8d4a803324443ca8797104e0064395856d1a75014e16a838d073e0862008c38d000e00141cf80ad12222364002839f199a00d46118001015a0e5c482801100a608ac10e8e2d1bde073c8a28daf064a00ec827830709ed014e002839f199a00d448280111c4e34840468049015a01a40f08d6500a60ffc1fc8e2909163872029c035060900460248001046a02b41cf8069072e001407d84a905ae38b411581e11aca014c7148fd708063c4a003c38d22ce00040e08007015a0e7c034801100aa05fc02e84a9005210bc34091fe80bb00144438e6b0eda066442c85d7102614ec17981f680ab00140c8402989520c0a008c3971f2237040148074800f00141cf8d99071a459c4248001038202b41cf8069072e00146b281fd01fe031c115821d1c5a37bc2d7876c800302b41cf8069000a001c6f582f100023594111884480030014003839f015a00440308065000233340bf8dd1051206ac69040019bd6088c03482f10002052a008c3972222004201cc6410e7500460568005073e001c6f5822300d20bc401c8011071e0e5c1c683870b26029c1348ccd0512015c69080d700aa46ac06085870cfa11ea02acc2300ba053448880550206359206bc0f3000a08f4254873b1c4e036c8d5876f028238a414d8042814f01a46f5822305e20df4246886d01ae37bc0538e710aea16543ce86c51e8e1f1c430833b067a20540aa845081af0e34111806905e200e419189112356034c2e240a79c5a37ac111806905e237bc1228e710aea1e742bd87c71c460cec19e891105d23f5a003c0ad028e088c1cf806905e20544008838f000a0e341c3853f0676164c3e38783014e018407280dd01ae001c071819109b6341c0bf843f10b1038e0928fb110e9001e0a8822305e20cec3e2876b06fa0acc191800704c2038c0e68111040a0a4478d82d0814f02b4111839f00d20bc42898f5880031e747c582f104d200040534147873e00140cf8d25024a0a240c44117822e04f206ac4830279004600882890022049400281888023051c05680d5059a0b2c1cf8069000a0044127805702a200e4178822306761f34097804307de1da442486428023051c05680d504be00420a3c323015a03540a8825f073e) (ReplayFast.packedGroup 6 0x3ec0658548821720341d540ff82b6417404983aa81e30d3c1d540eb825e01ca06ec06500061642062c1af1a7206c46de409980b6023a028c51d0043411c04c8021018a05b485b858d0ae60374280820908be0bb4028843481bb05b4314837f04920e6c3eb882300a210d430082810c66168c32280eb08bd0266062800f0131031628c857c804303fc010877b0dd1008685b80210a2229ea010c50701fe1b5406e8603123e2b14313844f208e04f48868377003a0e2c42a8a070b2a208c31f8f79041e2c5415980f1004226f458d824b018a3cc207fc0ff01ba180c85b8a8d0216281c8f384a4821740a4085850709ea1ba2085c9bd072a0292082c37906ee19e207fc5190329037627a86e90a2215aa00bc0dd002d03ce0ce8758802f005c680819f1b25016605e8059031a03cc094801b0002069202cc0bd000a157c1ab824d04a20162079c3470d6202f40c6812f0252030c27283cf057903b61a384731d9a05c406a40eb88324482062c313018900de05e861f006e08041ea812903d20f12074c6a10d4a1552065c0cb0319038e1b684bd01c5039608584de81c744e46c840dd802e06840da8cf681b704b40a940d78ea61c1c08e81c704b1033e00180cf075503568079099081a0694437800281a7089430c870305820eac221903e81a31b4408f84d31fe602a41db88fc80ab090414e903e802b015400a405d80ba0052023c641008d007e320801e80571904015400380060052067c1ef002902de05b8014818f190411440c58c8248f205dc641045d02d60f38014807b00f400a404b80960052056cf51002902ae45a8014814f199c00a409d8cd2005204dc6410761025e3208ec4812719043f740918c821f0a046c3e50029022e6d68014811316dc00a40858c82135a03fd22b002901f68e8801480f704e400a40778c72005203ac6110029019e306801480cb1d5400a40618d421aa409e40558006015202ec2eb06e205bc1b585fb00661c5c463805d02fe04bc8cd8487076e3c2404d405d8796124a02cc6b102f608dc02083da80ab1d5413b405380a6015428f911d0a4e27d202ad0b700a6015488e8a0880ab42dc2f14053a16e085c501852313fd014635c84f0802f06cc00b403d810a00f2025c00308c5012611f85bc804b07ec09f401580ba0bf402e80150d12012402c806100ba009422e8e4501464152012c06100b201240298855117a0174025802509fa2cfc0288347002a276403487530e6201545378ecf23ea414c1e08b5b0b2a051482a8f2b0db6163c1ee820b02a501760308059009601240298aa7109a3b8475f8a1f00b22a9c4b0802500a240a44ec80f11a45012602e80610096009403284fd00ce3d94024806107c1019e27a8061009621347708ebf004a019427e892d141a00548148b2d138e03c48238a5680cb012c0b68061004a01ec42688071dc214741b1850706fa1ebc565406180ca13d4012806106ee012c823850714ad0196012806106ee0164691406180b2012c28e8adf00bb012c28c84ed04e611e43bd8a8080b3147c02540578c2e07ac13d40558f0a0b7c3db4053804a3d94028c01516a1012e0298fc3009617ac591404b80a611c424b8025149642dc545837700a22134770891b1086281410489bb01e2012a029cf67208e014c85b805514962ba40128a8b06ee014c1c78051109a3b8402b88431409015e3d78b09004a292c354873106ee014442988151dea165426090c51632066c025405380a62ba202acae9006a014e2f98b2280a300947b2804b802a2c4a024c0151659011e1c68eb5218a00a4859910710fa102c78083bc8077071c1a2803a805343048488eb50426131431e8028808b13647f4835b00770ecc000808e80371d1c0f64015802a006c01bc20103d202d4154401b802a011401b82011ef208e41ea801b05f6124c27084e3012e054c184401b9ef2080411c801507aa006c2498417012e034405c8437114a063200dc037008a005400d85ef0451006e1ea82fb043500567bc80150036105c0ed401b840200540f48f7904720f5435c803b016a12440b180bb003500ee01d8015806e012402282011ef208e48a28015008e174436d83bb0451011e00a82011ef208e402281f500923d9c39883d5004a105c20a85b3086e06040bf90f9008e14cc03f8a96802b3de40228049006e0054042801b03020ce200ac2011ef208e41ea85d1009600540b1826a809708047bc823907460c22024c0370d5e089c47581e300921b2c57e403b825208040f4803a80933de415881610172006a023c8b906ee0de44c64045840207ac7bc823907aa185c02282a9092611dc20b80511e9a10f407a804309c601f2022c20103d61ae4095813100a203ac114403f8d72134c278403b80a208a201bc4710d72185c1008f7907aa13c411c841709aa010c05c843d0a1e108420e828a803f007c22c4031a08212e2012c025098612d2012cfc3004900ae1c682c100560972012c031004a139a018c03109d60e3c27780c50f5e13cc01a85b50ab642dc26481dd06fe01041578b41019e00fa01ac747020900c627983950a4a139a015c17d076100a68cc802b00621a1c85a85e91d710096277852109e500660248e05036a345a001c001000a000c164818922ce072a001c2c905aa3f8c002800105aa0b4c1678019004a0a1c014803b006a))) (q (q (ReplayFast.packedGroup 6 0xd742cf801b0dd21a8c35f83830026181c2ea846b05b60062004c0150012411c5164009801e005429b8a9d005611ec31880090dd2069c1f380ed1335002600a82ef003614dc05a80290012266a015c03105de006c00a85370d4e157437482110056167c2f38565133500ae007838d05de006c2ae808b00563b6a018c0150a6e006c05a909d00530dec76a8855117a0ebc2cb8a788037005401491f7003e006c05a860300621aa401482ef002a013c2cf871d109a3b841b98035241e25e201ac01b006a007c05a80310052013c31285b100a211344e24051803600c400f80b50c061aa401482ef002a013c2cf871d109a3b84907404f806e00d67b380290a3e2c12018d04700623d9c52440318a3e00a60078029005f411c52e4029801e006c59982ef0da20d3c0148a13071a0a7c06988e68053003c00d8015153a007c00e80b48037003c823801b14ba005454e82db1666007c1bb86e90d4200bc5098029139a3b54123826f109a05ac770903b1db62c3a017c00f00362ccc0178037139900be007801b002a2a7400f860b208e479c52e401b801e007c37486a1208e005435f801b04be182c2cf871d109a3af4770802f03e6483c908847a805f003c1c6802f1db6053c463402f802a00c40178a868063007c00d860b0dd21a84823801504be167c38e884d1dc2483c1e6401b80621ba48238015003600dc00781f31336167c9068978803700c40079047002a00a42cf80bb0036147c4db4029801e0e3435c90470c320b0412e922d016207a4027802901be026c0c08099092900a61c6802880630054549904714a60b6c00f86e90d7e1a841bb8438805f146c53b40298052033a00fc00f002614e200dc6b900ce000c1c6801b0bf6092c12984f9221e02a200dc0770e2a111c0568423041a02a476d40198c5e28da009c5270a29003e03e838f0026003c00f80188027006c41990b71fb23f1c2c080811ece4994017925901fa0454089810700261b5401840139066003c00f83e9002606840eb401b801e43c2009cdab1d023a0c73f8d79035a0ffc438400f803e0ab40e181c7001e060404280d8801f007c13f8db5003600140df8713006a1b5c1ca80d920de17842f8800f106616ec82e9137021e050c0168013010e386c2c181b902362242007c01f00d236d400785db1b62124a01ac01f01ca1bb4070401fa08e3d9c00f90b70e260d1c05e861f006a0014166808506ae027c2334035817a00dc03c83171fa5007e85b8053003e1dec2cf401f80a642dc035803500ba014c85b800709da42dc00f8627089e014485b80e90892155425d8101086101ae7e185ac80bb42dc288805b87221672029c06b216e014c02d8035000e13040378f011ece1a0c02e406f871e20cc03580f3072a0252035d0b700a6071c286859e80a7014c0b2405d871e061a02dd0b709ea167a029c16706f60de4514403d9ece20cc16140398d5e08047bc83d50472051413540339db601ac0ba825680530d341c6824b00fe02dc01e85ec804b0e34014402180ea10ea00fc57f0042131a00bc4530a12150459d858a802b203c00a8387002e071c048401782de005426590b7003e06fc00b80c8803f00541c38090802b043407b801502b2325400bc2fd02f61a240be8005070e00341b881c320aa0bac0198af10146098c3d5801709a20f24249401785fa0e1c1728689001a42dc1e18043096e052410581ff027a264c4c585990c55005682a825b021a0e1c1758033002a0f2c1ee4015821a0e1c17286890e2e3f4482a801f0bd217ec36e8015031a121c21e4015a0aa17ec12d838705d601bc01988bb0dba0b947e880f5091e0f0c085400d8e2e0df483080390d120b94175880f20aa3cac12d800d06de132c41a86d1069e043400f810b027601bc01286cc801b0df401c8053002e014c82a825b0bf6203c1be82eb05ca1a2401c9061021a007c36e800d0692005408583a508b100361be82eb20aa096c407810d00660edc006401586fa418401c8689101e007c175810d20aa096c00a90b7013601bc01985fb077e102402e401f81fe056c038400da0aa014c1be82eb04b6203c08680331e5600e400a90b70772016c006801f0006029c1d5823f0ad2104418d8464801b203c344803920c20df438b800d0ab203fc038c0030755016e1be82eb20aa096c407810d00660ee42fd82e50072005438b88bb085e016c2ac80bf0755016e38b867f090e0632029c80f20c23f6201cd0b7002a00e407b80df101e05f483082e506fa0bac1d38053121e0cbc04386dd01560752029c37d00720e9c172880f037e12dc85b801501ee037c175905504b605bc01981c302fa001482e8053008602348f940538bf6021c11980a7233a0edc0ea4039a0c20df40e8805b05d60dc40e1926d018a0b94407831d078605bc64a807107c600ca00ac1c7002a00e4830837d216e10a404785490a9621743a980170d120bac0b980ff05ca003436e806f02161a7c2598337074a0f5c18c81bb0476014c1c28b0a811f023c1be8091802e418404a408f86fa10a426791b6802b0df400a403986fa0bac01c9061011e0e9c21481730122005c0ad810d06363cac36c409186fa0252047d06106fa023c40d81c90fa1023e0e384588073071c1be803905ca429a01cc37d011e01943449061075602440498717041622fc17286db0072) (ReplayFast.packedGroup 6 0x21b41d68645057e074c22880e70ee900960038011005a003c000800d0046218440a88631046180c00a8285038e0ea41c682bf1e92074a011c015095e149c1c1851f08c1003600a800f0c4a0044006800b0a4a06547e1851f1519003600a800f0022267c1c1802310be0d8433c400789620042000c01109620014016800d004a000401b80110c06003401282b3001e0e1401188631046217c3ad8a95002a001c84a82bf0c4a1ed4013802b1f9a016a013c595070a009a006c00f00220034011885f0eb62a5400a801108f60014823867c801b00341c1847a804f0f9c4774025804a0014013402f8c4a02842d4849e804b003c00883850046217c3ad8a95004a1afc430881510c6208c3da87b10c4a180c01681c70a523b5413682b5051a1bc43a682930c92087c06085950b4e08546fa8c0d104237c48d588f9030a17dc0818d8c804f0044301802d002a009c8f3884e804f0054008800f070a008c42f875b152a009443188230f6a00b40178027208e00ae4c082492056016a013c5a30f5616540158011001e0e1401188631046180c01681c70d7a010c0208fe706a60d4401382a7036e02e4233402f870a180c15f9239093e080c15c82b702aa0ffc01782dd09ba01e2017c86d10d246aa015c5951ef20c3a012c0a5002200540028105133d008e0078527095e147c7b38ac4801f0044301802d002a008c012808d011e003c8f3803b027900968238011002a008c301802b0b2a168c7bc8024805700b40088023000a3d9c00a81c70056185c35c8fc907aa450c01e8145010500ae05480a7005602b4440402b8d422a544268ee110aa22f4301802b00be479c0314025805e00a48f3803280470054008802d038e0e3403b86a1004643041608055075607fc19b834506363d1412e806b14f20ddc02b4023805a005403b838d002200dc0548061152a215445e80250046019c04f88e10065008e0168011002a01dc1c6803700c202a454a8855117a208c4268ee1004a008c01e8853006a00ac0088061152a21347708855103a3b6c023816b20160254014806d0d9201aa01ac81500c601443d586c30a32168c737833f0dca014c1e0846f066e107c27d9001028a41742364023802a02a41c686030a5212747e1802b00ba028c01a862700460134027402b848e021c16d88e1207600aa043c0810052081c0364077816e0232012c02d1f92009202bd08d01c50096016838d006e185c012808700ae01da043c03d038e0d2c1a6808382a6152203bc46d0656451404b4057871a00dc02b829f11cd015e780803d21a1004600880770a3a3d9c0384037a0a200dc29f401180223d9c0ec403788aa049c6d74011800a411c02b8383095e217c3e98863103a00dc01681c7091a1a9416d808309023f0c22f84750c6a110420f804709f205ac0084083870612bc42f87d310c2205443188230c4a41143948485048617641c68f6123e2110203cc1270f55015e00a8056806f005401b838300af147c7b38542808714b435e81c70c2e01042ca92390896015c91180af22820422020c6170d7a05e42b880b3244607c406d818c806f00b400a851f0b423d9c9148543240e1282016c0ab00123f0c0584005817a001404380830de6033411680c3017a04a40c6818b02260434484833100824342002c0bd006e00b403c8005031a041c0c440058c3e02f40e1800500860e4c1e8843c80f306fc05d402d806e00b405e904700f207e400280cd0177048c0c64037868e411c34480bd017600140c68189006e035409780cd116207e205dc61f017a411c1c980f904aa01e2007c00f01dd02de00781a8816b003c13240b1801e1efa056c00f104902ae007867a8153003c2c940a7801e151a051c00f1109027e00789a28137003c2c44099801e286a04ac00f148d024e00789fe8123003c53f408f801e288a046c00f1555022e00789e8810b003c5484081801e294203fc00f141101f600784fe80ef003c2744075801e1332038c00f097d01be00784ac80db003c520406b801e29aa033c00f1465018e007899280bf003c4bf405d801e26b2029c00f1381014600789b4809f003c4eb4035801e2222019c00f154100c60078ad6805f003c50b402b801e2c5a014c00f14c9007e00c80128037003c1c6809a802f0024289800f002a005c3548009003629fc28382db04de0ed4564401b8a22002200bc0092052144400b401989a600ca00bc00f0a2626b2004c015001e002400b851f153900260048017002a2a1a00bc01f002e00a400c904720520024524835d0036167c4c48247146e106c31783548053003c01740198036181c823835d00321ba435f80090036154452489e1237a0d944314019801e411c02c81f2802f005c014838d003100a61bb801b0c0e0aec00780090a0900661bb801b1eca2134770920f05de002400d855d0a3e26dc860808b160e18942264017801e24ec00b89cd00b2003c0048b0f06ee0bbc00d86070aba154405d8f6510aa00640458a130b362b4200cc00f06ee0b6c00d86070d4e0df41c680631425005e00c801a80130024009c00f118d0026009823700361574269871507d61fe436786b11e2a104420f84f902f616541e0812f222600241ae80b5069e0b9c068831f01e20c54036859f1072005a009c00f0012006c13e80ed002624ec29c8a5d139a0066303805e8027)) (q (ReplayFast.packedGroup 4 0x14008801500fa0064038816d000a004400a807d00021ac4003904700b2134c238849500de046403a4007800a0044000809b007200140088001013600fc05a80058022004c00b800d001200142818030800b00140088007002600340048503001641dc02e400b80260044823800d0012140c03640078002001c008800b0026140c0494017802a004c00280110002005c39c80090a06017200bc0011c9a006c823800b002200740458099002e215423e401d856a18a48238005002202a400980010e72002427e911f0665006e008801300021ce400485030121005e3118553000248c420c8039018d004e00a800100261d4c0058011208e005c03f8085003a020200bc01f0001004e00280690022005482380a8801700540028011208e02a4000800b00d21d4c009400b8016005c000802300360b1c1628024802f009c00a80050022411c05481c704fe070c0df80010d621b8c26984710b2a12441e080731072170c00b8028804f071c009401980320002012c3d90d6211c424a8ff301d61b8a007c0b1001d008e1a78000802300342898008801f0024006c001038e1d4c02280010ea6071c01e854a8017035c00040078e720022000c0012052411c007800d0d7e001c00086250022180c011886310c2208c40a802500160e0c0af802f10d2) (ReplayFast.packedGroup 1 0x802d009600b40008065038e001400181690111000e016800100060194002823f00f602740e3854f0092000405c8020800b00b406e8001801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27298 : (runProg 6 (evenMask 217) (s27298,get4 s27298 0) p27298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27298 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z5282,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),(R Z6278 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z7442,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4178,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1127 u94 94),Z5555,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6550 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),(R Z7735 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4550 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5815,Z1322,Z1322⟩,⟨(R u47 Z2402 47),Z6908,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3101⟩,⟨⟨(R u78 Z689 78),Z5074,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1568,Z6002,Z1568,Z1568⟩,⟨Z2645,(R Z7151 u64 64),Z2645,Z2645⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5310,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6346 u64 64),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2806,Z7472,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),Z4244,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1166,Z5576,Z1166,Z1166⟩,⟨(R u47 Z2196 47),(R Z6650 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2947 57),(R Z7786 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4642,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1381 91),Z5833,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2418 47),(R Z6945 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5113,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 Z1642 96),Z6070,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2675,(R Z7226 u64 64),Z2675,Z2675⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3859,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z5372 u103 103),Z1018,Z1018⟩,⟨(R u47 Z1979 47),(R Z6410 u94 94),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨Z2859,(R Z7521 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z289 15),Z4302,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1210 96),(R Z5726 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2248,(R Z6730 u64 64),Z2248,Z2248⟩,(R u57 Z3001 57)⟩,⟨⟨Z546,Z4676,Z546,Z546⟩,⟨(R (R Z1419 u27 27) u32 32),Z5850,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2497,(R Z7023 u110 110),Z2497,Z2497⟩,(R u96 Z3294 96)⟩,⟨⟨(R u78 Z797 78),Z5171,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2706,(R Z7277 u64 64),Z2706,Z2706⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1081,Z5404,Z1081,Z1081⟩,⟨(R u102 Z2067 102),(R Z6478 u110 110),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2905,Z7641,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R Z5750 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2280 106),(R Z6855 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3072⟩,⟨⟨(R u68 Z586 68),Z4719,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,Z5868,Z1469,Z1469⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,Z3351⟩,⟨⟨Z887,Z5201,Z887,Z887⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R Z7387 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z948 91),Z5291,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1853 68),Z6298,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z7448 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4187,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,Z5561,Z1137,Z1137⟩,⟨(R u106 Z2176 106),(R (R Z6568 u64 64) u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2935 121),(R (R Z7747 u64 64) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4594,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1335 u94 94),Z5819,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u47 Z2406 47),Z6917,(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5081,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1581 96),Z6022,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2658,Z7183,Z2658,Z2658⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z5331,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1954 102),Z6358,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2810 53),(R Z7482 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4258,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1177,Z5584,Z1177,Z1177⟩,⟨Z2223,Z6666,Z2223,Z2223⟩,⟨(R u57 Z2953 57),(R Z7796 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4656,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1387 91),Z5837,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2454,(R Z6972 u94 94),Z2454,Z2454⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u15 Z719 15),(R Z5145 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1652 96),(R Z6086 u110 110),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2684,(R Z7247 u64 64),Z2684,Z2684⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z5390,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1995 47),Z6430,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2883 u64 64),(R Z7538 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z310,Z4310,Z310,Z310⟩,⟨(R u96 Z1217 96),(R Z5731 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2266 u42 42),(R Z6763 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z555 4),Z4683,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1424 91),Z5854,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7030 u64 64),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u96 Z804 96),Z5175,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1740 106),Z6150,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2713,(R Z7292 u64 64),Z2713,Z2713⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4125,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,Z5409,Z1093,Z1093⟩,⟨Z2073,(R Z6494 u94 94),Z2073,Z2073⟩,⟨Z2909,(R Z7645 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z361 68),(R Z4520 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5792,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2287,Z6884,Z2287,Z2287⟩,Z3086⟩,⟨⟨(R u68 Z592 68),Z4726,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z5872,Z1473,Z1473⟩,⟨Z2600,Z7086,Z2600,Z2600⟩,Z3357⟩,⟨⟨Z897,Z5207,Z897,Z897⟩,⟨(R Z1813 u103 103),Z6226,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),Z7405,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),Z5296,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),(R Z6310 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7455,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4198,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,Z5565,Z1153,Z1153⟩,⟨(R (R u106 Z2183 106) u110 110),Z6582,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2939 121),(R (R Z7758 u64 64) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4618,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),Z5823,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6933,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z707 15),Z5086,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1588 96),Z6038,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2662,(R Z7192 u94 94),Z2662,Z2662⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z5338,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1966 102),Z6374,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2821 53),(R Z7500 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4282,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1181,(R Z5718 u103 103),Z1181,Z1181⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7842 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4662,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1391 91),Z5841,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2459 47),(R (R Z7000 u64 64) u94 94),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5162,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6102,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2694,(R Z7251 u94 94),Z2694,Z2694⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5396,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2040,(R Z6448 u64 64),Z2040,Z2040⟩,⟨Z2894,(R Z7577 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4392,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1224,(R Z5737 u103 103),Z1224,Z1224⟩,⟨(R u106 Z2270 106),(R Z6805 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z563 4),Z4695,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),Z5859,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z843 65),Z5182,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1750 102),Z6170,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2717,(R Z7306 u64 64),Z2717,Z2717⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4134,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z5416,Z1101,Z1101⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6514,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),(R Z7650 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4528 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,Z5799,Z1299,Z1299⟩,⟨Z2302,Z6899,Z2302,Z2302⟩,Z3092⟩,⟨⟨(R u78 Z632 78),Z4730,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u94 94),Z5966,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2608,(R Z7117 u64 64),Z2608,Z2608⟩,Z3375⟩,⟨⟨Z905,Z5234,Z905,Z905⟩,⟨(R u4 Z1822 4),Z6238,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7423,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z5304,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨(R u117 Z2786 117),Z7462,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4230,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,Z5569,Z1160,Z1160⟩,⟨(R (R u106 Z2187 106) u110 110),Z6630,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2943 121),(R (R Z7768 u64 64) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨(R u91 Z1373 91),Z5828,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6937,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3158⟩,⟨⟨(R u15 Z711 15),Z5107,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1638 96),Z6054,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2668,(R Z7201 u64 64),Z2668,Z2668⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5367 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1973 102),Z6394,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2836 117),Z7510,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4291,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1192,(R Z5722 u103 103),Z1192,Z1192⟩,⟨Z2239,(R (R Z6698 u64 64) u110 110),Z2239,Z2239⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z523,Z4670,Z523,Z523⟩,⟨Z1409,Z5846,Z1409,Z1409⟩,⟨Z2467,(R Z7008 u64 64),Z2467,Z2467⟩,Z3259⟩,⟨⟨(R u15 Z765 15),Z5166,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1694 65),Z6118,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,(R (R Z7256 u64 64) u94 94),Z2699,Z2699⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3879,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),Z5400,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u38 38),Z6458,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2901,(R Z7617 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z340 4),Z4404,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5746 u103 103),Z1235,Z1235⟩,⟨Z2274,(R Z6828 u64 64),Z2274,Z2274⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z577 68),Z4708,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),Z5864,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7068,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3317⟩,⟨⟨Z864,Z5189,Z864,Z864⟩,⟨Z1771,Z6186,Z1771,Z1771⟩,⟨(R u53 Z2725 53),(R Z7353 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4164,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1123 u94 94),(R Z5537 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),(R Z6534 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),(R Z7695 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4542 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,Z5808,Z1310,Z1310⟩,⟨(R (R Z2345 u110 110) u111 111),Z6904,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3097⟩,⟨⟨(R Z651 u79 79),Z5066,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨Z2613,(R Z7128 u94 94),Z2613,Z2613⟩,Z3382⟩,⟨⟨Z914,(R Z5263 u103 103),Z914,Z914⟩,⟨(R u4 Z1831 4),Z6262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7432,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,Z5284,Z940,Z940⟩,⟨(R u4 Z1838 4),Z6286,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R Z7443 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4182,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1128 u94 94),Z5556,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2164 106),(R (R Z6554 u94 94) u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),(R Z7736 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4552 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5816,Z1328,Z1328⟩,⟨(R u47 Z2403 47),Z6911,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3102⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5077 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u15 Z1569 15),Z6006,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2646,Z7173,Z2646,Z2646⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z5311,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R Z6348 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),(R Z7473 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z225,Z4246,Z225,Z225⟩,⟨Z1169,Z5580,Z1169,Z1169⟩,⟨Z2198,(R Z6652 u64 64),Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R Z7787 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4646,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1384 91),Z5834,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6949 u94 94),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3183⟩,⟨⟨(R u15 Z716 15),Z5114,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),Z6074,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2677,(R Z7228 u94 94),Z2677,Z2677⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5387,Z1023,Z1023⟩,⟨(R u47 Z1982 47),Z6414,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2878,(R Z7522 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z290 15),Z4303,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1212,(R Z5728 u103 103),Z1212,Z1212⟩,⟨Z2259,Z6736,Z2259,Z2259⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z548 4),Z4678,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),Z5851,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2498,Z7025,Z2498,Z2498⟩,Z3295⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5172,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6138,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2707,(R Z7282 u64 64),Z2707,Z2707⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,Z5405,Z1087,Z1087⟩,⟨(R u102 Z2070 102),Z6486,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2906,(R Z7642 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z351 4),Z4418,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R Z5751 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),(R Z6868 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z587 68),Z4720,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5869,Z1470,Z1470⟩,⟨Z2582,Z7080,Z2582,Z2582⟩,Z3352⟩,⟨⟨Z888,Z5202,Z888,Z888⟩,⟨Z1793,Z6210,Z1793,Z1793⟩,⟨(R u117 Z2738 117),(R Z7397 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3743,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),Z5293,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),Z6302,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R (R Z7449 u94 94) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z175,Z4188,Z175,Z175⟩,⟨Z1146,Z5562,Z1146,Z1146⟩,⟨(R u106 Z2177 106),Z6570,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2936 121),(R (R Z7753 u64 64) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4596,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),Z5820,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u47 Z2407 47),(R Z6922 u94 94),(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5083,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 Z1583 96),(R Z6026 u64 64),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2659,(R Z7187 u64 64),Z2659,Z2659⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z5332,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1957 102),(R Z6362 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2817 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4270 u103 103),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1178,Z5585,Z1178,Z1178⟩,⟨Z2224,(R Z6670 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z7802 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4658,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1388 91),Z5838,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2455 47),(R Z6981 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5146 u103 103),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6094,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2690,(R Z7248 u94 94),Z2690,Z2690⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z5393,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2030,(R Z6434 u110 110),Z2030,Z2030⟩,⟨(R Z2884 u64 64),Z7567,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4312,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),(R Z5734 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2267,Z6787,Z2267,Z2267⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z557 4),Z4686,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5855,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7033 u64 64) u110 110),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,(R u96 Z3300 96)⟩,⟨⟨Z811,Z5176,Z811,Z811⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6154 u110 110),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2714,(R Z7297 u94 94),Z2714,Z2714⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4126,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1098,Z5411,Z1098,Z1098⟩,⟨Z2076,Z6498,Z2076,Z2076⟩,⟨Z2910,(R Z7646 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z365 68),(R Z4522 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5793,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2293,Z6886,Z2293,Z2293⟩,Z3087⟩,⟨⟨Z599,Z4727,Z599,Z599⟩,⟨Z1490,Z5954,Z1490,Z1490⟩,⟨Z2601,(R Z7094 u64 64),Z2601,Z2601⟩,Z3359⟩,⟨⟨Z899,(R Z5224 u103 103),Z899,Z899⟩,⟨(R Z1814 u103 103),(R Z6230 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7410 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),Z5297,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),Z6314,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z7456,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4210 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,Z5566,Z1154,Z1154⟩,⟨(R (R u106 Z2184 106) u110 110),Z6594,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2940 121),(R (R Z7759 u94 94) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4620,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),Z5824,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6934,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z708 15),Z5087,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u91 Z1592 91),Z6042,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,Z7193,Z2665,Z2665⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5339,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1969 102),Z6378,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2822 53),Z7501,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4285,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1182,(R Z5719 u103 103),Z1182,Z1182⟩,⟨(R Z2236 u111 111),(R Z6686 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2976 121),(R (R Z7845 u64 64) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4664,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1392 91),Z5842,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2461 47),Z7003,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3244⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5163,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6106,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2695,(R Z7252 u94 94),Z2695,Z2695⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),Z5397,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,Z6450,Z2047,Z2047⟩,⟨Z2895,Z7586,Z2895,Z2895⟩⟩,⟨⟨Z334,Z4393,Z334,Z334⟩,⟨(R u96 Z1226 96),(R Z5740 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2271 106),(R Z6817 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z564 4),Z4702,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),Z5860,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7043 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u96 Z3309 96)⟩,⟨⟨(R u65 Z845 65),Z5183,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),Z6174,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2718,(R Z7333 u94 94),Z2718,Z2718⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4146 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5417,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6518 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z7651 u64 64) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4536 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z5800,Z1300,Z1300⟩,⟨Z2320,(R Z6900 u64 64),Z2320,Z2320⟩,Z3094⟩,⟨⟨(R u78 Z633 78),Z4731,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1498 u94 94),Z5970,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2609,Z7119,Z2609,Z2609⟩,Z3376⟩,⟨⟨Z908,(R Z5259 u103 103),Z908,Z908⟩,⟨(R u4 Z1825 4),Z6246,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7424 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z5306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z6330,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7466,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4236,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,Z5570,Z1161,Z1161⟩,⟨(R (R u106 Z2188 106) u110 110),Z6634,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2944 121),(R Z7781 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4635,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1375 91),Z5829,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2415 47),Z6940,(R u47 Z2415 47),(R u47 Z2415 47)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5108,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 Z1639 96),Z6058,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2669,(R Z7205 u94 94),Z2669,Z2669⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3839,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5368 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6398 u64 64),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2843 117),(R Z7511 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u102 Z270 102),Z4292,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1203 u32 32),(R Z5723 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2240 u111 111),(R Z6710 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z529 91),Z4671,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5847,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2469,(R Z7015 u64 64),Z2469,Z2469⟩,(R Z3260 u111 111)⟩,⟨⟨(R u15 Z767 15),Z5168,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1698 65),Z6122,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2703,Z7260,Z2703,Z2703⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),Z5401,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2054 u38 38),Z6466,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2902,(R Z7622 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z341 4),Z4406,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R Z5747 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2276,(R Z6838 u64 64),Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z580 68),Z4714,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),Z5865,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3331⟩,⟨⟨Z875,Z5190,Z875,Z875⟩,⟨Z1782,Z6190,Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4166,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1124 u94 94),(R Z5539 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R Z6538 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R (R Z7696 u64 64) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4544 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1311,Z5812,Z1311,Z1311⟩,⟨(R Z2346 u110 110),Z6905,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3098⟩,⟨⟨(R u78 Z679 78),Z5070,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1518,Z5986,Z1518,Z1518⟩,⟨Z2623,(R Z7135 u94 94),Z2623,Z2623⟩,Z3384⟩,⟨⟨Z915,(R Z5265 u103 103),Z915,Z915⟩,⟨(R u4 Z1833 4),Z6266,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7433 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),Z5288,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1848 68),(R Z6290 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z7444 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4185,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,Z5557,Z1129,Z1129⟩,⟨(R u106 Z2166 106),(R Z6562 u94 94),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),(R Z7739 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4590,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,Z5817,Z1329,Z1329⟩,⟨(R u47 Z2404 47),Z6912,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3103⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5079,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u15 Z1573 15),Z6010,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2647,(R Z7178 u94 94),Z2647,Z2647⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z5312,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z6350,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z7477,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,Z4250,Z228,Z228⟩,⟨Z1172,Z5582,Z1172,Z1172⟩,⟨(R u47 Z2207 47),Z6654,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2950 57),(R Z7790 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4648,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1385 91),Z5835,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6958 u64 64),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u15 Z717 15),(R Z5140 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1650 96),Z6078,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2681,(R Z7237 u64 64),Z2681,Z2681⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u53 Z1027 53),Z5388,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z6422,Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R (R Z7527 u94 94) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4306,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1213 96),(R Z5729 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2261,(R Z6747 u64 64),Z2261,Z2261⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z551 4),Z4679,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5852,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2499,(R Z7026 u64 64),Z2499,Z2499⟩,Z3296⟩,⟨⟨(R u78 Z799 78),Z5173,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1736 u42 42),Z6142,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2709,(R Z7286 u64 64),Z2709,Z2709⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3970,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,Z5407,Z1088,Z1088⟩,⟨(R u102 Z2071 102),(R Z6490 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2907,(R Z7643 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z352 4),Z4420,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5752 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2282 106),(R Z6873 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z589 68),Z4722,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,Z5870,Z1471,Z1471⟩,⟨Z2585,(R Z7081 u64 64),Z2585,Z2585⟩,Z3353⟩,⟨⟨Z890,Z5205,Z890,Z890⟩,⟨Z1799,Z6214,Z1799,Z1799⟩,⟨(R u117 Z2739 117),Z7400,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),Z5294,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),Z6304,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2780 117),(R Z7451 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4190,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,Z5563,Z1151,Z1151⟩,⟨(R u106 Z2178 106),Z6574,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2937 121),(R Z7754 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4604,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),Z5821,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6923,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5084,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6030,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2660,Z7190,Z2660,Z2660⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z5333,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1962 102),Z6366,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2818 53),(R Z7488 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4272 u103 103),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1179,Z5586,Z1179,Z1179⟩,⟨Z2225,(R Z6672 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2973 121),(R Z7822 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4659,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1389 91),Z5839,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2456 47),(R Z6991 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5147 u103 103),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6098 u64 64),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2691,(R Z7249 u94 94),Z2691,Z2691⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z5394,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2036,Z6442,Z2036,Z2036⟩,⟨Z2892,(R Z7568 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4380 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),(R Z5735 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2268 u42 42),(R Z6792 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z560 4),Z4690,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5856,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7036 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u1 Z814 1),Z5177,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),Z6162,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2715,Z7298,Z2715,Z2715⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4127,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1099,Z5412,Z1099,Z1099⟩,⟨(R Z2081 u103 103),Z6506,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2911,(R Z7647 u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z366 68),(R Z4524 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5795,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,Z3088⟩,⟨⟨(R u15 Z615 15),Z4728,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1495 u94 94),Z5958,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2602,(R Z7106 u64 64),Z2602,Z2602⟩,Z3372⟩,⟨⟨Z901,Z5227,Z901,Z901⟩,⟨Z1815,(R Z6232 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7417,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,Z5300,Z966,Z966⟩,⟨(R u68 Z1863 68),Z6318,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R Z7457 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4212 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1156,Z5567,Z1156,Z1156⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6614 u110 110),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2941 121),(R (R Z7762 u64 64) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4622,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),Z5825,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2412 47),Z6935,(R u47 Z2412 47),(R u47 Z2412 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5104 u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u91 Z1597 91),Z6046,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,Z7196,Z2666,Z2666⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5365 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6382,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2833 117),(R Z7502 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u102 Z264 102),Z4288,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1186,(R Z5720 u103 103),Z1186,Z1186⟩,⟨(R Z2237 u111 111),(R Z6688 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z2977 121)⟩,⟨⟨Z493,Z4665,Z493,Z493⟩,⟨(R u91 Z1393 91),Z5843,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2463 47),Z7004,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3246⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5164,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u1 Z1663 1),Z6110,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2697,(R (R Z7253 u94 94) u110 110),Z2697,Z2697⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),Z5398,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2051 u38 38),(R Z6454 u94 94),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2898,(R Z7587 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z335 4),Z4396,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z5741 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2272 106),(R Z6819 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z566 4),Z4704,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),Z5861,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7044,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u65 Z854 65),Z5185,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6178,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2721 53),(R Z7342 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4158,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z5534 u103 103),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6526,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7659 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4538 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z5801,Z1302,Z1302⟩,⟨(R (R Z2342 u110 110) u111 111),Z6901,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3095⟩,⟨⟨(R u78 Z634 78),Z4732,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,Z5974,Z1505,Z1505⟩,⟨Z2610,Z7126,Z2610,Z2610⟩,Z3378⟩,⟨⟨Z911,(R Z5260 u103 103),Z911,Z911⟩,⟨(R u4 Z1827 4),Z6250,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7425,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z5308,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6334 u110 110),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2788 117),(R Z7467 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4238,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,Z5571,Z1162,Z1162⟩,⟨Z2189,(R Z6638 u110 110),Z2189,Z2189⟩,⟨(R u121 Z2945 121),Z7782,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4638,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1377 91),Z5831,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6941,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z713 15),Z5111,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1640 96),(R Z6062 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2670,(R Z7214 u64 64),Z2670,Z2670⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5370 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6402,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2845 117),Z7513,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4296,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1207 u32 32),(R Z5724 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2241 u111 111),Z6716,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u91 Z535 91),Z4672,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5848,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2472,(R Z7021 u64 64),Z2472,Z2472⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5169,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1700 65),Z6126,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,(R Z7264 u64 64),Z2704,Z2704⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1070,Z5402,Z1070,Z1070⟩,⟨Z2055,Z6470,Z2055,Z2055⟩,⟨Z2903,(R Z7632 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z345 4),Z4408,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5748 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2278,(R Z6839 u94 94),Z2278,Z2278⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z581 68),Z4717,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5866,Z1447,Z1447⟩,⟨Z2560,Z7071,Z2560,Z2560⟩,Z3337⟩,⟨⟨Z882,Z5191,Z882,Z882⟩,⟨Z1787,(R Z6194 u94 94),Z1787,Z1787⟩,⟨(R u53 Z2735 53),Z7365,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4174,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z5540 u103 103),Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R Z6542 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z7704 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,(R Z4546 u103 103),Z387,Z387⟩,⟨Z1313,Z5813,Z1313,Z1313⟩,⟨Z2351,Z6906,Z2351,Z2351⟩,Z3099⟩,⟨⟨(R u78 Z680 78),Z5071,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R Z5990 u94 94),Z1553,Z1553⟩,⟨Z2634,(R (R Z7136 u64 64) u94 94),Z2634,Z2634⟩,Z3385⟩,⟨⟨Z916,(R Z5266 u103 103),Z916,Z916⟩,⟨(R u4 Z1834 4),Z6270,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z7434 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z942 u27 27),Z5289,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1851 68),Z6294,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z7447 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4186,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,Z5559,Z1135,Z1135⟩,⟨(R u106 Z2171 106),(R (R Z6566 u64 64) u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2934 121),(R (R Z7740 u64 64) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4592,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1334,Z5818,Z1334,Z1334⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6916 u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3104⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5080,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6014 u110 110),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2649,Z7179,Z2649,Z2649⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5329 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1951 102),Z6354,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2809 53),(R Z7478 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4252,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,Z5583,Z1176,Z1176⟩,⟨Z2219,(R Z6658 u110 110),Z2219,Z2219⟩,⟨(R u57 Z2951 57),(R (R Z7793 u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4652,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1386 91),Z5836,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6970 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5142 u103 103),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1651 96),Z6082,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2683,(R Z7238 u94 94),Z2683,Z2683⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5389,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1986 47),Z6426,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2881 u64 64),(R (R Z7530 u64 64) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z304,Z4308,Z304,Z304⟩,⟨(R u96 Z1216 96),(R Z5730 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2264 u42 42),(R Z6754 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z554 4),Z4682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1423 91),Z5853,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2500,(R Z7027 u110 110),Z2500,Z2500⟩,(R u96 Z3297 96)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5174,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6146,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2710,(R (R Z7289 u64 64) u110 110),Z2710,Z2710⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4122,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,Z5408,Z1090,Z1090⟩,⟨(R u102 Z2072 102),(R Z6492 u64 64),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2908,(R Z7644 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),(R Z4518 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5789,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2284 106),(R Z6877 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z590 68),Z4725,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z5871,Z1472,Z1472⟩,⟨Z2599,Z7083,Z2599,Z2599⟩,Z3355⟩,⟨⟨Z895,Z5206,Z895,Z895⟩,⟨Z1805,(R Z6218 u110 110),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R Z7401 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z956,Z5295,Z956,Z956⟩,⟨(R u68 Z1859 68),Z6306,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),(R (R Z7452 u64 64) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4192,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1152,Z5564,Z1152,Z1152⟩,⟨(R u106 Z2182 106),Z6578,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2938 121),(R (R Z7755 u94 94) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4606,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5822,Z1338,Z1338⟩,⟨(R u47 Z2409 47),(R Z6931 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z706 15),Z5085,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6034,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z5336,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1963 102),Z6370,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2820 53),(R Z7491 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z257,Z4280,Z257,Z257⟩,⟨Z1180,(R Z5717 u103 103),Z1180,Z1180⟩,⟨Z2230,(R Z6674 u110 110),Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z7832 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4660,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1390 91),Z5840,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2458 47),(R Z6992 u94 94),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3211⟩,⟨⟨(R u15 Z722 15),Z5159,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6100 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2693,(R Z7250 u94 94),Z2693,Z2693⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z5395,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2038,(R Z6446 u64 64),Z2038,Z2038⟩,⟨Z2893,Z7576,Z2893,Z2893⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4388,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z5736 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2269 106),Z6797,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z561 4),Z4692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5858,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2506 u110 110),Z7038,(R Z2506 u110 110),(R Z2506 u110 110)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u65 Z840 65),Z5179,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6166 u64 64),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2716,Z7302,Z2716,Z2716⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4128,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,Z5414,Z1100,Z1100⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R Z7648 u94 94) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4526 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5798,Z1288,Z1288⟩,⟨(R u47 Z2299 47),Z6893,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3089⟩,⟨⟨(R u78 Z631 78),Z4729,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),Z5962,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2607,(R Z7108 u94 94),Z2607,Z2607⟩,Z3373⟩,⟨⟨Z903,Z5231,Z903,Z903⟩,⟨Z1818,Z6234,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7422 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5302,Z970,Z970⟩,⟨(R u68 Z1864 68),Z6322,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7460 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4220,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,Z5568,Z1158,Z1158⟩,⟨(R u106 Z2186 106),(R Z6626 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2942 121),(R (R (R Z7765 u64 64) u94 94) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,Z4624,Z436,Z436⟩,⟨(R u91 Z1372 91),Z5827,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2413 47),(R Z6936 u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z710 15),Z5106,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1637 96),Z6050,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2667,Z7197,Z2667,Z2667⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3832,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5366 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6386 u110 110),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2834 117),Z7503,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4290,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1189,(R Z5721 u103 103),Z1189,Z1189⟩,⟨(R Z2238 u111 111),(R Z6694 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z517 u27 27),Z4666,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1394,Z5844,Z1394,Z1394⟩,⟨Z2465,(R Z7005 u110 110),Z2465,Z2465⟩,(R Z3258 u111 111)⟩,⟨⟨Z758,Z5165,Z758,Z758⟩,⟨(R u65 Z1689 65),Z6114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,(R Z7255 u94 94),Z2698,Z2698⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3878,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z5399,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2052 u38 38),(R Z6456 u94 94),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2900,(R (R Z7596 u64 64) u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z339 4),Z4398,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1231,(R Z5742 u103 103),Z1231,Z1231⟩,⟨Z2273,Z6820,Z2273,Z2273⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z574 68),Z4706,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1436,Z5862,Z1436,Z1436⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3311⟩,⟨⟨Z859,Z5186,Z859,Z859⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z7352 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4161,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R Z5535 u103 103),Z1115,Z1115⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2922 57),(R Z7688 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4540 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,Z5804,Z1305,Z1305⟩,⟨(R (R Z2344 u110 110) u111 111),Z6902,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3096⟩,⟨⟨(R u78 Z635 78),Z5057,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨Z2611,(R Z7127 u64 64),Z2611,Z2611⟩,Z3380⟩,⟨⟨Z913,(R Z5262 u103 103),Z913,Z913⟩,⟨(R u4 Z1828 4),(R Z6254 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z7429,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z5309,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6342,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7468,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4240,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,Z5575,Z1163,Z1163⟩,⟨(R u47 Z2194 47),Z6646,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2946,(R Z7783 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4639,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1379 91),Z5832,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z6942 u110 110),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5112,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u96 Z1641 96),Z6066,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2671,(R Z7217 u94 94),Z2671,Z2671⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3858,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5371 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6406,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2847 117),Z7520,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,Z4298,Z281,Z281⟩,⟨(R Z1208 u32 32),(R Z5725 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z541 u79 79),Z4674,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1418 u27 27),Z5849,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2480 u64 64),Z7022,(R Z2480 u64 64),(R Z2480 u64 64)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5170,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1706,(R Z6130 u94 94),Z1706,Z1706⟩,⟨Z2705,(R Z7271 u64 64),Z2705,Z2705⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨(R Z2056 u38 38),Z6474,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2904,(R Z7633 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),Z4412,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z5749 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2279 106),(R (R Z6847 u64 64) u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3052⟩,⟨⟨(R u68 Z583 68),Z4718,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1450,Z5867,Z1450,Z1450⟩,⟨Z2576,(R Z7072 u94 94),Z2576,Z2576⟩,Z3341⟩,⟨⟨Z885,Z5192,Z885,Z885⟩,⟨Z1788,(R Z6196 u94 94),Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z7369 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4175,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1126 u94 94),(R Z5541 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6546 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),(R Z7734 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4548 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z5814,Z1316,Z1316⟩,⟨(R (R Z2372 u14 14) u38 38),(R Z6907 u94 94),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,Z3100⟩,⟨⟨(R u78 Z683 78),Z5072,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1567 15),Z5994,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2635,(R Z7144 u64 64),Z2635,Z2635⟩,Z3388⟩,⟨⟨Z917,(R Z5267 u103 103),Z917,Z917⟩,⟨(R u4 Z1836 4),Z6274,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7438,Z2753,Z2753⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27298 ok27298)
