import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s31811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 52231030431759) (lf 1117012562409111580) (lf 52231030431759) (lf 52231030431759)) (node (lf 1613893) (lf 720652910354235404) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088606) (lf 8117288053041151606810) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1646737) (lf 3309873) (lf 1646737) (lf 1646737)) (node (lf 10847144904496058220550) (lf 1144037462197927980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 6936651389728249266190) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563297027211302) (lf 8117414157129253093408) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943849737030778894) (lf 139652338729038) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836757) (lf 8117504219226196017166) (lf 14832836757) (lf 14832836757)) (node (lf 16980484301) (lf 999900278654697520) (lf 16980484301) (lf 16980484301))) (node (node (lf 32437673631771) (lf 1008908580172857402) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289616048152) (lf 846767996055027750) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 990873288056487956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798679) (lf 990910671452045374) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 999887088878043278) (lf 9297933719155262193694) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 76969975087116) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 828746997992718362) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11476885643) (lf 3309887) (lf 11476885643) (lf 11476885643)) (node (lf 3825541157) (lf 1144016572013559860) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 8191048001141289992206) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257893) (lf 8117504229121800667168) (lf 15638257893) (lf 15638257893))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 1144040763819868250) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 693635710636474388) (lf 52232775720983) (lf 52232775720983)) (node (lf 15973843176) (lf 972886377069330480) (lf 15973843176) (lf 15973843176))) (node (node (lf 981886983952621714) (lf 139653010202720) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665770) (lf 5460875833932270125068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 7969687076654419230742) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 8191345279398627213400) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 122887) (lf 3473693) (lf 122887) (lf 122887)) (node (lf 15100813457) (lf 139648580567070) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 8117414146134136815628) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764496) (lf 8191237158922709663770) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 1144052855897817140) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 8117315068041846112270) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811083) (lf 7231952429390097743908) (lf 811083) (lf 811083))) (node (node (lf 10256777031044749778950) (lf 3506557) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 93091568025196665124454420) (lf 1022401787203895308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 8191075026037589147668) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 8117540271112959230008) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521685) (lf 810742494416699420) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064438813) (lf 6124985642184786214924) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353243) (lf 936831191234248726) (lf 16980353243) (lf 16980353243)) (lf 1007707))) (node (node (node (lf 598033) (lf 3162407) (lf 598033) (lf 598033)) (node (lf 88255274414894044026257412) (lf 8486313016404165951532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638143177) (lf 8191345237617185357836) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076773038304280644) (lf 747685503234785312) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187857) (lf 3277145) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 1144052856300470330) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1794259) (lf 7674692289463813898254) (lf 1794259) (lf 1794259)) (node (lf 2056363) (lf 846767993437683750) (lf 2056363) (lf 2056363))) (node (node (lf 5972893717) (lf 1026915279751708679) (lf 5972893717) (lf 5972893717)) (node (lf 12416606359) (lf 1022405086678351898) (lf 12416606359) (lf 12416606359)) (node (lf 15101272279) (lf 1044916484390125588) (lf 15101272279) (lf 15101272279)) (node (lf 8389566565) (lf 8191291220809935880252) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 1135006070465789980) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576082975) (lf 8191029985643268849676) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909873183) (lf 8117459187627968741398) (lf 52232909873183) (lf 52232909873183)) (lf 1148555360443678942)))) (node (node (node (node (lf 286731) (lf 3293449) (lf 286731) (lf 286731)) (node (lf 88521357615247) (lf 139653009899548) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953832472922519257092) (lf 8117288045344570212364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510338141) (lf 8117306067439661121562) (lf 6510338141) (lf 6510338141))) (node (node (lf 7379454317793767374980) (lf 3211577) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15503532199) (lf 1144052855360946220) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 7969669057857863204878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805324288167) (lf 891800691847708704) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 130853629149350) (lf 139653412601934) (lf 130853629149350) (lf 130853629149350)) (node (lf 16443482309) (lf 8191345238716696985614) (lf 16443482309) (lf 16443482309)) (node (lf 7449927759) (lf 936852081955274800) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738724379) (lf 1135009369739460666) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515673) (lf 1130524465097834552) (lf 1515673) (lf 1515673)) (node (lf 122610379350219) (lf 8117504222524730900500) (lf 122610379350219) (lf 122610379350219)) (node (lf 2040055) (lf 1044957166320730174) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 18144022470681) (lf 1144009973467299870) (lf 18144022470681) (lf 18144022470681)) (node (lf 98531217821732469624815622) (lf 999876089398820876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288929) (lf 846761396502233114) (lf 6510288929) (lf 6510288929))) (node (node (lf 24740957888523) (lf 3195205) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046897705) (lf 1144026467618357300) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 6936696425724523053070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 8560262115688654241824) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182836929063844724740) (lf 3473779) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1532083) (lf 1144039664710877280) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 8191048004439824875540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15839592656) (lf 999917870841004080) (lf 15839592656) (lf 15839592656))) (node (node (lf 18143888236565) (lf 139653278638180) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124557991190806554) (lf 6124958620587021942796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 6125039690877872898070) (lf 68725718605901) (lf 68725718605901)) (lf 136905641238745))) (node (node (node (lf 1171591) (lf 3490079) (lf 1171591) (lf 1171591)) (node (lf 11208532131) (lf 1144034162723471390) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 972854491232059404) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976446263456) (lf 8117540254620284813338) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 43432789794827) (lf 3408207) (lf 43432789794827) (lf 43432789794827)) (node (lf 12550791339) (lf 1144031965579231290) (lf 12550791339) (lf 12550791339)) (node (lf 101553310987325458780586000) (lf 891790796242944014) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958125) (lf 7969840206738331500580) (lf 1958125) (lf 1958125))) (node (node (lf 10671546515) (lf 138547391594524) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 1130488178395004942) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 738671706910261268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 882808885621538876) (lf 2023635) (lf 2023635))) (node (node (lf 33537050976269) (lf 1135001672419213340) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 666609714825691148) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 8117396137233185439766) (lf 139103322218701) (lf 139103322218701)) (lf 2056411))) (node (node (node (lf 79791760605869320014184452) (lf 3309863) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 125906229436579) (lf 8043618180232095678508) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107553867) (lf 5903624714399380570126) (lf 6107553867) (lf 6107553867)) (node (lf 130307766132901) (lf 87965091364896) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957263) (lf 3391835) (lf 5435957263) (lf 5435957263)) (node (lf 130304812884133) (lf 1144031966787190860) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134467) (lf 882783596854099982) (lf 14430134467) (lf 14430134467)) (node (lf 7315693645) (lf 7674692302657953431590) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893333) (lf 139649520541740) (lf 10268893333) (lf 10268893333)) (node (lf 12013854871) (lf 846761398985261082) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930391) (lf 7969822183543728963604) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114405) (lf 8560262131081817030716) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 1135009369000722460) (lf 34636831121423) (lf 34636831121423)) (node (lf 12617973920) (lf 6789095450437302304780) (lf 12617973920) (lf 12617973920)) (node (lf 123710025195679) (lf 8117540252421261557782) (lf 123710025195679) (lf 123710025195679)) (lf 1148555360443678942)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606352326799) (lf 139653412601884) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940561512800755716) (lf 738667308863750156) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332690018337) (lf 8117315074638915878938) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812062219) (lf 3326265) (lf 1812062219) (lf 1812062219)) (node (lf 15503581351) (lf 139649654308910) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301387) (lf 6125012664882062114830) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 999887084515213344) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 1071952929991475342) (lf 1144037465016500310) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691524) (lf 675621312126959636) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2089199) (lf 118753161887792) (lf 2089199) (lf 2089199))) (node (node (lf 120407194820755) (lf 139651668041804) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 936852083230507068) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 8191345242015231868948) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781975) (lf 8191345268403510935620) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 106501) (lf 3211543) (lf 106501) (lf 106501)) (node (lf 10625756950164884652056) (lf 1144013272002232350) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1035937878814244998) (lf 7674674273965792755724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025212065) (lf 7969840201240773361690) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416524453) (lf 9150566944242804670516) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 7969714093854136991758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241449) (lf 828752495148138532) (lf 15638241449) (lf 15638241449))) (node (node (lf 12147957909) (lf 3449251) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 1144040764490956900) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 720657307461222420) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 8191201146618365050936) (lf 974947) (lf 974947))) (node (node (lf 15944730714125) (lf 139654620815480) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486450842) (lf 7305550241306580729868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555702301) (lf 7674566193072293806102) (lf 53332555702301) (lf 53332555702301)) (lf 1121531563521933528))) (node (node (node (lf 204807) (lf 3244321) (lf 204807) (lf 204807)) (node (lf 12013854883) (lf 1144050655398133790) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 7969885229540465754124) (lf 14027399367) (lf 14027399367)) (node (lf 811075) (lf 8560280126788628873242) (lf 811075) (lf 811075))) (node (node (lf 87420906365067) (lf 3244369) (lf 87420906365067) (lf 87420906365067)) (node (lf 1417261) (lf 1144034164602519610) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 6936804512115580141582) (lf 15101206733) (lf 15101206733)) (node (lf 1941675) (lf 936838887815757860) (lf 1941675) (lf 1941675))) (node (node (lf 7895918115861830975622) (lf 837756401169678366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 1022401787740766228) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 747678906165018644) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 990895278289043516) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663781805736280084) (lf 981880382318559260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 8117234002149041668108) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 8191201127926667378710) (lf 53332690034775) (lf 53332690034775)) (lf 114852565098911132447113276))) (node (node (node (lf 1384583) (lf 3457325) (lf 1384583) (lf 1384583)) (node (lf 125906229502117) (lf 1144016571476688940) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 7969660050658608447502) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229124) (lf 999887084515098656) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288604689) (lf 3539291) (lf 3288604689) (lf 3288604689)) (node (lf 1062952877763674252) (lf 1144034165810479180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832836819) (lf 990869989521604622) (lf 14832836819) (lf 14832836819)) (node (lf 7315497005) (lf 990883183661137958) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780629) (lf 139649654775854) (lf 10805780629) (lf 10805780629)) (node (lf 135252279705750) (lf 1130525562596212762) (lf 135252279705750) (lf 135252279705750)) (node (lf 16711885001) (lf 846758097967349780) (lf 16711885001) (lf 16711885001)) (node (lf 2072821) (lf 891820483057057854) (lf 2072821) (lf 2072821))) (node (node (lf 34636696870935) (lf 1117004865827602460) (lf 34636696870935) (lf 34636696870935)) (node (lf 1507488) (lf 7969687071156861091852) (lf 1507488) (lf 1507488)) (node (lf 140202699612375) (lf 8560289131788860375062) (lf 140202699612375) (lf 140202699612375)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 6641602572536254922782) (lf 122606218043535) (lf 122606218043535)) (node (lf 13758963909) (lf 8191093036038052151308) (lf 13758963909) (lf 13758963909)) (node (lf 53332555800657) (lf 972862187813339162) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13624254603) (lf 3473723) (lf 13624254603) (lf 13624254603)) (node (lf 3288670247) (lf 1144050656471875630) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 693632412101591054) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500755045) (lf 7674737335355692335136) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 3441003) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842846736) (lf 1144052858179518550) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269451923604) (lf 6125012668180596998164) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114718383) (lf 891820483057057840) (lf 17114718383) (lf 17114718383))) (node (node (lf 120409073868947) (lf 139652339114070) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622825) (lf 1044938474623098940) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 6789095455934860443670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032793) (lf 8560280150977884684358) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1155205) (lf 3326231) (lf 1155205) (lf 1155205)) (node (lf 10805829785) (lf 8043699237328807100446) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 8560117989505461846028) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 972862187813453850) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552835723) (lf 3260743) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485291) (lf 8486529193584326639668) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 7305649321597894688782) (lf 52232238784527) (lf 52232238784527)) (node (lf 893027) (lf 999889283538354212) (lf 893027) (lf 893027))) (node (node (lf 47830836371475) (lf 3391869) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638464533) (lf 1144052859253260390) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 7305631310497920057364) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 1044936275599540280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 139654889177095) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 8190993956846249820172) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 8117306065240637866006) (lf 15101305051) (lf 15101305051)) (lf 1121531562716496056))) (node (node (node (lf 335877) (lf 3227941) (lf 335877) (lf 335877)) (node (lf 55528894341157) (lf 6862999537914772619308) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 8191291194421656813580) (lf 14564270277) (lf 14564270277)) (node (lf 1859779) (lf 6936714450018637217824) (lf 1859779) (lf 1859779))) (node (node (lf 711647915559436422) (lf 3473751) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538124849165) (lf 1144039662160740410) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206673) (lf 8117396132835138928654) (lf 15101206673) (lf 15101206673)) (node (lf 1958059) (lf 1044925280483262500) (lf 1958059) (lf 1958059))) (node (node (lf 3825410071) (lf 139648581034014) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 846759199962005526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 891794094777827348) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007157) (lf 8117459208518689669180) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1135002771930857500) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 5903633720499123699724) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 990874387568115734) (lf 53332690001951) (lf 53332690001951)) (lf 1139548161054572732))) (node (node (node (lf 1384581) (lf 3178801) (lf 1384581) (lf 1384581)) (node (lf 8412526040113757855876) (lf 1144031964639707180) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 51132458688581) (lf 5903633721598635327502) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892455) (lf 846764695037116448) (lf 1892455) (lf 1892455))) (node (node (lf 10805715087) (lf 3408225) (lf 10805715087) (lf 10805715087)) (node (lf 26941189316623) (lf 9298276018015710412876) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832787605) (lf 7969885230639977381902) (lf 14832787605) (lf 14832787605)) (node (lf 1941677) (lf 101159230963760) (lf 1941677) (lf 1941677))) (node (node (lf 14563942553) (lf 918836587625283642) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 137999447212064) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 8191201126827155750932) (lf 1794139) (lf 1794139)) (node (lf 2007221) (lf 999907975236206654) (lf 2007221) (lf 2007221))) (node (node (lf 52231030431771) (lf 17046290460) (lf 52231030431771) (lf 52231030431771)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 6936696432321592819738) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293443))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 86441664369572614550798350) (lf 1135026961187029020) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 42336097181763) (lf 7305631306099873546252) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843297) (lf 8191075029336124031002) (lf 1843297) (lf 1843297))) (node (node (lf 1384601) (lf 3424565) (lf 1384601) (lf 1384601)) (node (lf 10847144907794660253702) (lf 1144039661221216300) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132727140365) (lf 675618013592076302) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407277777095) (lf 8191201133424225517600) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 936836693155233932) (lf 3424613) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 96218744414351) (lf 139652607197262) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449541) (lf 8191291195521168441358) (lf 16443449541) (lf 16443449541)) (node (lf 16980484269) (lf 1044936275599491120) (lf 16980484269) (lf 16980484269))) (node (node (lf 50029859676187) (lf 1026922978682372154) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515701) (lf 103360737280048) (lf 1515701) (lf 1515701)) (node (lf 104576584816600607743361050) (lf 999880487445446676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114800375) (lf 999917870841004094) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 999887088878010510) (lf 1144008873955655710) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 56630687948871) (lf 891789696731316236) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510321697) (lf 7969822186842263846938) (lf 6510321697) (lf 6510321697))) (node (node (lf 13624369291) (lf 3350935) (lf 13624369291) (lf 13624369291)) (node (lf 7046766629) (lf 8043699249423435006004) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 6051252710184853962766) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835916005) (lf 8191291205416773091360) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 29139004465171) (lf 3359091) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550840499) (lf 9298276025712291807322) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 7674539170375017906196) (lf 48934106488855) (lf 48934106488855)) (node (lf 130857723298000) (lf 1044943972181000240) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 981886983952621706) (lf 139653010219104) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178124558541550665754) (lf 5534662810227242549260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 8117261029244364079126) (lf 53332555817037) (lf 53332555817037)) (lf 136905775456473))) (node (node (node (lf 188423) (lf 3490077) (lf 188423) (lf 188423)) (node (lf 1008894837821472912) (lf 1144031963700183070) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436416069) (lf 8191201122429109239820) (lf 5436416069) (lf 5436416069)) (node (lf 8302034753247350751392) (lf 8117459189826991996954) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 918828891447050372) (lf 3457357) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550774955) (lf 9150503897146556252218) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 8191102044336818536462) (lf 1712209) (lf 1712209)) (node (lf 811051) (lf 8117396144929766834212) (lf 811051) (lf 811051))) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973740197) (lf 1022405085738827788) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 8560009907512451268628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 8191327247407931654200) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477261) (lf 837764092583575580) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 666609713886167052) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 972859988790083606) (lf 139103053766861) (lf 139103053766861)) (lf 1007675))) (node (node (node (lf 335897) (lf 3211559) (lf 335897) (lf 335897)) (node (lf 88255274414894044227608580) (lf 9150395803058917769260) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663051) (lf 8560280119092047478796) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280612) (lf 7674593220167616217120) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1140973581) (lf 3293529) (lf 1140973581) (lf 1140973581)) (node (lf 103915460059301) (lf 1008918473160114252) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 7969840194643703595022) (lf 1728707) (lf 1728707)) (node (lf 1663147) (lf 972868784883105830) (lf 1663147) (lf 1663147))) (node (node (lf 3825475609) (lf 1116987273641295879) (lf 3825475609) (lf 3825475609)) (node (lf 12416508055) (lf 1130491477735243802) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 6936804515414115024916) (lf 14564384969) (lf 14564384969)) (node (lf 8389566517) (lf 8560226102284798001212) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 139650056749084) (lf 18144022421519) (lf 18144022421519)) (node (lf 174826577149982) (lf 5903651734897633214476) (lf 174826577149982) (lf 174826577149982)) (node (lf 52232641437727) (lf 8191246163922941165590) (lf 52232641437727) (lf 52232641437727)) (lf 140204511772910)))) (node (node (node (node (lf 548875) (lf 3326217) (lf 548875) (lf 548875)) (node (lf 122606352326811) (lf 1035953265466703900) (lf 122606352326811) (lf 122606352326811)) (node (lf 97926681079912863791333380) (lf 8191075021639542636556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051105) (lf 8191093043734633545754) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1138699) (lf 3227961) (lf 1138699) (lf 1138699)) (node (lf 11745419427) (lf 1144013273075974190) (lf 11745419427) (lf 11745419427)) (node (lf 100344827939107644646129676) (lf 8117243010447808053262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608413863) (lf 936836688792502304) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 1071952929991475342) (lf 139654620708942) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832672917) (lf 5903633724897170210836) (lf 14832672917) (lf 14832672917)) (node (lf 7449927727) (lf 990895278289027120) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 139650460065850) (lf 50031738740763) (lf 50031738740763)) (node (lf 2039993) (lf 103360737296444) (lf 2039993) (lf 2039993)) (node (lf 122610379350171) (lf 8117540251321749930004) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783975) (lf 7969885260326791331908) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3293461) (lf 1597587) (lf 1597587)) (node (lf 53328528793629) (lf 6862999530218191224862) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023060679) (lf 1044912086343614476) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510223393) (lf 7231970438291049119770) (lf 6510223393) (lf 6510223393))) (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 11342766245) (lf 139650056962100) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 720654009865863182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257833) (lf 8191345248612301635616) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182836931263069331460) (lf 3506547) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1466531) (lf 1144040764222521440) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 8559982885914686996500) (lf 122610110882003) (lf 122610110882003)) (node (lf 958563) (lf 999920069864292400) (lf 958563) (lf 958563))) (node (node (lf 18143888236557) (lf 139653278654564) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 639588116121894924) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 720658406972850198) (lf 51133398229021) (lf 51133398229021)) (lf 136905641238713))) (node (node (node (lf 1237127) (lf 3522847) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 1144037461258403870) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 990868890009976844) (lf 7047094345) (lf 7047094345)) (node (lf 1013430876934635680) (lf 8191327230915257237530) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 43433863667727) (lf 3440975) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745452171) (lf 8412697184591615311930) (lf 11745452171) (lf 11745452171)) (node (lf 12396644407632502259728) (lf 936826793187737614) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941731) (lf 8117414159328276348964) (lf 1941731) (lf 1941731))) (node (node (lf 118208171532435) (lf 17046741020) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447573) (lf 846754801915494414) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 7231862348601457147924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 891816085010497596) (lf 2023603) (lf 2023603))) (node (node (lf 51129237020685) (lf 139649519812636) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 7305577262904345001996) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 846759197478977558) (lf 16980353229) (lf 16980353229)) (lf 2056379))) (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 8264979109117012951084) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980291) (lf 6124985643284297842702) (lf 13758980291) (lf 13758980291)) (node (lf 134705812644037) (lf 936836688792387616) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2214731789) (lf 3440987) (lf 2214731789) (lf 2214731789)) (node (lf 130304812884109) (lf 8265123241897275113548) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 891790796243058702) (lf 14430134419) (lf 14430134419)) (node (lf 7315693613) (lf 8117414160427787976742) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780631) (lf 1135002772535476270) (lf 10805780631) (lf 10805780631)) (node (lf 16577257623) (lf 137999044558874) (lf 16577257623) (lf 16577257623)) (node (lf 15101272265) (lf 8117396136133673811988) (lf 15101272265) (lf 15101272265)) (node (lf 2040053) (lf 8191345264005464424508) (lf 2040053) (lf 2040053))) (node (node (lf 52229017165839) (lf 139650459451420) (lf 52229017165839) (lf 52229017165839)) (node (lf 1540280) (lf 6936669403027247153164) (lf 1540280) (lf 1540280)) (node (lf 140202833862871) (lf 8191327228716233981974) (lf 140202833862871) (lf 140202833862871)) (lf 8389599329)))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1138821) (lf 1138821)) (node (lf 87421577519247) (lf 1135043453861691420) (lf 87421577519247) (lf 87421577519247)) (node (lf 13758931139) (lf 7231862344203410636812) (lf 13758931139) (lf 13758931139)) (node (lf 6510338129) (lf 8191102050933888303130) (lf 6510338129) (lf 6510338129))) (node (node (lf 9597722763) (lf 3359035) (lf 9597722763) (lf 9597722763)) (node (lf 8486285992611741450374) (lf 1144031964773924910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 693632411162066958) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 1044923081460006944) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161191059) (lf 3342697) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 1144039664039788630) (lf 26941189365801) (lf 26941189365801)) (node (lf 990910679371776148) (lf 8117243013746342936596) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1958063) (lf 120952453578800) (lf 1958063) (lf 1958063))) (node (node (lf 102815008776331) (lf 138547525812302) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622837) (lf 972880880249536572) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 8560280123490093989908) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023655) (lf 8117540278809540624454) (lf 2023655) (lf 2023655)))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 10625756950164884652048) (lf 9150422816960100646942) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466154191170060422) (lf 7969822179145682452492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 8117414153830718210074) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637749925) (lf 1144034164199866420) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 8117288046444081840142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016073) (lf 90164114620452) (lf 16712016073) (lf 16712016073))) (node (node (lf 810731505810817156) (lf 3187075) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 1144050660095754340) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 6789122476433113088020) (lf 135804653084887) (lf 135804653084887)) (node (lf 811091) (lf 972878680487870520) (lf 811091) (lf 811091))) (node (node (lf 33537051025429) (lf 139654620831864) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486385306) (lf 7674485122781442850828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725987057693) (lf 8117288050842128351254) (lf 68725987057693) (lf 68725987057693)) (lf 1121531563521933496))) (node (node (node (lf 598023) (lf 3277089) (lf 598023) (lf 598023)) (node (lf 12013887651) (lf 1144052854421422110) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 8117459182130410602508) (lf 14564270279) (lf 14564270279)) (node (lf 811043) (lf 8560289133987883630618) (lf 811043) (lf 811043))) (node (node (lf 96217938927759) (lf 3260753) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538393350181) (lf 9298167921729048674362) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 828740400922951694) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958115) (lf 972867685371592740) (lf 1958115) (lf 1958115))) (node (node (lf 1253401) (lf 963857190736281630) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 1022405086275698708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 8117315071340380995604) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 999902477678002236) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736280076) (lf 1008901980485435420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 8191020978444014092300) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034767) (lf 882787994900611094) (lf 53332690034767) (lf 53332690034767)) (lf 139104664395965))) (node (node (node (lf 1646727) (lf 3506477) (lf 1646727) (lf 1646727)) (node (lf 6641602578041397330052) (lf 9150503889449974857772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 8117234003248553295886) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229092) (lf 828750296527601696) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436088337) (lf 3342685) (lf 5436088337) (lf 5436088337)) (node (lf 1062952877763625100) (lf 9298167931624653324364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564352197) (lf 999877188910563342) (lf 14564352197) (lf 14564352197)) (node (lf 1941733) (lf 999890383050096678) (lf 1941733) (lf 1941733))) (node (node (lf 12416393365) (lf 837768495663366196) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675349635222) (lf 1130531060154433562) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711884953) (lf 7674692292762348781588) (lf 16711884953) (lf 16711884953)) (node (lf 16980549813) (lf 972885277557686334) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 1135019264605519900) (lf 52228882915351) (lf 52228882915351)) (node (lf 12617973920) (lf 8117261023746805940236) (lf 12617973920) (lf 12617973920)) (node (lf 122610245099679) (lf 6125039693076896153626) (lf 122610245099679) (lf 122610245099679)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 720663361889681550) (lf 6862963501421172195358) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15369576645) (lf 747674507178983436) (lf 15369576645) (lf 15369576645)) (node (lf 6510321753) (lf 990876586591256602) (lf 6510321753) (lf 6510321753))) (node (node (lf 10403045515) (lf 3506491) (lf 10403045515) (lf 10403045515)) (node (lf 3825541159) (lf 1144052855495163950) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 7674539167076483022862) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731273498697) (lf 8117459193125526880288) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 3457387) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227708629008) (lf 9298167939321234718810) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1098999269854576788) (lf 693635709696950292) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16040927441) (lf 972885277557686320) (lf 16040927441) (lf 16040927441))) (node (node (lf 120409073868939) (lf 139652339130454) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622809) (lf 138002668585022) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 6936669408524805292054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032761) (lf 8117540284307098763344) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1220741) (lf 3244315) (lf 1220741) (lf 1220741)) (node (lf 10805829777) (lf 9150503881753393463326) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 846753699920838668) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961569) (lf 990876586591371290) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552868493) (lf 3293511) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959791659) (lf 1144039661758087220) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 8191093037137563779086) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007725) (lf 1044925280483147812) (lf 1007725) (lf 1007725))) (node (node (lf 10256524826167014998022) (lf 3416479) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33538661720085) (lf 1144052860461219960) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 7674566191972782178324) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 8117450199120411656248) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569883) (lf 139654889267324) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 5682263784414951669772) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977997) (lf 8191093041535610290198) (lf 123709890977997) (lf 123709890977997)) (lf 1121530463204868280))) (node (node (node (lf 598021) (lf 3260709) (lf 598021) (lf 598021)) (node (lf 88253503491431971867082756) (lf 7527082324569524437036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 8117540246923703418892) (lf 15638012101) (lf 15638012101)) (node (lf 1859747) (lf 738678303980027936) (lf 1859747) (lf 1859747))) (node (node (lf 783705509597364358) (lf 3178841) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 90671650296583557193433100) (lf 1144040761672384570) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1008921229187940496) (lf 8191183109130111352846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859787) (lf 8191246171619522560036) (lf 1859787) (lf 1859787))) (node (node (lf 5972893719) (lf 810742499852582956) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 1130524462816133142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987498008) (lf 972858889278455828) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389599349) (lf 8191246184813662093372) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454295) (lf 139649654046748) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980091061) (lf 675616913140924428) (lf 16980091061) (lf 16980091061)) (node (lf 53332689936415) (lf 999881586957074454) (lf 53332689936415) (lf 53332689936415)) (lf 1139548160517701820))) (node (node (node (lf 1646725) (lf 3211569) (lf 1646725) (lf 1646725)) (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 6051207674188580175886) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273252903) (lf 7231970441589584003104) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940559) (lf 3473761) (lf 14026940559) (lf 14026940559)) (node (lf 34637904994319) (lf 1144050658485141580) (lf 34637904994319) (lf 34637904994319)) (node (lf 14161584277) (lf 8117459183229922230286) (lf 14161584277) (lf 14161584277)) (node (lf 16980484325) (lf 882806686598234160) (lf 16980484325) (lf 16980484325))) (node (node (lf 14564139161) (lf 102263641718842) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 1130525562998865952) (lf 66524279119897) (lf 66524279119897)) (node (lf 52233044189211) (lf 882786895388983316) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023543) (lf 972891874627551294) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 1135024762163740700) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624729795) (lf 720652909414711308) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973726) (lf 720660606935629850) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 155655) (lf 155655)) (node (lf 86441664369572064459407374) (lf 139652607197212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55530236715075) (lf 7674566187574735667212) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690051161) (lf 8560009910810986151962) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1646745) (lf 3473717) (lf 1646745) (lf 1646745)) (node (lf 11342766243) (lf 1144040760732860460) (lf 11342766243) (lf 11342766243)) (node (lf 51132458639373) (lf 7305586271203111387150) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407277777063) (lf 8560136014899087638560) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 139653009899598) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 8117540248023215046670) (lf 14564237461) (lf 14564237461)) (node (lf 15906480301) (lf 103358254252080) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437539397643) (lf 1116994971229945914) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622837) (lf 120952923586608) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 8117459186528457113620) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 1044953867785797694) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1335435) (lf 1335435)) (node (lf 999886538786652302) (lf 7895990176750040891422) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98530627489893313900199942) (lf 972854491231944716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288977) (lf 8117396139432208695322) (lf 6510288977) (lf 6510288977))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825606697) (lf 8486421107193269551156) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 6125039686479826386958) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608659625) (lf 8117540257918819696672) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 1144050659424665690) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 7969687075554907602964) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973843152) (lf 990906273405468720) (lf 15973843152) (lf 15973843152))) (node (node (lf 981886983751221386) (lf 1117018059967332359) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 5682236762817187397644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 8191048005539336503318) (lf 68725987057755) (lf 68725987057755)) (lf 136905775456441))) (node (node (node (lf 319495) (lf 3522845) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 9150566932148176764958) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 882782497342472204) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976714764448) (lf 8117504225823265783834) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918828891648401540) (lf 3490125) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234443) (lf 1144026468021010490) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412365) (lf 846754799298150414) (lf 53331750412365) (lf 53331750412365)) (node (lf 614443) (lf 846766894060372004) (lf 614443) (lf 614443))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 101716973740181) (lf 846753702403866636) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 738671705970737172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 8191345261806441168952) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 918828887084204060) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 6789068428839538032652) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305037) (lf 990874387568001046) (lf 15101305037) (lf 15101305037)) (lf 2072827))) (node (node (node (lf 598041) (lf 3227943) (lf 598041) (lf 598041)) (node (lf 99517145063587) (lf 9297969755648862617644) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302231115) (lf 5534689832924518449166) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076771388835266596) (lf 8191102054232423186464) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731791) (lf 3342681) (lf 2214731791) (lf 2214731791)) (node (lf 103915460059277) (lf 1117004865827618892) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 8117414147233648443406) (lf 1728659) (lf 1728659)) (node (lf 9224444023323630321834) (lf 990883183661023270) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972959257) (lf 1135001673023848492) (lf 5972959257) (lf 5972959257)) (node (lf 16577405095) (lf 137999044444186) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 828743699457835028) (lf 16711885015) (lf 16711885015)) (node (lf 7852564533) (lf 8117540273311982485564) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121431) (lf 1008908577555300380) (lf 34636831121431) (lf 34636831121431)) (node (lf 174826577051678) (lf 6125012663782550487052) (lf 174826577051678) (lf 174826577051678)) (node (lf 123710025195735) (lf 8117504223624242528278) (lf 123710025195735) (lf 123710025195735)) (lf 140204511772894)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 88521357582479) (lf 139653278367772) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940559313576148996) (lf 8560009903114404757516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018385) (lf 747682203760377882) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1006739467) (lf 3277113) (lf 1006739467) (lf 1006739467)) (node (lf 127005338427555) (lf 1144016571610906670) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114897932) (lf 8191029986742780477454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143297191) (lf 972865486348337184) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 130853629149326) (lf 139654889177166) (lf 130853629149326) (lf 130853629149326)) (node (lf 16443482261) (lf 675621311187435540) (lf 16443482261) (lf 16443482261)) (node (lf 7449731119) (lf 999902477677985840) (lf 7449731119) (lf 7449731119))) (node (node (lf 85232590831888008332066826) (lf 139650460082234) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 882808887701962812) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 8191327227616722354196) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114783959) (lf 8191291225207982391364) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3326229) (lf 1597603) (lf 1597603)) (node (lf 10625473221738958618640) (lf 7896017198347805163550) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 6936804511016068513804) (lf 127008023044291) (lf 127008023044291)) (node (lf 106389051217826615441096736) (lf 7305757414586021543962) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 42334217805837) (lf 3260741) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524455) (lf 1144031965176578100) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 7305631307199385174030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016101) (lf 8560280130087163756576) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 1144050659827318880) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 6051252713483388846100) (lf 119311441748167) (lf 119311441748167)) (node (lf 958547) (lf 846777889176649784) (lf 958547) (lf 958547))) (node (node (lf 33537319477275) (lf 139653412855910) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 6936615359831718608908) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 6936696430122569564182) (lf 68725718605853) (lf 68725718605853)) (lf 136905641107641))) (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 12013838499) (lf 1144039660281692190) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 999876089398935564) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 8560262112390119358490) (lf 827491) (lf 827491))) (node (node (lf 81604190059559036492267526) (lf 3457359) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 9150566947541339553850) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 990869989521489934) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056429) (lf 8191201135623248773156) (lf 2056429) (lf 2056429))) (node (node (lf 14429642899) (lf 17045880839) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 990869989991612430) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 7969732111551181389844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 936852081955291196) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569877) (lf 95662746484764) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 7674512144379207122956) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520908) (lf 7305757412386998288406) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2072701))) (node (node (node (lf 1187975) (lf 3375405) (lf 1187975) (lf 1187975)) (node (lf 125905692598437) (lf 9150422824656682041388) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698520779) (lf 6936642382528994508814) (lf 14698520779) (lf 14698520779)) (node (lf 134705812644005) (lf 972865486348222496) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473613) (lf 3473755) (lf 3288473613) (lf 3288473613)) (node (lf 1062952877763674276) (lf 9150566957436944203852) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14698569923) (lf 936826793187852302) (lf 14698569923) (lf 14698569923)) (node (lf 8389501005) (lf 8191201136722760400934) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393367) (lf 1135002772669693998) (lf 12416393367) (lf 12416393367)) (node (lf 101167016493206) (lf 1130522264061280282) (lf 101167016493206) (lf 101167016493206)) (node (lf 16711950553) (lf 8191183112428646236180) (lf 16711950553) (lf 16711950553)) (node (lf 16712114357) (lf 8560280145480326545468) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030448159) (lf 981896874993221660) (lf 52231030448159) (lf 52231030448159)) (node (lf 12617973920) (lf 693631312589963276) (lf 12617973920) (lf 12617973920)) (node (lf 123710025162911) (lf 8191345243114743496726) (lf 123710025162911) (lf 123710025162911)) (lf 25770819680)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 122606218076311) (lf 139654620708892) (lf 122606218076311) (lf 122606218076311)) (node (lf 125907840311491) (lf 7674584201973245181964) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 846761396367917082) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403029131) (lf 3391803) (lf 10403029131) (lf 10403029131)) (node (lf 1384489) (lf 1144034163797213230) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 6789095451536813932558) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 7305793446681575456800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 1144040763551432790) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269854691476) (lf 8191029990041315360788) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114718439) (lf 122052099424304) (lf 17114718439) (lf 17114718439))) (node (node (lf 120407194820747) (lf 17046741070) (lf 120407194820747) (lf 120407194820747)) (node (lf 136901614280873) (lf 990895278759051324) (lf 136901614280873) (lf 136901614280873)) (node (lf 120410684874907) (lf 5903651740395191353366) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023639) (lf 8560262136579375169606) (lf 2023639) (lf 2023639)))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 10625756950164884619280) (lf 9297996769550045495326) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575462789254) (lf 8117396131735627300876) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 123710025179297) (lf 8191201130125690634266) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017453136398098436) (lf 3211591) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15637881001) (lf 9298167918430513791028) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 8191075022739054264334) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712016041) (lf 972867685371478052) (lf 16712016041) (lf 16712016041))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 1144052859119042660) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 6936696429023057936404) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 990893079265787960) (lf 811059) (lf 811059))) (node (node (lf 51129237069845) (lf 139654889177093) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224218816401005428890) (lf 7969633027961332547596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718491165) (lf 8191075027137100775446) (lf 68725718491165) (lf 68725718491165)) (lf 1121531563521802424))) (node (node (node (lf 139269) (lf 3178789) (lf 139269) (lf 139269)) (node (lf 8338730055520019054755) (lf 9150368781461153497132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 7969930265536739541004) (lf 15638012103) (lf 15638012103)) (node (lf 1876195) (lf 6125057710773940551712) (lf 1876195) (lf 1876195))) (node (node (lf 96217938911371) (lf 3342673) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941055082509) (lf 1144037463137452090) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 7305739393590442262542) (lf 14027432081) (lf 14027432081)) (node (lf 2056431) (lf 990882084149510180) (lf 2056431) (lf 2056431))) (node (node (lf 1677910037) (lf 1134993976576671774) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 846758100450377748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 846758097833033748) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 8191237177614407335996) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663780156267462668) (lf 1035923578652311580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021045) (lf 8559955859918876213260) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034719) (lf 936831191234363414) (lf 53332690034719) (lf 53332690034719)) (lf 1139548161054703836))) (node (node (node (lf 1187973) (lf 3522861) (lf 1187973) (lf 1187973)) (node (lf 8412490009117514285188) (lf 1144026467081486380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 981896882577490058) (lf 8191020979543525720078) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9003056068993060733092) (lf 7969822190140798730272) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1144037464345411660) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 7305793436785970806798) (lf 14564352149) (lf 14564352149)) (node (lf 2072813) (lf 8191291208715307974694) (lf 2072813) (lf 2072813))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 14563877013) (lf 14563877013)) (node (lf 135252279607446) (lf 846764697520144416) (lf 135252279607446) (lf 135252279607446)) (node (lf 136904298930329) (lf 7969840197942238478356) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007269) (lf 990899676335603774) (lf 2007269) (lf 2007269))) (node (node (lf 34636696870927) (lf 139651667558428) (lf 34636696870927) (lf 34636696870927)) (node (lf 1597507) (lf 8191048000041778364428) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 720660605996105754) (lf 140202699612319) (lf 140202699612319)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 7895981169550786134046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369609413) (lf 747674508118507532) (lf 15369609413) (lf 15369609413)) (node (lf 53332555800609) (lf 999883785980215322) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476787339) (lf 3522875) (lf 11476787339) (lf 11476787339)) (node (lf 7046766631) (lf 8264979113515059462196) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 7969687072256372719630) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 8560181050895361425440) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161240211) (lf 3539307) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1144037465284935770) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 6789095454835348815892) (lf 1761367) (lf 1761367)) (node (lf 15906709713) (lf 1044942872669356080) (lf 15906709713) (lf 15906709713))) (node (node (lf 837756402512576650) (lf 139652607549530) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 138003473989694) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 693636810148102166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8120901689) (lf 8191327260602071187536) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1351813) (lf 3375389) (lf 1351813) (lf 1351813)) (node (lf 15100813471) (lf 9298077834343338311710) (lf 15100813471) (lf 15100813471)) (node (lf 5436416071) (lf 7674692288364302270476) (lf 5436416071) (lf 5436416071)) (node (lf 123709890896033) (lf 999883785980330010) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 774698310208405636) (lf 3342663) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959808043) (lf 1144040761269731380) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 6936723447322287325198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893003) (lf 6936804524210208047140) (lf 893003) (lf 893003))) (node (node (lf 84023517438318590189256710) (lf 3441021) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 138001326563388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 7969714097152671875092) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 8560172056890246201400) (lf 2056437) (lf 2056437))) (node (node (lf 18143888187405) (lf 783713199668314140) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 5903624713299868942348) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218715) (lf 8191102048734865047574) (lf 139103322218715) (lf 139103322218715)) (lf 2056315))) (node (node (node (lf 204817) (lf 3309861) (lf 204817) (lf 204817)) (node (lf 88255274378863047984037892) (lf 8043591158634331406380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 8191327223218675843084) (lf 14564335817) (lf 14564335817)) (node (lf 1876069) (lf 747685502295261216) (lf 1876069) (lf 1876069))) (node (node (lf 783713206245908614) (lf 3211609) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 90673421238059478307651620) (lf 9298276008120105762874) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 846754799432466446) (lf 6107619411) (lf 6107619411)) (node (lf 1859755) (lf 8117540260117842952228) (lf 1859755) (lf 1859755))) (node (node (lf 2214797333) (lf 837764097616855084) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 1022439171270885398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 990873288056373268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 8560181066288524214332) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454287) (lf 837768490630152220) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091053) (lf 675616914080448524) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938767) (lf 8117450180428713984022) (lf 52232909938767) (lf 52232909938767)) (lf 9335178535360133824700))) (node (node (node (lf 1253521) (lf 3244337) (lf 1253521) (lf 1253521)) (node (lf 10846892702916925472774) (lf 1144034163662995500) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132458688525) (lf 6124994650483552600078) (lf 51132458688525) (lf 51132458688525)) (node (lf 108203214782563847118798918) (lf 7674692299359418548256) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 34637770711055) (lf 1144052857508429900) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836805) (lf 8191246159524894654478) (lf 14832836805) (lf 14832836805)) (node (lf 15906676941) (lf 972878680487821360) (lf 15906676941) (lf 15906676941))) (node (node (lf 7969822190145161576596) (lf 963872583899070522) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423310975000) (lf 846766896543399972) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825608357357961290) (lf 936830091722735636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 990906273405468734) (lf 8121147495) (lf 8121147495))) (node (node (lf 52228882882575) (lf 139652338728988) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161600707) (lf 6789122472035066576908) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479582) (lf 7674566195271317061658) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3260681) (lf 155659) (lf 155659)) (node (lf 88521357615255) (lf 1135030259721961500) (lf 88521357615255) (lf 88521357615255)) (node (lf 55530505183301) (lf 7969714092754625363980) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051153) (lf 6936714446720102334490) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1646761) (lf 3178809) (lf 1646761) (lf 1646761)) (node (lf 11745435815) (lf 1144050656337657900) (lf 11745435815) (lf 11745435815)) (node (lf 100344237589254090412032012) (lf 7674521152677973508110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805324288199) (lf 882793492458749984) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 96218677297294) (lf 139653278367822) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443449493) (lf 8191327224318187470862) (lf 16443449493) (lf 16443449493)) (node (lf 1957999) (lf 891816085010481200) (lf 1957999) (lf 1957999))) (node (node (lf 50029725442059) (lf 1135009369605242938) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515689) (lf 846777891659677752) (lf 1515689) (lf 1515689)) (node (lf 122610379350227) (lf 7969930269934786052116) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130775) (lf 999920069864292414) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597579) (lf 3227925) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 8264925058224903012382) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 990868890009862156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 8191183115727181119514) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 9150503893848021368884) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 720654008926339086) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712016103) (lf 8191327234213792120864) (lf 16712016103) (lf 16712016103))) (node (node (lf 10182728842672787832836) (lf 3424627) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 1144052858447954010) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8117261028144852451348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15973810384) (lf 990910671452045360) (lf 15973810384) (lf 15973810384))) (node (node (lf 8043618172539877081226) (lf 1135032459349426276) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178115550791936065562) (lf 5903597691702104670220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555816989) (lf 6051252714582900473878) (lf 53332555816989) (lf 53332555816989)) (lf 136905775325369))) (node (node (node (lf 581639) (lf 3408159) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 9298140884738121613342) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 936825693676224524) (lf 7047028805) (lf 7047028805)) (node (lf 1013431976714698912) (lf 8191291202118238208026) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1171471) (lf 3359055) (lf 1171471) (lf 1171471)) (node (lf 11745452195) (lf 139650459615290) (lf 11745452195) (lf 11745452195)) (node (lf 53331750395977) (lf 78069486714894) (lf 53331750395977) (lf 53331750395977)) (node (lf 109412288176133264657432618) (lf 7674692301558441803812) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429659287) (lf 3309953) (lf 14429659287) (lf 14429659287)) (node (lf 103915996995733) (lf 1130525561656688652) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 6936714443421567451156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 8560280143281303289912) (lf 2023651) (lf 2023651))) (node (node (lf 51131384602653) (lf 1008900880973791260) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 6936642381429482881036) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980386013) (lf 999881586956959766) (lf 16980386013) (lf 16980386013)) (lf 2089211))) (node (node (node (lf 598057) (lf 3260711) (lf 598057) (lf 598057)) (node (lf 99517413499043) (lf 1144013272941756460) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107537483) (lf 5682263785514463297550) (lf 6107537483) (lf 6107537483)) (node (lf 130307766132933) (lf 846764694902800416) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473615) (lf 3359067) (lf 3288473615) (lf 3288473615)) (node (lf 103915460010125) (lf 139651667574860) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 8191201123528620867598) (lf 14698602707) (lf 14698602707)) (node (lf 8389501029) (lf 999890383049981990) (lf 8389501029) (lf 8389501029))) (node (node (lf 5973155865) (lf 1135001673158066220) (lf 5973155865) (lf 5973155865)) (node (lf 16577405079) (lf 1130504671874973722) (lf 16577405079) (lf 16577405079)) (node (lf 14564384921) (lf 7674674278363839266836) (lf 14564384921) (lf 14564384921)) (node (lf 16980582645) (lf 8191327249606954909756) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165847) (lf 1116994970222805020) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685090977) (lf 693631311650439180) (lf 12685090977) (lf 12685090977)) (node (lf 140202833862875) (lf 8191291199919214952470) (lf 140202833862875) (lf 140202833862875)) (lf 140204511707358)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 122606352326807) (lf 1135033558256893980) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940561512599404548) (lf 6936714439023520940044) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338137) (lf 747682204699901978) (lf 6510338137) (lf 6510338137))) (node (node (lf 1812045835) (lf 3309881) (lf 1812045835) (lf 1812045835)) (node (lf 15503515811) (lf 1144026467215704110) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 5903651735997144842254) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 990879885126254624) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3211625) (lf 10403094675) (lf 10403094675)) (node (lf 130853629116558) (lf 1144034166481567830) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443285653) (lf 6936651393026784149524) (lf 16443285653) (lf 16443285653)) (node (lf 1958119) (lf 114354578505776) (lf 1958119) (lf 1958119))) (node (node (lf 102815008776339) (lf 139651668025420) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 891816086956720188) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 8560262109091584475156) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089207) (lf 8560262135479863541828) (lf 2089207) (lf 2089207)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 9297969747952281223198) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 963880284776317062) (lf 828739301411323916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123710025212121) (lf 7674692296060883664922) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637749927) (lf 8486484157588052852788) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 7674566188674247294990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 8560036937906308562980) (lf 15638241481) (lf 15638241481))) (node (node (lf 12147925139) (lf 3424633) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 1144052858850607200) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 6125039689778361270292) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 8117414170323392626744) (lf 958515) (lf 958515))) (node (node (lf 51129505521691) (lf 139653412872294) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126003273486450858) (lf 639588117061419020) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057741) (lf 720658407912374294) (lf 68725987057741) (lf 68725987057741)) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3211553) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 1144040759793336350) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 8191237151226128269324) (lf 13490512069) (lf 13490512069)) (node (lf 843875) (lf 8191345245313766752282) (lf 843875) (lf 843875))) (node (node (lf 81605370651179753903570950) (lf 3211601) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 9298140900131284402234) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 999877188910448654) (lf 14027432137) (lf 14027432137)) (node (lf 1941707) (lf 8560136017098110894116) (lf 1941707) (lf 1941707))) (node (node (lf 14429708439) (lf 17046757404) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 1130525561790906382) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 747678905225494548) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 972880879511126076) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569869) (lf 963865983540641820) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107381) (lf 7969660049559096819724) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 7969840199041750106134) (lf 1826911) (lf 1826911)) (lf 8389369917))) (node (node (node (lf 1253511) (lf 3440941) (lf 1253511) (lf 1253511)) (node (lf 125906229469349) (lf 9297996777246626889772) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 666610814337318926) (lf 13758980235) (lf 13758980235)) (node (lf 128108474179749) (lf 990879885126139936) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957261) (lf 3490139) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 9298140910026889052236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 972855590743687182) (lf 14698569875) (lf 14698569875)) (node (lf 8389500973) (lf 972868784883220518) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877015) (lf 139649654759470) (lf 14563877015) (lf 14563877015)) (node (lf 135252279705766) (lf 1130524463084568602) (lf 135252279705766) (lf 135252279705766)) (node (lf 15101272217) (lf 8560117993903508357140) (lf 15101272217) (lf 15101272217)) (node (lf 16980549861) (lf 8560289152679581302844) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044242358287) (lf 1008918473160097820) (lf 17044242358287) (lf 17044242358287)) (node (lf 1540256) (lf 7674539165976971395084) (lf 1540256) (lf 1540256)) (node (lf 140202833862815) (lf 8560280124589605617686) (lf 140202833862815) (lf 140202833862815)) (lf 211114555015264)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 122606218076303) (lf 139654889177116) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369543875) (lf 8117306059743079727116) (lf 15369543875) (lf 15369543875)) (node (lf 6510338081) (lf 84666556481562) (lf 6510338081) (lf 6510338081))) (node (node (lf 11476770955) (lf 3440955) (lf 11476770955) (lf 11476770955)) (node (lf 2751782949) (lf 1144037462332145710) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 6936669404126758780942) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 8560172043696106668064) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3391851) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 1144050659156230230) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070428668052) (lf 5903651739295679725588) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16040911023) (lf 127550328651824) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073901723) (lf 17046757454) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280857) (lf 999902478013808700) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675210) (lf 693636809208578070) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 8191345269503022563398) (lf 2039929) (lf 2039929)))) (node (node (node (lf 565253) (lf 3293463) (lf 565253) (lf 565253)) (node (lf 10625756950164750401552) (lf 1144016570537164830) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035945575395639430) (lf 8191183108030599725068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025113761) (lf 936833390257618970) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95117487743115) (lf 3227975) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 1144037462734798900) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 738668408375377934) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150634525732254580904) (lf 990882084149395492) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538930286613) (lf 1144050660229972070) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 720657308400746516) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 999900278654746680) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 139654889250940) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126002723126591642) (lf 8117206980551277395980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12839366271999406604316) (lf 738672806421889046) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 9187586568371679461560))) (node (node (node (lf 204805) (lf 3195173) (lf 204805) (lf 204805)) (node (lf 1351717) (lf 1144009974406823980) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 8117504218126684389388) (lf 14027399365) (lf 14027399365)) (node (lf 1892579) (lf 738678303040503840) (lf 1892579) (lf 1892579))) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538393350157) (lf 9150611983537613340730) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206729) (lf 7969822180245194080270) (lf 15101206729) (lf 15101206729)) (node (lf 1958091) (lf 999889283538468900) (lf 1958091) (lf 1958091))) (node (node (lf 2214797335) (lf 139648581017630) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 1130524462681915412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449987498056) (lf 81368021598228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9224480056518695862450) (lf 7969885255928744820796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85837127663781805736230924) (lf 1116988373152940060) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 5682272791614206427148) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001999) (lf 972859988790198294) (lf 53332690001999) (lf 53332690001999)) (lf 1139548161054703804))) (node (node (node (lf 1253509) (lf 3457327) (lf 1253509) (lf 1253509)) (node (lf 8412526037914533249156) (lf 139649520091180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 5682272792713718054926) (lf 1679437) (lf 1679437)) (node (lf 9003074083391570215076) (lf 8117396142730743578656) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9731956877) (lf 3375457) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994343) (lf 1144039663368699980) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787653) (lf 8560172033800502018062) (lf 14832787653) (lf 14832787653)) (node (lf 1941709) (lf 8191345251910836518950) (lf 1941709) (lf 1941709))) (node (node (lf 12416458905) (lf 139650057412660) (lf 12416458905) (lf 12416458905)) (node (lf 135251876954262) (lf 124805307678752) (lf 135251876954262) (lf 135251876954262)) (node (lf 9150593986187843141784) (lf 8117414150532183326740) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 936857579513495614) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 138546787237916) (lf 52228882915343) (lf 52228882915343)) (node (lf 4765294659) (lf 8559982881516640485388) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 6789122479731647971354) (lf 140202699579551) (lf 140202699579551)) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 999887088878043286) (lf 9150359766565317345310) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412634141899923931268) (lf 846753699786522636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321745) (lf 6936804518712649908250) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624270987) (lf 3162431) (lf 13624270987) (lf 13624270987)) (node (lf 3288670245) (lf 9297996781644673400884) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 8117261024846317568014) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282196222757233557544) (lf 7969930276531855818784) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1144039664308224090) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 6936669407425293664276) (lf 52232775721031) (lf 52232775721031)) (node (lf 130857723298000) (lf 936857579513495600) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 981871590588432522) (lf 139652607565914) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638710399003) (lf 138003608223806) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 7674539171474529533974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 8191345275000580702288) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1613957) (lf 3391773) (lf 1613957) (lf 1613957)) (node (lf 15100813465) (lf 1144026466141962270) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 7969840193544191967244) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 8117450182627737239578) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 918813498284261508) (lf 3375437) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745468587) (lf 1144050656874528820) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 7305658328797149446158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 892971) (lf 828752495550857252) (lf 892971) (lf 892971))) (node (node (lf 10256777027746147745798) (lf 3473789) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 1022398488668962828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 8117288049742616723476) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8117504242315940200504) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477269) (lf 139648580173852) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 6051198665889813790732) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853197) (lf 82467533226006) (lf 14832853197) (lf 14832853197)) (lf 1024123))) (node (node (node (lf 335889) (lf 3326245) (lf 335889) (lf 335889)) (node (lf 88255274414891845003001860) (lf 8264952087519248678956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 8560262104693537964044) (lf 15638077641) (lf 15638077641)) (node (lf 57731139018789) (lf 6936723457217891975200) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 783713206178758790) (lf 3227993) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 90673421238057828838834188) (lf 1144050657277182010) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761491) (lf 7305757407988951777294) (lf 1761491) (lf 1761491)) (node (lf 2056395) (lf 8191345250811324891172) (lf 2056395) (lf 2056395))) (node (node (lf 3825410069) (lf 918828887084204039) (lf 3825410069) (lf 3825410069)) (node (lf 12416606375) (lf 1130525562327777302) (lf 12416606375) (lf 12416606375)) (node (lf 12691900407449987383320) (lf 999880487445331988) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121131061) (lf 7969930291925018607676) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 1008905279020367900) (lf 34636831121435) (lf 34636831121435)) (node (lf 1135011022429913260) (lf 8117243009348296425484) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938719) (lf 8191237156723686408214) (lf 52232909938719) (lf 52232909938719)) (lf 140204310388959))) (node (node (node (lf 1384593) (lf 3260721) (lf 1384593) (lf 1384593)) (node (lf 88859811084653856798556166) (lf 9298167914032467279916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 675618012652552206) (lf 51132727140421) (lf 51132727140421)) (node (lf 108203214782563847118798886) (lf 7969840204539308245024) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169870) (lf 1135024762163740750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443482329) (lf 8560181040999756775438) (lf 16443482329) (lf 16443482329)) (node (lf 15906676909) (lf 990893079265738800) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 981886982408585274) (lf 1269787) (lf 1269787)) (node (lf 1405189058262794264) (lf 1130524463755657252) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 104576584825608357357961242) (lf 972858889278570516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 999913472794427454) (lf 8121147479) (lf 8121147479))) (node (node (lf 52231030431767) (lf 1008926169741606940) (lf 52231030431767) (lf 52231030431767)) (node (lf 8338874188302428700867) (lf 6936696424625011425292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621446814) (lf 7969714100451206758426) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p31811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc8748832904b24d441250fb94ce0efc53850f9820e04f287bd0f70ba2174c58050f7960a177458850f5961e175c58150e3a1aa1ad487386d50e4a0e2c87150f386320dfc878c88b10f943be26c8088a1c71d1439e87b521de438c044817907e143be3a7874521db012c0268376a1d71d94493c931124e1ce246fc92d11bd205e4998816a1d324b442848d98f02149c46c867c901f24d4407495b87860efc4ad50e78e8a1b5439e86b30e3e11743d850e582020fba870c1010111434e3a2873d07161ed42b9838b21a61b54392873d0e8a1ecc35986b521c2438e08083f0a1c31f1c4d550df808620c409e50dd87160fc286dc6d50e49201e034880711c1435e86b8804a1b3237c86bc92d11a1435636a872090b324b442c49ab935226ac04450d38daa1ab439041a381f602220d0c1a300460682868c2bb07860e92867c713061943361d2889d0b09146e14f825a8a27144c3a0851aa1971b6c2ce86e509de13b416282c1005d4326198832f20c93fc63e38ff0913b227445288f0a18f1f1c3c587150fc541163e49044a0871f14821509ba1361f8a46bc93111ad3e962708fa49fdb1f0c0c485ab1fd94316452889c921b248448650c38bde3eca824c6c720922262860c3df07dd42fe7f18936a17b13742e8857ca1771f0c0c585d50b01231e4a288c6a09b193c82650b98592418236dc6db0ea2167285bc4230cf942d62d886f1015a3f7a830c7cb20c142ce6c081bf1d1d42c61949046a15f116c04450ad88da13842df859c9f5f1f2c7d583b51f5e0cbc1989068a157201c0344fab8f961b8c16682cf1f55222e496888a9def3bdc17b8f2a922f245c49d88c8a153238c447c8f5111d14a626e8528a14f158432250a58d161ada851c4d121431bdc39247ff8ffe21b284fc23d07dd42763e587e6a1371d2c1d75099858641aa838c5c720e1425e3898724a0e30f4c838491b92361b1a3f0c7110fc141c63e587db0fb21b4483850958e260c22833c5bd0fb21d042cb49398f961d54197833120ce167a1dbc7cb0b321d541db47fb8ff624e2849c32920a5424616486e4a11f1074254508d8e861d5428a48e7928a239a845c081010a090a477c7cb059223ba3f3c7110fcd422637a87d6a10f1f2c19483b0a10b138c272802ea1071f2c1db50818f961f9283fc7cb032e41722a5c795029e0dda2a2c54b0e921512340c64f0d0141f63c687e0a0f70abc1558672a0af1bd482b50798cae196c14949158ffe245436350778bda192283ac7d10d8e24dc4a28914a0e71a8439043b38f960eca838c743075d41be161906d87a241ae3e588ef86520eba3fec7fd11dd23a649d88e8a0d311cc833c471005d4196237846b005d418e015819e87af0f5c38182eca0c30ca41db505f8cb2196c017505d89ce17cc2cf505b927e230e49088c29f8b17247e2505985520a8c75f50158e0a405282bc7cb0ee20f4c3eb505585920c32829c795029e0dc2828c3710eaa1532827c93112153ed67da86c6a09b108c34048d9921a248446c504b8d8e23b4824c9211235411e36c86d5075d41163b885c10fa9410e2e387710fa941062be848911ce251445f503f91ce251449b4877924221da81ec0df01ba008c03e8150a0770dfc034888d100f247c4035039865a1d5c08c8370a06f0fe4218435d807a0aac124827686a70d4c3a1835ca06b209449a884ea067139c2cc503181d608b2089c11302221d5a817c323075d40b63ca8150a0570c841b8502980760c8419681329f4f1e4c7d350278a5614cc3ab5025807605cc04450238cae1a343725021849209d4139877706ad407e1248274a03b1de41ab501b809e0fec21750198c66136a74ec04d057e0b041494e979d1211047494e959d2a3a7421d8e969d2b11042238e94a02f113c22884a8a02b1f2c16186e4a02705ec23090109cab0a6414f8e54a02301341568088a01f043c099500d854a0df2805c10f02e604ca804c2bf0e0a401e23686e49ff33fe418a5005809e1154044500380723ff2800c11d09c2067a7ffc2e701793ff6087834d02653fee05e80bf0e0a0bb205ec03901793fe643d8857926a215a7fbc3e71e0922ce49988b29feb1f1c3c18ff0912b225449d88469fe71efc39685810746239c39787ff126e1f42396c7bf1126226c3ff87fd126e23bc2bf85810e5a1af43e84ff18e321f8a7f7c3e10196080a7ebc7c308ce06247eb87ff1126239c7f6c3a70e6e160a7ebc83d117e3f5c0e94feb8f8a1bec3b787d69fd30e641cd808892471ae43e889370ffe224c49183a10d861ce235cc6b90d7e1ce41d089271262225a7f3c1971fb13f967de86c5091506460c88195005d3f8e4a288929fc31f2427085969fbf13147eec46509113ea67d4859e9fb73d2461d84811e993f663e582c307a20eca7dec6f11f793ee632687650dd63ee27ebc62b09113f563e287030ee20f743eb4fd3829e151a7e8c32306b53f3e32a86709f9b20cc496881a9f971e543ab4fc989c23f1e3e4846d0b393f1638087da9f870e4c1ab4fc18caa107433b4fbf927622527dec0ad05bd3eee18f83a09f7309643324fb783160af42bf873707513ed649d89169f671f1c3f34fb18f82062c1d24faf8b3a1d541da4fad815a074a7d5c59d1f5313b4277802e9f4f195c38b82910d293e962e085969f47175c23284230979295615e82bb14a9) (ReplayFast.packedGroup 6 0x212a422c8a51089231647e88c4909323f4424484391fa210a489c9211235240e498892e910724c444148f39262240a451c8a311e522c645188b09223228c48948e59146239246ac8a311a922f645188bc91eb23d448848a191ea2282440c8f5110121a647a886890bb23d442e491991ea251a3f9c9350fe522a649a88a88fe324cc3f8489f9266227a430c93310c11ce64958738901724a439c46c7923a1b1a404c9190d8d01a64058068900720240344801900601a23fbc80100d100463fb80108ff31fe400847f58fea00423f9c7f300210e863e183a087531f0c1d443a38f860e8a1d3c7c3074d1f463df87d08b031f042c045858f8216122bec7c10af915fe3e0857e8b071f042c146638c9a198a332c64d0cc945060279140a27f012489f50e38f8e438a86dc7c721b522163b68884a1cf195c87350498dee41223dec7c50f79455e15f90ce8fcf1f1c3f350898f8a422283ec7c720f940b6025902ca0f7195483d5037809e40da1ebc2c307ad3f163e28fc4a0bb1f2482e50338f9240ca817c7cb205d407e155901ea01700ec805500f8076403a801c17320053ffe04a8ffe852701341494433809e10ca21bc04f086d10c60278430885f013c2174435809e10d23f2c7c70fc91f8e3e387e28fd31f1c3f44275807a09d22cdc7c90b3516663e485988b3f1f242cf45978f92165a2cec7c90b393e963e48fa48fb31f143ec40c38072030a05fc039017d095632d825487ff19641ff4133807604ca06dc04901b5037e02480de8d2b195c34a41518096054206ec04901b9035e02480d681b3012406c40c180720302062c039018919ce32a86728ceb195433a46938cae1a4a348c6570d211a3e32b868e84e700f41394279807a09e213bc03d04ed107e01f841e875f1f2c1d743b18f960ec21dac7cb076919de32a86768fbb1f143ee47db8f8a1f6a3ebc7c50fad1f563e287d4a28701248a151398f7e44e2856c7c92159447601e911c8ce31bcc33851218df2448236dc7c90db541e60269078922f245c363515583161cb47d85153911e0dfa3f8c7f10021454607a843d2211453e06b809d229b027c372514b8b1606828a4c4330cb20ff43ab514797b2342c0d88d94a28b1b7416782cd0eae13a627484eb005d450e07d913ea2830fec218513f813e036289ec049009a0c2a6bdc657052235ea89dc3290a9544e63e08b26a26f013c2a251358cb61b7413b82eea2071dac8814fd38bda3f4a899c7870a8e1d043da51318f0e1dac897c5650f69443626f85168f771dac88647b98f721cec3dd512d989636040de8e8ea25706a40de8bf2a25305bc0b687b4a24f1dac2708756a24b43b4014811505260dda891d123038207145e951239b2206f4630438d8f121ad41c687b2a23b01c400f8276a227300469b81cb1d1d43fe6798f7f096e3de24adcca118ea06c45dc486f803600740cf406ba23201ac009807510de256c89090fe92b71c4c164830d06521e241c5906106e20fc410380d890df44643de90e310de25da482c789222d21be3de886f2226256c48282d121ff0e2c4b9c3df07d52416871803f0ce226a4871896f0c9a438c8898039007a01e4482897307c225a44ab87890716445417790dd134e1a5c3718e9d047a26b41ba91170e16053c10782070e861d544cc859f0f6a26742a7899509ba43dc87f4973a1c6262a482d0e3222624124aec23d07e1256e01c803d07720bcc4ad897307922572887c15f2075224e01d803f221d1ffe3ff8892920b00fc33889a912d244544d38697120a26b2889c06b00f2005c3c48329222e0a4c353911290e32484438510f8ada144a824c039007e13442594b6183622d827ddcdf51a6206c45fd4df3857a3eea5fccdf317f206c46974f73892211d26bdc6a70f0a439a4d3c6a7130f1c3c39049758ed61eca466c921119925ae01d8039007e25966bd8e87037a31124a4c94517fe06c46fc4945835206f45f549058dce19343b187bf007200fc4c5890512de0af418f83a108c6224c4a288ff126e19843e885a108f212c44c74905931625bc15e831f07421c2c8244885807600f4887486f90de3fd44db486fa23a0e2c3c4896b00f201ac88986a7002e0a4c4ba8697007e19c44d3864d0f7a1d941b7831d0652261c3e182bd1ee6259437583bb0cc623fc4818905128a24c4490889310de22141d382df068206c44a44f73807200f47b94975807e19c44d38039007a1ef43c4838b06de0c844ba825912ca3dce17786d90fc626da7b8c33d120a24844424dd39ee63dc42918dd2a24300e401e911f857e0bba88ec97522331db488c511b8db21c9288cc03b007a0c84887511787160dba88ac039007a1c8436c82eea2271dac86950e78e1e1a423f0c5f70fc1438e3c190db8e221f8a86ac7130e41434e1c587890f6519c632a86709217242c49888ca8ce31da435686708f7b438c01c803d007e435434b90d321ce1f1c37086df21b60bbc88984b10b4226dc3e389690dce00ec01e874f0e7a443c3de5113807600fc3a6873d221a01d426d47bd8ec219343e387bd12ee0f2412c87d1220e198a888c9211209443e1c58358a21b15b428b510b8c02191a402c92d100a01a2884c4cb21af435c0345107920624c449e510582da0222881c5730f69440646d882f926620ba492c93b124a1ce287fc42311b143f61c587b4a1d3)) (q (ReplayFast.packedGroup 6 0xce49335273a4be3a342228e87087210fc81b8e88a4e31a8420f526fa2261274936c095017d49a6934841ea4d702840cf52698d4210c2933c06500ce097c095926590ba20aa931c2470501498669b806500c211dc24e8c0122260234093921f0161497e0bd83f0a4bb0bd406d525b887210f42218e8922de3a1a92cc7af07e1495e21d8e890872110c74584451d1a14c421a863924ae01f486384db0b7e17e292bc439088e111421d8e931d1a3a2492ac531086a1a9c2bb483b856a0fc20c6c10b031a04f4419883aa4a7024c07b80d8a4a31d4c3a38372a49f025c07f80bea49b1e241b749ef8b5216b44f750af807e42ba925c77f0aa617442934f5f9ece3d7c30a8e7ea4931de48428516a48f039c0728e6aa48b0244067524381e603a46535241906604ea6a5c033006e00d46a5428385320a0a34fc80311ea1a7a91fc4e90a8d48f63a5923b8eaa151a833c44f20cd48e61f082bd1fde22541d252378f960ca47e5523585860eca919c0ad03ad48c63c48932a45f03f4062522d81f20372915c825106148a604a819ea44f026c0cf522583de32aa911c32906e148461949211242548861d883b30e961b643f1521f902620a290ec2c92105486e233848a907b239c41e52198f12477a90bc29106ed485608a8150a2f30e148bc52138f1e1f8a908c6d921053ec615e8fb0a41f0ca43ab520d84ae100433b520b8ef21d5a904c7030faf0f743eb520784b21d9433152058706480e190901c925b0efc4965179864245e28f2c38323c943f63c490fca4030e0c1f651ff8ee61f5a8e6c7710fad411e1e99047239a1f5a8fec78f1fe147ee1c587670f6947e63b983db0fad47de1958292a3eb0c841c28354a3e70afc18651f1857e1b928f7c18b074d43f63b590fca3db11a438684c0a3d70eac3ab51e988ce42ea8f3d145076915a62b491e2a3bb1d8c37791dca3cb0f3c1f651e38f0e477a8cfc763233d478626f8548a2f71bb48bd51df8eda0e4c3da51dd87921f4284dc70d2135476e16783b2a3b30b248d842ff81961c3417f51d787260faa7e1c76d1f85475637182f0a3a711a4065870d097d474639683a2a39f01fc0418242a39b1b243688944a08f1cec3a190470fc5094e129802ea39714542898775083d472626f8514a38f104c28850f1a1e20c6a1abc32306ad0ba617486e4a38b09c48e1c6ff0ced470616183aea37f0c8c3ab51bd813a037a8ddc2c3236146e616682cf210946de04b80bca36b099c176512b88da44aa8d9c5ab0b0146c61e7902ea35f3e943679044a35b1e2c8d5c7150fd1229645288d0a353168c0c18faca34f1ff42bf51a588da1bf420e8e4d0c6612a28b7c3f9085d458e2df84e11c9a458c20e84610aee05d428c45c98b9245ba8d1c4df0a210d1608983450265468608a902ca33f0f2c3e8519d881222c4034519b8df61dbc3ea51998b821f6239cc7fd0e71465e04d80d6a32b1dac2b887b4a3271e343f2519188ca41d276dc4231db5463e2b287b0a30715b48c1518d8a4e235c475518b8d7a1f428c4c1730265461e8bd8580a30b026c06f51638dfa458a8c1c76b0f6146060898132a2ff200c4408318a2fb1714325517ba07e1f42726c4e10b7e10742884e239c461e6c72648198fe620628bcc76d06ad45de09f9175905e1fda8b9c7751f9d423e37e85c5211d45c637e908ea2df1c043ea516d813603623c1c7830fd1247e2d18467123d45ae2df8fe0a2d31c647d951678e321fa21d4c31f07513eb61158faca2cb1bf43ba9163883a3f3a8b0c7010b861f5249dc4c51275457615e915ca2bf1bec821515d878a1f4485f83a4a2b71dc43ec515981f603728a8c8cd11d9453e38085cb0fa944d626e85a908ce15f2895c5bb0b2d449e2dc8596a0eb1efc15e83c520e94496152903aa22f11a42be50f99006220418d50d18bca43362738596a1971b9c3e850bd857a0ea285bc8cb11ae149a84dc2b91225419e1fc84329faf16ac7eb5041808e454281ec7c9219540863e190cca0331f048204fb787c23eda491c7bf12453ff6024914e9ff7195489a4fed865a449246cc64f11b13f4e2338fec9f531f247d44fa3807a408235dc0391ff51ae635d86b89be71e0485b49478f92419a4a2c7c7213524ee3848fa2926b1e547e949338f92449a498c1c1225524be0df8944925b1f0c6f9492b808643e23f0c7c70fc10bce37c82f292530ca488b49218f86434248fc7c12179146e01a851a923b012c81e491b88ba4062480c1731ff923f604a9000874b1f0c1d246618c9a198233ec64f0cf9098601a826084bb00d412e425f806a097a12dc03504b5103e01b840e881700dc2054409806e1022206c037081902ce01880b2815f00c405740b1806202c205ac031016904fe021813e827b010c09e41438086050a0a0c043028104ee021813a825300cc09440cd80820332067c041019d09fe022827e85030114140427d808a09f2095c0330255104601b841084c700d41314283808a0a0a093c033024d109e02384268853011c2144425808e109233fc64f0cfd20fe49d883e91a724ec4804011923e0042456c91f1159219e48f886690b7247c42d4813923e204a43fc91f10fd207648f881c9173247c46948b7923e22e23fac92d0fe922ae49688aa90cb24b44324833925a20ca413c92d104d229649688b690eb229443a484b914a) (ReplayFast.packedGroup 6 0x72473c82e30e361b94051858f07f63dca007c65d011a110c745848f1d1a49740328061087202bc40888271156049c0078107081e36bc24285391d1e18e42bb86a308690fd60468263016a396c053848f1d1a0184033843916ee2de4016824504920934730875705f213c42968e8f222610cc2428679016249d413f405380ca018402d8053021206c40938829102602bc05882d1080609cc122801084c702d472d803d091e3a3492e806108722ddc5bc82631bf6023c282850109ea141c7438e8f088e10ec0dc84851d263a2405882b3009e204404488ab07ea1a1c1a887570a370d240994351856600a40898351080f19b413b4263816a098c72d43f5a502197420783f50861098e92e803d1202403c1a783e8816b123c746843916ee2de434d84071a6e25ac743843b1d1202d4131850109ea141c74781cf1cf20d1c3ab84058d0e14dc21a4263891e3a3492e900f0a0237ec0dc8e8e816b25ac743869b05aa098c2038d37102a0abc7308247091e3a3403080670a023a3c24280b51022203442c851b04ba0ccc202925d00b6014c099900f020a1fc40478dfa92d7101c69b848f0a0a3a3240ac03b091e3a3492e90051d1210ec2828e86880f029c2478e8d02423fe4889840709fa3a1a203cff9014e0484889869b04c60b5492e843b24ae3a242038cab0fce205441dc83b2009205600980db0feb44844b4440784c61a6c7fc896b1cc2091c16a806100b6014c033808d05f2205428d825d0246101420387f5102202ca4b5d25d087201341578089003225ac21d8e8924c31a2c2184ff98d36098c16a925d1ff249849328e8908763a1c857804b009236bc6558107011a49a2930c06500c200240069260a4cb098c34d925d009e0b547fc90af1d0e10e404480150032123c746806500c2019c9328829024e04ac003810702120ce40578daf1bf639cc408853910b20544219836304ba084c33c8e61080e49de93c8caaa4cb0184033881310b602d4203825c9ff3019403382af056a39847398247067204ac932825a8d37098c16a80a7091e3a34032806100ce10e47498e97088e3a1c1fc850509fa34dc889869b102202bc05a8007001211dc093841f1052197442d825c8d37029c2478e8d088e3a1c27e8505222634dc01f925d00ca019c21c882710ca049c0958007001a0ce493b8e730d3640441408e6084c70b541318e931d2e112c2238e8b1d0e03ec655808d091e3a3421c850524d234dc0838daf0a7245ba131c2d504ae029c2478e8d00c210e493f8e870876110c7448e8b01f632ac04682631ff24a1c42c881510220be40578e6122261a2c27f928325014a1e74384431d1610ec7448257091e3a34033843904ba091c730868b25024a163ba92838e3a19da7fcd27f1d0e110c74580fb195610ec74482d5091e3a3421c865d080e4a0433c868b1cc2091c93c481580c2019c7fc4263a4fe3a1c2218e8b01f632ac046807f05aa018440a88591022098c057481580fe49fc74384431d1603ec6558815001a10ec74482d5091e3a34033843904ba197420392810cf21a2c93c8e60a50301fc35b856508692056046843b1d120b540308067250202bc4088815101a2164440928525060972942c43b1d12018402d805300ce10143f89283848a091c730868b05260bd418b5281811a098e21d8e89091e3a3492e806100ce10e45bb8b790a0213d42838e8f039e12140dc8e79016637ec408900f10b20ccc1a382630eae19743d186870d6d49fe16a927f000e023465580fb1d16029c2478e8d00ca018428284fd1a6e444c7478127090620a440980b4a4ff0b54053848f1d1a01940308b7716f2141427984fd0a0649a469b9113020e02bc6d78811104e04ac19c8e7324fb0d9c1b08756a4f70da43ab5277814e123c746806100ce141427e926922260034057825d10ba2052934c0a7091e3a3403280610a0a13f469b911324c302bc90fd21f024d123e93d84491d1649a407f8c0101f632ac0468e6900fe49846d784451d0e00fc21f8e8907f2013c2268e9300ca018421c8b7716f211dc247849b085e10c428e87910cf21a0c34586e51cc249dc93c80b3048a003412388111cb620cc337827504ee04f4162877903de137c0178757023637ea93bc2d105aa396c337824b04e949a69308daf088a3a1c21f8e8907f2013c2248e8b089a3a4c92e806500ce10e45bb8b79215e0abc1598e611cb639a4123926908ee1274247849b18020b5493b8cab085e10c428e86790d060a043728869013a20dc06c81d9028149de030806705f2023493b827ca4d30fe49345261888a3a1c2248e8b24c23a3c24c927b889a3a4c2228e87087e3a241fc843924d149c608481b1024d498621f8e89088a3a1c21c90370b4210e421f8e89088a3a1c1fc92610a9e1914938527980c2019c17c808d04fe49de0599275901e218a938c43f1d1210e42228e8707f24984748860524e149ce41d90aea4e310fc744844d1d261a1c341843908923a2c2228e8707f249843f4868b1cc2013c92e927101f632ac1878e6905f22a5a938c6ab215d498629f842ea4bb49740b683f0a4bb10e492f8e8d088a3a1c21f8e8907f21124745807d089a3a4c939927109321a0c5bc8b77091e126c372849d00de020c032806100ce36bc73483f1204a34dc8898107024e49844148cab10fe027492e8318a4cf))) (q (q (ReplayFast.packedGroup 6 0x8bc81a8126a2df113c8b7492f925e2eec0d68bc68faf1c0c39f87d6a613234c484525180960134928530782aa4c16083813a84b7003412d5303a1564c064148126a5ff03dc04980d6a5fb42ac3cf888d070122961fb88a4a5f7127c05f52f9803601b405f52f78126036a97ac91311320e9a979c63d0fa9440609e91010ab1229628f88a4a5df05a497752f1902e0332977c10d02654bb601180bea5d7055c09e52e981e243e2973c02302654b960c492e38ba213742bf52e188ae107a96fc2b50e414b763a3875306e1104603488b108214b6e1ae8308a5b303fc26d52d7856209da96ac73f0fa94b4e3b787dca14b11548524807900e1562452c4490c1a12d421288a509914b46401888f20194b3e36486d106194b3645b88e0a5971bfc7e750a5855e42924d2c79f0cbe2692964c8ad11c14b1e4288234a4f740b493d52c5849209ca8a7c771229d3b8617e8ee0a497137492552c386521e4c1b852c1865e4afe16683aea57b05c40994e078cee0acc7e74d479c0e303c0d88d46a577310c76682d51e194ae637b84d501fa12ba95bc0f9232d482e02580490449478e0cb893923c547fe23685bb0b35478e0cb9047210524e63aa8938a08f1b8c16682cf1f511ca6394909d13b527667f480890d6a1ee24ebc6d70d9e1c924eac2b104f1274e2b291e28e531ca44ed49d18cae1e444de49cf8a2e128c28a47298e52273c4e6c78d21b50f5637a83d523fd26f626f920a8e53173c39489bd13b617bc2fa89d313a227344ea904713b1275626e85a5222e23ac46b84dd21c6431c4eb89d50846492a95ac78906e14ace10583eea2f744d42d4917a8e534ac439481d90a3a1802958c71124254abe16690608e534abc2f389da8e4f1ca436487269be7193c6f952af93b6274c82389d921c61fac4eb52ad82d60542955c7550b0e16447d590829273167c2398938a553139c2a152a78f12483a83fd07f032e1b8c84152a58b961f6a951c19707614a862008660a53f1a9c869520f8f96483a94ec46d20b93f063ba8fc0a5371ddc138929987b20d5294bc5e520654a56149836ea2571794895529386424a463ca837090f7203c43d528f8dea410a946c6a10e1e1c7a405c913101547ee3c491faa5170acc13c528987b61f62943c45b083d4a0e46684bca5031f1c3c783f4a4ff0aec1d05279883a19c293bc69722c949d63c98756a4e709c437f82eca4df137c2bb52698f120e148155267832e42b2932c41d0a31498635a806b01114976080863f0485496e3d487a30ead495e08c81170ead49360b481330ef240b48148756851b0a348f8c717061145ae0b7853902a13fe6083812889671b2436b84ac895712cc36784aa9ee7129c24b86e49d2f0cbc16683b490570df4447882a9d131bfc339449b8cce126c20f4e878d0610c2739c71d0e361b926f1c1bd024d2dde08481a9024d289e3d784610d6e25ac33b43fb88b61bdc1fd496b8f5e254e37986b6923718e4392485988aa498241dc0470086378a18bc80311020c5a413c0830aed20562788756902701f42bb480d8276003413e469b88aa10d2343c46d22d5163e39d87490a29123e36486d7095d103e38291f0880b05e42bb4403864249321bac7930e2e0a44348436d892612843724263854200d402181592155094e1ba874b06d9093627985030ead003e734848f1d1a094c744843b1d0e13f41298e89087a3a2c0078c0108763a1c24e80ff091e3a3448d826304a63a2421e8e8b001e300421d8e87093a03fc126848f1d1a497421c85051a6e100c20f865d0cde396c202840f215e0abc15a8e611ce6091c933440f9d22012c0248daf044632ac29281fd12a5101669b8e8f24de06d46fd440384a63a2421d8e87087a3a2c0078c01093a03fc01380be84c7094c744843d1d16003c600843b1d0e03fc126925d04c6012c939426384a63a2421d8e87091e3a3427987950a99094e027800f1802093401c848f1d1a10e45bb8b7904c63a2c2218e8707f213f427985031d1e496c81b85610a6e14c429c86830d161d5c7488607080603dc929809301b6087c184811b04a5100e7308daf1d2232ac187822305f207f451343fb8cce107a131c00f1802093492e803901fe20ea126c48f1d1a10e47498e970896111c7458e8701fe1274122d16f0ac2136a05ac1fd1b5d008608d8756801f098c05a8e5b014e123c7468439001e3a4c74b84471d0e13f48898021055645bc81b853721cd02be083812680433a5c74984471d0e112c745804f1a6e00f492e8439011203ec655916f091e3a34032851d0a6214e47488daf020e07f4093922b1255003e05a8e5b007a123c746925d08720acc00787a90eea140c27f87790d6e3a1c747911d04f209dc1ae86790886121404482d1048a398474580fb24ed003e05a8e5b0566098c69b80a7091e3a3492e806500c2019c21c8b7716f2003c744843d08763a2c74384fd09e619bc88980210eae093413b827506660b44095882910fe0c6a010c7a30d6e1e442bb84d109b2107c01090ae801f123c7468439080a123c746843916ee2de400780af07eb0c843ab40af87fa14b4217400f816a396c159848f1d1a2ddc5bc800f1d0e13cc337875700a7093413b400f816a396c159925d007a40141318d37014e2ddc5bc84431d1603ec655808d00a637ec1fa827704e619a4168800f2226) (ReplayFast.packedGroup 6 0x2faa15c6c90dae12a2831c02720c544b603488d50991444e8969113038207145e454299ad638940d88c34885b013c216802ea84f0ab4149542581fe4ee28f8c16f02a10a4614891f0a42f1e4c90b54238096012411143b7876e1b8c2cd5421804e036283dc32f230e420a823d07b052524e682389392105507e33b8e0704e5507616a8ed6a837119c3638913218a23b47e95419812a030a8dac2c12369505e0b68150a82b04340a84255858e0a2c12a54138d2e1c9aa08c6e70ec2198a834c46d0b350c9e3aa832720d2167aa07c473005d13b627684710b2d40562369014a81b099c12a540b8df20b0c17652f58f864bd2a04c6e90c9a096415c83c7122a21b47de5407857e1be437254059f4e0dd422a842ea257139c89554038e0a0bc28c3c0250052067a4a3c4670b52461a3edc7db0d9e251aa00c0ad078e303a9f9c875128543be26b90eea4ff0c7c1dd927ea7cb1d9444c88972222220c331879b06794ef61bc83ea8d03193c340455f82ce157a930c6b324c1479e3e591e6a4ab18cc92a4409888a102281ac15d20694d0e21d93428cf70a7433d530b82ba4c2a8a2c7cb22893eb62d88faca293013c8a4501988ce40627dbc7c31f6d4ece0b393f2a6e3042c9b8531382ae4c4a93ad07924e94936086924c944f0ad4513424588ae09128d2c5c52349458e3ba91629ff71b2c7fd4fa385563e8a870c04b21c14a661c192988943127c250532381da4c8a342c2af0d094d2e23893bc8927124c9a552df8df24b7a6f1c15d1bc549760b8925c92d711844b549ef8b4a27ba9c5c3d107dd156e3c5855aa6af0acc9c5534d85664f9224dc45f0935101e1598406a66f05e49ab524988de4eca097c12f24914cb622d9336a5e318fc9a64e8788aa3a1a201c385080537ce3848df2a51b1bcc946524781d2491a921c0f5248539363ba8e4c9257055449547e18f1a1f82494c7891251240601d890090f3039c18c92f110f14bde049932ca38b03dc97b47778eee4712952c70125491ef636687bca06f113c81b501f807a407a8e9c5e123a54ffe44e83a6a5370c841c1929aa7fb1ab43b490d2a3571e4c34a455b8bee46aa2abc55700ca156a9fdc44901ea1fda9fcc0ff01894a1622f928526814fde2288434a717116c9c553f589f6143c3ab52cd8a3e18349fa92cd0ab14fd628f84b508494fce3cf837ea7e3091c12e53ef8ed219ca9f6c2cb060a45329f5d0ad0b8a17f29f4c0fb27cf085c8b653e58cde09da9f1c1b5024d4f8637c8722a7bf03fc24f926ca7bb1b2436c82ec846f08dc18d885390fe214a9edc0fb01b54e8e07f93a2a7b3028c05086e4a7af1dd49d2535d81fe4d729eac02d04e94f4e07d84daa7a31bdc37252c9833200ba870c16b21c110269648408a37f1f2c8df529986424a629e7c7410e921ed29e6d3cd148629042ee8a48a79b4f3458085e1161d4f362f185df16054f2e28985110ef2403a409c817105e033c003813a861f02044094307861e1b6418352d38df64b4a9e4c2bf259e0bc29dac78927694f062cd859d09ce17fa250c7c90942025436d933aa7634ec425444ef82d64f040a884ef0b2d4f1e1e189e4a78b0ca49da53c381f245b29e0c16b262a4c942ce53bf870640aa9dec027005613b40ce859ca77703f49dcc09501794ede62681cb1b054ed61c58370a76702e416280a4a7631c1405e84aaa75f1c3c34753ad8b3a082c2cb53ab88461a6446c53a98be64332982c107260902be0aa80aea74f42ac470855ca74b1bcc33953a3893a0302010c11d004102c624181cb011a02c27e0c6fd1f8102c607180b0a743091c13e539f86da02fa9cec49909b54e6e1fb843b08114e6622980888f5b1e9c3d68112a72f083c1215395917a01a297dc0ff25f54e4e07d80d8a72311849c652498046007400a802924914e3e3c986b6a71b05e4994527580520a4c19692748d0b1a143898292a71719bc35b53898412494a9c3c02301794b269648558a70b1144217537383624dca9c1c77504ed4e0613992cb04ed4dfe07e937d894602fa9bdc0fd017d4c6e3bc931aa6f303e406c537781fa02f29bac49d09b54dce04780b0a6e3055c0ed90e902794dbe15a8088a6db13842ce536b82b20aa409d837f261f223c41b530582aa4c3c9825369840e48529b3c6ad0de61c829b2d25702a14d8e229842ea6c311fc204535f812603dc05f535d893a02fa9adc2b320094d66270859892af25644ab8088a6af117431f8576a6ab005400e8088a6a7004c00d8088a673085499c5351890a02c29a7c07d010249ba9a6c45d0202136a9a5c63725b11a0649289090d014d2622e8531085d4d1e00380b0a68b04cc3b58112a687011c1fb919ca6830ad435b4b7782ba2dda99fc11d09c2069299ec34b20154cee04b80990dc94ce629a932e8abf157c854d0a907014cde337841ea66b0bf406652c585564b12981c03326054cce37c8724a663171c8ad532f82de4852996c0f701794cae26f854ca65300e407e8088a64f22a445a5325842a4852991c2d501654c8603e80850dee136a170c29b06f90b6e16d86bf05c14c7e22a868b22814c763188242a63719b41ae53199006223c1be467b808a110433d880310d20a0298bc1570216076c874813aa62b14f408c8150a6270a841be531189be15943b58516a61f48ac093530d8dee12c2985c1c1206b)) (q (ReplayFast.packedGroup 6 0x51aa927c6f907b2493aab7c6b70e4d55b637c93dd0e4955ae1ec83ea90b7216c44652a3879e4a8a8c8c5b52321517ea2f88ecaad30f1450a4fb791ce3f8c7db55678b9e48e2ab2c713200d558e1c183f0aac30f3c1d8555f8dee4242aaec38320a5556e0ac9318aab315b43b587b4aaaf1c449b3443388a610caaaac4010a21554e0118150a6df117c9b755518ada43f280cc5ab0de202b480c4adba5622b6aaa7c5ad2a79449e2709126a1871c44861554d87161e243da4145828a0e241b8554b8772427a339c7750ce524d62b084df126920ce01280290349203641988651019552604680cc8cf71bd43b387d4848f091c33d5507832e541a807c171201d551e5fe81cb1a6555169468b38aa871a1c32a9163204e3932aa0c02300fa04ca39cc7c1123e137439c553f878e3dc2966c43f259920263858808aa7b13742ee9116aa7705fc90e55399132226c46187fd108654d62d8818908ce54d42c0861503a5486e2d5921aaa6f44040018806a97317748bd54a58dd652e2a4dc7c1293542463e59090a8771f14a5253b3837a50ea83dc2cd20f5401e3e49006a34b0aa49d95163a2c61dd48d2547f8dba51fa903c6eb240d47e637a91f8aa6b119c2d184889ee31bac90382591ee154ce37b8720aa630ef41e08a66a247448c7558d410396302a927c3f30e4a0e3c927552f8e122022a96c45d09b554ae58f9529a51a2c82a6fc46d0e02170ca6f46c391d623c449390c50d860e9aa93c3bb1511549626892898e224cca3b9c7732511524637d9490a4e702b453b42718eee09c493993dd05e60b149ae9332aa4701f426d51938bd6464aa90c3f9083d4b2e3ba92caaa3f1be486a551d88ba0c3c26d487b90f60c52950c72309521a5c950510182b64402a89c7790a22145420c9512aa3709249a6546f8dda51baa8cc70f266546968d28686aa2f1b5c258520da41a3ef23fcc7f904b9545615a872692d70ad44b5551382620222a88c75d0dd2198a927c39121dd0bb637c82f327ba0bb28ccc77121111f6e3b8919885db0bb492793328b7b16f43ed550f857e4252a7fc4d129fd3f7605686f11fb91e462a38791206d543611e90a6aa17137c2b095098a8a151c39d8791206e145aa83c5e926b154160c4942f8b5650baa81c6f52089511e0c49446aa031bd486a439d873a0f7a38bc6cf0dae1c82348c7910e2e1a42a7fc6f7212d53f615f94410df21c4c84b90d505da44f415990eea9f7134439346938e1e1a4aa7cc6a90f221c3c215868ea9ef134432354f59a6e071c6b854f38dc20c32a6fd4df0fa953c61a683f2a9df1be439054ed874242fc3e850738e1e41caa75c6d7061553a6160934ca9cf085c91354e582ee090aa71c04b0092086aa70c03f007212c2a6fc7410b2d537639d90daa5bf0ac49ee92de846700a40ce42318462017411950738de641caa6dc45f09b5536615e94c0a9af1aa426d54518ede19dca28941ea9ab4f640d254d3812a4deaa68c37907e1533e1ed8feaa99b13a42a447dd8e021f72a65c4e7246d53269ec819ca98f1bac18f83bb24fe4f9612c93e48fb31dcc3ec54c5a03e094aa61c32107060dbaa60c70d08ca2452a35c46928d552fe36c82f0897f130c25f4fcf8de63f3a145c28b06dd105620a83fea81f13b4a078596a97b0a2c18454bb8df20bc2a2bc64f28ad13be2778252a9731a6490354b7857a0e9a8aec3e122b94b4615292d0a96b0afc14854b383161cb47d8c3e11f6152c63ca84e7029e17cc2a354538656514aa57d3f90e4952b63c68756a9571bd43ea54a984ae0cf2a53c54d08a64502a52c77307e950560b49414a94739a46df81e3198d1f762e187dca9431e4c873549f85560a4a804c7c90e264022a4eca4b163a178458250918e264242059c08d01c602caa03c713280d526e327846928ad52663c685f10fc9525e0c09238a0fb17c483e5495875a1b92a49ccf11bb2078c7475449a7b2512286fc1c917c51fa63f9815521bd1c663c687190bee1fa2a48c03f007a19da7fec0f91ff9523e15f91f30612494ca46c24905dd522e26886f70b76522623684ae9c3306a470c54878c9e1c242348912a90b0534275811ea9071e4c1b754818d420dd2a3fc747065241840c990ed031e417a8a2c795228951f699d80c29d97310416a8ecaa8f711349d34327864a0c9aa3cc6c30e6a0e82a3bc18b0302281212ac32b04aa0a2c12586d7061151d645488cea8e706c460441998332164482f920ea8e3065c830546f88ca244aa36c1ef1a114646376870d232151ae3868912a8d301340278694a8cf1b8c177427d84fa219c41a54658c9e426aa31c087052551862338488a887092414948d18dfa3f3a205c8d11156102a8fac64f28851db63b691f4a8bf24346f9545d81a6040a3bec77d0cf9516e3278709122551662738756a8af1c2448a5455829e087aa29c32d005d5146962832b0a95513e2c1944d8d8a0e92a25c0950349512601081a4a88f160c3608926a88b062452454438f02249a975c8f3101145d68ba92ea8ff321743fc540d864a0b04a065021831611a48105441807a00e4179543f804e00ac0ce50078dee401aa1ecd77188206f4740543b8392072c7405439896a4102a1bcd0b1a8207f4634543588d21612a19cd5d1c3606c46134495892a129437254319c4a39dc0d58c34a85f119c2c1542da676) (q (ReplayFast.packedGroup 6 0x11742bb49ef93de55542d385ab15e555564f78a070b4627ca433c8671119549e24f93f893db280c2d789ec95df16c42d98aeea5ab1b2c96a54778c1607140ab822ea5e703e412151ab8e8e1f8e36987e29f2f03d418c4ea1910e0df24c2c6d30d9626147cb8720930b3a8436590d5212e0abc4c24ea18e8e1b4c36e87530d961cfc1c5909706e20c341f8912901f646ac9798ea0a88b51dca2289bea3a3062c2ea85a523a15336a528ac115420f144f154a5a94a0f2c1de8ae0a94b285c1df89eaa1f743ec5709527158151fe90b89caa0bf063c0c9905ea5db46242e292eca5bb485c54489cb24a30f145385217a42e2b841e689eaa42f0f0c1e08a16a027404c92892170e7e404c36587d50e8e1b4c3a992dd0e4a51fc4c291fb2252246c1f8836f02023a847cb547fa0261d1c3a982af06dd51a643a82dea7574d4c05e4b5396a62d460de81ab16a1498615a8984a42f485c8099251856a1b4c365838b130a1c9287dd0fb07920f0c5504b61855e0a4a5a9cb6116a540fe81f9326a42f0fc48d5d2510e8e1d4c1b8836f02d61b4c32a86cb0cae1c94390845f02020abc93086b6a2771b4c3658724a12711a4ada507f87b20fca82ac9ad0d3226c2809c6d30d961c82750cea104853f2e2d09554867b0c7c1df833c9f2f0abc83c4ea18da61b7496e820d061937964e5906f13d5260632a8980931b26c44db87eb1341261622f95b2930716fc856846d0dee12a425884d5277125fe4bf862b0c523e6a4bfcea50c4a3a824beca15141a1a64508497b8da21b64390428f926a0a3a156c0eb02ba06f4116428f8f2a0ca40a2906f12f625f400b947f2276424c15690ed029e1f2c4c08983031e26141058217051e1e540a7913b065243b484982ad002e25f40a2947f13021f844a88983130a085c2e7817f12fe137caae907f131a11442b18548931b44e4837808921ca135421683b9131a2a245938ac1142e2bf454d8b35161a119c3869408931b263437686e715ed26364c687eb163a251c57a498d96762c944a38afa930b137c2a3854d2732429411d87270346088a216c71320a90a3e26f87950e4e42942a4856320264d042168103051e4194a0c4983865225ec849814f243a0ec484183e70da21b6410d80db01f61c924bdc2cf03264182216c28f09d21e544bd842d005e09341ff498189be1dd491b497f802e51fc3ac84df246d068e22e81a292f71e54147842d299923be05381d48ab700b41478430802f424c1c588ef12f6005c0a78329242e1c6403b807500f644ec84982ad23b241bc2ad89ad129625dc4d88969135616b48ee9107294923be00b88ef0e320f4c4db497d8716424a4bdc0170e320ca483f899c8ab700f401f87130de61c9494290d4802f005c89d9093055a0a4c2ad897b12fa26dc3f58935134125f6849838b002e44ec15682930ab626c24bdd09322760ab483c895092f3252c1e689b692a3137c3b8923691b3514c7e5478b9276242c6f946b38d661ad40444715834206742708025281d17be7cf8d09096e3e5a0d3c1a70fce26322f3c6f50e49069e0d38981003e01c42f385ef13121dbc37d919b09fa19dc90491f904e517be3f589852aae26322f3c1a71302179c4c485ef0fd626122f7d0e31319179e4c690e30bde01c403986b70dea1c4439041a7834e25fc2f3898c834f25ec0d385cf0ac215b44c2854f12fa1c5494789888e2b13742d48979131a17bc56d84230e124eac46c9277130517be38a878b28d1069e4bd81a712a217bc4c64de1809e01348d541a78c6618bc6f08635009e013400e801b0092153c0ec8de519f634140ed8c9f034e17944be842315b646ae38791aa9bcb078c74d84b71d4137860278049009637846f284b719154d6e01e935a801b04a4006825ea5470c8c95155cd8096013c2a655cb8b724d6240cc819019d57263ca832b0ead571e3068e8aa733013c9cc54e18dc61b44a7055c5964a1754528556186465582879c2a521e551360b693249fe751347f955c3879e4814843906b021e49aa8d9c467236557064738733222d4c9e37783cd0fa145469938428898311a4a9e9151098156fe0de8c3aab7b0774679543589ba50d2addcc490c1e3132adcc0ad187956de270859ea9db0c7c3b194eca09b1e0482655b58bc21602775c5cf0fcd248e399872b0e621cd4491448d857a3baa243c48d0d7a121aad9c6570caa1adaa30c6ed0b525182ad8c93f2b5f444490355ada18e0a4aad5c3c30dde0aec44d89410b5a06243e8872f074d56a62d487d0ab4f0e0cab555a58202090aad1c4170eea5686379941eab3f05fca5b559d856609d2acdc3290ef20e0c1e78354ab33105c28c504d8e124132acbc3cf2b2b0e0c1f54b2da5622cb2ac9c5b50dda467aa2cc7c928b156461ee915aab1f095c0908340ab1b087c04d8222ab171de401e803b06b143d687b90f4aabb0c84aae5589a17e0e9aac3c6151ef54eae38493aaa10317dc84055858d3237ca474c18b23de211e39b857e8b0b062c2348fef108e23a47df85850e6e42f2ab9c64d2ae553663e194d8ab0706041d355818dee1344abfc46d0b7612a2abec6e3095155ee3f58b1c9a0b32cc31a8d04aaf3175c4fc5519942254644e553c384124f0aabbc5db160555d616f80ed05b955ce375909aaae31c142544eeb87c20e92672cf0b19ca0be4775546b857a) (ReplayFast.packedGroup 6 0x1b1c03586f7007e19c401c803d05e64ac44b489a9131e0964a00894a8027004c01dd2b112ed004e958886d007a00fc009906b0da219dc43989a8802b1d744c64013807200f417989690d8e26dc1e4803b002a004c01f894b12f226a412c94011a8e263c4c181a490db21b4a6e807700ea01e403d887312f226aa439c039007a0bcc4b486c7136e0f2412c8c0f131a1d745af898e90db1cec86d89768f7706f40d48be68d8f1eec87186c68f771b1c94788e921b61b1a39cc77f0e711b1e8fc89770d8e25a48a7898f129625844d482590dd6005c4b782b9251e268401c803d015a0f1ca0082df07a621b443987bb1316239c42188c52a6a2672483c7c1283521d66ab8c21037a39a2363c3dd288111f619d8339185911ee3bc8fd088f30f24376864d04b211f47dc847923ba24fc438847b122511e623c848528d21b1a23ec3c90dda23fc48388f3122a21d449e82df08fa477223dc47b05bd26660a78252932b1de41c987b292a30b2414847f5a3ba441c7dc47d589c216e42f485968f6313842dc859c8ebb17148244019808645da00bcfa50e2625e44d480170ef21dc44bb89b7132a00644c787b10b52267200cc5a120261f54824899d0b4a268200bcfa50032005c4c7875d0fea17144c647f580ee00ec01f807b0a261464824926e8ebb01dc01d803f00f64a3c2e5851324de146200bcfa512f226a43d8899d0eba26dc94789a10b46119c3fa9121003226c403b803900f201ec00b88eb11e2235c862895109be26642bb8553249610847d3894b0d6e41540568c5e92a31f148098077007600fc03d85170aee25443ca894b13161d5ca1d95310576062418e83a6802f01e403b807500f6005c7d2858102fe42e46e3898a8ebb3e944bc89a90f6226742d4899512ee1fd4375801913621d748ec898b0786574415d893711ce3f8c7e9894a932b3e9400c897913521fd48ee893f2222481c34b837520a925e601e803f110b1dd440ac6f30ced1f562df94e1200d1ec67d287bb136e13843fa803b007e1ec42dc85190ef225dc12c894b007200f42da80ad182d1eee270803b007e1dc4a3947b19f4a268400c87eb136100667d2803b007e1dac00c84e10f7614644d085a10b8216fc4db894b131e1bb43fa8671015a25e44d487610fa224fc4618fdf132900667d2899d007e00ec9888999110a268400c898f123e1ff44a088ed222223ac2d1911912ee1e2426e87c10ed6404c3fa86711af647744d489ad136e1d9490391f50f8a1bd434b831d0faa20543d840199f4a44644bb899d007e00ec9888999110a26842e88019007a01ec7e089a90fea35ec12c8995085e17e476d89ac9127193487548859f4a00fc01d93111332137444987bb0b4217142e387551296263c4db86ed110a3e94a82942f2a76262a442c7fd1282467c44289769fe30b5c75c4fa59fea3e947f888e980ee00ec01f807b0e7623a2a39c5c10a31518e69e8c07036237fa7d2c03b007e3fc48b4873b0e923e94317851691d31d243c685770a2d1b1685d86c511d1251e3768946a63f07dc0f78db4a44b32d40f98c78a1f71d5428c4fa5807600fc7aec73b0e9214626f8c7550a2d379e6fd92251b5d377e69f94731c01371e0c4894a9b7b2f1c69a81ab1a3d36ee0b18d6892bf4b3c84b401792be1a34044803b0072006401e803f0b9e45a44ca8017280a10bc6dd8999135a26742eb842309c2268489395cb0b721eec36786e3032e14643bc87750ee20bbc35b89a907be43ec82a8f5c802f1a3404485cf22d22654809895f007200640a780170f2a24d426f898b134215342e98431133a2d74343894b12ee263c26d8dbd296a0ef42628fa512d20f7cadc4dbd8dc60a426ddc9990bba26525afc0ad1295257e2e7916912be255a5aec7950ef20c84a2c495f8d1a02242e7916912be26542ed89a092bf257c34680890b9e45a44ca85b90bc62d744cc495f8d1a02242e7916912be2d7c2f0899496bf173c8b4895696bb00ec01f85610a2525863b7949092bf173c8b4899c90a70c841c1958a9077013402486e329d51a360268049060d0c0e18186f7060620ec379868d12c2379c0228dbd16ba0c0c379901f1b76214c5f0848112be0b546e34961808a36f45ae83030de6407c6dd885317c220ec228871d2a42371c6f88ddf05aa197c4b04b5d8df20c0a429c041191a4d7c37b83028e47214c11a468d9bbe156e22795208607010464680451b7a20ec5af8b5d28c603ec2ad8303060a1b9498f87228ab70104646946301f601fc04080451b7a20ec2ad82930d1a1a2c3915463808a36f441d8b5f00823234af8902381b6009c012809d013e408ca318430abe3010464680451b7a20ec5af8b5d06060c14372931f0e4157be0c78331243957b6225917ea5cf01fc04192e7017957ae27a85070ead047e196811eabd30f6409955e7875e068298ec1710485102629184088c1705c498e42318c1608c213ec27d0275579622090aaabc7042498155e1856a42ba86cc449099243642ac485390a60c52aeec1db2bb9577e2918806abbb042c88055db856a4092aecc6251659575e0468878a58f18dc963481f90d2207a0c6c57b0a4a0632aeac63f2b65574e2f585f7048557461e187d0a6d305ac9b455cf8c66082cadac1012b6705e4121555781fa090a963c1710416569246fc8df258d555617d887895e7))))) (q (q (q (ReplayFast.packedGroup 6 0x5384489804b225252b435983f10202179c36994eaa9db0f8454554eba07215940a854e188c20e2c84b90dd020243840bc8253009a1aca8bec4d122f952b63b390d329234374a42c23904761aca796cec51e5a0ce46b84a83a5622a0aa3bd5bf1ae151ce201901f28a151be192827493b3090411f89d90d6618fc39349d9848208fc4ec86b309ae1c9aa35c4d909ae262c1f8546989ce4522a29d0130ead5146190838506b1510e1e38a7087630cc40c783b0a88334dc0e18bc8a8770acc15a8358a8371114206540f8fd62c5aa05c6a11f9d50062b2856116594ffe10680dca73f4cec9cf53f3806203b485553ef81f24f9a9e8c81d25dd203607a84cc892f1b3c36b849726764dea13ec32106a9033615395ec80130a64406881b019a001c004827ca743083ca0a536b8f364daa3d9c74b0f92441c8b287a31c9915f623385ab0af91da63c286a30ed21eca9ccc45127a54e5e29885f8a6df1bd44d343a38e6e0e8a9a1c16726314c561559442a5931f1438786f50dc94ade14486ab294148363b88516890f02b44618871241a121a48fc91f03124ffa955c23b04720222950c6f1015a0624a9c83a69fcb1bc443888c3015a3f921ffc46b07fd4a6684283fea50302540ce505ba0b61f42937c4230bc633f292ac23d21b942de1c583ea963707c40ac9119261e403225ec78108461c242ee846909ba42dc25e41a393de2bbc58d40138026068a82fc01320bd1ace00986b2a49f004c9cc48d98026236249cc01312711c560098714a49b004c927524b8026544a8f1c01323c548fe00994528323004c0c851f78026503a8a2c013228906660098198864f004c19350ef802643ba870c01321c1276600989d8a3eb004c95551b9802646e28f3c01323cd46fe009923e89d3004c2744ffb80263fea864c01321913eae0098faaa07b004c81e4faf80263eba832c01320c9421600990849f53004c7d4501180264042802c013200900be009802e8113004c044519d8f961f240d0518f82b6577a3dac74b0f69305616b82d318293c1e7848f07096e331260bc159182d45deace8726a1971d8486551498f8e52b2890d1fd2b5944660ac813a936f4da426f89b6a1031e34840442582f2109223cc7bf08f14456075947689831774260458587c2161287ac60321e9441e3ba9542a20b1f04a3547658eca54fa166c0a1059943ae37795d095df169c577505582d64e5a32dc65b2b91412614b93a09fff1e3c9df4fe98b72541a7e9c0e32a910cb6196948486af1de41ab4fd18ef246fa7dcc77925313e963bc928086ab1de41aa435b8ef20d6a57cc4df15f10c0e02183029eeb082495b44078ef2101a7b8c287060d3b6e1e8940a9b8f1bdc9504db18df651426bdc7bf28dd33363b28f709983117c92a4c17806e4d0a4dbc2072499256698d868b22911f761e683c913c519ee0c0848c8bdf40a4af545af89be159447443d7982e0f5c33d89ba87af268c4cb83d7132213144ac80490b5e340406589710e26425c368913c87af305c4cb89a312b2176c4db846d27820f5c4dd8cc10bde17fc2c88af887af01b400e801b0ece1c043ee83d7291133064d185b3129d305e4d189b3182e1fac4dd4c17aa0626da5afc1e903f636c2591c73b0e8215221ebcfff033a0f5c05e4af9809e012c2b287870a9127c636486d1061127460f481e5191926de037806d048617f44d1899f132e174c2f786230c3e3a8a2f7c04f009217ba4d8c45b083a1ada166c013059a4b221acc77906b126b60b281af0c3a08ba4d5c16d262a49f24d4c43d089231424d0c5f90bfe085c856499d8026514c2a5481d864220724c7c6f7134d263635589869317004c7f44979a286037406c84db013a1c4c9e84977a93a174c52448b780264dba40ec79513791096845857680d701ac5098b230b562be2035c06b0b6a16a4500400b903a22dc067800b084925be0af833906f925a61fb843b081925869ae92fb0a25252e04a858b033d24563e5832313a1242e3ca85430a92053c2fe467d8cfa242c25e491384a647dc1b848e98ed61452439c1630c2e08d2436c2fb05f23bc2429cccd19820bdc67847d58faa2cbc2d88a168fab16bc2da8a08867b1e1c3b5918e85bb0eec15d831f04b21d94375893f127a24dc888887111063f8c7dc82dd2aea0b7c19e8341074e111c15281b102be578a3aec0270056069238fc0e701da2eda363c705058a02e417746ad82b604f2338c71300f70b2418440798de61ab49f740778026012c88240759efa312c2408f7480d727c42d68aec807f1bdc38784cf007b1aa438f403b806e1204221919c8027214c0094039994e0bf472e401783d207ec6d5401589ba160a009c6c700ee01d401f807900f600ec009867100d61bdc37c92b1002e26dc4b489ab131e1efc15c84790e161dac94f89ac8027004c01c83d100760ee4363807700ea01e403d92b1002e26dc4b4894b057225e44d58259002a263cac993f31f7900e601c92b112f226a201cc0130d8e1d7400b803b00261b1c4c5803907bd0056363801480730af418f86c7136e1b9c3b283b900ee01d401c803d00f201ec37c894b05de1b8c43687d129da24dc1f08fe312ae0e9c0c4899d0d8e1f544c6486d8d8e26dc2d085b529c2263a00bc017256225ba3aec3df0cba01e403d86f9222a431c35b401380261d7487189768ebb) (ReplayFast.packedGroup 6 0x6ac71941cf8376073c5f14a3d835a071cb114a39947a16b451c4b51a27e167a4ffd6271b2606f463146778cee27fc0e281c117852d065a08bf71a551eee5a887bb03562f0a5fbc1bd17ed2fbe0d481bd17dd2bbeb128c7293ff309c0de8d5c86a70d4c80e49efa0ca57dc94c43b1a5820ec48ed4353a8de0d4a4f6c9ef13da27fa0cac195247d2bae17e8ee483472bbc0d185b50b5a2baa68dc1b31c012f56021907896a724c469381ab17a125260b79256925f24bc4a48dbd21be345a5a8c7bb1a352d0e5f481bd1a39209e0438826968306a40d58bd4967f2d4c5a18b51167e06a45a0562f838a06bc5f5562dabd60d1cb15562383862fca604cc09036e38024f2c9df140e0efc4f254d59b663a3c0f88e0090db21b442954bf85ee0bec652543d837a070462946779cde588c6984655804a09da28dc7750caa141433b811382ea044c28d95eaa767006c0ce52578f8e05443c79256a7634ec405f51d58d9e4752702c6c9297d17d69d985f51c0a2ef40e78d3ea7674ecc0e181bf038e2f429d9d43d038207145e34e05839a4ecc60445f597fe4ecc69a40218f8e00849ec94d50bea0672606cd43181a06c470242e988a610d2171c2e305d130160d88c04ac5705d48c05629857e46f2b13c1c1038a2f52b12c1bd03822edab11c1cb17f558860e58c0c966319343278b30ab331dd4acc546786e248fc20990fa9d131dd474453838d9e519a9c0ce371efe07dc6765299a53200ba74cd383270132be7518caf09763a62b09c339105532fe0238045008232fa6f7c35f0eae1b746f7554983ca078c6765079808e584a5dfc033006a00c45df4def861a41e26eecd0b1a6e07ec634465f9bba37bc32f8db89bcf55246f350fb8e8643eaabec6d12af958663c78912a2cf1e3c8b3554383e237e28b3c0f70126459a965d2c525960d72643c1eb18ed2d7e6438b5f1ba9332e0788cca9bcf379caa18c8f03f6365279ecf3d199544560ed81e503ce38f279ec0f52c313c8e0f391149e3b026c9c94f199e323c7421d8f229e33111c2208f189d770a841548eba882300d432f844708213b0679e82a31d81587e021961e9b7f36fc70b81fb1b2d36fe0fa81ef1b7d3e7630b8f9cac3f010463c52fd85524bf26ddd3d51b755876221840caa93550caa481e903ca31dab06c26b071e0d4a0c6c1f30319490e9218cae8b6f09941ac457b8af616da923c7891329490e5af8e8a9997491c9218ccaac175834b058c64a747115c9d1561b88c215da9d1c0ff27451a8e22d83f90ab61a8c218514d85964534185561981ce32bab0bc04f089e0222b0ac15d0459584e0208c8487fb0ff428c5167a2ce036a8c7c043231d58460f581e31a29583e0f18be0ac1b078c0f48d10a7474d4c9d155e5808e579297ec44d25f9582e0f28c6e98d70bdc17d8c6a9637042c58d482b82be20ac0955609a59e4352b03c5d1140948ae495922b015d5816229853902de15dab01c3b907d5580636a86cd0e4955de2ea9576abff301c0db8dfeabfb01140208ca4a6270cec77f829f1d850cee15082a51d6d0cde19b833b1d7d096e1509313110e2224417885704b604eaafdc155260e4c3e987837ca3b7476c017514586524512497c949038624ba666c31f0776534466655f9995237e40f78dac9b7b06cc0db8bbc929325246de55499b3a37ec0f18c98aa87550c0fa81df03e231e2aa1cde703ba076c641400985f2002298fd1e9263e076c0f08c8ca44b550caa451e9a3d24c7c91251e9991e36540fe8e029993055c0aa8d30976332e466482d51761168e2d191e8abef104c01755f58fd628528c6c4dd231a54f2af9c7790cae1e4c1fa55f182ee040445b46ff857e195437f86e4a94f529c8df55ed89be158c28b40138092004aaf1c24b04e5577e3a187550a214d861fb9360a7ab05840b281671a6500360af83390019033e33793d5265900060218813019e00043fb542181f20844a10842eaba3013c22a95daa7a34f44a0a55c9893a03fc22b817126ba4fe497c8089004e09b497055bf894649b29bac0ff08ae4dd2205c44308161322adcc0fb009205ec45b5417822a505aad6d25725594c7e0ee931eab173b5479a83391b012fb66908dfb037a2fb2abad41902055526701862b1c8d550e30986171bf954fea228a369e1f389c69483391c153b467688c4705aa3c3a822ca7d0ba229e22e0c5c1208a1b3c9b6553ba79e145aa9ccac90ba22b42a9ac1b1035634da0bec23902f92ece07680f101ce30141088bb2aa43290c5258b110bbe2c72945c66f2515544ea898c6117a606d45fa5513aa26393c0e58d28aa2706c40dc8d90923f0aec48f54778096013412952398302176c91c52bb809a0abc0444ec78bb608aca4b4c15982a3b1a7f8c20907dd306695d8c1905a60b646144c199fe23062a20d441180239e40e48d36a88351dc0df94409f3b18ac3148f9caa0f197c5414a69943629a40c189c29d8f3b1c16a8c3c920f0f044834a43948617642ea8b0e948729242e88a42982700dc01a8031182547ee3fe884323f553ae2ed85d9160143de5208a4b0bae290a87ac6392a593bbe87b90f49cc33bbc3148e60a9c34d4c9aa81a4a95b057c0b38d8ca6df36940f18ca0a1eb43d458e51fb815a1bc4a9a490785761bc4483469f8cbe111c34f47678dea4dbc3b387c523f61e241c590d3071a)) (q (ReplayFast.packedGroup 6 0x52ea605cc0b2c1e2ee2920ccf31bb6078c7484bf78e1e4d5c3934961812a25825f7c10f0e292b4e5888a4b0bc62c1253fc81307960f3452f49c7938e29ae53f83cd078a29aa53fca7f07822b4a54ed4c717ee524a4f2c9e517de27941e283cb153936d6b068b2e940f2ffc0dc8df8938f281c9e389c6956b1dfc58849e980fe09da4efc7d515e90f264ef83c9138d204e53f8a07078e2ad23fbc78927890fb680583ec8003204c00087f71036000c920436d81fe4fe48db836c93c3380c0f88db48e9f1d143a783708a231d2428849c993d227841dd89c88943128405e562f942e1f744e554a5a94a2a841e28ac0ac5b1384474526d81fe49b2b13c78912250fd63bc83f4a5fb059c97e4fc3a3be1d2c7e15625a94a278ab11c389070e022252cc3cd14b127761e183c913b955962d98afc9f430b5472c497f9f4225fa34fc4e127951826304869e872f0b1cab24395872e0e52a91c4d5099e0222755c0852a451a7e755860f0c2e3a92151c2a30d3d0b06160802eac43188c30d8e8c9f43187c311861b1d3d182630496209d573e843148eaaac43186c3118ea6ac1b2c742d68a08ac17360c79b83391dad581e65a81fb1b6957ee07d952c93df38f46c181b118991b1e36389ee8b6f13540814325864a16daafbcd5f037a30a25e5cbd30a022f2a05cc0b913dd2bbe5778cb29b03360471d81b11895575ea1e8f9eab5f02ec26a84b29d5f2bd42d58b1c9c1f2bd40568a8097a72f4c6a08c0b0362380a6a8cd5117513076153829f05323aba5d4cc1d05ee0bec5d44c1d983a2eba6a8cc6b036232466a882f705f632426a8cc9905f2383a635cc6b1aa20be4637559995321c2c59b4bd3ab3234a40d58bd2ab3306f40d48bf4aaef1c3ca9b4a5b86720b5452d556f942a1fac50b5537a90e55ba4bcc0fb12f133de67b8447087633faa36cded28da393aa8bc1f503f6368aa6ad38305de0b1494c4f9f857e547c3898f9ea947528ca6a54c7a98e07940f18cf0a98f37640f48c8aa947528c0f281db1c75528e6d181df1bb1527669782f71a6d521e230845d0e4d520e1c383f089671bdc259546f88ca5022a1ec71301a647ca259c4b30e49441686586e7220a24fa1cac39501114fc617d95d68467009411953b38d7e467a16ec93f05ba56ba9b7c3e114953f360fb8caa9b7f3f347e94c7f9b7e31fa8f5c28904a547a6a638a0c990f47ac8f4936f03ce321a9a3cb4f16e207ac5a44b4f83ba07845a7531fa0ba1732964d2f727720892932c92b001620d27d2c84d109e20bc4079347027908b60ab822c96f33e945bd8b6303f22de2914c1152451498e2738fc6a4bf48fc1b852578382582a909ce812bd525de4bb8a409d031d0c7404dbb82ba36ea8f5c17f263d476e3e09486976703d45d9496f854225ba8cbc29724c516162f08584a20f1f248834ff982aa3fe2887c4e32b313aee1528ebaa1bf0f64b0646df82e2555a067c2b3019d125e36f8496a0f3195c9645065852e4fc220ac46b0829417e0ad95368cfb1c2433e403b81de00ea362c5d50d89033607a80cc8333066c0cc4fbb9bb238ec0f98f8698ff331c63f81f119253e967d281e103da2daa7d2cb9f03be2dc2653c82f1255005ea51801718fe07946534ed9a0b20a7c76c4d85aaee52725ddd33b177533ee023804119f5314e6c28e430362314a110c21b0a6a08827cfd2bb0611342e3e591ea97b32f640e58d0a9f231f2c1d5905f0ead2e9e5d381cb18d1369e5ec82d51b4d3e3660082d51cb512c638293830961174e50489f90ba6281260ec2f9183933de67b844119e9166e89f859a9d134f0cae54bbb977602f2740c74f0ea658b26efc2532576434a69fc77524c912162428f9f18c212047c84d35854a57ea498d43d1261313e4fe8a050bba27e2352c55b0d4a419a242c485189e11fc62c4485890612147c64d1ba47e520a5f1c15d024d09b61368e8897972f2c5f181af038a2fd25f1ce030372302a0e3ca092c0e27f20ddcbe31a3606ec69f81ad1a4d06ee0e381bb1a2d346e5f18ddf037e346a5f1cbe31a6a071c6bb4be39bbe3a040d48e329797318472781ab1d552ef67ec91b7210524c65e581c51b0921b64368931177a2f8c0e58d16977b06e40da8bbc9e7b00cc8874ee5a0520dc21a9c35304f13ab66398bb70362327a6c9c1b51b2536ce012824f0d750ece7ec91b70765311e6d98c4703c2079c6d14db39c0236cc0f98eaa9a7703ec8cb4acf8302060c5674d23a8563eca38ad3b30e293016adb85cc97df2b4c1de8ab48d931b4c12684ff0d9127fe4ff8ead2c42350a5a1cb43035606a45e24bcd979a348c5f78dfc979b30145f781ab179930166028d3a93ab0d344ea47df8fbe1d5a5d5c0ef01ea03a45d54bc397863a2a6efc1cd038e06d46fc4bbb8e0a0b9437247bb8f763eea498c93110da06bc0e28bba9b7b13f42564d93839607345f54d89836206d40d98c408d931b24a8b4ccb99963cf26bec3392bf525263c78948947328e42da8a390b56291a604ca3d18123a02695d2130da63e924a4c7e3129127b60d189ec98c7068c4364b53a4be15da575c0bf05d64cea436cb531bbd214e436885315d63c4a62bcd8918ae06c47224c479c9e076c6f641c78382071c0d78d1e97ef36cc0fd8cb29787311c0de8d7c88df13b4831400982b20022052c46f014928f651e962f1882) (ReplayFast.packedGroup 6 0x43bc99951a7ac46257280bd62307e13d6e4c6808892470f142da89229eaf405c21a4dcd9eb63d5c2908dcca33f24dc473893d0f7e13742d6944694d713740c485dd1d9229aa882c64d2209377e93b8df287470e8ca274145a56205126dac5ad156b13743bf85dd0846445c8c688ed121a1e646f948858dfa2ad20a2ca09028a415c0a288852ac205145888ddf110a4a8c6da817f163a13745408b2f079e3bbc8eb857f165a1ff43ad8941264d22165978ddf15021bbc4428b11028a2adc9338b1d1b6a467c49b88e72a7a2c126efd06f028922160a29057165e469c54083cd15ea2c440a28885163a17348e38ab7079e377cab051c7879a1d8c777917a910b2cbc54083cd1c1e2bd437687bf13be4a8c5828ab708ca564c49f88c310e2122c2008197110a42e454b488588ca0ae438694091f7a2ca412b8884a34f05147dac6f905863f641e88fb505e1412e234904b2a793f2e99e83f09f831d8c4a34ab5883a2ad27dad4d307dd2ad63ba941e9127509c1bb483b88e611c441d802e8cfb065c90591e28867108c33e4145828a2b521bac771295505160a2843306ea2cb455a8b111f6a2bac58e84dd23f2224c55b4fb5aa060512767c4c30bcd3b2618f875f0d85224e3e183bd063e1d7c361950515ea4a942e583dd15020aec1d388971106224c594841d1f82563c28946c38f861b0a535c18928690dd63b3814586ea0512493c38b0f72234ea3b949086eb29acad389e4828b2b54597964d028a2cb455a875b06e91d96389951f201250f4a6b933286eb404c58889a30f8610cc58283750ef2249cad38b2b1502193c384904d0dde0aec4848fb508ca11a457a964b16390dd65888b0520261f0c55b831f06ea2cac327904d12121fec492959309ba2bd458e9009215a1a1c1ef92b286eb2adca408375296a2ca434b8a8107be4ef43b24145828a2cba360c7990f363cca0cac20b07e105160a28b112b4e2a04360964d165a2a5c0a289271656193cad38a810dde1de4588875b0866234c5949163032a2bd2469c4e10d32234c48495851609249ead38a81162234cc360ceef234d0516b268b2d152e2c443ad8ab508662adc18f86c1124e05145954927863e1d6c327819515ea39348568b2902fe52dc5828899121a56120cad19116090516596875b028a0652360c7c315d62c746da94b709ba225c44d89270ffa1b0400a41458f264adc3878b2d156e268c3ad87430eea0514594864d1d921a5c3548089047633345409333160a548c7e54ec98e1e2adc59694a129de4b1454083df04b23b243cc8ece832b1e4c80989a3032a2bd458291910c9a41cc5944dc788da16fc38792b70f2606543a181452a46371a0cac7c909c242b42df91c7032a1d5ab26c43321f9592e270964aa09b41346f9827b0d2e27c486a473f8e8e1cfa9f0c70f0f261aa49f08451275d592e2df90ad072e471c0c8553584f641327e5d19115e93dce09081d49a671f2427095f291a71d8446987fb0cc23f2c3e84b43888e103224acb431a6502f606280bd06da3dcc24a86f7013212a274dc9311d35248e49191909b7b55dc39244339b7a10cc5a9d48716a5469e5978b1d1b6a137458e8ad515d6469cad550f58e264cca6efc9df1c1e50646204bed87720fba3d3c7a707e12f265f69535180206a45e44d339a662ff40d88df693d31c9c4bd82ef13d243d26dec38b08660fc25d4cc6b037a2ea2219c17908664cdcb0d872688670e2c21947a9a5721bdc6de443382f21ea4080933708ba1dac21993691bbd10ce3d4933708ba1dac219810102f2482c1c680888013039c0044ee785f60bf47734c299c3a30a40d88d5eac9330a40e58f2a8f531ea4b204fc99ede1e6c79847a9847605e47e493690e4e1ea42308dde9f9308ec21981792416358e3598726985b38a46b881b118752eee6168d630362387a219c20b08664cdc8718bbb0bf23f249784bbb886617e42df92f0886708444af843295d72c740c48ad4886759041078432894f129c57580c4894f129c5dd44338e4e1a9c35a962687fb10cc83383fcac8f275c9b65645a32a4aec4ba55e9804657a23d1c7a30e4d590e3e486cf0dae11b4a165641a90e10124f0cdf903e636b23d5c9e10f563a426cad60d1bf607fc6ca563b995207dc6fc5517a8ee497a96dc24b080d46e63b592a7065246e48414f9da3ea1672753c2b104a51d460198031178d1cfe39f87530ea2514a607c2b104e511f65e3847d181d3a8e7518cf11bb207bc71d4ea3aa2e327c0f88c8a9d3f3a8c74f4c8dac76376c0f88c8c8dff1bfc15f92da9d473e747514e9f9f3a3a9c3098e9e86a70acc1a9563f95121fac543563d8d621abc04454c78c52531ab1dc1f51bb558e604881f52aa92e965d280e701c62f9a5d2cc9301da2e92b1bd04706b932260218041191133f6023804119f927863d589e09bb733cc71e81ef1bb558d6289845723953eee7278ded03e23eea986cf831bd607c4725501ba2de406c986563388b64aeab18c0ed01ce2ebab07cf5105ae312aaded393004e4e12776cf0d19ce0be47764f95888e10ec7ca5493a926077cade54939c7a07a465047aba92644546d281ed1b391e963d587a50ead3a8e312860f1d4558360f981f91b5d531e3078e02a927077c0ed8ddaa78f07740ed8c8094ff584463a4813a10a471c01743c9902629fc1e453c58586))) (q (q (ReplayFast.packedGroup 6 0x412c57d8d7b2b261a5c6e3893ca09742b48b1817f166652dc85f90ca9af70f2c57d8d7b2b261fec0bf893f166e230c38794ef2095371e82788f30fd62b7c4d9901307961d8c2d986031be62cdc387908f0d421aac3548b3325561934373919115f62d4c6e3508f95be53bc1ef8f6d173216fc8c88afaa0e303542d9838d1fae1fac8388b252a9e1ff44a091dd20de58fa838c7eb0ec616cc7f381972c7e4c9c49f88c320972a1c85690b515f53f5e3f58b0a9e032b1c9728b02962b1a1c856820b21b92a7e38991572a1e501c9b38b14871b1dac3c4838b071a465454f4ec98b4e54f26fbc4692a7a4634476862525051fee3fd893a94e30f0415d80ad0de23f5a2bfd0571bee29f45438a710b4e15fa75cd40f16312c3e1e38ae915922c3c18f82bb254129661e28a589cef16c42d38af08d870a343618a71015a2b12361c4dd0d8539be99b85e68d870c7c0c486c2923f2bec55f8b2515be2a1c48f8df7aa62510a6facac10fd62afa6bdcafb16762b7cac9831f2b11357e0c48ec898c74d7c631457f89ba17440c4877f1d9215fa551cf011d720ce46af4a5d954602b452e4a9f871635ea260ca6f09822a7a537c3c7077a0f2c537491f863e247a146c28d14f9241e48387dd0796299a6e7c51f0a4a373a361c6c325c535eea3b92ab07e1358e39687fd074e25049d94bfd8b66169c5934bfba76e3e1a5f3cd6d186e072c7a24b13ac92357a542c0c32a820312532ca65150a07140d78be6950b386c0d58c2694cb37d473781b917f51caea18872b038a06bc5f4472b8e5637da3e0c7c11ad639dc0de8c348f83551c0e081c517891cae0dc8bfc891741c418842b79c7a06e4626428d815a2bc206ac14521860c440a28a650e561f048ec8b0d16321c4c2ee846909ba26ecaf782c9209653fc2168a8515122bf418480d50b4215f405686f1203223b415b84c311862ce439389d709160a34345840125312a16af7823d209610b44ae92f72312448c10b886c8f831cac5328311028a2c6454d87c10b562a123e0cb0d2a7a23b42ee846909ba1f048258a89057255cc59a8b13150b2a1457e4b138de240648ed84c32a891cae188872b23b20c443958a651626051258ad35f06ba4e0a589c5ad209635ec58a8aad14f2477449f9111118653fc57480ad28c2130c84b87270de61a5c9038b12962b412c2d6954f0ffa25046b18b1529fe423a58aca67162a2afa847d1dd2b2629d26bdd04b047a0b242d68aab160229dc26e91dd126e239c38994ff12ba2b9c1849135285e0d8c2e7817f043d358e11e8d628ff723243fd95928e570c440a28d7b0e552c563ad93268e57299418881450b5a1f0411e938b0e562ab45808a9314f211a437791dd057224fc8ed9573162a41cc589472b8b5a1f048478a8b1556299c234954f0dde23b43fe89410e55423e2d683cb0ec6423caa794b90ffa25048ee8a8514e9423e11e8a9114ee0ae454285ad23ba24dc473893f10e2230c37783cb15ce44d40568fbd0b9e518490d825704b2130c2008b070c8e192427f88149fd31bbc84d472ba64e1cac84d4a65862205145328fe9164d412e11e938a895f134437b84ae94cb29946dac311028a35ee11e91e494cb0c440a28a851fd22c3c55987bf15e216d43769593127e24344618b0308ca41bc53e80ad0912130c5328a95059241341488b2094cb29f458184650e1a0ae4532945b2a51358e164871312ba10b489e839b01a651ac6b14a85a4aa134411e85c522fa428ca4189d722e255da15bc5dd0f821c2415b490795820f1c544458388ce241c1e085828623051494783108b071cac2c14a6596062acc53e946f163d21ce3bf8ae715e229ac5544735909a21ca347c32106b113061de83c114c9005618f875b031216b41e284dd0efe3b248cf918b00290c460a290c3028a1cd434742b78846193c26e91170982412c47680c7056e2434a9a83108e6b257484f8713238e0e0c1c480730e63575c1ef468f8d1e2b84347814523c62c645868b27047a1cc41dc83bd24022b02398d25516761dfc11e8a6b2ac62b02347c14523c6482c3478ad115922b1c56f954b0b5a1d6ca9e87fd1282432ca5c8ad9158a13449468db515b51af617e91ec8d1f0f1434785ad03121af45498b01162e11a43ad91051626160c8c88d7b15d1160e39987310e6a1b0c2c146bd831216b41e2823d0d7a54f42ee88ed0ffa1cb448695ab211e45cc3bf875b14d652e493b84d1251a4a9494d8a85084637cc3cc918ca54b2af4a098df2a4ef2aa494d8a74a2e72a6454394b725360c7c55f508f878a16b4a9e87fd1282432cad58b3315061dfc5358abb1bbf0f6490046bd89ba06242d683c516161dfc3ad8ddf219643ac3e88b0714ee1af494d80151d922aaa6efc23d09ba06242d6893711ce15fca1785cf15ce1714a7b468fa3c644e4592875b16062c3c34785a10b6a2bc426887272146275c34b870f285645c45908401163e37cc37393090cc11a3e592875b078a1a3c86587d1163e1bb45788d7ba146134436b908e8d1f2c3c5928b03152a0af4386893f1af62c7c379890d126e377c57886ed08ca515c590870f0f261a848b9916f0d1d377e5878b0309a24a346ef8b209af7243432695851af62c84578870f2145482e92a8144a3c717a42dc91a7847a508c32286470ad613648d351c7847a520c1c1838907be) (ReplayFast.packedGroup 6 0x30fe24090d8987b24d42e6440b8972102a60ccf6f1d9a3d5460c950692070bdc48149138f2a244a60fd2fb093e026498f4c1582ce057c6ba4bc181ce03d4670476582be2f0209acf5f0eca04d2604c14f0435301e3e5949497ff1e541479448852f395472e82971cad2fe60de8d1097cb0bec8bf4bc182b2343a537ca6f17f12c8617282eb0dc92c562a2804f237d1c2682987550f2a053c384854c961f1cec3a0854695b703a425c92448aff31042bf8e32957b368c64f8e1b0012384255dd429157606e40da8bc495772fa40e58d1c947b010c82f4a079e2633c479a8dd900123bc20e7cc09147a073c5034ab1889210f47c9400180820002557c033006a34b2556c14f0445052ea11814f0f2a052a4d2c79f28f51fee02380410ff633e465c8cf5134a33fa555caab293a0bdc4958dae955736a44958d2e8033041c00c4a9f953e2f3c0d58d24953f06f40d48bf094df29bc5e081ab1a3129be0de81a917c929666dd93d5153d052eac6814a898313045378a58921339fc4848e30954f0204ad18430954b30547844a5d8f2a297254fce7502be058c69e4a8b92562f6c0de8daa94d70a741538ee294c70a9ca3d414b906646fc0a581a494c3010c0208c8094bb053c91d9052934338c461f81b11ae9263e0228041197924ee1c383892c2e242a47bc4df0f2a242c77288f70a2d247e3ca838711b226743698dee922f12dc9324909835630fa19bcbff1f42399a19ac3371a920cd46b2490385f632f247dce2f1ae606c461e447d88fa0b546a348f7a06e47acb0b48cb849236ca463c2b304e5230693a899c90e732a473c82fd1cbd1fee023804119a91e8622488068f1711242ae47658c22183473e4731a58220ca384c55b21f51ba627085148d873d9c2918dd08d273b8466246739c6a35e40d88c428b63143425e457f836235da25ec1712301122e6aa8c1f0362385221ac2590dd60b7a1bcc1b11b1500fe01f8379251e05121bcd2b106f200fca81914f0ee2482482b8aad161e29e21bcc03f06f210d42eb87670afe12f42d88ab109ba1d9c3b8914f24122a9c2458a62897b00fc2bf83790ee2540c82b914f24121b0c3888ecf007e1dc4904914f06f210d42bf86f52a06415c36190db0e8e1f14388947d218e154c339869327ee1ba425e8adb154a29c453046e994ba2abc2118c508d87299c5508ab314e22aa22bfd2b10afd1a4e38885e68ce700fc388876706f2180c7378b528aff00fc82b803f06f210d42d887670ee2453c904891f0ee248248a7857f0cae1bd43e2870f28fa52ac2d091cd0772180c2fc87670bae154c3bf875f0ce613143618c5d2a3a31622bfc7712412453c3b3891f0ee248243b386730afe42d445f88e7118e3b2449d8b208ce71bd48e683b9229e21cc56245b1aa0600fa294cc07039634f2245c4c5203110d69588aab06f210d401f848b20ae1dfc26e85a70af22b1c78083bd1abd122e3b38b0a886b00fca818b02871b362c75281bd18b50de60a2848b007d04d67b086271d0500fe958803f155a00fc56080d5007e04d46fa80d5155616cc1bc94a5162a2accaa787fd1282432c93c8aba86f3175c2d9898f157a1e0421187091bee499c559413581aa00fc6fa8aab0f7e03548098aa908ca1bb43de813520de2a7c37c8aa11516269c38682bd157a193c48b893a826b16cc5338907216a22fc46188c7127e24ec8658abd15761a9c09a403f81aa0e3401f8eb8867f0fc41f582390e6104d63798775281619cc8b792c50d2500fe3fd838d01aa2c3409a803f06f22bf42d8833e86f32cec01f8697026a52943bf8b0d15c229ac593837916721a648b18b3486f31c3ca99433f96761e6c570831f294a175c2a9875f098a0de4b1f82bb216a230445f88c311063f8c47d833f074e06a431643798d2e2b8418f94a50ebe1be4a77870f167224ec34c88cb166a220ca548672807f04d4a528b3b0efe2c345708a6b164e03543018553202600fc2d8862315fa42b434391631342082c59a8ccd2c7e40245a98a9b2c4239b417d8cb0807f04d4a528b3b0efe2c345708a6b164e0c7c06a855306f210d457e86f708da14a41ef963f007e2ce421185bf1eae3d6201fc9bb007e1a843558b3525563332294cb3b0aa62b8418f94a50efe2c345358b27086a2bf48099009153614a459c8df3121242b47df959e8a5326ec387803f0d564ccc955952307120fc221acae1294a2c342eb89bb2026180c3c58b390d421aac3548b3525561934374843515360fbc3b283de886b119426287c30e1a0af4a6092f5117e23dc7ef81ab0c590de6a528b0d06f214a41ef94ef0e4e1c3c2678b39086a108c2df8f988a5316fc7b643799676154c586860315fa13143c58b390e1e53bc1ef8f632a3a3da209acb0d01aa358c5fe8b3b0aa6175c3bf8b271d9223ac46b8529026a240c3af8ab5231a2ce421083790f421a5c3c993ae86f30de49614d639fce065c6b1869712f651c26b1c0d5161a358c8568afc9ac758fc3c590b516722304479920720e62cd23fdc3cb01aa16cc1c690711fae175c3f58adf063e1fec59281891ac6553a3fdc0d50fd62b7c8098dc7153235ec34b87fb15f642b434391632012082c5998ccd2c7d1fee3f590130c06564c3fd893f166e230c3b290b52c7d35ee38987eb15be547ca99963f057635ea6e3c7eb15be0c7c1e585b3057a)) (q (ReplayFast.packedGroup 6 0x342110c03f051e021c11083e72332128c0688221050600fc2f6808704760f9c108817b034e17dc2608c2d0916521c808830712061b22141c03f010e08ec8c4801d0d75088604380d102f6128c0d3803f099e24bc4368b3f07be13f43e987c504422f2481387bb290636c41af801314de2f3414c82f71f2e21f443282830cf254da267c4a3034e00fc283850107be073a1cdc4df12764832068c03f0bda021c267803f051e128c2a58b3f10da24bc0d3803f010e0f7c3e287d329c60e6c3ca85ed0be617dc26f851712161d5c49d83f901a248fa2a5c03f051e021c8c48023003a00ac01f84df0a961dc43e288d9130a26722a5c1a72181128e2a584a301fa021c0d393770036521cb1146bb8ac6588a2a5c087094600fc2f684cf8be617dc1c3819509be242a251c1a725ee0e6e604803e834f133c0d382170416021c805803f0bda17cc1cc839b0ece2be425144cf9faa152c0438389070e00fc14781a7042e082c80585ed0be617dc8ab84cf0b9a068c57791130cee16de17d86c8899f16dca7094f9099e23da2a5c03f010e069c10b85f3051e512c215c01d070e1e548ab8fed0e1e53e499980ff2c45069e043838b034d086e4658292834f00fc043821b02ee17b41f3823b08560e1c10885f30bee137c35d82f32792245c01f84df051e17b42f985f7010e588c808804f223a242c7f586c9034e35442a5848a8d7700fc26f8087043605dc2f683e7047610ac1c385f30bee1aec48bc563032a242a35dc03f09be17b4043823b042205dc1478795029e17cc2fb851d03b2588c808804f25f243b4183890b229e1b240d3854b0d76307c9ba90fa8d77013c1f386bb12063c1c4cb46bb87ce3d347a58ff71ae233746e580f5087a245a2a5cd2f13c910ae1c385ed0be617dc8c484df205200a401193550a96158c49d890b2ba210ac74c8e9d0d760bca10dc03f010e0e2c1c383891642086c1ee83ee8437053c10d94e30bda17cc54f87052a46425c99991c518852c8601f8087071240a42a59189005200ac26f814f04360e1c2f685f30bee2c8442c890b00261a149994b21807e021c8c48023029e086c37c872721aa4f6a251c33d0b5e4c442e684990946040c8574a9f8b9a318a531cc371c4e06c46b649e98e4e3a1c392467d8f2a497a32cc79d0ab914de3cc8a628a5b2a7ca3145078f8a141c28092d519a912c62b0864882fb2d046064087810e05f410383f0867f2f0c31586131d210656027823b0472401495584510e4d05f619f803f032a25741f8823b010e403c1f583d32a06453c696817d09be2c841578998867f34f46aa8453007e14b429b804f032a021c1f883eb25561964a6984b10f9219f41ef833f0df226344f484ed086127a637c852d09fe13f470382530cb634644f444b1810e34f46aa803f07d6114c2588d628e130894ac5963f14bd1b2660b8a9689630fc41f5804f25561be41e8898d09611966027845325561bdc4c6843122821c240138659180e1f2c1d583d11f224ddc3644d55807e06543ca932a9a7b0654043803f1a1e34b626f95089a1f403c1f84195832a021a0bec17d0ac653822b3c5670a8d32a685184d118871c3c47b4be98aca44ca47bcd4917d11c2634384b18eba10c21e4c3c92c7e0f1c6fa4087810e0dd4258803f07e2021c1f5823d047608e43e984df0e1223dc59092bb2c6657b2590c7272a5a136c22b920c91ef08e46aa4709933200fa258d14f010f0fc411c803f11ee0fac0438211164212c49af87091ac52d5e26d87268e13355437c8fd9049e2d5c82987090e8641cc82344b187d6358c37b8049047608e47ec8b57238a12c412790530e86343a5abd0d516ae425a590c3f1010e083412942259daa3c4c16a8c4a810f00fc590808704492c8601f83f10472355447b823d047634b40ec8c4303462c82621cd3d009a0fac47b803f07e208ec11c8c4306ba358c258c6f705de12c4b19897a96af117c19f4b2199522aea043c3f1041e00fc69e898507d623dc11e823b1a5a08e40ec8c411ac60b9c6af81a3017e3554989802501322d5c590870f16c20a4c393808709b5357e01f83eb1abe358e14783de9abf00fc1f882391a7a3554107804d11ee49243ca94669aab04cc08890529a931b4488d4d3d807e34f4112c14f044934f61f8820f04a531ee17684c12c7e3b2c78548f7807e0a3c47b4c1795321fac54d4bd7984a370c7908efd1e3602ac60b4ba3974602a416a955518f52e8e5d1963917ad31266248f1105aa3b4a47bc3f1047a00fc11d8d2d0b9a1bdc47b814f0f2a29743a78253044a4caca43833f204534be1de8df491ef0fc411e803f047634b42e684df0fc2084410788f707d614cc9cb84fd07be0ffc92495169a5b4a7482e8d1d93ae536c38b48f7807e0fc411e823b04721f842f9820f20a61d0c47b4be98e4e1be4259935705dd2f165e281b7039234725e2cbc503662fa2127c24f291934663458b609a1f58dc15594f9255533fe8598f5099f339dc7574cf589be146266ac5332c552e2661d81cb1ae12dfe6c881c918c12d6e15293f096af2d5c5c48b5b1afa2dfa65ecb0f23912e860e281c1174105f62b3817c99732ea46524cb181fe4e7a55ecabd1c4932a66c094331d5a0a94b1c9555011a2fca62ccf2f1c4a06dc61a4c43ac7a4592620d157236e433a391c0f10e452ffe32b870f17fd) (q (ReplayFast.packedGroup 6 0x167438b93830bfe1e541a8411f8df20f2418c82230f9221b459f87bb125e16242c3940707ba1b245e482f714de01341b1835f06ca093c08f8757284e1c3c83982e329de429428494d487930c6411180192016164c2c582330a960f9c00c94e501f2040495c915b1a92257ca5d8c0f07921a4c419861f18f520ce364936f15a91a4e5c48f508a97088c2c5831907de1f242c98693201619dc8898019046656442a586c905ee0bec1c38389230a2bbc65c804d284e1c3c999952310661f5451f483387c21f54562467d8f321e7479c431986321c4411185f100320fc48458405239e19f43e488330b120fac86390db235621f439d95a526423aac39085c309321adc1ef82e3102920ce00c883302e24db4ad289d69207037caa080dc90fb1c4494485e707bd1d9639389530e4919f611183190be200641f8900f0b16422c202858f21b5129e93a927a892713848e5431980320fc4111867d0632124c1f5449f87960f145154493892603f43e4905524a6473c4eb913b18824f04253870f122617fa249d08b09264f0424f92d88633088ca8183188cdb1e740b390f28a0f5554b1c808d17e10c6633e801907e2141c33680870632130443e88fb0eca03e4ad989a111ef1e74aec47658982122c47d80f5010e0a943a888cb0eca010460a89a108922f9461647658982232c460857f091623ec07a8087054a1d4400c908b080a14d427e876514c230b45f29639088638aa465cc6d175a06c464b48c19b262f1c0dc8d1e90fb19f41f88223003256948568eaa9067422c9a584e1215a472a18cc66d1c0a4ccc00c83f10cda381437c91d50cfa141c11195a500de05e481e858705e652ec70286f929de0c6496d85168cdb19f400c83f12116473c28382230f920f7c7fd88330b12161c2a5887d05c61c3c2ff88c10e4e1adc9ab866d0a2e14d448948c18032422c8e790e1122521f600c86f905de3524ad290ad0df20bbc7558d48906717fc9e0926313ae1f8e75595a48cfb088c1f8867d0032141c940811b01fa56cca6993bb2116473c88389610eba4cca3ebc6f72911187eb1f861f154919f61f5867d0d26088a3bec7250ebb1c9c38786b68cfb088c00c83f10a0e19f42c586f92116473c9998d490e4e1c3c17793570bfe1adc3368cf48cfb0fc4ae780192116473c87082230b1650fc28385ff0cfa1c3c2188b23239119f600c95a500de422c8e790e10f923fec37c943f27b219f2381ce9b126234e40e58c028d77116c2894693aa060f7a250c4a127f1196e62193328bef275c07f96428a971be4389950f0142447a295ce191ab5141e68780190bfe0fc40b88133004600ac98e806d2b4a088c27087c913ae44ec9b6850d11b1133e152829f1d79128e8568a848843043c940429d853a28ca0d6c9092bfe070c0d68bf087631e6c7118c5f03563aa21bbd12106ed0e6e2fd89cd0bf90cfe1e383bd14d90c6617994e905e10a760c48a44852f0fbc123c0fd29c9088e00c824704450a0e3c687e32291091e4e685fa844700642fe4117ac32020c77240d382a200a408b929481431bfc9624087978a2eea01fc41711b10066050823b010e05dc00c80d3007d064e1d88193005d0696481869281a7053c3ca838709be4cac9278546814302841ba80d282971f5c38193dd26750286050803f010e0064069817b02960fbc1e987d3070e2ab4009814f2b1a087ca1187c509be46bc2b194e10eba0694a2e88c0834f453c5ab414b87de0f7497b8aac81a7034c01f85650141034e050803f0ac200fc0a7803f010e02840bd8019034e034c26f8795051e0e1c2a6821f07de004c80583df0e4e4cccabb910f1d0d034e0d380a10032021c01f850102963fc4111828f070e0f7c7fd817b070e004c7f883b902fe13f402485632c46034c3ca932b084213fc26f87e12b5e4ccc39386f9187a1b5438395770d061a5ca2c865b208e0c74364824728022b54a5b8899121a1df45954247867e091c17b82830c2e18ac77a42839cc6184c7324247848e185cafb42479cd6184c7384223807e02840d38087009203dc35d414b8032087a092c12502ba05946c741259d5205846a140a1807e00640a580a101360492110cd83037a3a420d3c0190445052e00c9455007d04960a78795051e52c409240a1807e0064050412590662c52068cccb2bfa34dc7458e8d052e05843d040a1851e3024a58814a80330064147803e80330064068820b034e1d9c8604019807e0a0c2b1808702f603442f9838729c20384036900b034e20cc607820b04422efc10a82170bda17dc9cb8bd50a56153c3ae851d03b20fbc08183b907be130c3e287710dea2ffc48f94ab011602842d084fd219e4a14a138019183a04945d4831910f221f467b880502ae05746324125983a021c068900b177e085410b8bd5041605fc0d3803f0bda17dc2e7851d03b23a54123829d073605540928da714bd0e6e635887918d10a7631688f9107e07440aa81251b4e299a123d17f215620d45554019977e3c6400c8247199205746864247977e091c0de8a8b1856308c60d8835053a5792123cd611a8a353c1238d58803334c414b8dab02aa0062141c0870946069c1ef803f0bee17cc2f680d110661bd43e2900b09be0e6c3b8828312162ffc55344a3a5660342141c4df241a453c2ad890a844350641f7914f07bd034601f82210aca) (ReplayFast.packedGroup 6 0x187c02f8425007e0f3c3bc914b034250fc2c880a9068e05c408783c707f64f2a054c1a1084a1ba202fc61f00be08442ff405f8d2a187c1f3803f07b614ac1dc85ff0b0e0d3c38485f9215a14042d08121047608e41078227245e142c01f8779102a05140ec83330b9e3ae4b1f805f0e4e257c36480a90c4a3b4412990a503a23c7c2918dc083a30c4c17140a98d9200fc1998c4904a6429495d843901520c4c77e82a11d6902a660980a9184a02b45eb40a9991207645d98ba32ab60f4a02fcc130986536c26d9609087211443648bd503a215542a980a90702017c75d831305463b021c0cbd518260b8c1c080ab1846148c5ed4381a6323bec151cf0305463ac2171cba305f6148c5d840a985c602a4b1880ab18410b8e82c8ed91d763c0a054cc130cee20144468811070230bc77c8ebf015202b499141d197aa18b447c883f03ae074491980ab05c61b7475d83131df91b765eb86dd07a50b8e6e98dd71da63ccc7c2815905c51c2611d87090bf11c5e2368d1c8e1342b468e936c8b0f17e430f86950bfe1c2411d823907ce161cb20820f007e1de428b83510e4e116c95d82528e13187c01f85f92c821de437446dd96362e8a36dd28d0ec91a5630f820b0bfd1a4e2a0853d1fa119de3fd90ab0aa23e547c584411f1d0fee37986f707f64b84393466b807e1de428c461faac600fa2fbc9ab07e117061a583f08a971fac56f437998b60de4724452b87b200fa215c44326310f1e3e381a1299216443ef4199a04e443201fc03f033210aa092c3c7145d00fe0cc803f2422152c092819900324faa092c125033200fc1e8852a8a9717040cc803f244200640cc854b0b82066401f9221003204940cc85c1007e4be47d785fc8b8300fc2e081992421170601f83d10332049400c854b0a5516c63a58e808a9717f493185fe8a57030c1e4c2cf20c10666092803f003241bc95894192772509437b808100fe01b44eb87250e4e17fc2fe870f0d6e1e542c581990cd612a2092c3c90ea6049401f86dd21050f2695883c8876b35241da4507889243e21e4c3c9024a10ae843803e87a7141c66b43c9803200fc09283d32116473c1f392af217241841e490e11a910f4e01f83d3085600641f885fd024a17fc295850d299514ae3dd90b91792006411186c905ee29bc8308363237a379a251cd49210510ae092803f003221b497782231bce0fc48c483310823420c1d8c2c923790eb63ce83b0852f224c1b840a38146164c0cf4125824a00fc3e5873e824b006414b812485c70aa4208412580320b8c09283ad007d0fb61e583cd14310f2612992c305250eb61f581772b4a35248354319a586244a171c12507da17d2092c019024a0a5e2c5839a824b049400c908b201e0a5c86d878d0e761d242028514852f04949e18019073600fc216812507ce0f4c1e885910032473c845900f007e0eac3e582970e1e17fc171858f0a26145481b87750a921adc870872685c7573c81387752a6d0a5e2c98019201e00fc1d583ad180e0a5c2c782230de6401c14b900f0032473c13c82e30d920c644ef87d52ac90c66384831907921894b1f8edd18b60b5479343c9960a383c0658bb68633340417d8f2485c700648e7908b21c20dc214bc019239e422c01f93392b9e4b0c3b24223949629443f58a52824b049480583f0824b0064092839a83bf047c88981e903f62f6454e41258b1600fc1d68125200e1f5c38881de824b162c09290db0be22d4c2c741258b1600fc270801903be04941f8872704461ba4289858f0eea116c2ad93410e1e1a541b1854a84470fc439382b516a614c44c091851f4e54da092d113007e0f4c09241df8b16444c1e993e9024b10b433b86c905f6047e5778ba1174d03461e481df2a8636b205bc6f90e2250b407f9332812f0624519403f80320c6408f8297023e0c6400c8247007e402c11190ad2312008c05f80ff0102128c17380970a1a142c8e193330e4e1c3c9a04097823e0c6400c8247007e402c11190ad2312008c05f80ff2c8d00fe958803f08560b8c111403f84461f2418c811f085600642d880970b0e1be41c4838707de425c393933305ce0f7489d92ff0e1e17fc09280d1010201b405b93410eea00fc88640d18f2a14743938019200a152402583632bc2352c364852b106603442e08e170352355a2e0cc91035231aa092c4fd09fe289a04bc389070e03fc97d80250036025c0499353116e433c21c845d08a2115c9f09427197e0b4400c83ef05ce0f746a586c9024a14ae2e085f7007218a429545f7992231ac17b82fb035232922e0ce610b823c443148e688b83324463582f9035232aa092cb2d106604943cc8f111d1a29ac6bf815d25d1049678b8e93024a307497445b18db617dc9e0459d9b36078c64b454b8a9217fa215d2b107de006408f92810446162c2c9831908564ee4a1283df01023524393919b0a9510ae2ff92530855077e0f281df1b350f2673c8dcb03b638a21bbc3870f1e0dda08fd2b1023d0d46856851708ae136a08fc3c90632088c3e48019023e422ca7283e7020203e44eb8d490e4e44ec4af94bb0b3a0d449b685b10f2a17fa2cecfeb0a9741e49a04351898230b424585b71195047e1e48223023e0b8e2e090c0823f0f2418c82230f92006408f918909c200ac00e802305c614341c38ffb11b217fa171c7c90db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404c372452d8306424a244d2b721dd11e69a38b6286af030c26c84d7202d05f61c7839121dd030e2e280c2825f272c8ee89e281874ac4061812f2aa205f432485b90bda173c50b88151bbe12220bed551025e030c32485b90b42160450b412f825e030c0be83570c9216e42e7873308f111ee809923688f327f450b89f5140a28543ad917b0e525584b174357a02604bc28484f7254d05f60be8648832720cc4df417d825e142c2dc80c30b9e064c0bf817d07de0ee41ab417d879e05f21abc893142d064e809854882fb063c8dd847b06ae064c39882b102f9105e03e80d881874ac4061864887db06242c1412587da049451043ed80320fb20bec41704e9030e0be80c30d4612542e785b9019f377c51f8a531492529451887a51f81030e2fb812f0d46404c23c84950c0616e42858601019e030c0628027010201fc20f86db0daa0fbc40e83de819f24bc5e6852d07be112406746dd947e294c5248a510eb61e944a346a3a02612542a4c12f0b72152223cc50b08f243022fbd0130b1612548a5812f0a93142427b92370c01125630185ed01a905f60be8648875b009c01684711f5105f6097874b03b2452c2dc850b09ee14242a486dd02fa1be499986d50db21c3c393935705de4d7c80981d90bed05f6b00901303b220741ef891f125d033e199852d07060c841ac8495019e0eb42af82a902f915260ec87bd0a921a8a3a5c12f0dba1cce80984f70a1248da394d33317ee3b6a36ec5b90d4707643004549a0261e1c898833d13561a8c2a446c1822a4684954815088f30e4c3dc91df07263f0c3a583d9019e0d6216dd45f2a7904be958812e83330f34498412f8b7219240cc90fd05b617b450b85cf025e2054244877926660f6488694f127b904be2e7906f13ea27e450a875b140a272c4c0812f13b642e48ec817f0fba251a097ca0d13961c3415c8479025e278a16dc199142e16840cc90fd05b616062e7857d942a27d450289fd13f227ac3ad917b07862ad4a8c4489937e28544fa8a0513d6272c0c5875b0786251a16dc5a1033243f42e7913920de28544fa8a0513fa27e44e5875b08ce44d48bd87dd11da2ad48ec8a110e524a34ab98a0c854727744e183bf1381066630185810331064e96081928333231446585a10c9217940cc8bed0b9e44e45208a5314a2292451f875b08d21bb43e88947127e24dc0bf87a511ce15f439990b91452426c114d06f14450666324822907720a8c99982ed0daa1c3c39383f3033241bca524199a0260d340cc42a38bca44e448382db161a2bf45938a8908ca1bc4151921711da476448a8a9b28ca2ce216dd0130ef2137c91b88d88453179411486f92666425c36c82db09121b045938a9b054623c48628fb120de2b82360c5e50b9e1d6c3e890cb0dda2bdc5788a8f0eea0a8c0c1872d1f6244344788ac50242211447786dc891324dc4738fe305462a5433d906d15a10b6e2e78b2516762bec15181831f821bb43fe8abf12824a6c36042298bca44e449d88f9161a2bf45938a89136a26e423286f10546060c05688ed11e244444618871108a12240ea81d3024208a488687790eea2b0459a8259240e55cc06682da91f3173c3ad895312b21bb423287d1127e24dc4a0911110e2239c7f18843054629f44b08a95212e1c9c3798697163e481c55991d911f1258615c957328b654aa4accaf114ea40fc151495396062b9c0c18946927717942e78b25150e2cec57d82a30306251c05688f10eb221147b9910c92630f1450d491fa0264d7c2fbc5f71bcd245e58c85df164d2426190837291f323641518ad115e20a34a2282bb03aa0e9c7de8121063a095c1c1835891b30f3492846c18fa2432c3ad8b328cfb19f43608f8491971ef44628787230655643b584df068a4c42462c6490b7218021d1c1890745160683b80d48547173c0c190930b02119c573412f825e0f3c15195608f4b060ca9f4345a02605cc1a287a4912727d45028fc113c521f630180d4907f29fca1b483393fa177c5024815942e27d450289e313d65894a228fc08afb29242be8a3e849f093c149480595320f8456f47fb9e9a12e466e47df93c207840f38d9a8e131eac3848d95222a36723eac1ed1b291eee3dd87d503f207b41008c8e8fab1eeca498e0303ea32d23ddc7bb0faa3f346fd47d583c207ac64c47bba9263a42110c22118991ed63a187b48eaf440cb22475382fe32321dbcf9d076d096e0ab825a8e8f2764a3546cb87821b2a39fc0f927fd1c260f0960c8dbb0f449e246d3ab9a529a12dc1e504b51b2e46291fa8d2b11544ac4677887e463a32bc02d2b4518b6a3b8d1a8b2317748c645878ed654ea006c2a1001914ae22190d707a711fc26643c785ce549a1c0c07300da136a1a8c6030bda0c421a1c115250106663bc8199221a0d0c5134313a90e15da171d02b04fa094c3c9949e85470684935902e83a3268c4dd87eb136502a61c1827c80bf017c32b86d301520744107816b2116473cad2876483a302a402f8747007e0f9c81540a980be1b4c365872107e24984392405f8c3e017c3a286d50d9a00fc392810120aa4efa02fc61f007e0f9c02f879507ea14f4815405f8c3e017c054820f1ffe00fa054c61f00be431c84591cf015207440b895a50e221d920e8c03f0bf6473c212908b218e1de438890db0eca1d2408083508153) (ReplayFast.packedGroup 6 0xe02027d2b101aa268c4a7806f00e201b4039838512ae08ac2fc8991009e01244cb84db09890e164a7801901aa0e14a1145f99212508c4a792b101aa247c2fc861e923f11b448480d50b7e253c00c8fe1070b0e1430f4909a562265c4a7801f01aa268c2d9896d00de01b400e801b009201c4039819d10de255c236822b0bb6247c4b880cb196a162c65940d592da4ac4037806d009e007400d804900e201cc06a86f709a2265c4c9819d10de255c89585bb08da266ca44891f275625c43d680cb0e1e26bc211890919d5264e4a7835128450356301801f0f9a253c4c983510f0203524c9d2b10092253c4b6886f00de01c4036807312ae007c4c885b5009616e454e498983ce32aa4b6c94f0092012c4b68019043a0e141a8861e92db2d7c4b3d2b100de01b4038807312ad25560a28a4a85c71c442a4401f803e415c95889ba803f1a3400f876712da0b8c4b3838517110b8e00f87671312253c171818112a90b8e346801f0ece253c171895592aa2c6400c42e392da007400d81d9033a0b8a00fc68d129e007400d8af9131225b400f899285c70134024804b1655007e57c8ba112ce1a344a7801f009600641ec82e297431a3457c896d17120e0ca3b4993809206744aa818107c2264c0658c989713253c00d82d113120f0400e83df003206744aa818107c238a257cc94f003a006c8fc8019033a4ac44a7801900de01b4038807312ae253c00c806f00da0124025928f0486187c64345f995f217e21c2c78907092d8e027804924dd24260278049009632140f28cac8bbb177426e8526870b013402583848afb1c4c2be4385870a2422262c4c5195d1e062b08780929f4ac44a74b5f8092012c6f34b5d8b1e472428985430eea156a2f0c5e1164d2d5e3aa874d01520e0c4c2835896a73bdc7c34b4f8e2220ca587d31b28a51a0615e8680957f4ac455f41998c6206623c8c545161e137c3c891a2968307e40f98dca94e3490caa48b5e943f29c450f4b3f87c22a3a59cc0f926390f5e464896101b10e061c083d6966b46bc2e94b2189be1e54a2941dd9ba2076c74141c3990e24ec0ee41bf9c0638d40df81c31a522fd449d8b209657324463f4b21a4a6321a3edc05f0fb50fb62d583ec94974ac45254b19872655aa3b6c76d28a2477c3de898486930d243994b15835e4dc2577c73b0a212ba6224816710052b7e4df8a050bc227e20c6c08f0372063237fc2f31c0a475437f4ac188be4aea55ac4df2c6902c60e5921f01612ace24e94d2955b043c104809b1d12067a555c58b021e539a08dc2430b76067c0d0811b23812a9e15a90048acf110c9b04147828e1e542b349779b0a25da552c7130d712a7e120823f01112a2e26c93328f070f9c83540c38186192a333c6670d0e4a1a2c4c6d70b121e0a0f0c4c103c12a262e38644950b44a44bc4a7f8f7e3fa2537c6310c5e0d5a535c7b100be56da530c75b0b6a4c9a44ac779228a46c23c0c04b226d1a063c0868087530af41f08fef112a0ea252fd55d00311a8635090e7258a4e92517d2b115d128ae216909722862312423c3c50e5a0aecad583a70ffa211a513c31f0576560a4edd20512763ffa492c03f0fcd1b162d286c4919346f44f080de90171e1c3b584df28a51af61f089ea8d7343bc39246818846193c3e184dd08d22494340880b11921af435c49c9a562276a28dce4d0a3634fa374cbef0dd10b8e1c182e2892b0bec152887887ab475c00c435180320d441ea84948e7b207c7e942c593fa1dfc50a42c18e7a1d3428a42a3858a0b0201cd4bf0071078615189c883bb07746a08c6903ee345a0eec1e118ea077469441e183d60784633400b81d212dc00547d58b8e158406746dd8bc22c2a351d44513d61e94568457d9a920c2a067c0cf0fce066631785c6819f1f542e38639144216842dc85c509fe13f4278856b0e4e1a8c3e693cd0afa033c0cc86dc8fab171c31c862f144216842dc85c509fe13f4278856b0e4e1f54351d06f23ca1a8c83d83f12b421e4c9a047d583421f549af87ba8fab06849e68bcb0af91eae3a1836e8e131eac3ea87088b23108c2c84a218ada171a1b9d31506e5286e87a88152286455a50cd1f90031278604f854893bb25744ee9096816f1c4405b94ae93bf1d9c50f49dd89b2135cb1144878e4a130c24349c3a0e628422e3c5c706ad025e0c180968d8737346e786c288671e04219448989ce135c3ca92a90a8e10c40a3848893830a94878837e88f311e45a78b7a937b0e3c1f849b98306062451a49b79c961e747134693a0261a4a4dad013196102de80980b6894f404c25349b3a0263ff225ed013097917be80985ee817b404c05e49aba02646e21cbd013072d0db6809836c87eb404c1fa499da02653224c2d013242526068098d0a92f3404c9b24113a026044a010d01300412586809914c92b3404cad64953a02651a249dd01327a1125e80984969267404c4d5481da0262072498d013136d247e809955e922b404c4bc4907a02649f247cd0132bd523be8098b5c91b3404c91848cba0265162462d0132121230e80994ca9127404c9ec4833a026401a40ad013280d1eb680990148e97404c9f64733a0264fd2398d01326891b9680987ac8db7404c4de46a3a026483a207d013081d19268098e728bef404c92d424da02609322c1d0131265160680990388a93)) (q (ReplayFast.packedGroup 6 0x207c02e8b5511f22e3403188a7116220b448088b316d205949b4490180a204249388127168a00640da80fd2b6618ec5ca48f9967a194c327850309e6241c5c382a9117b0a045c0836906d6514a40fc05d16aa014459e864d10c621ac4128857115222f40318b8d0a0613f42798b95120e2e1c0068b7d02862e640b2936916d204249f141658ca2193c28e8539171e1104214414388b24d3494582b3005a092c20a94032659019614c8b8280c705bc328864d081a58744b48439088e2e445c78b990c7e040429c83a308090176031805d170e05bc59e829b00c9018e977816f167a194c327806310c20a04032cb8106d617ba031c05d06662e1c0288ea080bb2cf402e4051967a01445ba815d02ca058c0ab8b5517262e1c5ac805d86c20d9c47c40578a0a2e32028c0630ca6193c3268051172605840ad816716aa2d645c3836317020a04431885725de0ccc1a6881e80a3015c02880630ca61944327806516b205540ac8b55170e01740a18b810502218c42b890116d2042c3f98091011e2e9e5a5925316892406329864d201e24045d3414380ca2d640ac8b8702aa2d540a98b3d028501760328b5902b22e1c0aa8b5502a62cf402e8b8102870d942f7405d83b205645c3805700a2018c0a986530ca2193c326828110c621944348857103620dc02e8b4b01f208441048b9716d2042c3f981430116023c2928b45171e4ddc92782d1056241945be405d90ae05645c3815516aa018c329864d00ba02440468b69168a403c8018ba78666207e12f8b7c80bb076402e93351715019602e80630ca6193c03281d9040e08345b48b8b169602445d38b810502207c99a4ba782a62cf41b1836b170e057c2f78b5480cb015c02880630ca619443278ba7169601940828115021a2da45aa809102be1fcc5c3886306c622ee1408b8080cb01940318153167a194c328864f255a45ac816851d171e10a445d886905022ec25d3c06500c6054c59e86510c9e03e45d492ad22d640b428e8b8f085222ec4348ba717632e041b18369170e23e40af8b549753008c06c4ba78ca6193c1404ba39b0634a40f88d149743360c68881fd18dd2e267a98dcb03fa33720e6d4f50382073473c4417882e04ca5b1cb631712079c0f58bdd24a6320a5c4d24124a631325b1ce911b5e30040fe925319552d7e1a783ea965734440d88bdc8ac7158c0fb81f31905158e64c81fd1b39153615293f28a8f137c2a3854d0ac610c258cc93b11f2151a57cc09f0b3d28269588a0892a747641e789532b36481498a89708f0b1e14353897495e7158448f4aa58bc627f229dc53b0f122bca54fc1cb015d15b62b680c2951b4ac44fe4a898c7a171a537cb0b0fd62c32510ca3104b2288a3aec4d12aa21d7485149dd93d60064351401180224c024ecd5b123b926fe12991a106dd25b64b695209377060c8d947db8fb646ba4d7d2b1151926ae08f82012245268e0d98e82933f1d0c39d837093370aac753499786421de4a0a897906ce40724c9cb6104a52646a77845f2665262e3ca83f492e30e0ca6182530f2a50524b6c019038d1dde34d83f08d7300f4387877700fe1ae201ec70f09ae00f24b3c5f90e4d255e6a4881312f5254e1e7889507064814a0a92c2929f1e3ca614945a56227d249cc15721d20502494c7f70f121f2c86e816b125208ec87e85650ed625e2494c92907161e243ab4345a56226fa0ccc787067a137c3b59131068a16ba00dc01b0331247e00d8a888187006c061490980362a7a44ac01b112922de00d8aa49127006c53747d580361f52437c01b13b90a8e00d82a282fb006c0be448980361222423c01b14411ae600d86b88b8f006c2e340cf8036033a1abc01b06ad0eb600d83ac9027006caf8478180364aaa3bbc01b1eb51d1e00d89aa8d8f006cb1e43b780360eda359c01b102502e600d80b8872b006c1ca469b8036588a346c01b0d8d17e600d874689d7006c4ec44e980365212262c01b2bc10b3600d82cc882b006c9c643ff803622da1eac01b2bb50e8e00d86b28737006c49c4385803649321c0c01b2495064600d819086db006c8fb432780360c9a1aac01b21dd0a0e00d932883a3006c9c8418f803647d2096c01b215d035600d84e8814b006c864408980363eaa039c01b210901c600d8fa880df006c812402f803600ba036c01b0111013e00d898a809b01347c186271efd0136308958680970f3c00d871106461de437b87c700961f843c689530506479c2758893033d012e00d871121461bdc390872508be438c3e387e721b6431c910894525821d2434d889327d2012c9a08415059a00bc0c7839a8097006c22f83230dee40741aa82b326ae548c35b877707fe04b4134802f06da224c16780a48093239c7f183a2803f0624423401d9b4a32840fd8dda80370354aa8804b00da01bc0e8868d256201c403989711336255c00d899701962d8c6f089ae80374ac402781d10d1a25c406a804d009218c442980d5009e18dc318806d129e01bc958801f003a006c03880730b6a16b44c8899f2b0242b43eb819d0e524eaa025c1d101aa013c958801f129e007400d80490096259c1c085e50c62067c4cf85ad1d450e063c080d483a3035411e804e81ab013c06a83e728ed035600f92b10f9a07444a7806f00da013c1ea8242809f25b495880d50bf20e14437804f0b16) (ReplayFast.packedGroup 6 0x10c32981070fe23fe4199801901722da445488dd00a24e245a580e502ee2e1c5c182a501ce01a2072c0b916d2534c23b938916961004328864d2aae180c0728b930c6a18fc5cb8b9101d2102a072d5570c0600145ac80510a9e15642908b970c62144a05ccb55036202445d3403b914e20bc01b800516b2010c02886530ca200ec082810f0fe204345b4403b806e05c4457885d116204cc0728b9302462da405c8b450076229c40b81d904122d2c5c58fd305f62e0a01dc037000a2d6402180510ca249740848b910ad6242414a803a81730ccc329864d01fa4eeca6982d104c22df41358267249e02e2091c8a7105e00145ac804300a2194c328810b0fe20436048808f16962d1492981d90275039601b80e5172a05c445488cf1162229c099810d172e018c08486030c6e2e4423f880d1705043645488dd000a2d6402885210c1e1562031c00516b2010c329865100c5039645888a7000a2d6402186530ca24af40728521172e18c40848063841608445b48b4b0216018a084c00516b2010c028931d01c22e0c03482a5053e2e1c1a68b7c81cb22a446e88a7105e01442ac86030c1e2e5c0728625172103960b8800516b24b1cad28b6903b2042c35640778a3a45ba032c0472c29018e04887f080a701442ac4047837a06a40e08b4516d24f7c5ca404591be1562006c50516a900160068b8100ca2e0c02380e50562194c327800d17020a04430884d00c62d540198053171a2e2c0228005172601449fd8b9108ae438403b8b7501fe03ec5a28b4b03d20ab2072c6530c9e00345c0828110c6215c0298b8d008e05b40028b930c9a2df483282d101ca11242268b9117320ad45c193a305aa2d12072c6530c9e00345c082810c9a011c031886b122221a45aa803300a62e340b68045000a2e4c028880301c213145cc87990d39018e0298b8d008e0d9c1b08b3d0e65014e0028b93088a00345c086530c9e018c457886900ca0a02023c00d170200145c986530c9e2e1c14d828110c622a402380e51719011e5c3800d17020a6c329864f0502218c4128005172621ac4888047173204345aa920310ae050c5be81090cde4d340168025008a1934029862d1415014e9a6802d265a19bc01480250566014c94580330ca61944326801902461fcc0958b691d2e42b40c38185159504ae0ce819f11b21eb43879356821319bc9a6802d265a092c014802500a2193c326812902562ae4084801916d2067c38788328287194c326833904bd04360028b93170e194c327800d17020a6c140886b1222011c5cc8b3d021a05a40a18b8d0266116c13e8349056619bc3c4938e8287194c327800d17020a0443188a9000a2e4c072c6510c9a506a006c00517262cf4328864f0c9a0d8c1b4836b170e00340b48733171a111420688af114e22a447a88b3109e011c5cc81432636514c26f84f912f21a545ca81d9171e10a428f8b9727424c9410c8b7516d22d2c07289ac82870d8c0068169021a09f4099400d86c62e1c1b58369000a2e4c5aa920302862224487800d171a011c5cc951b12de2df2023c64f0c9a1e7c154844d0d390036002836306d20dac9018143116a2d540198b8717262cf432986510c9e19342008445081a22bc45388b110ba20b40068b7d04923e8c1ae92cb21321dd4a29910d09c201cc34a808b171e011c21487f10a3e04245cb8b69042a06820a1cb55170e2e4c59e86510c9a209442b88a9001a2df41ae877528a6050ca0d8b8c828713843ba8b871726107427b866f172a4b4c5cc87b70f3e01aa031c6510c9a103202ec63b2b65001e0788b82800b01745aa8b3d0ca6193c0318b75000a140c27e84f3120e2e545c39203171607041fe882b06722df4003828111f22e04a8d8b98800f07044318861104a21345bb8b6926722e5c0f68230800b018c5ba805d16aa2cf4329864f0c9a2e34002814306c6241c0038b8109fe2e540e080650502218c41288a917c625a4082916b171d050e5c680050286018c5ba805d16aa2e1c1fe84cf0e761d0c3ba84ff172a07041b7835d2c262df2267cb8d000a0ff402e8b3d0ca6193c28c88bd02de0144328864d10c62184454888712d25874206837f171e2e4422387970a7218e4b0d8b9887fb2cf414d82a905422e045cc8b7d06d20dac5874005823214bc8f88007170e00140b2c2a517050016297811923e2001c0a1801909e21d243aa874100c62dd402e8b5500660144328864d02ca103445488b1105a2ddc5f18b69000a084c40080e516950596223843b17322e3c1fe868b06dd001e0a1801903b2018c5ba805d16aa194c328864f0c9a0d8c5c58b8100ca0a044318865104a22a440d8b7717c610345b4800700c2084c99a8b4a8287018c5ba805d16aa014459e86530ca2193c32683330ef2480c1b18907170213c45ca81c10256208c4148861115a0a04033840c80c701745aa816f00a22cf4031877922f2480c190881d266e0d8c1b38907132e4da45c88b81049a13c41068b69008a01945c68b95169604240da844301d24c0a031c05d16aa014459e86530c9a05945cc8b83103e22c40318b8d0a0613cc0a1890716fa133c5c3833904be216c806481f82ca2e6402e8b55167a1934416885f12022da49b4852f103e2e342818143120e2df40068b86903f0454103916b171e4da428e86510c9e018c21d915082cb))) (q (q (ReplayFast.packedGroup 6 0x3cc029808b011e2d1407b806300d2188498b4069800e01a45c64063800e02c45c6405380762dd40028b5903b6042c0038b8d0086014432986510fe6213c0298b4501ee024c03180b1835e01a69be8b9480c700ec5ba800516b2076c5c880f30459014e0d590308077001c5c68003172611645c8800516b2010c02886530ca205e401d8b690216014c5a28031011e1fc44118069169603e4036806324e22d52034c00516b2042c0f7807680c71944329800516b200ec5b4810b00a62d140188043011e1fcc4318b9101de001c5c6800317261164028807f052a200405c844b1731014e0018b93000e2e340068007171a000c5c984fd172a116420a80fd000a2d6401d8b6902162e4402180510ca6194401981b5024e0044411882d011602444518b4b008a14740298b970c0e14942bd8b8f08ee156c06086a504d9014e0038b8d08b2105407e863500c6209c2ff8ff501ad01160028b590086014432981b5021600cc328801101222d2c045922b03b24de201dc003172605e40038b8d08b200145ac850516aa01145a28415277600ec28e85612aae076486f8019245501160018b93000e2e3427e8b95000a2d642828b55020e05e422c8b9100860144329864f01de072c05881271696208c07c8f7510c201b417a829504fe4c0c5c0844b2c662e6201dc0031726001c5c6850516aa00cc22c8b91000a2d640218051082a4e2414a8b4b01d245bc5c7843d272a0432001cb91000e2e340028b590a9e01145ba800300d2014c083813916aa142c01d8b9480a7153c0228b75000601a45c88449000a2d6402186530ca2048c0708b69027a2d2c074862500a6236c47087f11172032404684c9168a11dca69413d808a2dd400180e102534f0c5b440e1800a2d640f88b8a807718640b8844900a200ec2ac406983b2001c5c6800516b200cc01a803116aa2df45a2850b01fa494c5a581ef16d2403c08794d3012a23f4287838104ca1aca001c04516ea2e440038b8d02522d54285804516ea2e440948b5502e211240038b8d000a2d640288b3d172a186409e800302162da480784fb0076156428e8523171e57cc833403b8c3211240038b8d000a2d6446d88e1116622e401d8b8f089e01a41419617168a038424184cc80d323940028b590086014414a806901ea2e0a09ecb91172a1864224800516b2048c880407781d2001c5c6800516b2010c02886530ca21fcc0958831096e04f403b8b8e8253001c5c6800516b202bc094412b8ca6194440c412982522e5c0028b59020e00cc2248007171a010c3298651125620c441c87f311ca022c0298619172a4dfc5a2808d011e2d2c9f78b68825300145ac8107089214843069100808b00145ac80e50089048e0038b8d000a02bc5ac40459722189c0798449000e2e340028b59008a02be28e852322de2e3a022c051008900ee328864f0a4610a2003c6510c9a001c01d941b172500ee00386510c9a10340918b9108ba04a45ba8179020201b414a803b16aa111c21d80af17322e3c431881326b6215c5c3814316f904a60918b9102520196002806516b104a601d8b5502462e440238005260a2d62091c0070ca21934b0e403b800e1944326803b16862e6201dc0070ca21934206846102ea194c326806700c2110c21d8b91171e2e0c01d8b75015e0404431806d26b6215c5be825f04ba0ccc16882d525ce2d1201dc00516b200ec032c1db03c6079c5b48b4b27d22e5a01dc17508c200ec5a595b901f62e1c05c8cc110c21cd45cb403b82ea2e0c230800516b200ec1ea92bb170e00245c0403b8ca6193c07f8b4500762e0417c873d04fd00ee07f8b45000a2d64028868b10b20ba4016851d1a320bd46df8140800f00dc0028b59115e229c4548869102e213c01d8b75000e10e40338061088a110c223843b17262e445cc8b8f170601945aa80b901f603fc5a58b4503c63f4c17a82f91702044e42c802d1a3101960028b590086194c328810700ca1fc40ec81e301164e4c5a540b98ca6193c0ba92bb1175001e01d8b75000e048c5aa8037116202e45c9800516b2010c0288b3d00d22e0c1528299054e0a7c5c38b8117322df498d836502250436328864f0219048e01d8b750212229c4178005260e2d62086c4b7084d04260028b5901cb07945c540b980762dd4458882d000a2d64028854f01722d54083812917c6378c199804703822d1400c8b91172a494c31385c71696078c52540b9800a2d6401b88b100762dd40218051017205cc5c3800702ca01a205cc8a700762dd405c8b691152237420080e5168a042404a854f2bbe4f2c03992bf267d042604a810f0a9e2dd40028b5900a24bec2e38b910c4e1564084852103b2252c5cb40e5914e00ec5ba80b916d2153c455881111522374427800516b201440728b950b8e04345cb81e70c220422086c03b0a9e171c0028b5900a22dd445380b916d222a446e8aab1696078c31481098ab214744aa40e581d6153c20085a10c3a07149a893cb045e022c0ec9000817320bc0028b5900a2076c085813a807722bc434803b015f193c2228443088e10ec5c98b9117322e3c0bc810115824d6c5c0919716f900ee458882d114e00dc0028b590086194c328803b16aa041c0578ff90fe20ccc00c80b916d203945a2808d27862d2a072c03b116220b40028b5916aa02bc3288037114e) (ReplayFast.packedGroup 6 0x8340b582430c060a9404183790f3a059c1bf8887111a224444f887f11ca023462b86372a26166c03b9445011502367cb878b05ea147448e408b83f20f8a041c86d00b203e4032943307ce2aec6c0806900c208340b582430c7e18d42cd80770d460ca42514077a2d2464c48e4069854a0194436810b02b22c6c0f89119066620dc00c8881111e2464450837f0f3a0de4ad986030c7e315c07a831b0fda0f8c16887cd073901962bf8d89036e2f42030cd1303622f7a02cc0651a4e2fcc0e4857f10da03e41f394331576360403080591ca2118435d405990da2fcc69381c90afe50cc1f38abb00b2368c0af80ed0f3643cc17a873e80c3057c15280ed00da0184704896f05aa43c2030c2ab0566384472882f70f3643ca02ccd2710da2fcc0e4857f07ce2aec0af9433054a360403280f90086041c03b83391c120164a8981ff26d64c1c728883505664fcc21c806c80b3349c4368bf3039215fc1f38abb02be50cc076806900622dbc02c863518ae01841bc40779a4e21b45f981c90afe0f9c55d815f28660a941be8889104a3fe2034c0651a4e2fcc0e4857f10da03e412183e703b20064106943315760ccc69a8da280cb349c5f9886d02a605ac0bb8da31576010c0838065027e20d4034854d286501a6034886d02f20de4041808516de112421f8e4518a6065448a4069847e21b2032c86d02f20de40b58da3010a147429085231c9e5084629406380464de2030c2a515d21e748a9405b97be309c5f98c4b163630d202cc2110c6e015e8458914801710f400540558036051430540538c7a5692028c2e110ce4122023d3d725c10116334959c807715cc1ca832500d900460978a16801b083449d40078c924e92002c4df16b9000e0038b8d000600ec5aa80471726048c02a805300ca2dd402c8b95000a2d14559804516d1001601d8b5500b22e54001805500a601945ba810100ae00145ac8107001a010c02886530ca2072c008808b011a03645a5405980060154029806516ea04040038b8d08ae4e7202ac0471726048c0028b5900762d54083800d0006001c5c680430ca6194402c86ad10621fcc02a808b26ba2d1202cc057000600145ac806516ea18dc5cb81fd03e6016c5a54055808e00145ac803b16aa000c412805480af011c5c98123000a2d6401d8b55020e00340018007171a010c329865103b21ab441888250fe6022c029935d168a015654f8a891729014e0028b5900762d5408380471726048c35688310ca2194c0028b5900762d54083800d00861fcc4128007171a000c22b9375168a2a7c0468b95169612649e9404780aa00ec5aa800300c22dd40238053168a03ac02c8057171e00145ac80510c0618cc1178b97109a1494653405580762d54001806116ea011c02a8b4b000e2e34afd8499172a188c504406180aa2d2c02b8b8f00a62d140038b8d0006115c0028b5900a22cf431f92f12786245424c8b6904222e540c68b9680b301545a58007171a000c22b8b3d03b2019448a863f16e901563288653000a2d6401d8b55020e00340218053168a02343f98831260e000c0028b59001a00ec5aa810700a62d1402b8b8f00aa2e5c31981d900ca56d45ba405581c612ec02a405780a62d140028b5900762d54083800d0006001c5c680430ca619441fc9349172e4d8c28e8057169602340fe87e880af01640038b8d07f2014c5a2800326922e5c9b1851d09fa2e540028b5901f6091423b805703b207cc02dcf1d16d101660298b4501da2e0a02bc03b16aa072c0028b5900a224ac7d288311e46203c5ba937302510156021808d03fa04aa029c007171a000c22b849d25b2014c0038b8d000603fc24e800516b218cc5cb8525048a2e3a029c03b16aa000c0028b5900a618fc5ba8065008e48aa029c003000e4dd45c6403b800e2e342828b930246000c0038b8d000a2d642858b9500a62d1401d8b7500ca187407581c5127100ee0038b8d0a162e540298b4500762da4091800308ae0144329864f0c9a04040b8900f258e01b41998b97052a181402a8b7d04be215442f886111ca15642268b992c66465c5c04055852a048c006800516b2010c02882b305622e645c38b8301da269201dc123001a001c5c6800308ae00145ac8043167a194c328810b0076023c5ba87f310621ab40ec81f303de2e5c5a586371229014e0038b8d0a162e54091800d0006115c0028b590086194c328864d093a49b45b4810b00762dd40b895c905064d749178b7d052a022c16887f88077187458a80612bb900360018007171a00145ac8033006a00c402c805b00aa2d545be8b452b922dd403285051726142c5ca861d015e28f2001c007171a000c5c9803b0066003201dcb9100762dd4079800516b201a45a2807700a62e5c30a805716aa041c0de903480a701dc0348b4500c6014c01d8b7500062e4c10b80930c5e2e540e283448127018c029821700ee00ec5ba8b910c56292a03bc03b02122dd2034c03b16ea00145ac80e5172200ec5ba8053000e2e3403180f72b7e2e543108003172614145aa800516b2041c079930a80c7015c5aa806900c62e52034c0031726001c27e8b8c80c700145ac810700762dd45a581e3172203cc310930a80af000c5c9800700ad014e01d8b75172200145ac8b690216076c0298b4b012201da029c03b16ea00145ac8b691722)) (q (ReplayFast.packedGroup 6 0x6720b1c12b0ef24a7c0b1412b8f7a4ff4494838b0f121d9c0ca83eb07be48640959472810724a43b38083216e06340ba83de81070e2c0418785033d020e30186f9134e058c1c5808307e1067e4948163033b0e2c3b3897282c70c840b193151209020e37c838b030e272400c8082832b1ef4a8f90dd09d2286a0c6c38b05ea1be44d3818721ba13ac0418927290e1e02041d62702d61e240698243010603f412780ae830f0e2c3c486b512e906167748f0905f233820bad24713a60bd435381750726234a0bac3930ef21ef43c4832102c62a141b9416d9de63c5417c8cf282d305947bf860f1ef5059631286131f05058e3c4876c82af1f1c4ed40b78f8e02da0a9c44307a5051eaa88ca88287073467f414182ce1962086c4d5021904fe8ce899c827b003475640e18eea0382092c0190249007e2d6801e82770eec51341398032127a095c1750bdd03fe07f84a08253137c0a341278c722a22091c2f31831045e3c7811681ab0354369410d81fa1ea2084c5710ae601b2083d3872311041637b84a881ef4ac4079c223003203aeab78a0881cb152c57040e3946253b455040e18d8e106c7e740db94661d9c51a40bda36e02f2034c0691ea5033657790da81931d043a687550e92137c4ac83708183130491780a081730cd479640af8e761eaa050c8c10afd027ea528673040207e464b409797122e840e48c4d175e07f45ee408d853a025c0c08acc80ef0cfc55f40699e9e3d346b88f4b1e9205841fb92cc80b7016c6e88e3503e23d4a02dcb411c5207fc6cd40598e8637c2021cb6f0f961f243e386a2801b0034929800d25ee010c1ec801880870034021822724a6480400c4043801a4d7c0218e0124a6084400c8e4f20d2459caae823d1ddd010e00692f7246a4d7c021925300320cccaae8383277e3ffc188874907d2180c7e382111dde3d147c38f2b163637b2021c00d24a60064106920080272b3c034400d80b600347008059002600640e7834b1c4a058c1a78e0905420d1c5f980eb066607645b7837d111a222c42882350c06010c727821900be368c05082630aa2392427a85050bee38fc2238e508087180c7008b6f0b9e184430a821f1c9239140b4853b1309003604f8013003201640b880f9011a5584108805b1c9e2dbc00680430fce02ba021cda300860ccc5f9803102b202e429285211c86392403b924f0a0a391414a8e3f01de10aa05ccda303b2028204fc01300320164046956100b62dbc0068da303b2147404f80a1015f2fcc71283e707260d3470d8e3305e61f6416b963f138d02861998159028220dc447900d1c35027e108800d01f246b438c878d01b6009c2a3408d847a004a042c5610f21004e02d805900260214046809d813a4254916408da6f2004a042c0f902e24c745b7893b1b462fcc0188e1b01da02140468e49011f02c4393408d80622dbc49d8da301f205c498e8e1b01da021472286030086056c04692bb2c66115471f8e4309020fdc204408d9c8a386c72880cd05ea48b2042c603008618dc31f8ac11c9e3924728815b0a4214da009c05b00b2073c009834b1c4a0d3c70483331c022dbc49d8da317e6386c16a825b1c75004e02d8bf31c0203ac02c80310026009c011809f013a46240998e25010a05d4724808d011e2dbc49d8da302ae010c48180a11c8a189c3d086770a3a10bc72140a180862dbc48a86030cee390c9c284310a3a1a4434188070a92111424d8e3e811f016402d801300464624712808d026605d47248085013e2fcc7008b6f1276368c0ab8a6512060bd418294a30142382416a87230c06189c48a8e44802701640098416811b0a9470d401380b6380402c8b6f12764e4c72280131c92189c32594a31495004e02d8013272639140158bf31c02073c5b78059130a14cc2828e3f088612049b18e43273622a4467862b101a386a009c059020a016c5f98e0101d62dbc49d8da302ae010c0188e4f188e02340ba85051c7e185c52585610c8e56f40098e43052a10ec2929174811b311c7278e011c9218443228a4a80ef114480d939880df42a42ab405b80b2016c62581ab1d1e05c4037801900c604ca037c05b00b22e7462581ab1d1e00346ec81b71ea20d2c79a8159069e3b541508333021601bc0ec808e80df01645ce8c4b03563a3c0068dd9036e3d441a58f3502b20d3c76a82a10666042c032807707b20df4112888714d220bc0c0813a80b7016c02c81cf00de0064046872b23120444011838b015e420c16480de815f00648c4811100524bbc1bb86a314d6024e8a189d6811b016ca6840838f0e44ba037c05900b617040e7405b810608449ac80830422083400c8333011a558411e805901f2024c307805b07ce0e3c037948718b606dc7b2405b80321de40b8805b186a316477f834f07b23b0c16a8f410a0a030479d8f470cea541a049c1d912aa1f84575405b82e200643bc833303b2016c1f5834f07b20cec0498dc51b7203b416a80af02ce37a428280b9018302c412940b98cea197c54140b188c24aea057c019066643c41be409382160564047d30f223102366308ded036e3dac1f38f2b16363d12041c05900ca01dc35180f923fa037203bc0f9263a44fc3d840699372291a032c0f902e2558409980230662487406b4061a0524a4202cc86d00b203e4032943307ce2aec6c0806900c2) (q (ReplayFast.packedGroup 6 0x7469398ae6830b2a6c0658b0c82cb3cfc0e58d6682970bec18b411b8ac607fc10081f918ed02963ca923b06e1027e3438492812f327c0fe8da2812b059c0af8d8a808f00641f38055008e4eec07e94d32aae025408d8097013e1314a7d409f8e0a55fcab8957d034202941d7409780aa0064023955709a2534a023c055201e006404b95a500a6134440983550bf2061c23782b1008e030204bc0d30e4e025c02a900f007e090400d84c50181025e00c8727056a275c4ab809f219e093c02a900f233a0f9c3f3838b20d606840e881e1029611840368909269e0c3c07986c91fc213fc3ca89071196025c1af81a482970064127895707ce41ac1c58055034207440f0943f013e1f9c39390cf029627a455388590dee0fec12086c91dda06940c287fb1fb60594571414b803201540d081d107ce1b042a286c3029507461f38feb0dea16f40b194e48297006402a81a10fce275c8938eb91621044631b95a4813f4f0c02a40639922385a02ac01900aa091c1f380630e4e53ec1aa922f05620bb2031c01900aa091c4ab80fd07ce0ecc15a881303a21b1c2628aa70506275c95886a901ee018ca66809e80c7006402a824701fa0f9c7e280630caa02fa07bc0fd276208bc012922f04ee0bb204fc01925da224c0349253219e086c0d289af1452060471a8201192d018e1f387c500aa3f14917814b017d01561c3801900aa0d54ad24055a5620f9c12c80630716257c8cc80550d9200fc07b805b25de0d8c6a8848a80ab00641f3838704b24ac48cc872713ae018c4af824f210e180c1208909033a131455394870d5209e404f918925de04443d88029284e0a5c3ca8aef00aa4f3402d86c31dda289204fc019014230b46a38893013e2884526425987ce421c1278251a3320782127c3e71c0a53bc409933280c70f9c843801901f2090c0318251049e4cc40f04251803248b2031c3e7070e03e4036801904860d54a4392b10e4e35240ce8aa7297609e40318631245a4de484a802306c604cc02d85450d86351c5268a1d04b228b2031c3e7003202840319188849f0afc17886cd0dfd09366ae8d5305f231ca125c2b303a10916a1b961118ca079c41f423582025752118c6f7095908bea1590a0845b1f1c17141bf9476036c50f8a448353076423c81bf038606a44d142158036187a026c04d1d1a571c74840b381da0bec43d80b2821338ec5ad8c9e818304240608215045a17f47ae90fb09c2160c335422d842a03040848f5d21f6144c11685f10b061092116c7c7042a04240608f5d21f608b436d85fa845b00fc2d785fa842b3d743f2851302f2042406095a52116473c20a84ab042a275c7f0897713da544c2428b1318c22dfc6c88f6b0342461c1f383cf07a22f9c1398a5b1dbd030628981791eba43ec31f80c10e4e090405883e706dd030611685130ad618fc2b08635021208547ae90fb13ae35247f095e70c7e0ed431a81790fca090403686350c7e4f34a8980c12666428c91740c1a85603049ee82b30e4d08b6289856b21f605e431f824100da50ec3934109842a00643bc8cf510fa144c87d8f5d00321de467a817904760c4c4ca943b0211085628987730ee24a3c00c8cf50ece1092105c4eb0322136426b804e833f2ebc5ee81e3180106462e3864a819f053c949801880971e54828403b819e191a010c04b215a11b427080111306067c504914f007606443eb84d500424eb40cb83ef07be26f41c04021802228243e4914f00421a1c2ff81992add064624e93bb12fd00ee3438011229e28244c180210a0a00ecab785af0bfd00ee4c190ad0a0a1a1c8a7841908260084008846d09c21f249d68197042e06441cb820b09aa00ec128824d0f4e03aa01dc9c91412085401d956e842b07841ef88730c463392105d0ad0022138423693ad27521f5c9dc872724b20c3a0cfc04b13061064008819f215a522c9dc807f0eb9067e27087c90f661bf428d4021a9ba1a1c85686f713061c445a78413059a1e3c010404ba5622812008c5cb0b8a16fc50480111406012c3f58a00809716fc00890e314090046025819f0022082c8ec81751391082e2e28a090b9655ba025c19f00960046105819f0b8a28242e585a12562004449b88e70fd6285410a89fd25c605fc3a34215a56216842e28a09033e082c0d789cb0fba172c00887eb142a24f444187630f96202c18e832f110a28343fa825908020d0409093108417172c50b820b21c6284a105c5cb142e067c2e28a090b7e168410a820b0bf64272105c5cb04150856117908113f5067e2e28a090b9616840cf8a17042a2a341168a13045f1dfc2a989f70b22431c507422d8b96067c8718a16843355cc4e442158b96067c105c9cd142d076e85d889d23dd067e2e28a090b96067c958956e833f438c0ed85650f0e067c2e585a125ba272c4a69279141a432c16e91df035d076e2e585a1151a438c96e89f92a7a1ff44a09279219628320cfc9eb033e438c4f3419f8b8a067a0e6c2bb078617540c5872d0d8a0e9c3fe872f128243aa0e4c0d3157d06de2758846835f4ac44f1419f8fd628220cec23f04821b1c3934195a51218020c6c2bb02761ffc21a41878c6e00fa0b1c08100fe04043be412b865a00ba069d0fd02c604ac04190e307161e240ca86f9031a269c4e48019030e159454b857501a6589a0cac1631252) (ReplayFast.packedGroup 6 0x36a0bac767063e29541d3889b0ffa210c0ba8fad0d9629120bac76714f6168c4ef414583420234ae281bf0456380c9178bf5015a2a1a079c767251e2cb43b8920915da2b0c53983c1057647e42d38abf00320c7c51d81db08d22b92067c23d096102a63b38061a5622852025c04b09d20cf2025c7e1047a0764025955d01e5012e8cc83e70096159427487b8809701843c0804b04220f9c0128239047600d4a7c891280c3012c2f9823d015228243f083e7004a08e4067956f0ee2137c4cc80610512242c070d0372219033e3f0804b047a17cc9cb853307ce009411c823b2aba0a3c4cc899f0e9e266c142858101621c9c978914f0d1a0f7a025c23d07ce009411c823b019e29744cc804b0162114c0d340cf87ce00945f4823d015228243f0956e81530f9c0674035860e086cb044025829e083401a8307041e00940a280751392006419080e1047a24144a781c7015105160ba814482930d6c1f38358828b08f41078207028a08ec1374145847a051401a820f0e821d543a4890506de530c1f380190fce4224ab740e1847a0924070814902eb083c3f3414982ea0512070c249029208f40a2820d006a0c1c0128207041e08e400c9561129e530c20187490f26094412e953904d20e7c0d2834f07b20382134cc911c1a0bf4649425d8032095c1d6859f08c611cc236802f281a09a412e8a2f14f22cc45648b010de2536445f90b484bb175c5988b0716122b1c5858ae714ee1bac38586990f860af4975951084a32a4c2eb8a908493083401a8307004a083c03a89c900320e0c5af8035041a0c1c107802500ea272400c8403129e08f490281c787b61b2201ac1c707ce0094106820f047a07640a787e7028a00d400c825d25de09244e48251151a55e413ac27505f62a8a13accdb18ea0ce465d425187ce4b141ae931507ba1da40794249806a071c1b4820d040e08e411d921d22ae0f7ca80821b9582257a01ac239047600d436686d52c022b043904035843608ec11e81c707ce053c01a83d907b605141078025041a09243f38eb90bae29ba124c36b07ea1f9c1b48c172ade08941ac8b5709f213841248bfd05f63caa124cd070c363422112c24905564c5483982748437071c1f3836b041a4b3c10d822507ea1c4c1238072844b1b54a7940bd9076167a012c0bd00320e0c01283ea82eb55e454640bd841e1f9c1078025047a0fac05e838b141246bcab740bd804a02f44e4820d041e08f40ba81c786c60faa05ec3eb041a0d8c1834025841a083c11e83e7004a006497780bd044a0c1c0e389c8844b0064958825d07ba4b1459a960a838f02f411e802500324ac4106820f235e05d60ba81c705f2174c67941c78ba63c520bac5d31de502f610787e7047a00940ec80d301e50096012823b047a083c10384e1049d009610787e7047a053c0a283db07ce0834103820f03b200940e38cf31c7a3c5479b8091054a55bc0ba8878804b0f9c11d8025006b1e243ab8402804b08f40a783d9040e0ccc1f3820d041e08ec0ec8277173e33cc71e8f151e6e01040738091054a21e417a82f91de608949bb80bd004e0094387843716c20a4c98a8f791f12209c76b84411f0600d49a14225840e083c11e82b704a2089213bc23d029e3bba128c019028a1f9c1288eef13dd09461ed83d90ef214041a7954d2b7658fc624860f283a3c52112c01907b2081c107823d1b023e1c0a79359069e05143f3822520890386183814500be00648fc823b04de09449bb824f004a038460b8bfd16a503861e380e122ed09be1278eee84a3256c4f785b71851093e38b859e83c3531434741779b6a00620a9c5ad0a59038613780e100d904468a180fb118a0372083c391071e01b207bd02f07d643941c883ff12f50336080931c80eb3b9c66182f7199d01a612083e702ee0e0c1c3869b019a01d44ab8355290e1c9c83584c5200a03dc034825107ce3fdc7a98f4f1e9a3d2c7a48fdb01ea2292034c0c5020e3f140f0806881ef01d41c3817706aa09043939005098a1a6ca43864107ce255c835819d019a0e0cab6824f25ae4bb4012806926f63f14a6640cd870e0e0c11e834504820f9c0bb807512ae0d54835815329fa1c4c86790950bce45b41b181e100b501d60bb823d02221c9c15a8241200a13144ab863500ea006c1f380f7019a574c0a9909506c62c8c8d140cd82ee08f40888727003609042628635019a180207bc177047a04443938241098a275c31a801b01ed054e1a289c920d61af207bc69f0f6101d600d827702ee08f40888635048203dc03a81530e4e3dec5cd82b5098a40147bb851315de24ec8f08dd50a4627ea13bc3e722b5054e1a28727098a08bc4f9848308fe31149298c4119d2272406589f681ef054c03ac01b1e2605dc11e811104820f9c4ab8727033a0ad4262822f01ee583c03a94bb138903de4eb822f018a569c07b415387ce006c0bb823d022209dc12086030f9e3fdc07a8727056a13148028f491e96159ca3a815284ef3d343e78f7c84e70e8c393426d8baa26ec41e91a884cf137c23d42658b721f242b085e5252e13b4042800512621224321404782ee011a131d5150eb9098631b87268297039c152814a84bf097c3ce87991871097e619879b18bd097600c81ae84b711249d385e32211096625c84b519d5091e16589610e960c3210dc32b0515))))) (q (q (q (ReplayFast.packedGroup 6 0x224c2f685e5015e18dc04a92291e3a047a057c0770a6a224c32580770a6a224c29e85150a261de4023824102d60984b1980ae812b025443640a38bd61794581400b80ee002c29a88930bda179405180770a6a224c28984010a7a14543bc87590eea17b400592530a7e02cc67d85e5245217ac28e86030c6e05ac07e804701b6060c13c8a4d0e4e1b9c34b96330cc215f44798a29127a09340d987d081b7392464f8d271c8a389470d816701d200cc15287a0816701dc2f285ed001648a429a853d0bd6224c2d685ab016609e428a80c1211a0b043bc804700ee03f41138bbd07d60f7c57e8b0d15c210642c280db153502ce03b85e50bda002c29a88930147030c04ac513093a09f2005c0770a7e14d42a0853d0bca224c2f6851d0c06002c381886d0bea06848c38981012a1f0452c80a30b5a02cc29481c1038a2f3a051c51d071a1e7421f855d11c6223c8d2837f13fe0a8415284071d6d0256005853500ee030c44985ed0bca144c13e845709a61a6a005c0770a6a224c00580470ef24722005c077012a18dc29f85351126147455d800b03062aec30180a30b5a02cc69281cb17e102ce3ce855711c624643f740a3801a315c67d83792866349c5d28ab10f3a0942005c077012a18dc29f85351126147430182790b5a315c09e8c5306f2002c55888e10281025603b85ed02d618dc29f85350a7a224c2f2851d034204549e18693014611ec0238241125241bc05792c5012a180c2d5814b02c202cc3cc879d02c658cc28940b3816630cc0e58d6881672eac5df80b313522ed45e78c2518a2010425b815f054a44b2059c1cb1ab635fc6a68c71054a0b54059416182c21e746c381cb18a905860b28c30829701dc257806a812b18dc04a8f251f363df46808f3f0e3e0bec3364095a62633ec5df822717562ac40b08f411dba3c9c6828f8118b6025416a814a82c3180c3d0809502c235aa13ec513156a009c831935d10d909ee1f884d909ae1a6a13cc0770bda17ac529427784ee09e461082d3182109e616c82d71d6509de7628f0505aa30ea137ce4b1b1a06c462e415d82ba0584746426d8af21a1c02f802084d327e4508842313f902d605a8caa842353ac569416f82de084212cc2a3236d020e87f825919da12ec7bb406384d2018a030d2b104da01843f58603057a0bd43e6808304462c94ae283e10b4a55a48aa426d80c21fac17a87cd01062c94ab7801904da55742e88eb884db006400f95a7150d018613692b10fd6180c17a87cd0106018457d956f00320e0c1f5805f0d0d018613682f501064ac403087eb142a020c3f587cd078a00643bc83832b4e0fc4b1f8227004a02b49df82530ef61e4c13d8225166e5664347812103ae2104422890d128619fc8658697274a2cca136c6030f9a4ac417a8083044609b44778eb90bb21fac50a87eb078a08aca4b8b0a84db1fac3e68df5077e2c2c763956e80c31fac2d980d300c10976163854884a30a9479e4249858e52f210dc72512362a22108c78912f1083e52985e11619081e83d8992805b1c9c22a868b055e21643b2802d0d09079e03b8a1683b7461400641c78bda2bca0dfc0f927862d420d3c1e717f1063622f810100d905d637495ca82db01d40b6401d8ea600720b1cc391e8e072c6b7414f83e607dc6454145a82a4812085c17b0f5e586a079c52f1315038e0859118802300442e640e1808e0faa06dcf9f0472286a067cadf019e313a046c5cf15be54346274077a3f2036c958808d20ae01dc3b387710dea4a3c8cc92092956540c50489eb035e272c1dc85a1140a1d7c18f82bb08ce076c1a280e101e6038c54640f38e72193c4e140e38ece01dc82b808d2562036c37a928f23f206bc3b892091396540c5029199077228244f5831f08ce0aeca5585a103b60d140709073029e36c43ca84fd206e4782070c9eb063e1d7c5048a0d0c9a1ce4546804b199a1a5c4c3897c81b74a3c06d92b1011a11dc82b8ad50ee22864a818a4b19f22c748fc86f524122adca988a811c1e063409d82bb07da2ca444c8707090d036e06d87670c0647e401f80192562023423b90570ee21f6c90486a3034248bc9fc922481b71d9c30191f9007e006495890570fb61a8c0d080db298e25dc5e58e4a81b7415c8fc80190ece180c3ed81a125621a8c046837523321f4c1ee803f0dea11dc03b83e701b641cc32b80e113d2425c4bb922d1c7a2fd470e8e271c8e328467e80e3006202b41bd84c70295038630191cf2116068435182352b4a43844db8171148603842a240db8c06473c845816309b61df2054c10129b50236958808d229e2bdc8af808d229e2bdca67914f15ea25143b3803f01521f6c57840a9a29e251400c8a3f045602a40c0808d15ee1bec82b80770af217540d08e03008e26dc71e8235212e2cfa054c08d20ae2b64562876f0152458456840a98ede1724a6790570af227ac00c81a1146e27743b38ad5007e169c2ea85cb1c9d023682b8767011a4ac456280db015247e456a8ad113d6169c4ee8019007e172c51b81a10baa393a06dc0a90b86415c3b3915b29be017c4f540a98e02410a046d2b1229e25148fc8019147e2aa418f83bd00ee1dc49048a750dd64f9409d4077a29e02a494787670fb6415c3b3928f165a1dc490487cd01e647e455f803f003201dc046814522d205d45368acd04da) (ReplayFast.packedGroup 6 0x2c5a071c7750d41036e1df8763063e1a0205fc4dd204102761d89185210502563688290812334cc4fc8df31421022e9588ac4809f0e0c1f583cf15a2281404880db2b4e29f4377804f0706034c592875b0fd62c744ae8a4903421a8c04589d7012a53fc0828a950b42457204aca7d079e2b4415d8a050772036c377838315e20a342da8a61127e2504438884305be075412b81210d1d022e50280db024e1c6c38e84d1295e022a048d5a707061de406d90d3164a1fac58e9595079e28144ae872729f60684351812727f2022e578828d0b6a2fca027c0db01a62c94abd8a0501a62c941c180db12ba2924ae18ad103421a8c1e2804f0a0a142c0458af10b6a39243ce8e24811753fc268917d16062a5432082272acd013e50280db07062574ae18ad1078a034c592875b064248141ac83d904ae29f402785b515e253ec37b841d09a21064a1d877c809f036c3778401264e24fc8888fe50cca2bc420e8b1e801302749bc4001800202040b88009048215da004c04f0f7a00244c287af07d5013e0048001132a04040b896010e61002600081010f450006004863b0a0a18fc02784ab000208f427a863513ae165c0458193090a27d2045c0090c6a1f9a027c0090a0a18ec31f8727045e092c91780bf05d900260458171009e024499b800881231f1c048404f809e038cb00809481c700040754095811605c4048c3eb07261b94099404f81164cdc22e804f07d5022e98e80250b6205c400493b5266d019e2d281cc801309cc189400180020024ad983eb008e00de2b581068013000400c83eb290e041a000c001047a000401285b1051e4ad40b8831280030a3c27a81712b6608d4a0a805d0c0618d404a85990002002403285050ad601b414a80670d464f347138e471c3a3694720830302b203d401b852a80cf45a49164009a82a0004ad9863509ea017404a8599046a002408d81850a0a348c9e6400980020174ad98635012a08d42d8828f00ce389c7238e1d1b4a328407a8e3d02b20bec0fd800921e6384c3cd806f1ca5019e27a85990ea6061428284ab28562ef47d986a280030174ad98635012a0a3c0068ea300023d146848f2b1c9e019c7c3400180ba56cc31a8095001a3a8c11a828f0002281c037872680030174ad98635012a0034751828f0002322c6d18dc91b8a019e048849480030174ad98635012a003475184f50b32180c11a828f00ce327c7128abd1c8a386c073815900de12e4152800108963942033c08b1e7e336477f80f509722b6c04888212aaa235403384ca8117038c41b88a101160f94a2282f5235a045a147c34b008d02fe91780fd02e257a405f428b933e094cb1985168513011c034428583fa2622141c1d9044224ec92041d18bb60742140d13f27ce1ec2028c2fd00a10776230817b00d901de3ef81dd1c69004603b8010841f01dc107427f80ee15b2075c07701d509f603b956e824b01dc092427980ee51fa130c07725b9039603b80e484ab01dc537425180ee3012126c0772999088e03b8916840701dc36441cb80ee088a0e2c0772949070603b8df4834701dc75c418d80ee58fa0c2c0771471059603b89ec82c701dc4f2416180ee068a035c07700d5053603b8afe829701dc56e414180ee2cba096c07714a5047e03b8b3a821f01dc54d40e980ee2b8206fc0771619036e03b8b26818701dc1ef40bd80ee1732044c089255e0edc841847108e60cc401740b3829a139c2cf8255017902c648e80df09ce2be2021c07700861732057c3d9240a02bc36c83d9069a41fc36f94ba815f0f6413592051bbe05c4999818d29dd028e55289f8812b043c80783cf0e2901be0bc80b0808701dc2b0835680174674021400380ee17ac44985ed0bca173c005809500de554400180c3016616b43e785b5015e028c57882270c6e18d411f824109be1bdca7d90a3292e352435c848f28562b448d89037025a1ca459192e7139d030e03b8893152a2a4454c85ad02a61d6c0ed87fd153a3a8c4a0863703424c9c4eb8a571f6a1ca4ab840b380ee17942f685eb012a01bcaa880030016224c0ed8853153a3a8c31b81a11a921c9c15787830631000e03b88930b9e28a45248a510b5a076c3ad8a41000606843d280b31c360bec64f400388d216b48378a23264e030c49f8a3114fe0f3c1e68002818711a48ee893f126e570453f40b38b5a1e9451b83c5057a1cb41d240af812a17ac2f285b50ac245f4578406f80ee01ba04ac077012a01be0058795277e01bc31b804721ea488c4b9406f80ee0fc41c4838700de0d54061409584f201dc2f58a9b00ee025400585eb11260f845708795277e0ca41b88389070e011c1aa85610c95025603b85eb0bca2c9c13c8077001617ac44985cf03062c340c28a9b0ac202bc4dd809515f902be47688f1119a212c8e982030986089c325409589a21bdc85189d709521c3c81b879523c101be38985310c663e9c392896b0e4d004e9f493c30c95002e03b88930bda179428e8535001624ec97787cb233a010c04a85ad002646743018b6d06660e0c5b38b650f3a059c152806e812b01dc00585ed1276224c8ce80430daa17ac2f28b270b6a428c578400b80ee14d42f588930bda179400580a3012a031c057864b02d6144c12087272c6615f454a80cb149102be29a80770c6e224c2f685e522fa09f204ac0770a6a)) (q (ReplayFast.packedGroup 6 0x176c057808281c7095458240bf81ca2b52037c06f004203643e580e30ed602fa084c1970111038e037802101b200943fb40d980025902037c0012c8201bc00c802524d102fe0b787f6811f084487b406f8002034c2124001847a023c31a863b0c7e275c7f081a10ac20004393856b12120acc120806f006e4ac400480bf0d46014671e8d291c4e384c7058f0f1942057c028408f8ac2090431f803702f20ca4047825326d2128a05dc3eb006f02ec12092b1006e0a2205dc1790176040422e806d0732036405d845d0096101206cd5b501771c9c3d7810b139a03ac1c18046801b00343dd40b7a2560992056c11925590126024896701c602b4acb92b114621d8c1a283cb016e08a2056c0bb009202b406c92b10de643545148a3720e604b45288a3f149e1d6c327810881770124a7d40ad809253ec95880ad009228dc5268727068a41bc05d80f7024a044205dc3b90175044695880ad009228dc3938a4d017603dc07840bb80921c9c95883d1068a04b43b080bb144502b69588049015a547c09680d9149a28fc514864d0ec204268c88344815b02b407140b7a562012405d8726815b4ac451192b1149a4ac43b083c300921c9c05d834480934ac405680b70092030c07840ad815a293435886af1212558a056c0ad2ac502ee37784c309a228fc06c85b520b63f72056c0e30ec2193405b8a37047e09041a280ad09a21c6c31e8ac1147e036405d91910dc6450c1858a28815b0d1411380e30ec202dc51b804914460f0c377869713ae02ec2d0801b0fa224fc4a091111086504433082570802042409080ad03a605fc3518327029102b605380ad096628fa084d23303ae28fc05382308177090411f80e30cba02dc02483830176068411993c32b3a1a3c4b88d33006a2d8205dc383068a288c9b68227146e0f0c52486a32b5616b470d88431c4a003408481d2816f038c02492b1144602ec4eb8d490d2e254c8308a31068a02dc9dd819d149a27642d085b5095e28fa05bc0e3016e4ac405d8d4920c20ca402487d50c960fc423082b503ba04dc51f81110e2625443b2413793ae45c4131411188ee506404e810281774ac407184d109ae136438e8a3f145628a43bb871d0222136426b823f0c7a0d1495d85b510a5012602480b789d60fc43d7820a809302dc958804907a203c205bc04901b2038c05b823f04820d143638139008e02ec91681372a4a428c2688a37145229340a39105149256042dd963310a5051e36b85a10b5a50ac524963321a213ba09bc049016e02ec120823f0d8e0d1406c80e3256228dc5148a31147e293438687630dda16d4232864d20e902ee120823f0d8e04da05bc0b70e262a2c4c88776816f0d1402480d901c64ac451b8a290faa28c43b183f1016e28fc2da89232322076c5c282fb169902de15a814709a202ec0ee864a80930f641f795970df20f648da80d901c608fc120929b29fa1ae406e8b6100920bb405b826b29760d546a440498df20f648da823f29fa1ae45b0824101ba4a6c1a2959701c61a5ca9290a309a228dc5268a290dae4f741e286e70ec2095c9ab81a50cc655fcab888ff1492168402440b7868a02dc51b8a4d145228fc1e28761034a248a09bc713296a2a2c4c886b70e260a1c7b889f1212a1b841eb40f187d60a241f740e3a56204b206dcfb3007e017c0ab40d9a5622902065d5f9278e167205fd127279902be1f08ad48147180c00c88ef02ed011639380450e4900860108a8c812f554c06c408d840207dc71d403da8da053c04b4021a562079c28e8021026627e404689c90e1a028c5028c4f007a284406d95a7035d00f6958851d004202fc0518c4f140a1be40f380d3142a1d6c387803d131a428c48489f5070a09348bd40a3817e028c8f1834481474ac401080bf014602bc0d740a3811a272409983e12562008405f89f901961474051870d057a180c0f382d1125a226444d8877119a212418082ff0532038c078817f0f6103c61f080cb075208140788137046d038e23184bf13ad02369588021017e27e428e94ff2a3e023487a89f50d2e0d142618465014610cca5a8a10817f4ac40ac40af87b20fac03483ee812302bc7dc408d8df221ba010d2b102b24ac413c89cb0266008404888d723c6079caa88a150eb614741628a05011a17144fa8c4f22f50236502823d03ce147404689f922f627d437b917d0a9e15bc2ee86b904d1024611e81e72aa228543ad88eb127a43ac2d091a70b9e17a4502913513ea1bdc268917d0ade428ca7d94830d7226c4a154021a562079caa88a150eb6272c3778133057609e43e183450042225c49e90eb0b4202444e483e1125a1234a3c81af02fe1a8c69987b11422118c40440918a3a4ac41a280a303ce554450a875b02661f0ca7f89f522f628149a589f9280a1194508864f2a5d008628e92b1068a028c0f39551142a1d6c13c904f00421af44e494ff13ea45ec50285b9269627e4a02904d1421008682788d70a3a4ac41a280a32aa22854162813313960aec13c81e700420e8493f89210e6e06bc35180911a661e641348526804314740519551142a272c15d8899004202fc4fc402183ce272c37782bb0f86281401089f513f21194a2d8a111a661e4c0d780e323d106162fc827e82b32824069827c82674ac44f541179cb636dc0f18cb6820f297c0bb4105a562) (q (ReplayFast.packedGroup 6 0x3e402580c314360372002c0b10096001407c800702d600f41214007800a02c40258007007b000432084d109ae48b49bc802700464af40394007800a03e40588065009656cc59c9359197a163c92987e512da544a002c0b100ce01940258049000a08d40378001006e40cc8e7908b2b66105405089d725de04340b2803c800b02c40258007011a1904042809909a2135c00291cb00564ab204cc085011a038405f80b100ca011c0258049007a163c65e864109a21f9404c806a810b02c4046864101c202fc032804700960124977803d09a2021403587e701334f3435189b6811b001c07080bf016201940258049011a4bbc98e803d020205844eb92b8811b422c8e780490a2a163c0608775011a43849ba8098811b422c8e787e50efa25dc37b86f9245e544a003c0e1017e02c4032804b00921d043a68749097a001c8e7908b239203044ac803d02c2107404c9375094a1df2003c7490e9a1d0425e80e1017e02c4032804700ce012c0248641011a472406084e309ca256400380998236544a003c10126ba127412c809900d64b8491787e5000e19249e682e71f9102363a4874d0e82012401e895923261a8c64f808d1c9d0386058935881b70194023913100dd02fe032804707d600dc03280470f6a4ad40328047279e4bbc47440b180ca012c058800d0186000c31b80b393ae1ec40ca40b18096019401f90e3008e44c42ff406780ca019c5f6408b8bfa000c3004067808e580a00ac3ef0096012400a8061a4a61eea00ac04b00921eecadb804b0092450c00a801fa5de1c2200ac0c30772572c0328bd3003e00549448140803f019c02580490bb617642e780652b6e4d6400f80610dae162483e81050fd60532030c0490bb601840c08ac6803f173c02595b70dae01242ed80c31f66007c06f40678b9e0194025804904561f2403380c3011604840a795b726b2450c2808e9e8117173c024822b0c06022c6439253228e184c30781f31bfa37fc85695fa8117173c02487bb0092176c2ec85cf0c0656dc05886d701b602cc580406780ca012c02487df2c764bbc929892e80c301241158df90b9e42b4adb86cf0dc6125c17881d117d5007e27095b7158e06fc36b91f300c22a42006c0e100c9002e0058065124a438c005c00b163a2b543e4804b00ca058c55b800d218a250cac9801f15e900360068048803f1f24032804b0d0e16fc01f81990bfd00560b180650096007c4e68067156e25dc2e787c900921a1c00a4067939a2b5200fc04b1dd6023a00acaf52b2624dc7f1800d8cf604ec54b8a1b1501002e005806521c62492005c00b017e002c5508065038a012c024818315aa17547e0808b0b5a49e456c90cb126e239c0a98ac68017002c55b87eb0391002e069804b009201940e285ad0af200fc03387eb002a2c44005897702ad002e2bc81a10b5a01240c183e1152e007c05e800b001a00dc719401f8252137c2bc89770dee1c4c0248183003e2dc45408815028e091ca47846b0255019e3b1831f0af206842d6804903062cb42ea91d100ce251c5b88e4f100a2a1c57d8815092243d2032c0d300ca06ac0d68a05031a57d4504418d826606bc0d683bf0ec606ac18f8021009601240c585610386272435e90bd218a250c0c689f522fa27e41138584838706b40258049026606bc0c583bf035601940e08adf1f810706a7f89f4835b079c0d5c9cd0041069605b802080cb008405b802129320562025c01900421f84025802101a6071c075404980924ac403240dba1c6036a0c9d5e3258a42520c6c6ed2b5101ce28982c10e26472c20f86f300e60b2c4f0407389c201cc23a825c82ff4de488541799452177c5494177807207940f482f718f9055e0c5815681634614058409f89da027a07dc56b01f505ce0ff828482e317a414040f7879e03da0b7c2b503b9055e39683a50d7e3fca077c0ef187d053e0ec81c2825f04bc0f3400b8252137c0058147000905262d285ad1411051e3ca90291631035611e81c7004102ce273859f08e61b5c3ca94b50166092406a4135a546254a08ec115023a1d3c129899f24e9048e101806101c903ee26b819080ef0634540406581a6072a025c04b0041015602a893b051e04e403280fb02462ce431e80f900ba04d403b81ff1b3e36646d081471b2d01de59c863d01f2017403b4135967218f407c805d1c96391c70e81471c4d048e95886a281f7012459c40779c6e385c71c81471c41015602a893b00ee016c024407780aa24ec9298b390a02052403b81ad149604d407d91430a1609441f481730a1a0ffc46889d50246184473d8e591d0a0cdca834149a4a647547028251081e1c14464405597da0ee459c8aad07d605c41c18054828f112459c8603054a1e749bc8023257a0ccc2af41399d122ce2096cb7b16e206ac5a340d781f208341e480d68107084c041412583b2379c8a58a9c8223070455b410b80be03aa057cf831e6e23dc7bf4083822a489a01bc06f0096000401b81790aca569412191cf01f22734041895f01d6017c1298727122600b4344932a810705e4037804b0002569412180f912be473c4e68565269e14d40758203010605b405787cb0f924674071c6a316e102be0bc893b094e140c27f80c081070004037804b02f2090c07c89cd0aca56944af8203039614d429c89d712ee433427f88c301c6) (ReplayFast.packedGroup 6 0x1649bb90fd00ca0014010835914c609bc4f795130f3a049c4028713008901969b490830db21b4400084a30436428cb1a403387e201bc047806501a600ca032c3f1008305ac9794033a6d205aca0a804900ca01cc033815f006601e402081f51e2a3e0c07382a50f3a40ec5968551020901e668388f72b4a340a039c07326d2387471382a5282a34a40af8ca1008200cc073816b00de392cad28e47089226dc81d4073a6d22dc40b5815102320d8c483830702da1de402389c880cf360c69481f518e9019666d8f3703ea389a003c00702e6320c0f58dae803b046c00e405b80b6490202ed00b1a1d01661ec805880b72744b03405987a20012029c6f907b24a6c1f592df02fa36f40c8404b8e12087c024403d87a20faa007c4e10b721a1c23796350c81003695d86a916c1002e21c92ba800b001402581a100a616e4007804b211600140d08053001a00dc8078065008e50fc11985bf00161ee42c3841f269a01e2005c00500a6012c0d0858b001a030c01e87e7001500f68ce8a1a8017019400780470096473c00281a1001a00dc029858b0b1a422c2df805b023a0ee4807822700920164402803d0fd6002a01ec03d021d0166a1f81a1015e1c9c04787950a86044c218836f0d060164333813e80b7003c02587e280a7003c0068037000a403c02581a100ca016c007800d006e00148078065008e012c11981a100ba1904029943f0342019c23685952c69019e0d085970eaa1d241b8405d800a003c120823f001a030c0328047009606848ce85930c6e000c9b48253102a1c9c11992bb27c22d8202dd08b2c5a017c04f4053a6d20454273836c801b0034007403d81be050491c80e8801f003c1f7401783d631bc0de8bae802b26ac889400f81861be4007804b000a50fc11981a1233a005408a82a305de005c1f8401f824e1c9a00bd41725ae1e5427383610eea514a00ac0c3001e012c00281a1233a019402483f12016286c8c281df0b16091400a81bd033e001c6054015802a001cb034015816a0882007c04b000a494c1a18421014e0194024800f24ae04945b1800713a1003e025800524a601241a1801701860b9c21082d1287e08cc0328aaf1bba0054073800f000e581c00f8124801f587c00781171b5e0a7c0aa90f8803f168402483f1002e001cb0382fb2562455c1c383890716043c01f85b501f60d5409b8a8e802b01242108ddd05ce2abcb0f83f1002e0bac1688cab18f2328c003960702aa0a7c8ab838707120e2c01f86b906aa27a4a138ccb14e232b40bb843d062d001e0b981ed040231e2002c005000e005402580610091001e032804b2562001c3e4808a800f00542e7800701860b94175801f00ca4ac4025803d136a1b5c02e403d8096173c00380c3003e019400180b2803f173c0298006802b0014032805b10da00f400a800500961eec024401580ca001402d892f0186012c00f85cf002a21b403980bd0e0a019c8a19629045a25da039c86d024e4a243ea820e80cf034c32d403d8b9e006c01e405b80960014977804900b6007c2e7870880b7012c00292ef1bce012201ec005003e012c0248de700ca0014003805f007a012c3b5893307e100f600f800500ca012c02487c70f92022c23c401f800a0194025801f0f8e1f24045812c803f0014032804b009200f400f8bd2807b001c061804b00a600f402d405d8f62022a02dc0650006030c002804b04fe06544eb8a6a80a70194069805e807b45648a18814800f001c00280650096012401e892f24a606a400d90b7007d00f60258049000a019c97780d0800f00140338065009601240e781bb25de494c065400580ce016c01e800500ca011c0258049000e01040fb81fd1c3e38546cd82a501ce4bbc0b58d1f00a600cc0af8e2f0972184c82091091c5a1124718863b01b65812003c06700b600f4003800500ca011c025804919a2331464b82a503e63204977816b18da014c019815f03622f046708bad0e4e184c07e83a32872017466f8ce3005a1e744c7825a80b700f4003800501620194023804b0092030c01b811b25de05ac029805b010a021c0468073192a07e4669408d998e07e4649408799de07e464e4085993607e4676407381ea059c168879d1381016e02081f70402388470b8e3902d234849c082a501ce1e740b3803304b500f600380050162019402380670096012401e8e271c6a3284061804105a200dc71e8e1d1c9607ec17d82a501ce369418a92ef02d62204694805300662ba4723403d800e00142d080b100ca011c033804b0092060401e8ce71e6201040f78dd125de05ac3398d7900a603f4019815f1e1a2f047b0805d04860a947b38727036e06743ce84490d2e2b5c55f814b13b243e201ec007000a02c403280470096012406182d1006e1d4c977816b00a600f40fa895b19b6341c07e87e70f3a00d41398804807b33cc79b8f151f06360c9c08041295a0a9407380330a0d001e058804b007a001c3e387c901c5001e01e80050162019c032804b24a6001c02a8672807b0014025803d0d9a1b543e387c9043625da01ec03d000a012c07c805d0162019402380670092494c00380550ea22684043848b0c1e1e740b382a5165a2afc31e8d490e4e067447d94bb01ea096c1a9847d12c500f6002804b01f201740588065008e019c02487bd0f720e8c0b5805b000f)))) (q (q (ReplayFast.packedGroup 6 0x2b7ca5989c880c71c3c37c805920de4ccc4c8898d000a05f448483f280a70084508870f002628140a485a9214627d2010c0d3142a1d6c0098a05004216840a485a913ea0704a7d84d1214627244fc869713ae50ac8b88401141a1b9c33088ff29360af415c8de48043034c07580531396008450680d30cf225f44ec81af00ae27244fc80531396008450680d30cf225f44ec81af142a1d6c0098a050f7e11a416d957313fa24fc87588950265015e0698a150eb6004c50281c123b204cc13080d5288a2b7c4a3402180a6272c3278013140a1bcc0108005025e24fc49b88e702b227e4a9e846913fa29fc4e4893514550086acb805313961bbc0698a150eb6004c502813305760084875405380b241bc002827101a641bc002867900262814506897d1f7209ac02b80eb0e4e135c484805280af41bc09986f904ae0acca0886b711fe03ac22f909701aa015c4e48fb70091008649f91db13f1004e069801300b603aa009c0130f92066400980b701d5004e06980eb01a6138400780210212254c044804500260174393823f01b201a4030c24126d20a2a02dc01b001d015e2e7800f019d01561f880518c96521c393816f026e55d2009d2b100360114325872708c21584010906f07e205bc09b94190206026c10b801302fd011631b827a805701247e581df289a0fc2009c00f0bd2024c00d81710f6201fc03e84d9002646141f888b70e4e02544b54027a40a0e0c02c81e0801f009c11e8001001216e4015800f0c8203dc807402b800a1de42dc8174804f02dc8f1802700123c7402240278056009c0038048804f00ac013821c808b16e4323402ba3c60024997891e804f028c0cb81a480470684004401d8d561aa40364007800e016a008c037017500260248027003a009c008803b0046012400481f903e6494c015839b034a04e4595402b807600440138001001200ac002909d07624f3491e9082805700ec011922d22d24764351402780464ac40159561004e1a8c01d81bf11de02b2013c02b2ac200449588027127600ec1208023009200240fc81f718de014435181b1036647fc5d78cdd00b20312015c011256200ec27580010046012400481f903ee0014144839b00ca41840438cd30da21b643ce821b214601ac67840098056009c49d802300224ac40228055000a015c9299513024e1a8c00488ef0289015e02a804500224ac401580271276008c0248067036606d403081f51ea6015c7c34061808a008c0248027005624ec03381b50366015400892b11a12339c02bc12700121a8a02ac045004e00ac49d802300760124032906100ce0b3c16181b126ee2ee40fa8c4c808b4ac401580230076012402880650089014600281330042062c4778a04808b00ac01d816b20c20b244e4816d1a9225ec0808ac0805700ac2a780112562011401d806900de029401040458092008c013801d24a6011401d81b903623eec02a8ba2808b2f840f88c4c805700ec008804900024c34013893b0056004401d80010046012413792531a0e07d47c1402b802200ec000802300924ac47c181f51a0e01940028133004223bca224023807600440248001047e0904958805700460074929806f000a0ccc1c180a504a64f34005ce1d1b4a392c1818bf51c4e056c01880ed25fa4b440058e528047008c0028fd9255e0044958803b05120184013893b00ae090411f90610652128c4bd8ac1118e0dbc02887952799008e03080271276015c00892b10076090411f804907064814190868f00b200d4112836f00c61d248168795152a00ac014802302f20112030c03b00ca01840024065a172035a030c027103a00ec0088241047e025a02bd5cb0021002602c803b07ce0e6c00288ef0092002400e92ad0052008c4eb807080130e6c0088005064e00ec09c8359033a407c004404b8fca1b7459240278f961f243e380e30f961f243e386a30f9600141c187c90f8e2d9c9e68b6b009200ec1008b490f960014008800116da1f243e3874d0e8a1b8436a85690a8648b49bc8309004e21645b9804f0f3e1b7201dc04916f201243dd803b1276012a01dc0570076004409390a680af00ec2588010807700ec03c8004807700ec929886d00420c8c208403ba4a600442dc804b0022049c01d85c70ef201244a4822317a6565c010401180e6012404287bb00ca0184039801100ae24ec929897717a5021604c87e480c3021402b801100c201cc49d8065141218240108a09000a1de405e84df0119026603980490f76494c04280730022015c49d80650f2a1e3c010952117a5018604280050ef201cc00880571276019402480f300422524a908060811b145c24c8e9e810b01cc02487bb00f3418485c91bc80c301845e9407380e6421c03992b10022473c84590e107ce00cc1338743094501ce008816b00ae00143bc80730e92137c4bc4073800a1de400880571a56241c40e803280af1f1c3e5806512ee038a008c06500de001402580110e9a58043bc95a5046a04c428b8515093202f2008c0110096012400e83eb01f25392008c04b00de01940248059006e007406380f91672494c02b801100e61bdc05e8165027901ce84b80dc802300840088cbc80af01240258057003901be3e5804920c242e436886d9009626cc00e4065ab6e275c8a1846d00923aacad287ba808b4da4958800107d6) (ReplayFast.packedGroup 5 0x1c9c21680c90226150a00ed06f03b2254c194801702d6004c02389bf258a403c9dd8015256209dc05c8a66802f076400b906f003a4ee4914807d016e485200ec7cb1276004c00a91130b8e1584997401783b2005c960811520d60b3c017801520de007c85890630f9603fc009893b2881005e00e81d9003e34ec494895320de005495887cb284a004c49d803f0506005c600897704da0744707401f925207644a9801525621f2c009803f003e020c91489770505007e0ec801d230a0fbc49481d912a6004c01f802b20de005400f941707e1007e3e581d91276004c28e88c3003e0a0c5e18017180232ac69b84b90a1213fc4b2804d02ba03bc746402b9252076483780150f96004c49d8143222648a400fc26d28310076389807b06c60fc200ac01d07de007400a80530086004c024801f1252017c0159185000d00ae00980151252017c0218049003a014c95883f106c600ac101803903da01d2015c01f0086014c8c2401f8086004c00a83cf003a008401d401d803a005400f83eb079e004c010c929007d007600f802102d6007400a92b107d600cc01b80092b4a0eac8d0892906de00b426f85428043007400a80532562007c1f5803d079e00dc004805d1eea24a412980a504060444112808f04e9007e1f3895720d50076021801307d6015400c4015808a00840078053001200ac02c83cf00ba00741f8891f003e1c9ca7d94251a76005200fc17b0012012400782b502de0d548c280072452040a00ec23f008a00840048057242a4ac401583cf0512000402e83ab003a003c0298371040e007c2c74057a56200ac1e78289000208fc0228021001201741d5800f20c641ec00e805300ae0454816836f16c21c9ca7d81271569015e01583cf008a0084004805d2a1501564ab91b0808b08f41f78043879e011200ec01d00574ac4acb80f0803b00740108053079e004c1f3801900124cf402c800f0e1e428ca0c9185002b01240098007002a010ca0b401d8042003c1f583cf00260064004906307e2017411f80010482007435c872707f6049c289402180260d44015805325620084045402b830a13ac11e80530042004c11e802a80a7034c85c8671050e1c4c029842d12a245b478e80810ec9014e8ec80458032004a015d2b10115008609a832920de4ac4009803f0036063c078808900ba02740cd804500424ddc02a4021802600fc0228727003617940158001008e08fc030401380264ac40f34013a562034c0758053004228443878013140a1efc851907313ea283423380631396015cacb812f127e27e44a8821880af0084508806300a6004c50280050266098406a80570092)) (q (ReplayFast.packedGroup 4 0x82400b801d8bae095200bcd0705f63ca200acc492b76183c2a885530aaa00c405583031e2a449479b4009801a00141c18009034208cc1f8800911de56541c18779006e422c8e793692056094c3a4879305261c4c3b280cd0d1e009c37990d526ae145a006c00507060032003c0050706001c006c10b07d5001e0838b2d000a00240d086870122383c00480050ef20c848ce8b210122068434394191a6608cc1c183f1002200cc129908b239e097c34280a90ec900060ec89530002002400980210002004c0ec80092562000c00d80890c01000600687f703b2254c194906f002a4ac40098001007e001c807804706e2094c3ca92c50222023cb05400787e2076400687f70026254c000803f000e494c00a8b6320de4ac41c3900b044221d40d380771f1a064c8c24001802600343fb81d912a641bc958800105120e241c3900b06aa005c003821500a1005e00980152562494c889801b00b61f54107822080030fc483781d912a6003419483710f2a1d2400987f7002a4ac49dd900f047e0004120801705161c9a00bc1870c7a003c9e68bfa801b07644a9832920de045449480172776403c0b59369205a004c02389bf003a00dc00f80b7000641ec0418241002a10b400687270cfa18f40258bfa803f00dc4a98013008e05ac02095a5007e) (q (ReplayFast.packedGroup 3 0x3c11e8022800f00241e7803721fa001a004c0590032030c000c0010091000e0048037000643f402f400386a201240008005001200dc00186370036090411f83e700b21c9c0ce800d27424ab434780292b3900363bc8253205658cc288400980120d44005c0490002558c0024009a1ba017a003d2b1000a001cad38076800f003400380e5000a0e0c19982d100125574ab180110346009411c823b277e094c9648749002a00d412a82090bae093c0058189009d005600480050706558c012825305a2003411d92c9000e55740d180110666080c0918225002a047c2a98017003a26dc7948f43163637aa00bc11f0aa6) (ReplayFast.packedGroup 1 0x130006006400080048007565400180072ac60062003c00b0007000c00483cf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31811 : (runProg 6 (evenMask 217) (s31811,get4 s31811 0) p31811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h63 h64 h78 h88 h91 h95 h96 h103 h106 h120
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z725,(R Z4880 u78 78),Z725,Z725⟩,⟨Z1712,(R Z6784 u95 95),Z1712,Z1712⟩,⟨(R Z2453 u103 103),Z7303,(R Z2453 u103 103),(R Z2453 u103 103)⟩⟩,⟨⟨(R u68 Z170 68),Z3550,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z941 u27 27),(R Z5177 u63 63),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1937,Z6907,Z1937,Z1937⟩,⟨Z2639,Z7449,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z378 68),Z3776,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1155,(R (R Z5724 u63 63) u103 103),Z1155,Z1155⟩,⟨(R u106 Z2175 106),Z7023,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u117 Z2787 117),(R Z7640 u88 88),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z602,Z4396,Z602,Z602⟩,⟨(R Z1420 u32 32),Z6409,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2319,(R Z7141 u95 95),Z2319,Z2319⟩,⟨(R u57 Z3013 57),(R Z7787 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z755 u95 95),Z4919,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1765,(R (R Z6820 u88 88) u95 95),Z1765,Z1765⟩,⟨Z2469,(R Z7344 u95 95),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z218 65),Z3611,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z984 4),(R Z5339 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,Z6929,Z1966,Z1966⟩,⟨(R u120 Z2693 120),Z7475,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5831 u63 63),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,(R Z7059 u95 95),Z2196,Z2196⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z7668 u88 88),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4670 u63 63),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1469,Z6713,Z1469,Z1469⟩,⟨Z2348,Z7183,Z2348,Z2348⟩,⟨Z3076,Z7843,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3455,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z804 96),(R (R Z5011 u63 63) u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),Z6844,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2501 u128 128),Z7374,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z277,Z3674,Z277,Z277⟩,⟨(R u117 Z1056 117),(R Z5417 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,Z6967,Z2003,Z2003⟩,⟨(R u53 Z2731 53),Z7514,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3878,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1313,Z5966,Z1313,Z1313⟩,⟨Z2234,Z7079,Z2234,Z2234⟩,⟨(R u121 Z2933 121),Z7723,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z665,(R Z4752 u78 78),Z665,Z665⟩,⟨Z1508,Z6735,Z1508,Z1508⟩,⟨(R u106 Z2380 106),(R Z7232 u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3498,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z889,Z5083,Z889,Z889⟩,⟨(R u68 Z1864 68),Z6878,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2581,(R Z7414 u95 95),Z2581,Z2581⟩⟩,⟨⟨Z334,Z3729,Z334,Z334⟩,⟨Z1102,(R Z5586 u63 63),Z1102,Z1102⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6995,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2750 117),(R Z7568 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4167,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1370 91),Z6234,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2269 106),(R Z7116 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2951 57),Z7756,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z709,(R Z4797 u78 78),Z709,Z709⟩,⟨Z1567,Z6761,Z1567,Z1567⟩,⟨Z2416,Z7274,Z2416,Z2416⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z733,(R (R Z4888 u63 63) u78 78),Z733,Z733⟩,⟨(R Z1734 u42 42),Z6789,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2457 64),Z7316,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3582,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z952 91),(R Z5192 u63 63),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1948,Z6912,Z1948,Z1948⟩,⟨Z2648,(R Z7454 u95 95),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5746 u63 63) u103 103),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u106 Z2179 106),Z7031,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u53 Z2818 53),(R Z7646 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6520,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2323,Z7159,Z2323,Z2323⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7794 u95 95),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z759,(R Z4936 u63 63),Z759,Z759⟩,⟨Z1789,(R Z6826 u88 88),Z1789,Z1789⟩,⟨(R u64 Z2473 64),(R Z7353 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z236,Z3633,Z236,Z236⟩,⟨(R u4 Z990 4),(R Z5362 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,Z6936,Z1971,Z1971⟩,⟨(R u120 Z2698 120),Z7481,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z464 u42 42),Z3839,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5842 u63 63),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,Z7065,Z2212,Z2212⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z7679 u88 88),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨Z653,(R Z4690 u63 63),Z653,Z653⟩,⟨Z1473,Z6718,Z1473,Z1473⟩,⟨Z2356,Z7189,Z2356,Z2356⟩,Z3092⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3465,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z840 65),(R Z5035 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R Z6851 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2505 u128 128),Z7388,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z296,Z3682,Z296,Z296⟩,⟨(R u117 Z1064 117),(R Z5558 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2052,(R Z6975 u88 88),Z2052,Z2052⟩,⟨(R u117 Z2737 117),Z7526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4042 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1322,Z6040,Z1322,Z1322⟩,⟨Z2239,(R Z7086 u95 95),Z2239,Z2239⟩,⟨(R u121 Z2937 121),(R Z7733 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z669,(R Z4766 u78 78),Z669,Z669⟩,⟨Z1518,(R Z6739 u95 95),Z1518,Z1518⟩,⟨Z2388,Z7244,Z2388,Z2388⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3505,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z899,Z5107,Z899,Z899⟩,⟨(R u53 Z1885 53),Z6886,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2599,(R (R Z7425 u88 88) u95 95),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z341 4),Z3735,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1120,(R Z5679 u63 63),Z1120,Z1120⟩,⟨(R u121 Z2123 121),(R Z7001 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2759 53),Z7591,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4186 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1381 91),Z6253,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2274,Z7123,Z2274,Z2274⟩,⟨(R u121 Z2974 121),Z7761,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z713,(R Z4824 u78 78),Z713,Z713⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6768,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2431,Z7283,Z2431,Z2431⟩,(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z740,(R (R Z4897 u63 63) u78 78),Z740,Z740⟩,⟨(R Z1738 u42 42),(R Z6797 u95 95),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2461,Z7328,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z186 1),Z3587,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z961 91),(R (R Z5267 u63 63) u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1952,Z6919,Z1952,Z1952⟩,⟨Z2661,(R Z7458 u95 95),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),Z3799,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1181 u95 95),(R Z5801 u63 63),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2183 106),(R Z7044 u95 95),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7655 u88 88) u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z638,(R Z4512 u63 63),Z638,Z638⟩,⟨(R u96 Z1432 96),Z6545,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2334,Z7167,Z2334,Z2334⟩,⟨(R u121 Z3039 121),Z7812,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z781 u32 32),(R Z4951 u63 63),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1814 u103 103),Z6833,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2484,Z7357,Z2484,Z2484⟩⟩,⟨⟨Z250,Z3641,Z250,Z250⟩,⟨(R u68 Z1010 68),Z5394,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,Z6941,Z1975,Z1975⟩,⟨(R u120 Z2705 120),(R Z7501 u88 88),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u106 Z482 106),Z3861,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1280 121),(R Z5856 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z7070 u88 88),Z2220,Z2220⟩,⟨(R u57 Z2920 57),Z7694,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z657,(R Z4726 u63 63),Z657,Z657⟩,⟨(R Z1496 u95 95),Z6724,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2363,Z7196,Z2363,Z2363⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3471,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u65 Z851 65),(R Z5055 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z6864,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7393,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z309,Z3691,Z309,Z309⟩,⟨Z1076,(R Z5565 u63 63),Z1076,Z1076⟩,⟨(R u120 Z2070 120),Z6982,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2741 117),(R Z7533 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z541,Z4068,Z541,Z541⟩,⟨Z1334,Z6106,Z1334,Z1334⟩,⟨Z2247,(R Z7098 u95 95),Z2247,Z2247⟩,⟨(R u121 Z2942 121),(R Z7737 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z675,(R Z4776 u78 78),Z675,Z675⟩,⟨(R u96 Z1528 96),Z6744,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2402,Z7254,Z2402,Z2402⟩,Z3183⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3531,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z908,(R Z5114 u63 63),Z908,Z908⟩,⟨(R u117 Z1914 117),Z6896,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2607,(R Z7431 u88 88),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z351 4),Z3741,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1126 u88 88),(R Z5686 u63 63),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2163 106),(R Z7005 u95 95),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2763 53),(R Z7601 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4252 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6284,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u106 Z2282 106),(R Z7128 u95 95),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7769 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z717,(R Z4846 u78 78),Z717,Z717⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6774,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2439,Z7290,Z2439,Z2439⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z749,Z4905,Z749,Z749⟩,⟨(R u106 Z1749 106),Z6803,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2465,(R Z7338 u88 88),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z208 65),Z3594,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z976 4),(R Z5311 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,(R Z6923 u95 95),Z1961,Z1961⟩,⟨Z2668,Z7468,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),Z3805,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5816 u63 63),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2187 106),Z7055,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u117 Z2847 117),(R Z7660 u88 88),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z644,(R Z4618 u63 63),Z644,Z644⟩,⟨(R u96 Z1438 96),Z6561,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2344,Z7177,Z2344,Z2344⟩,⟨(R u64 Z3069 64),Z7828,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z790 96),Z4994,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1818,Z6837,Z1818,Z1818⟩,⟨Z2491,(R Z7365 u95 95),Z2491,Z2491⟩⟩,⟨⟨Z264,Z3647,Z264,Z264⟩,⟨(R u53 Z1027 53),Z5403,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,Z6952,Z1986,Z1986⟩,⟨(R u53 Z2722 53),(R Z7509 u88 88),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z506,Z3874,Z506,Z506⟩,⟨Z1302,(R Z5868 u63 63),Z1302,Z1302⟩,⟨Z2224,Z7075,Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z7703 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z661,(R Z4731 u63 63),Z661,Z661⟩,⟨Z1500,Z6728,Z1500,Z1500⟩,⟨(R u106 Z2375 106),Z7211,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3491,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z882,Z5074,Z882,Z882⟩,⟨(R u68 Z1859 68),Z6871,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7401,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z329 u103 103),Z3721,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1093,(R Z5576 u63 63),Z1093,Z1093⟩,⟨(R u120 Z2076 120),Z6988,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2745 117),(R Z7537 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4120 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,Z6193,Z1338,Z1338⟩,⟨(R Z2264 u42 42),(R Z7111 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2946,Z7750,Z2946,Z2946⟩⟩,⟨⟨Z705,(R Z4782 u78 78),Z705,Z705⟩,⟨(R u96 Z1537 96),Z6749,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2408,(R Z7261 u95 95),Z2408,Z2408⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3545,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z916,(R Z5164 u63 63),Z916,Z916⟩,⟨Z1929,Z6902,Z1929,Z1929⟩,⟨Z2613,(R Z7444 u95 95),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z365 68),Z3759,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1135,Z5705,Z1135,Z1135⟩,⟨(R u106 Z2169 106),Z7017,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7634 u88 88) u95 95),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4376,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,(R Z6316 u95 95),Z1394,Z1394⟩,⟨Z2295,Z7134,Z2295,Z2295⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7779 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z721,(R (R (R Z4858 u63 63) u78 78) u103 103),Z721,Z721⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u103 103),Z7297,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z729,(R Z4881 u78 78),Z729,Z729⟩,⟨Z1713,Z6786,Z1713,Z1713⟩,⟨Z2454,Z7304,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z171 68),Z3566,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z942 u27 27),(R Z5182 u63 63),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1939,(R Z6908 u95 95),Z1939,Z1939⟩,⟨Z2645,Z7450,Z2645,Z2645⟩⟩,⟨⟨(R Z384 u88 88),Z3778,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1167,(R (R Z5731 u63 63) u103 103),Z1167,Z1167⟩,⟨(R u106 Z2176 106),Z7024,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2788 117),(R Z7641 u88 88),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z603,Z4400,Z603,Z603⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6453 u88 88),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2320,(R Z7142 u95 95),Z2320,Z2320⟩,⟨(R u121 Z3026 121),(R Z7788 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z756 u95 95),(R Z4920 u63 63),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1782,(R Z6822 u88 88),Z1782,Z1782⟩,⟨(R u64 Z2470 64),Z7348,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z986 4),Z5355,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z6932,Z1968,Z1968⟩,⟨Z2694,Z7476,Z2694,Z2694⟩⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,⟨(R u121 Z1268 121),Z5835,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z7062,Z2198,Z2198⟩,⟨(R u120 (R Z2908 u88 88) 120),(R Z7671 u88 88),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4672 u63 63),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1470,Z6714,Z1470,Z1470⟩,⟨Z2350,Z7184,Z2350,Z2350⟩,Z3086⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3456,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z806 u78 78),(R Z5028 u63 63),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1831 4),Z6845,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2502,Z7379,Z2502,Z2502⟩⟩,⟨⟨(R Z279 u78 78),Z3675,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1058 117),Z5529,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,Z6968,Z2030,Z2030⟩,⟨(R u53 Z2732 53),Z7518,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3879,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1316,Z5970,Z1316,Z1316⟩,⟨Z2236,Z7080,Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z7724,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z666,(R Z4754 u78 78),Z666,Z666⟩,⟨Z1509,(R Z6736 u88 88),Z1509,Z1509⟩,⟨Z2382,(R Z7233 u88 88),Z2382,Z2382⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3500,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z890,Z5085,Z890,Z890⟩,⟨Z1871,Z6879,Z1871,Z1871⟩,⟨Z2582,Z7417,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z335 4),Z3730,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1107,(R Z5656 u103 103),Z1107,Z1107⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6996,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2751 117),(R Z7573 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4179,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1375 91),Z6236,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2270 106),Z7118,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2953 57),Z7757,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,(R (R Z4798 u63 63) u78 78),Z710,Z710⟩,⟨(R (R (R Z1576 u27 27) u32 32) u63 63),Z6764,(R (R (R Z1576 u27 27) u32 32) u63 63),(R (R (R Z1576 u27 27) u32 32) u63 63)⟩,⟨Z2419,Z7275,Z2419,Z2419⟩,(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z735,(R Z4889 u78 78),Z735,Z735⟩,⟨Z1735,Z6790,Z1735,Z1735⟩,⟨Z2458,Z7317,Z2458,Z2458⟩⟩,⟨⟨Z175,Z3583,Z175,Z175⟩,⟨(R u91 Z954 91),(R Z5207 u63 63),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1949,Z6913,Z1949,Z1949⟩,⟨Z2649,(R Z7455 u95 95),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1178 u88 88),(R (R Z5751 u63 63) u103 103),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u106 Z2180 106),Z7038,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u53 Z2819 53),(R Z7648 u88 88),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z615,(R Z4418 u63 63),Z615,Z615⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6533 u95 95),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2325,Z7163,Z2325,Z2325⟩,⟨(R u121 Z3036 121),Z7798,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z762,Z4938,Z762,Z762⟩,⟨Z1799,(R Z6827 u88 88),Z1799,Z1799⟩,⟨(R u64 Z2474 64),Z7354,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z242,Z3635,Z242,Z242⟩,⟨(R u68 Z999 68),(R (R Z5372 u63 63) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,(R Z6937 u95 95),Z1972,Z1972⟩,⟨(R u120 Z2699 120),Z7483,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z466 u42 42),Z3840,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5846 u63 63),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2216,Z7066,Z2216,Z2216⟩,⟨(R u57 Z2916 57),(R Z7682 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z654,(R Z4692 u63 63),Z654,Z654⟩,⟨Z1479,(R Z6719 u88 88),Z1479,Z1479⟩,⟨Z2357,(R Z7190 u88 88),Z2357,Z2357⟩,Z3093⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3467,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z843 65),(R Z5041 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),(R Z6852 u95 95),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2506 u128 128),Z7389,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z301,Z3683,Z301,Z301⟩,⟨(R u117 Z1065 117),Z5560,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2055 u56 56),(R Z6976 u88 88),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2738 117),Z7527,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z532,(R (R Z4046 u63 63) u78 78),Z532,Z532⟩,⟨Z1326,Z6061,Z1326,Z1326⟩,⟨Z2240,Z7087,Z2240,Z2240⟩,⟨(R u121 Z2938 121),(R Z7734 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z670,(R (R Z4767 u63 63) u78 78),Z670,Z670⟩,⟨Z1519,Z6741,Z1519,Z1519⟩,⟨(R u106 Z2391 106),(R Z7248 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3506,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z901,Z5108,Z901,Z901⟩,⟨(R u117 Z1903 117),Z6888,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2600,(R Z7428 u88 88),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z345 4),Z3737,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1122,Z5680,Z1122,Z1122⟩,⟨(R u121 Z2125 121),(R Z7002 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2760 53),Z7593,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4246,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1387 91),(R Z6260 u95 95),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2279 106),Z7124,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7763,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z714,(R (R Z4825 u63 63) u78 78),Z714,Z714⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z6769,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2433,Z7284,Z2433,Z2433⟩,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z742,(R Z4901 u78 78),Z742,Z742⟩,⟨(R u106 Z1743 106),Z6798,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u64 Z2462 64),Z7329,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3589,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z966,(R Z5284 u63 63),Z966,Z966⟩,⟨Z1954,(R Z6920 u88 88),Z1954,Z1954⟩,⟨Z2662,(R Z7459 u95 95),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z422 65),Z3800,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1183,(R Z5806 u63 63),Z1183,Z1183⟩,⟨(R u106 Z2184 106),Z7049,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7656 u88 88) u95 95),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z639,(R Z4548 u103 103),Z639,Z639⟩,⟨(R u96 Z1433 96),Z6549,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2336,Z7168,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7823,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z782 u32 32),Z4976,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1815,Z6834,Z1815,Z1815⟩,⟨Z2485,Z7358,Z2485,Z2485⟩⟩,⟨⟨Z251,Z3642,Z251,Z251⟩,⟨(R u68 Z1012 68),(R Z5396 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1976,Z6942,Z1976,Z1976⟩,⟨(R u120 Z2709 120),(R (R Z7503 u88 88) u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z487 u78 78),Z3866,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R Z5861 u63 63),Z1288,Z1288⟩,⟨Z2221,Z7071,Z2221,Z2221⟩,⟨(R u57 Z2926 57),(R Z7700 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z658,(R Z4728 u63 63),Z658,Z658⟩,⟨(R Z1497 u95 95),Z6725,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2364,Z7198,Z2364,Z2364⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3472,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u65 Z854 65),(R Z5056 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),Z6865,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7395,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z315,Z3692,Z315,Z315⟩,⟨Z1087,Z5570,Z1087,Z1087⟩,⟨Z2071,(R Z6983 u95 95),Z2071,Z2071⟩,⟨(R u117 Z2742 117),(R Z7534 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,⟨Z1335,Z6110,Z1335,Z1335⟩,⟨Z2248,Z7103,Z2248,Z2248⟩,⟨(R u121 Z2943 121),(R Z7738 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z676,(R Z4777 u78 78),Z676,Z676⟩,⟨(R u96 Z1530 96),Z6745,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2403,(R Z7257 u95 95),Z2403,Z2403⟩,Z3203⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3533,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z911,Z5135,Z911,Z911⟩,⟨(R u117 Z1917 117),Z6897,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2608,(R Z7435 u95 95),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z352 4),Z3749,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1128 u88 88),Z5691,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2164 106),(R Z7006 u95 95),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7602 u95 95),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4258,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1391 91),Z6288,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2284 106),Z7131,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2979 121),(R Z7771 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z718,(R Z4847 u78 78),Z718,Z718⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6775,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2440,Z7294,Z2440,Z2440⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z752 u95 95),Z4907,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u106 Z1752 106),(R Z6806 u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u64 Z2466 64),(R Z7339 u88 88),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3595,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z978 4),(R Z5312 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,Z6926,Z1962,Z1962⟩,⟨Z2669,Z7470,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z3806,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5821,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2188 106),(R Z7056 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u120 Z2891 120),(R Z7662 u88 88),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z645,(R Z4620 u63 63),Z645,Z645⟩,⟨(R u96 Z1439 96),(R Z6580 u95 95),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2345,Z7178,Z2345,Z2345⟩,⟨(R u64 Z3070 64),Z7833,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3445,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z792 96),Z4999,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1822 4),(R Z6839 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2493,(R Z7366 u95 95),Z2493,Z2493⟩⟩,⟨⟨Z270,Z3649,Z270,Z270⟩,⟨(R u53 Z1032 53),(R Z5407 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,Z6956,Z1995,Z1995⟩,⟨(R u53 Z2723 53),(R Z7510 u88 88),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3875,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1305,(R Z5872 u63 63),Z1305,Z1305⟩,⟨Z2225,Z7076,Z2225,Z2225⟩,⟨(R u121 Z2930 121),Z7708,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z662,(R Z4732 u63 63),Z662,Z662⟩,⟨Z1505,Z6732,Z1505,Z1505⟩,⟨Z2376,Z7212,Z2376,Z2376⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3493,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z885,Z5076,Z885,Z885⟩,⟨(R u68 Z1860 68),Z6874,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7402 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z330 u103 103),Z3725,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1097,(R Z5580 u63 63),Z1097,Z1097⟩,⟨(R Z2078 u103 103),Z6989,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2747 117),Z7549,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4126,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,Z6220,Z1339,Z1339⟩,⟨(R Z2265 u42 42),(R Z7113 u88 88),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z2947 57),Z7751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,(R (R Z4783 u63 63) u78 78),Z706,Z706⟩,⟨(R u96 Z1539 96),(R Z6752 u88 88),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2410,(R Z7262 u95 95),Z2410,Z2410⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3546,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z917,Z5169,Z917,Z917⟩,⟨Z1931,Z6903,Z1931,Z1931⟩,⟨Z2623,Z7445,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z367 68),Z3761,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1137,(R Z5706 u63 63),Z1137,Z1137⟩,⟨(R u106 Z2171 106),Z7018,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2784 117),(R Z7635 u88 88),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4380 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,Z6340,Z1410,Z1410⟩,⟨Z2299,(R Z7137 u95 95),Z2299,Z2299⟩,⟨Z2999,(R Z7782 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4874 u78 78),Z722,Z722⟩,⟨(R u65 Z1698 65),(R Z6781 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u103 103),(R Z7298 u95 95),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z731,(R (R Z4882 u63 63) u78 78),Z731,Z731⟩,⟨Z1715,Z6787,Z1715,Z1715⟩,⟨Z2455,Z7305,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z172 68),Z3568,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z945 91),(R Z5186 u63 63),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1942,Z6910,Z1942,Z1942⟩,⟨Z2646,Z7451,Z2646,Z2646⟩⟩,⟨⟨Z387,Z3780,Z387,Z387⟩,⟨Z1174,(R (R Z5737 u63 63) u103 103),Z1174,Z1174⟩,⟨(R u106 Z2177 106),Z7027,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2789 117),(R (R Z7643 u88 88) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z607,Z4412,Z607,Z607⟩,⟨(R u91 Z1424 91),(R Z6477 u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2321,Z7154,Z2321,Z2321⟩,⟨(R u121 Z3027 121),(R Z7789 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z757 u95 95),Z4928,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1787,(R Z6824 u88 88),Z1787,Z1787⟩,⟨(R u64 Z2471 64),Z7349,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z225,Z3620,Z225,Z225⟩,⟨(R u4 Z987 4),Z5358,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,Z6933,Z1969,Z1969⟩,⟨Z2696,Z7479,Z2696,Z2696⟩⟩,⟨⟨Z452,Z3835,Z452,Z452⟩,⟨(R u121 Z1270 121),(R Z5836 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z7063,Z2207,Z2207⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z7674 u88 88),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4683,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1471,Z6715,Z1471,Z1471⟩,⟨Z2351,Z7185,Z2351,Z2351⟩,Z3087⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3458,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z811,Z5033,Z811,Z811⟩,⟨(R u4 Z1833 4),(R Z6848 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2503 u128 128),Z7384,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3677,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1059 117),(R Z5531 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2032,(R Z6972 u88 88),Z2032,Z2032⟩,⟨(R u53 Z2735 53),(R Z7522 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3881,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1317,Z5989,Z1317,Z1317⟩,⟨Z2237,(R Z7083 u88 88),Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z7727,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z667,(R Z4756 u78 78),Z667,Z667⟩,⟨Z1510,Z6737,Z1510,Z1510⟩,⟨(R u106 Z2385 106),(R Z7234 u88 88),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3501,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z892,Z5086,Z892,Z892⟩,⟨(R u53 Z1874 53),Z6884,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2585,Z7420,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z339 4),Z3732,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1110,(R Z5660 u103 103),Z1110,Z1110⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6997,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2752 117),(R Z7574 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4182,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1376 91),(R Z6248 u88 88),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2271 106),(R Z7119 u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2955 57),Z7759,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z711,(R Z4819 u78 78),Z711,Z711⟩,⟨(R (R (R Z1578 u27 27) u32 32) u63 63),Z6766,(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,⟨Z2428,Z7279,Z2428,Z2428⟩,(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z736,(R (R Z4893 u63 63) u78 78),Z736,Z736⟩,⟨(R Z1736 u42 42),Z6791,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2459,(R Z7320 u88 88),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z176 1),Z3585,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z956,(R Z5234 u63 63),Z956,Z956⟩,⟨Z1950,Z6914,Z1950,Z1950⟩,⟨Z2658,(R Z7456 u95 95),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5752 u63 63) u103 103),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u106 Z2181 106),(R Z7041 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u53 Z2822 53),(R Z7649 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z621,(R Z4420 u63 63),Z621,Z621⟩,⟨(R u91 Z1429 91),Z6537,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2328,Z7164,Z2328,Z2328⟩,⟨(R u121 Z3037 121),Z7805,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z779 u32 32),Z4943,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,Z6829,Z1805,Z1805⟩,⟨Z2476,Z7355,Z2476,Z2476⟩⟩,⟨⟨Z248,Z3637,Z248,Z248⟩,⟨(R u68 Z1004 68),(R Z5389 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,Z6939,Z1973,Z1973⟩,⟨(R u120 Z2703 120),Z7484,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5851 u63 63),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,Z7068,Z2217,Z2217⟩,⟨(R u57 Z2917 57),(R Z7688 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z655,(R Z4706 u63 63),Z655,Z655⟩,⟨Z1481,Z6721,Z1481,Z1481⟩,⟨Z2358,Z7192,Z2358,Z2358⟩,Z3094⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3469,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z845 65),(R Z5046 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),(R Z6853 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7390,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z302,Z3684,Z302,Z302⟩,⟨(R u117 Z1067 117),Z5563,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2056 u56 56),(R Z6978 u88 88),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2739 117),Z7528,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4047 u63 63) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1328,Z6085,Z1328,Z1328⟩,⟨Z2241,Z7090,Z2241,Z2241⟩,⟨(R u121 Z2940 121),(R Z7735 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,(R (R Z4773 u78 78) u103 103),Z671,Z671⟩,⟨Z1520,Z6742,Z1520,Z1520⟩,⟨(R Z2398 u78 78),Z7250,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3158⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3527,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z903,Z5112,Z903,Z903⟩,⟨(R u117 Z1905 117),Z6891,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2601,(R Z7429 u88 88),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z346 4),Z3738,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1124 u88 88),Z5684,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 Z2126 121),(R Z7003 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2761 53),Z7594,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4248,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6276,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2280 106),Z7125,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2976 121),Z7764,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z715,(R Z4841 u78 78),Z715,Z715⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z6770 u95 95),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2434,Z7287,Z2434,Z2434⟩,(R u64 (R (R (R Z3288 u32 32) u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z744,(R (R Z4902 u63 63) u78 78),Z744,Z744⟩,⟨Z1744,Z6800,Z1744,Z1744⟩,⟨Z2463,(R Z7333 u88 88),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z206 65),Z3591,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z970,(R Z5291 u63 63),Z970,Z970⟩,⟨Z1957,Z6921,Z1957,Z1957⟩,⟨Z2665,Z7461,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3801,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),(R Z5810 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2185 106),Z7050,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u117 Z2843 117),(R (R Z7657 u88 88) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z640,(R (R Z4550 u63 63) u103 103),Z640,Z640⟩,⟨Z1435,Z6553,Z1435,Z1435⟩,⟨Z2339,Z7173,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7825,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z783 u32 32),Z4977,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1816 u103 103),Z6835,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2487,Z7359,Z2487,Z2487⟩⟩,⟨⟨Z254,Z3644,Z254,Z254⟩,⟨(R u68 Z1016 68),Z5401,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,Z6943,Z1982,Z1982⟩,⟨(R u120 Z2710 120),(R Z7507 u88 88),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,⟨Z1299,(R Z5862 u63 63),Z1299,Z1299⟩,⟨Z2222,Z7072,Z2222,Z2222⟩,⟨(R u57 Z2927 57),(R Z7701 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z659,(R Z4729 u63 63),Z659,Z659⟩,⟨Z1498,Z6726,Z1498,Z1498⟩,⟨Z2368,Z7199,Z2368,Z2368⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3488,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z859,Z5070,Z859,Z859⟩,⟨(R u68 Z1854 68),Z6869,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7398,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z321,Z3696,Z321,Z321⟩,⟨Z1088,(R Z5571 u63 63),Z1088,Z1088⟩,⟨(R u120 Z2072 120),Z6985,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2743 117),(R Z7535 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4116,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,Z6129,Z1336,Z1336⟩,⟨Z2249,(R Z7108 u88 88),Z2249,Z2249⟩,⟨(R u121 Z2944 121),Z7745,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z677,(R Z4779 u78 78),Z677,Z677⟩,⟨Z1533,Z6746,Z1533,Z1533⟩,⟨Z2405,(R Z7259 u95 95),Z2405,Z2405⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3534,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z913,(R Z5137 u63 63),Z913,Z913⟩,⟨(R Z1919 u103 103),Z6898,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2610,Z7439,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1129,(R Z5692 u63 63),Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z7009,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7620,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z4306,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6309,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2287,Z7132,Z2287,Z2287⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7772 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z719,(R (R Z4848 u63 63) u78 78),Z719,Z719⟩,⟨Z1659,Z6776,Z1659,Z1659⟩,⟨Z2443,(R Z7295 u88 88),Z2443,Z2443⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z753,Z4912,Z753,Z753⟩,⟨(R u106 Z1755 106),(R Z6809 u95 95),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2467,(R Z7340 u88 88),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z213 65),Z3596,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z980 4),Z5333,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z6927,Z1963,Z1963⟩,⟨Z2690,Z7472,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z431 65),Z3809,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5822 u63 63),Z1235,Z1235⟩,⟨Z2189,Z7057,Z2189,Z2189⟩,⟨(R u120 Z2897 120),(R Z7665 u88 88),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4646 u63 63),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1447,(R Z6588 u95 95),Z1447,Z1447⟩,⟨Z2346,(R Z7179 u95 95),Z2346,Z2346⟩,⟨(R u64 Z3071 64),Z7834,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3451,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z794 96),Z5000,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u4 Z1825 4),Z6842,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2495,(R Z7367 u95 95),Z2495,Z2495⟩⟩,⟨⟨(R Z275 u78 78),Z3651,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u53 Z1038 53),(R Z5411 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z6961,Z1998,Z1998⟩,⟨(R u53 Z2724 53),Z7512,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z515,Z3876,Z515,Z515⟩,⟨Z1310,Z5914,Z1310,Z1310⟩,⟨Z2228,Z7077,Z2228,Z2228⟩,⟨(R u121 Z2931 121),Z7710,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z663,(R Z4734 u78 78),Z663,Z663⟩,⟨Z1506,Z6733,Z1506,Z1506⟩,⟨Z2377,Z7224,Z2377,Z2377⟩,Z3105⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3495,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z887,Z5080,Z887,Z887⟩,⟨(R u68 Z1862 68),Z6875,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2560,(R Z7411 u88 88),Z2560,Z2560⟩⟩,⟨⟨(R Z332 u103 103),Z3726,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1098,Z5584,Z1098,Z1098⟩,⟨(R u57 Z2095 57),(R Z6992 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2748 117),Z7557,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4134,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,Z6222,Z1340,Z1340⟩,⟨Z2267,(R Z7114 u88 88),Z2267,Z2267⟩,⟨(R u57 Z2948 57),Z7752,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z707,(R Z4785 u78 78),Z707,Z707⟩,⟨(R u96 Z1541 96),(R Z6755 u95 95),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2412,Z7268,Z2412,Z2412⟩,Z3209⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3547,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z938 u27 27),(R Z5171 u63 63),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1933,Z6904,Z1933,Z1933⟩,⟨Z2634,Z7447,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z371 68),Z3763,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1146,(R Z5707 u63 63),Z1146,Z1146⟩,⟨(R u106 Z2173 106),Z7019,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2785 117),(R Z7638 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z595,Z4388,Z595,Z595⟩,⟨(R (R Z1415 u27 27) u32 32),Z6361,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2316,(R Z7139 u95 95),Z2316,Z2316⟩,⟨(R u57 Z3001 57),(R Z7783 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z723,(R (R Z4875 u63 63) u78 78),Z723,Z723⟩,⟨(R u65 Z1700 65),Z6782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u103 103),Z7301,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z732,(R Z4887 u78 78),Z732,Z732⟩,⟨Z1724,Z6788,Z1724,Z1724⟩,⟨Z2456,Z7310,Z2456,Z2456⟩⟩,⟨⟨(R u68 Z173 68),Z3581,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z948 91),(R Z5191 u63 63),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1946,Z6911,Z1946,Z1946⟩,⟨Z2647,(R Z7453 u95 95),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z3783,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5742 u63 63) u103 103),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u106 Z2178 106),Z7028,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2806,(R Z7645 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z608,Z4414,Z608,Z608⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6493,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2322,Z7158,Z2322,Z2322⟩,⟨(R u121 Z3028 121),(R Z7791 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z4930,Z758,Z758⟩,⟨Z1788,(R Z6825 u88 88),Z1788,Z1788⟩,⟨Z2472,Z7350,Z2472,Z2472⟩⟩,⟨⟨Z228,Z3632,Z228,Z228⟩,⟨(R u4 Z989 4),Z5360,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,(R Z6934 u88 88),Z1970,Z1970⟩,⟨(R u120 Z2697 120),Z7480,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z462 u42 42),Z3837,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),(R Z5837 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z7064,Z2210,Z2210⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z7678 u88 88),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z651,Z4686,Z651,Z651⟩,⟨Z1472,Z6716,Z1472,Z1472⟩,⟨Z2352,Z7188,Z2352,Z2352⟩,Z3088⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3462,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R Z6850 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2504 u128 128),Z7385,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z281,Z3680,Z281,Z281⟩,⟨(R u117 Z1062 117),(R (R Z5541 u63 63) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2041,(R (R Z6973 u88 88) u95 95),Z2041,Z2041⟩,⟨(R u53 Z2736 53),Z7525,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3891,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1320,Z6020,Z1320,Z1320⟩,⟨Z2238,Z7085,Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z7728,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z668,(R Z4761 u78 78),Z668,Z668⟩,⟨Z1517,Z6738,Z1517,Z1517⟩,⟨(R u106 Z2386 106),(R Z7235 u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3503,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z895,(R Z5087 u63 63),Z895,Z895⟩,⟨(R u53 Z1879 53),Z6885,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2598,(R Z7424 u88 88),Z2598,Z2598⟩⟩,⟨⟨(R u4 Z340 4),Z3733,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1119,(R (R Z5662 u63 63) u103 103),Z1119,Z1119⟩,⟨(R u121 Z2121 121),Z6998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2758 53),(R Z7575 u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4184,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1377 91),Z6252,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2272 106),Z7122,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2973 121),Z7760,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z712,(R Z4823 u78 78),Z712,Z712⟩,⟨(R u96 Z1644 96),(R Z6767 u88 88),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2430,Z7280,Z2430,Z2430⟩,(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z738,(R Z4896 u78 78),Z738,Z738⟩,⟨(R Z1737 u42 42),Z6796,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u64 Z2460 64),(R Z7323 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3586,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z958 91),(R Z5257 u63 63),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1951,Z6917,Z1951,Z1951⟩,⟨Z2660,(R Z7457 u95 95),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z418 65),Z3794,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5795 u63 63),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u106 Z2182 106),Z7043,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7654 u88 88) u95 95),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z637,(R Z4510 u63 63),Z637,Z637⟩,⟨(R u96 Z1431 96),Z6541,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2330,Z7165,Z2330,Z2330⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7810,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z780,Z4950,Z780,Z780⟩,⟨(R Z1813 u103 103),(R Z6830 u95 95),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2481,Z7356,Z2481,Z2481⟩⟩,⟨⟨Z249,Z3639,Z249,Z249⟩,⟨(R u68 Z1006 68),Z5392,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,Z6940,Z1974,Z1974⟩,⟨(R u120 Z2704 120),Z7499,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u106 Z476 106),Z3860,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1279 121),(R Z5852 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z7069,Z2219,Z2219⟩,⟨(R u57 Z2918 57),Z7693,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z656,(R Z4708 u63 63),Z656,Z656⟩,⟨(R Z1495 u95 95),(R Z6722 u95 95),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2362,(R Z7193 u95 95),Z2362,Z2362⟩,Z3098⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3470,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z849 65),(R Z5050 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z6860,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7392,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z303,Z3690,Z303,Z303⟩,⟨(R u117 Z1069 117),Z5564,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2068 120),(R Z6979 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2740 117),Z7529,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4048 u63 63) u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1331,Z6092,Z1331,Z1331⟩,⟨Z2242,(R Z7095 u88 88),Z2242,Z2242⟩,⟨(R u121 Z2941 121),(R Z7736 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z672,(R Z4775 u78 78),Z672,Z672⟩,⟨(R u96 Z1527 96),Z6743,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2401,Z7252,Z2401,Z2401⟩,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3530,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z905,Z5113,Z905,Z905⟩,⟨(R u117 Z1907 117),(R Z6892 u95 95),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2602,(R Z7430 u88 88),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z347 4),Z3739,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1125 u88 88),Z5685,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2128 121),(R Z7004 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2762 53),(R Z7600 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4250 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6280,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 Z2281 106),Z7126,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2977 121),Z7766,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z716,(R Z4842 u78 78),Z716,Z716⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z6773,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2437,Z7288,Z2437,Z2437⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z746,(R (R Z4903 u63 63) u78 78),Z746,Z746⟩,⟨(R u106 Z1746 106),Z6802,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u64 Z2464 64),(R (R Z7334 u88 88) u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3593,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z973 4),(R Z5297 u63 63),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z6922,Z1959,Z1959⟩,⟨Z2666,Z7466,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),(R Z5815 u63 63),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2186 106),Z7053,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u117 Z2845 117),(R (R Z7658 u88 88) u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z641,(R (R Z4552 u63 63) u103 103),Z641,Z641⟩,⟨Z1436,Z6557,Z1436,Z1436⟩,⟨Z2342,(R Z7176 u88 88),Z2342,Z2342⟩,⟨Z3052,Z7827,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z784 u32 32),(R Z4978 u63 63),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1817 u103 103),Z6836,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2489,(R Z7364 u95 95),Z2489,Z2489⟩⟩,⟨⟨Z257,Z3645,Z257,Z257⟩,⟨Z1023,(R Z5402 u63 63),Z1023,Z1023⟩,⟨Z1984,(R Z6950 u95 95),Z1984,Z1984⟩,⟨Z2716,(R Z7508 u88 88),Z2716,Z2716⟩⟩,⟨⟨Z500,Z3873,Z500,Z500⟩,⟨Z1300,(R Z5867 u63 63),Z1300,Z1300⟩,⟨Z2223,(R Z7073 u95 95),Z2223,Z2223⟩,⟨(R u57 Z2928 57),(R Z7702 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z660,(R Z4730 u63 63),Z660,Z660⟩,⟨(R Z1499 u95 95),Z6727,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2370 u42 42),(R Z7206 u95 95),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3102⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3489,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z864,(R Z5072 u63 63),Z864,Z864⟩,⟨(R u68 Z1857 68),Z6870,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7399 u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z328,Z3719,Z328,Z328⟩,⟨Z1090,Z5574,Z1090,Z1090⟩,⟨(R u120 Z2073 120),Z6987,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2744 117),(R Z7536 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4118 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,Z6156,Z1337,Z1337⟩,⟨(R Z2263 u42 42),(R (R Z7109 u88 88) u95 95),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2945 121),Z7749,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z678,(R Z4781 u78 78),Z678,Z678⟩,⟨Z1535,Z6748,Z1535,Z1535⟩,⟨Z2406,(R Z7260 u95 95),Z2406,Z2406⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3540,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z914,(R (R Z5147 u63 63) u103 103),Z914,Z914⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,⟨Z2611,Z7440,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z361 68),Z3758,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1134,(R Z5697 u63 63),Z1134,Z1134⟩,⟨(R u106 Z2167 106),Z7014,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7627,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4310 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z6314 u95 95),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2293,Z7133,Z2293,Z2293⟩,⟨(R u121 Z2981 121),(R Z7776 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z720,(R (R Z4857 u78 78) u103 103),Z720,Z720⟩,⟨(R u1 Z1663 1),Z6777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z7296,Z2446,Z2446⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z754 u95 95),Z4918,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1761,(R Z6819 u88 88),Z1761,Z1761⟩,⟨(R u64 Z2468 64),Z7343,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3606,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z982 4),Z5338,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,Z6928,Z1965,Z1965⟩,⟨(R Z2692 u56 56),Z7474,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5827 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z7058,Z2194,Z2194⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7667 u88 88),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4648 u63 63),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1450,(R Z6592 u95 95),Z1450,Z1450⟩,⟨Z2347,Z7182,Z2347,Z2347⟩,⟨Z3072,Z7837,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3452,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z803 96),(R Z5001 u63 63),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1827 4),Z6843,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,Z7373,Z2498,Z2498⟩⟩,⟨⟨(R Z276 u78 78),Z3671,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1053 117),(R Z5416 u63 63),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2001,Z6964,Z2001,Z2001⟩,⟨(R u53 Z2725 53),(R Z7513 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3877,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1311,Z5958,Z1311,Z1311⟩,⟨Z2233,Z7078,Z2233,Z2233⟩,⟨(R u121 Z2932 121),Z7719,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z664,(R (R Z4750 u63 63) u78 78),Z664,Z664⟩,⟨Z1507,Z6734,Z1507,Z1507⟩,⟨(R u106 Z2379 106),(R (R Z7229 u88 88) u95 95),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3496,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z888,Z5081,Z888,Z888⟩,⟨(R u68 Z1863 68),Z6876,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2576,Z7413,Z2576,Z2576⟩⟩,⟨⟨(R Z333 u103 103),Z3727,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1101,(R Z5585 u63 63),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6994,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2749 117),Z7561,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4143,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1369 91),Z6224,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2268 u42 42),(R Z7115 u88 88),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2950 57),Z7754,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z708,(R Z4792 u78 78),Z708,Z708⟩,⟨(R Z1551 u78 78),Z6760,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2414,Z7269,Z2414,Z2414⟩,Z3254⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3548,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z940,Z5176,Z940,Z940⟩,⟨Z1935,(R Z6905 u88 88),Z1935,Z1935⟩,⟨Z2635,Z7448,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z373 68),Z3775,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1153,(R Z5723 u103 103),Z1153,Z1153⟩,⟨(R u106 Z2174 106),Z7020,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2786 117),(R Z7639 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨(R (R Z1419 u27 27) u32 32),Z6388,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2318,(R Z7140 u95 95),Z2318,Z2318⟩,⟨(R u57 Z3002 57),(R Z7784 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z724,(R Z4876 u78 78),Z724,Z724⟩,⟨Z1706,Z6783,Z1706,Z1706⟩,⟨(R Z2452 u103 103),Z7302,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31811 ok31811)
