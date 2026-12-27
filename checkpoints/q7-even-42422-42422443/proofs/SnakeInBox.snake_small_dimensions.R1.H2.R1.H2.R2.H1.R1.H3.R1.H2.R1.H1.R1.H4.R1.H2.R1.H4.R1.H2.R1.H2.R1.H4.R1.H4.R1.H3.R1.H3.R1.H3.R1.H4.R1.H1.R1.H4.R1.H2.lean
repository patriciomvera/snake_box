import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s34452 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3162431) (lf 8560280124589605617686) (lf 90119)) (node (lf 10805821584) (lf 1144001175227121694) (lf 10805821584) (lf 10805821584)) (node (lf 139100906021037) (lf 9371981929517390020684) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 1022438074980466758) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3424627) (lf 999887084515213344) (lf 13624254603)) (node (lf 11879653543) (lf 1135001672419639340) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 139653412798566) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 6936768482219049484300) (lf 1859787) (lf 1859787))) (node (node (lf 3422740499) (lf 100064484311094) (lf 7674737344151785357360) (lf 3422740499)) (node (lf 97318524510351) (lf 8043600170231632674868) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 1022408384944848918) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798647) (lf 8191102044336818536462) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241345549) (lf 786437) (lf 6241345549) (lf 6241345549)) (node (lf 34638441930775) (lf 981884780768084022) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 1022439172210409508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 7674692292762348781588) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3539277) (lf 6936768489915630878746) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 6862972516317008347180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11732412989545260630046) (lf 125358150811726) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1062977070778040516) (lf 6051171644292049518604) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 8117396144929766834212) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 6863008546213539004462) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 990868890009976844) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147925139) (lf 981886982274367546) (lf 8560280143281303289912) (lf 12147925139)) (node (lf 1369121227708629008) (lf 112162266251316) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1712209) (lf 1130491477735243802) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 882783596854099982) (lf 1007675) (lf 1007675))) (node (node (lf 10478164998020239884300) (lf 1135033558995271782) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 31339772813337) (lf 9372080996614564446262) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 124806381420592) (lf 8389402717) (lf 8389402717)) (node (lf 3408159) (lf 6936669408524805292054) (lf 3408159) (lf 3408159)))) (node (node (node (lf 319495) (lf 3391835) (lf 936833390257618970) (lf 319495)) (node (lf 56628003266595) (lf 9371756731943835041836) (lf 56628003266595) (lf 56628003266595)) (node (lf 13624729795) (lf 1144040757645852758) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 8191020978444014092300) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113811198828687) (lf 810742499852582956) (lf 6936804525309719674918) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 9371783754641110941742) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 1022424877082640398) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 5903633721598635327502) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 13690830855) (lf 999907975236206654) (lf 1677910037)) (node (lf 12148170899) (lf 12080382004) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 1130525562596212762) (lf 1728659) (lf 1728659)) (node (lf 8523735103) (lf 675621312126959636) (lf 8523735103) (lf 8523735103))) (node (node (lf 52228882915343) (lf 7600842271570151194654) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638710399003) (lf 981886979791339578) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701903) (lf 1130517868027969592) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375405) (lf 6936723451720333836310) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3408231) (lf 8117315077937450762272) (lf 598041)) (node (lf 8486285992611741450374) (lf 9297996777246626889772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 139652607492186) (lf 56630151028807) (lf 56630151028807)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 95666572099630) (lf 828759092620623920) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 119858445107246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1022413882368851988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 6051252710184853962766) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 704519) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447603) (lf 9371783759039157452854) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856248672278) (lf 1130517866417356832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 6936714443421567451156) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076311) (lf 9371765731446508404766) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548349) (lf 9298086866831360507980) (lf 1548349) (lf 1548349)) (node (lf 140202699514015) (lf 124808529051710) (lf 140202699514015) (lf 140202699514015)) (node (lf 3408183) (lf 7674692293861860409366) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 6936696432321592819738) (lf 286731)) (node (lf 11476967587) (lf 9298140884738121613342) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 981897974504931406) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 990906273875329104) (lf 1892579) (lf 1892579))) (node (node (lf 11476885643) (lf 3449251) (lf 8191291205416773091360) (lf 11476885643)) (node (lf 12416524453) (lf 9371981911925203976236) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1022398488668962828) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 8191147079233580695564) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 12214255621) (lf 846777889176649784) (lf 12013707411)) (node (lf 131403384938639) (lf 9371765743541136310324) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 1130506870629826582) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023607) (lf 7674638246268285353998) (lf 2023607) (lf 2023607))) (node (node (lf 6241394709) (lf 139646903238752) (lf 6241394709) (lf 6241394709)) (node (lf 93696104730989123407855638) (lf 1026920777310273590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 124805710331942) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293461) (lf 882786895388983316) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8191147086930162090010) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 783720899605282860) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685025441) (lf 9372081009808703979598) (lf 12685025441) (lf 12685025441)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 3539327) (lf 8191201135623248773156) (lf 43433863553039)) (node (lf 11745452195) (lf 819750796135940142) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1130525561656688652) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8117504218126684389388) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 12482723845) (lf 990895278289043516) (lf 47830836387863)) (node (lf 11879702697) (lf 927840485727911988) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632502259728) (lf 846761398985261082) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056379) (lf 999877188910563342) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121435) (lf 16912523388) (lf 34636831121435) (lf 34636831121435)) (node (lf 1405154423445192728) (lf 918836585008037946) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353243) (lf 1022431476434206768) (lf 16980353243) (lf 16980353243)) (node (lf 3244321) (lf 6125039690877872898070) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3539291) (lf 8191237158922709663770) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 819749695953223724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530236715075) (lf 1026940568519573594) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282128667113555558440) (lf 6936651388628737638412) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842271574581174406) (lf 94566926172204) (lf 8560118003799113007142) (lf 7600842271574581174406)) (node (lf 95119232770189) (lf 9298077843139431333934) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1022431474152505358) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 6936651389728249266190) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 981897977524863054) (lf 1044956066809086014) (lf 3825410069)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (node (lf 1728709) (lf 1130494776672829472) (lf 1728709) (lf 1728709)) (node (lf 140204511772894) (lf 6789095454835348815892) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 52231030431767) (lf 9371729702649489375262) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124558541550600218) (lf 12483035194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 1130525564609478712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 6936768487716607623190) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3539303) (lf 8117360113933724549152) (lf 1384583)) (node (lf 1384489) (lf 8486430109994477797420) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 1144039658134208608) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 7674566187574735667212) (lf 811051) (lf 811051))) (node (node (lf 14026940559) (lf 11678048302) (lf 846773491130138672) (lf 14026940559)) (node (lf 8707709976289488437388) (lf 1135002771931267118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 1130511268542185492) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 720654009865863182) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 119853210615813) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99517816152213) (lf 9298077847537477845046) (lf 99517816152213) (lf 99517816152213)) (node (lf 52233044189211) (lf 1130525562998865952) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 6789149498030877360148) (lf 3260681) (lf 3260681))) (node (node (lf 999887088878043286) (lf 9297996769550045495326) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4094124077) (lf 981896875395989580) (lf 4094124077) (lf 4094124077)) (node (lf 1144036915530023070) (lf 138003473989694) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522871) (lf 882787994900611094) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 8191075029336124031002) (lf 1204357)) (node (lf 12013887651) (lf 1144001175227203614) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705591) (lf 1144027563506188366) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1130525566220091472) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5167521805) (lf 3391869) (lf 8191102056431446442020) (lf 5167521805)) (node (lf 15637881001) (lf 6715425586424339398702) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 1022407284762116108) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 8191183108030599725068) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 1144014369836744758) (lf 936849882932035640) (lf 14161207443)) (node (lf 1071953480082866318) (lf 837768493180338228) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 131405532684431) (lf 1022431474689376278) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023657) (lf 7305739393590442262542) (lf 2023657) (lf 2023657))) (node (node (lf 4093812749) (lf 15301910628) (lf 4093812749) (lf 4093812749)) (node (lf 100617327796375) (lf 1144014369366736950) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1130517866820010022) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277079) (lf 8117450179329202356244) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3244369) (lf 8191183115727181119514) (lf 565253)) (node (lf 125906229502117) (lf 6715425585324827770924) (lf 125906229502117) (lf 125906229502117)) (node (lf 12617973920) (lf 1144034160575987798) (lf 12617973920) (lf 12617973920)) (node (lf 108203214782563297027211302) (lf 5903624713299868942348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 86867861291013) (lf 999889283538468900) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 7527109347266800336942) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 1022401787338113038) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 5903624714399380570126) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517438318590189256710) (lf 1135009369000722437) (lf 8191291220809935880252) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 981883680853770292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912791199888) (lf 137999044558874) (lf 114912791199888) (lf 114912791199888)) (node (lf 114852565098911132447113276) (lf 8191246159524894654478) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52229017165847) (lf 17046683655) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416639145) (lf 927843783591706682) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 1022439173015715888) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 720658407912374294) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204807) (lf 3514795) (lf 8191345245313766752282) (lf 204807)) (node (lf 127004935774371) (lf 100067101294636) (lf 127004935774371) (lf 127004935774371)) (node (lf 11953940559313576148996) (lf 1144034160576036954) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 5903651734897633214476) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214731791) (lf 1026915279751708677) (lf 8191201136722760400934) (lf 2214731791)) (node (lf 130304007577765) (lf 113261375242286) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1130524462279262222) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 8117243010447808053262) (lf 974899) (lf 974899))) (node (node (lf 6107160603) (lf 13825531982) (lf 8117504250012521594950) (lf 6107160603)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810629) (lf 1130504672277626912) (lf 1810629) (lf 1810629)) (node (lf 3162371) (lf 8117261028144852451348) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550765582) (lf 9297969747952281223198) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399648923) (lf 125356808634426) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451359) (lf 1130517868296405052) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 6936804516513626652694) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92368641507460) (lf 3391851) (lf 846764695037116448) (lf 92368641507460)) (node (lf 7046766631) (lf 94564443144236) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 17046683744) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 6936714439023520940044) (lf 1941731) (lf 1941731))) (node (node (lf 11879587985) (lf 981883680853491717) (lf 8191201142220318539824) (lf 11879587985)) (node (lf 34637904994319) (lf 9371972905825460846638) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 1130524462681915412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 8191075022739054264334) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813717) (lf 14630821978) (lf 2214813717) (lf 2214813717)) (node (lf 103915996881045) (lf 113261912113206) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584816600607743361050) (lf 1022418281489170468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 1026932871938179148) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 127558583386174) (lf 6510338129) (lf 6510338129)) (node (lf 3277113) (lf 999881586957074454) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 6494001596149522546714) (lf 1204359)) (node (lf 55528894341157) (lf 126454441230366) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 9371927887421373104206) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307766132933) (lf 1044959922884509788) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552835723) (lf 3506557) (lf 8117360116132747804708) (lf 112711552835723)) (node (lf 3959791659) (lf 810743596881182766) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 1022420478901846028) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 8191201122429109239820) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 918836587625283642) (lf 8191237175415384080440) (lf 1220629)) (node (lf 26941189365777) (lf 7600977391653600460852) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781587041621250719886) (lf 1022439171270885398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16510681272) (lf 7305757407988951777294) (lf 16510681272) (lf 16510681272))) (node (node (lf 10478164982626674442252) (lf 1144039658738401380) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 1107986675685277846) (lf 126456051843126) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241869901) (lf 1044959919260631078) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 8191345242015231868948) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1613957) (lf 3424599) (lf 8191201130125690634266) (lf 1613957)) (node (lf 8412526040113556504708) (lf 8043591158634331406380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 139646433230934) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 666609714825691148) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124972175) (lf 10603446279) (lf 6936768496512700645414) (lf 113810124972175)) (node (lf 33538393350157) (lf 837765194645454894) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827885064449117683724) (lf 1022408384407977998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 7674512145478718750734) (lf 16040911055) (lf 16040911055))) (node (node (lf 86871553228934) (lf 981896877879017548) (lf 990899676335603774) (lf 86871553228934)) (node (lf 3959873587) (lf 981883681256456244) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1130517866014703642) (lf 6107619411) (lf 6107619411)) (node (lf 139104999932092) (lf 5903633724897170210836) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 17044242358287) (lf 9297933719155262193694) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515701) (lf 102261024538682) (lf 1515701) (lf 1515701)) (node (lf 53332690034719) (lf 124806918291512) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 6936714444521079078934) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204817) (lf 3457381) (lf 8117306070738196004896) (lf 204817)) (node (lf 127005338427555) (lf 837764094462738476) (lf 127005338427555) (lf 127005338427555)) (node (lf 15369543875) (lf 9371972930014716657754) (lf 15369543875) (lf 15369543875)) (node (lf 893027) (lf 693631312589963276) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 11543085063) (lf 7674737338654227218470) (lf 3288473613)) (node (lf 130304812884133) (lf 11677646894) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 1022399588717477908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395718072385586) (lf 6493947546356924235790) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 119855827861590) (lf 102815008776339) (lf 102815008776339)) (node (lf 64324987297813) (lf 837769592691966006) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960373522580) (lf 137999447212064) (lf 120960373522580) (lf 120960373522580)) (node (lf 3326211) (lf 720657308400746516) (lf 3326211) (lf 3326211))) (node (node (lf 88521357582479) (lf 8043600158137004769310) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126003273486450842) (lf 139650460008506) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364353055) (lf 1130525564877914172) (lf 69825364353055) (lf 69825364353055)) (node (lf 3375413) (lf 8191183113528157863958) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1812062219) (lf 3285391) (lf 882793492458749984) (lf 1812062219)) (node (lf 3825606697) (lf 8486484153190006341676) (lf 3825606697) (lf 3825606697)) (node (lf 126457663250566) (lf 138553766936676) (lf 126457663250566) (lf 126457663250566)) (node (lf 1958115) (lf 8191093036038052151308) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 1135006070465789957) (lf 990888681219276848) (lf 1204243)) (node (lf 34637770711055) (lf 139649654702126) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1022401787874983958) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800679) (lf 6936723447322287325198) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111373) (lf 1144034161046044762) (lf 1812111373) (lf 1812111373)) (node (lf 846776247694688404) (lf 1035927976699150390) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610379350171) (lf 1022424878559035428) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 828743699457835028) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 981871586225864734) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685107373) (lf 125358016593996) (lf 12685107373) (lf 12685107373)) (node (lf 53332555735073) (lf 1022439174357893188) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440955) (lf 8191246163922941165590) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286727) (lf 3309887) (lf 8560289131788860375062) (lf 286727)) (node (lf 2617548835) (lf 981871586628550686) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 138552156323916) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 1022439174492110918) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3473779) (lf 1044923081460006944) (lf 10403045515)) (node (lf 12416524455) (lf 1144008871808598060) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 9372081023002843512934) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 792710504392294412) (lf 1859755) (lf 1859755))) (node (node (lf 5570224147) (lf 981884783251111990) (lf 8191246178216592326704) (lf 5570224147)) (node (lf 97318524477583) (lf 819754094670823476) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606508239) (lf 1022413882503069718) (lf 131406606508239) (lf 131406606508239)) (node (lf 7986667575) (lf 6936768483318561112078) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241624091) (lf 1089632) (lf 6241624091) (lf 6241624091)) (node (lf 31339772698647) (lf 119858981978166) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 1044959919126413348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 8117414150532183326740) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3359055) (lf 792718200973688858) (lf 1335443)) (node (lf 99517145063587) (lf 7600842279266732589100) (lf 99517145063587) (lf 99517145063587)) (node (lf 11732696719070564040734) (lf 126457662455886) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1062977070778040484) (lf 6124958620587021942796) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 918828891447050372) (lf 3441023) (lf 8191183121224739258404) (lf 918828891447050372)) (node (lf 11611234467) (lf 7600878309163263246382) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1022438071088152588) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 999876089398935564) (lf 16980484269) (lf 16980484269))) (node (node (lf 98966046916740) (lf 102261024309253) (lf 882808885621538876) (lf 98966046916740)) (node (lf 97318524526761) (lf 9371864822732938641460) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412365) (lf 1022407285701640218) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072827) (lf 891790796243058702) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 1144040758115811430) (lf 1302559) (lf 1302559)) (node (lf 11511025036863824265240) (lf 7600977394952135344186) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369933) (lf 1022424879364341808) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 693636810148102166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 581639) (lf 3440987) (lf 990876586591371290) (lf 581639)) (node (lf 56628540203047) (lf 6863008545114027376684) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 16912449622) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 5903633720499123699724) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6420178585566483398790) (lf 819749699107340332) (lf 828753595062485030) (lf 6420178585566483398790)) (node (lf 97318390292645) (lf 918829987938271278) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1022425976594284558) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 6124994650483552600078) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214797335) (lf 1135019265344110668) (lf 990906273405468734) (lf 2214797335)) (node (lf 12550856883) (lf 1135006070466150452) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1044959918455324698) (lf 14698569923) (lf 14698569923)) (node (lf 8523604031) (lf 8117243013746342936596) (lf 8523604031) (lf 8523604031))) (node (node (lf 52231030431771) (lf 783713203023888414) (lf 52231030431771) (lf 52231030431771)) (node (lf 34638576115739) (lf 119859250413626) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332689936415) (lf 1022438074040942648) (lf 53332689936415) (lf 53332689936415)) (node (lf 3440941) (lf 7674593214670058078230) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3424615) (lf 6936768493214165762080) (lf 598057)) (node (lf 8486322021408760414342) (lf 9371783753541599313964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687899719) (lf 9372081016405773746266) (lf 56630687899719) (lf 56630687899719)) (node (lf 909387) (lf 6789122472035066576908) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 11677319173) (lf 8117396151526836600880) (lf 9731956877)) (node (lf 8707655931444491223180) (lf 9298140893534214635566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 1022420479438716948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 6125039686479826386958) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868947) (lf 1106006) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 918834385313693750) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 1022438072430329888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178761) (lf 7231862348601457147924) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 837756398552432670) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504365) (lf 9371873843126332932172) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790286) (lf 114357464334398) (lf 139652943790286) (lf 139652943790286)) (node (lf 3424567) (lf 8117414151631694954518) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 720660606935629850) (lf 286739)) (node (lf 12013838499) (lf 9371927861033094037534) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 113256140816462) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022438075651555408) (lf 1859779) (lf 1859779))) (node (node (lf 13624369291) (lf 3187075) (lf 8191345248612301635616) (lf 13624369291)) (node (lf 15637749925) (lf 138550008840236) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 1022399588180606988) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 6936804511016068513804) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 12214902838) (lf 8117414170323392626744) (lf 14161191059)) (node (lf 792729753094504590) (lf 7527109350565335220276) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 113813078204559) (lf 124804636590102) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114783975) (lf 8117360104038119899150) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093911053) (lf 139647037456480) (lf 4093911053) (lf 4093911053)) (node (lf 93696104703966975552176150) (lf 1035927976699232310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224362949183415074970) (lf 1022424878693253158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 936830091722735636) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3490127) (lf 6936804518712649908250) (lf 106501)) (node (lf 99517413531813) (lf 8486285994806401679404) (lf 99517413531813) (lf 99517413531813)) (node (lf 12416589985) (lf 119853210615894) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 8117206980551277395980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863536651) (lf 1089543) (lf 882795691482005540) (lf 43433863536651)) (node (lf 12550791339) (lf 8486322024702932336686) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 1044959917515800588) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 47830836371475) (lf 12483338298) (lf 999902477678002236) (lf 47830836371475)) (node (lf 11879702673) (lf 113261777895476) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632368042000) (lf 1022420479841370138) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 16912539772) (lf 52229017165851) (lf 52229017165851)) (node (lf 1405154423310975000) (lf 8412634134196832010298) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139103053766861) (lf 936845487771353136) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277089) (lf 6493974572352735019030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3195229) (lf 8117459189826991996954) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 8043600165833586163756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55530505183301) (lf 1035947767908532314) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621353597059530792) (lf 675616914080448524) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7600842271574514024582) (lf 981879282806915077) (lf 846767993571999782) (lf 7600842271574514024582)) (node (lf 103915460059277) (lf 9371864819434403758126) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 936826796073680910) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 675618013592076302) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 113256140750853) (lf 1044957166320730174) (lf 3825475609)) (node (lf 12550824083) (lf 9298194940028278063156) (lf 12550824083) (lf 12550824083)) (node (lf 1728661) (lf 1022413883174158368) (lf 1728661) (lf 1728661)) (node (lf 140204511707358) (lf 6936669407425293664276) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 52231030431759) (lf 6715425577628246376478) (lf 52231030431759) (lf 52231030431759)) (node (lf 94905178115550791936065562) (lf 1135009369001033786) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938719) (lf 1044959920468590648) (lf 52232909938719) (lf 52232909938719)) (node (lf 3457327) (lf 792716001950433302) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3228009) (lf 828750296527601696) (lf 1187973)) (node (lf 2751782949) (lf 113261241024556) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 15435874400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 8117288045344570212364) (lf 614443) (lf 614443))) (node (node (lf 10805715085) (lf 1144009971790233646) (lf 7305757426680649449520) (lf 10805715085)) (node (lf 1433647) (lf 1144009971320225838) (lf 1433647) (lf 1433647)) (node (lf 61029271347279) (lf 1022425976996937748) (lf 61029271347279) (lf 61029271347279)) (node (lf 1859763) (lf 7305631307199385174030) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 119855827910746) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 9371864823832450269238) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961290) (lf 1044959918857977888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 747678906165018644) (lf 3293449) (lf 3293449))) (node (node (lf 999887088878043278) (lf 9371783745845017919518) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 68723570860077) (lf 119860458373196) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943691934) (lf 122052435230782) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178809) (lf 891795194289569814) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 6936714446720102334490) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8486529181489698734110) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 981897974907617358) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 1044959922079203408) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5167751181) (lf 3416479) (lf 6936768495413189017636) (lf 5167751181)) (node (lf 8560118009301034123428) (lf 6862999539014284247086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 1022408384273760268) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 846753699920838668) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 1144014369970962486) (lf 990893079265787960) (lf 12013756563)) (node (lf 1071953480082833550) (lf 102266661453876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491791) (lf 1130517865746268182) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577798329) (lf 7674674275065304383502) (lf 16577798329) (lf 16577798329))) (node (node (lf 6241296397) (lf 15301640199) (lf 6241296397) (lf 6241296397)) (node (lf 135801968320663) (lf 8486529194683838267446) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1022438072832983078) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293463) (lf 8191237155624174780436) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3293521) (lf 846761396502233114) (lf 1155205)) (node (lf 6641602578041397330052) (lf 6862999537914772619308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12617908384) (lf 125351037239382) (lf 12617908384) (lf 12617908384)) (node (lf 131407277777063) (lf 6051198665889813790732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723237347941498886) (lf 86870479077406) (lf 8191246171619522560036) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 7600896323561772761134) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1022405085873045518) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 6124985643284297842702) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279848181766) (lf 1135009369605242938) (lf 8191345264005464424508) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 98962489655348) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 1022424877887946778) (lf 114912791199888) (lf 114912791199888)) (node (lf 139104127525053) (lf 8117504219226196017166) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 34636831121423) (lf 17046757502) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515703) (lf 8412643141396086767674) (lf 1515703) (lf 1515703)) (node (lf 53332690034775) (lf 1130525564072607792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7674566193072293806102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335879) (lf 3539297) (lf 8560280126788628873242) (lf 335879)) (node (lf 100617059377319) (lf 9371765739143089799212) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512800755716) (lf 8486529214475047567450) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241449) (lf 6493947545257412608012) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 1026915281966759980) (lf 936839987327385638) (lf 3288473615)) (node (lf 103915728511117) (lf 9298086850338686091310) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1022439170734014478) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 8191029986742780477454) (lf 811091) (lf 811091))) (node (node (lf 6107389979) (lf 1135020364721520718) (lf 8191291226307494019142) (lf 6107389979)) (node (lf 33538930286613) (lf 9372080995515052818484) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810581) (lf 1022420480244023328) (lf 1810581) (lf 1810581)) (node (lf 3195139) (lf 8191048004439824875540) (lf 3195139) (lf 3195139))) (node (node (lf 88521357615255) (lf 9371756724247253647390) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399583387) (lf 9371972912422530613306) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364418639) (lf 1022438074309378108) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 828744798969462806) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3457387) (lf 7674692299359418548256) (lf 1138699)) (node (lf 3288670245) (lf 11543429164) (lf 3288670245) (lf 3288670245)) (node (lf 113263053914246) (lf 1144052852273938528) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056429) (lf 7231862344203410636812) (lf 2056429) (lf 2056429))) (node (node (lf 14027071633) (lf 98962489376773) (lf 8560136023695180660784) (lf 14027071633)) (node (lf 34637770743847) (lf 126455514972206) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1022439171136667668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 6936714440123032567822) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214813709) (lf 14630838362) (lf 2214813709) (lf 2214813709)) (node (lf 846777897163571364) (lf 9371873831031705026614) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 104576584825607806998102042) (lf 1022420480512458788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 8117360107336654782484) (lf 3244301) (lf 3244301))) (node (node (lf 2214846489) (lf 927828391100006430) (lf 2214846489) (lf 2214846489)) (node (lf 8389107765) (lf 13690994764) (lf 8389107765) (lf 8389107765)) (node (lf 53332689952801) (lf 1022425980218163268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309881) (lf 1044917583901868054) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 747682204699901978) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 138549069316126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 13825212494) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 1044959923018727518) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552868493) (lf 3539325) (lf 8191147092427720228900) (lf 112711552868493)) (node (lf 3154468899) (lf 98967723868206) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 124803965501452) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 8560136003903971360780) (lf 16980484325) (lf 16980484325))) (node (node (lf 3556941843) (lf 102260353220613) (lf 8191246182614638837816) (lf 3556941843)) (node (lf 11215841098488869093392) (lf 918833285802065972) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297806) (lf 1130525562327777302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1024123) (lf 7674692289463813898254) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020239933460) (lf 15435874309) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1107986675685179542) (lf 9371981917422762115126) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369947) (lf 1022418282294476848) (lf 8389369947) (lf 8389369947)) (node (lf 3473693) (lf 5903651740395191353366) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3473751) (lf 8560136011600552755226) (lf 1105927)) (node (lf 8412526040113757855876) (lf 810742497369554988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 1144039658134208598) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198713999) (lf 10604306462) (lf 8117360117232259432486) (lf 113811198713999)) (node (lf 33538124849165) (lf 8412553062806469427246) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1022413881966198798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 8117234003248553295886) (lf 16040911023) (lf 16040911023))) (node (node (lf 100065692762246) (lf 112159246516300) (lf 999906875724562494) (lf 100065692762246)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 1022438072027676698) (lf 6107586579) (lf 6107586579)) (node (lf 1139548160517701820) (lf 6124994653782087483412) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636696870935) (lf 9371720695450234617886) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416622761) (lf 1026922976333447226) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001999) (lf 1022424879901212728) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 738672806421889046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3506533) (lf 8191093047033168429088) (lf 335889)) (node (lf 127005875298467) (lf 8043618180232095678508) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369609413) (lf 126458467762266) (lf 15369609413) (lf 15369609413)) (node (lf 1007725) (lf 7674539165976971395084) (lf 1007725) (lf 1007725))) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 8191291208715307974694) (lf 5435957261)) (node (lf 130303739076749) (lf 1135002771931185198) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1022401787740766228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056439) (lf 693632412101591054) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 9060483158) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025198314593337380) (lf 8412553067204515938358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 1022424878290599968) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 7674566191972782178324) (lf 3416479) (lf 3416479))) (node (node (lf 122606352326807) (lf 819742000042917918) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126003273486385306) (lf 9372080998813587701818) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202699612367) (lf 124807723647038) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424565) (lf 846759197478977558) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 891800691847708704) (lf 9597722763)) (node (lf 7046832169) (lf 119858310889516) (lf 7046832169) (lf 7046832169)) (node (lf 1035941177349128326) (lf 139653278580836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056431) (lf 6936723446222775697420) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 1144013270325116980) (lf 999895880608235568) (lf 1543675923)) (node (lf 91277957943850287122169894) (lf 9372080992216517935150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1022405086409916438) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523800663) (lf 747675607630135310) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093861909) (lf 1144034161180262490) (lf 4093861909) (lf 4093861909)) (node (lf 846777897163456660) (lf 12214517814) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510733439131) (lf 1022425978070679588) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 8117396136133673811988) (lf 3244303) (lf 3244303))) (node (node (lf 6509830169) (lf 86867861749790) (lf 6509830169) (lf 6509830169)) (node (lf 16980091067) (lf 9371972922318135263308) (lf 16980091067) (lf 16980091067)) (node (lf 6510321697) (lf 1130525565414785092) (lf 6510321697) (lf 6510321697)) (node (lf 3473723) (lf 8117504223624242528278) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 6493974574551758274586) (lf 548871)) (node (lf 87650737709102135901454371) (lf 8412697169198452523038) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091061) (lf 139651667968076) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 1130525565549002822) (lf 811043) (lf 811043))) (node (node (lf 11476787339) (lf 3506547) (lf 8191246169420499304480) (lf 11476787339)) (node (lf 15637749927) (lf 125355869110316) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 139654889193596) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 7674638245168773726220) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 100064484393014) (lf 8191291214212866113584) (lf 10134659219)) (node (lf 131403519221903) (lf 8486322028001467220020) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945487) (lf 1022418280549646358) (lf 122609573945487) (lf 122609573945487)) (node (lf 2089207) (lf 792711603903922190) (lf 2089207) (lf 2089207))) (node (node (lf 2214764557) (lf 1106016) (lf 2214764557) (lf 2214764557)) (node (lf 34638307581975) (lf 9298140897932261146678) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1022413883576811558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 8191201126827155750932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3408207) (lf 7674638252865355120666) (lf 1597587)) (node (lf 99517413499043) (lf 783720898934194220) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685090993) (lf 138552290541646) (lf 12685090993) (lf 12685090993)) (node (lf 1044961022799544484) (lf 6936615359831718608908) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 918828891648401540) (lf 3473791) (lf 846766894060372004) (lf 918828891648401540)) (node (lf 12550774955) (lf 819750795464851502) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 1130524462145044492) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 8117450174931155845132) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 102263507648570) (lf 891816085010497596) (lf 1237015)) (node (lf 11879702701) (lf 927840485056823348) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 1022408385213284378) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089211) (lf 936826793187852302) (lf 2089211) (lf 2089211))) (node (node (lf 18144022454295) (lf 1144040758250029158) (lf 18144022454295) (lf 18144022454295)) (node (lf 1405154423445291032) (lf 918836584336949306) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12839492374438441861196) (lf 1022425978875985968) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3522847) (lf 8117261029244364079126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3473755) (lf 999883785980330010) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 7527091331768779194412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 17046683734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 6051207673089068548108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600770206283894702214) (lf 837764092583575557) (lf 7674674288259443916838) (lf 7600770206283894702214)) (node (lf 103915728511147) (lf 8412634127599762243630) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 891790799799894030) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 6493929531958414721038) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 1144026464464650316) (lf 999913472794427454) (lf 3825410071)) (node (lf 12282388643) (lf 1144013269855109172) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1022407286104293408) (lf 14698569875) (lf 14698569875)) (node (lf 115457101795695841518534718) (lf 8191029990041315360788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636696838159) (lf 95668115193886) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550665770) (lf 9298140900131284402234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701855) (lf 1130524465097834552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 8117315072439892623382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 792721499508572192) (lf 79791760605869320014184452)) (node (lf 8486322024707362447494) (lf 112161729380396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630151012419) (lf 15301640288) (lf 56630151012419) (lf 56630151012419)) (node (lf 909355) (lf 6936696424625011425292) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 11678031918) (lf 8191183127821809025072) (lf 10805715087)) (node (lf 8707709976289488486540) (lf 9371927869829187059758) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 124804502372372) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 6493974567954688507918) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868939) (lf 138546787303429) (lf 120409073868939) (lf 120409073868939)) (node (lf 103915996995749) (lf 918834385984782390) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 1130524463487221792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 8117306064141126238228) (lf 3211529) (lf 3211529))) (node (node (lf 122606218043535) (lf 8412553054010376405022) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094124085) (lf 13690912844) (lf 4094124085) (lf 4094124085)) (node (lf 122610177917086) (lf 138002668585022) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473719) (lf 8191201127926667378710) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7674566195271317061658) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 10603986974) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148527) (lf 13825130574) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 999913473130086480) (lf 1859747) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 6494001601647080685604) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 139649520484396) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 1022401787203895308) (lf 5167996995) (lf 5167996995)) (node (lf 1941613) (lf 828739301411323916) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 12214255623) (lf 8191201146618365050936) (lf 10403111059)) (node (lf 1071953480082866342) (lf 7600896326860307644468) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122609439694991) (lf 1022424877619511318) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114783927) (lf 8191147080333092323342) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241394701) (lf 1035953267547095140) (lf 6241394701) (lf 6241394701)) (node (lf 93696104730988573316399126) (lf 12214599734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 1022425978204897318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 990873288056487956) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3178833) (lf 828746997992718362) (lf 172037)) (node (lf 125905692598437) (lf 95669054717996) (lf 125905692598437) (lf 125905692598437)) (node (lf 103366442483872) (lf 14630469718) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798918) (lf 8190993956846249820172) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863667727) (lf 927828393717252126) (lf 936838887815757860) (lf 43433863667727)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1022398488803180558) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 8191345237617185357836) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832447049751) (lf 12482723847) (lf 1044938474622795836) (lf 47832447049751)) (node (lf 11879686313) (lf 9298086853637220974644) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 1130506870898262042) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566525) (lf 7674737325460087685134) (lf 8389566525) (lf 8389566525))) (node (node (lf 18144022421519) (lf 17046683653) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416639157) (lf 112162668904506) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1022438073504071728) (lf 16980353229) (lf 16980353229)) (node (lf 3326241) (lf 6789122477532624715798) (lf 3326241) (lf 3326241)))) (node (node (node (lf 57349) (lf 3318163) (lf 8117504225823265783834) (lf 57349)) (node (lf 96218610196643) (lf 819749696624312364) (lf 96218610196643) (lf 96218610196643)) (node (lf 11953832472922519257092) (lf 14630518874) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1621353596925313064) (lf 8117243009348296425484) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1187857) (lf 981879285692973100) (lf 7674692302657953431590) (lf 1187857)) (node (lf 103915728511141) (lf 8043708253324154880046) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 1130517865209397262) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 7305586271203111387150) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 113258758144078) (lf 8191291225207982391364) (lf 1269787)) (node (lf 6863008549520194945170) (lf 9371981916323250487348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787653) (lf 1130500274231050272) (lf 14832787653) (lf 14832787653)) (node (lf 1148555360443678942) (lf 693635710636474388) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86441664369572614550798358) (lf 6862999530218191224862) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124557991190806554) (lf 1144016568389992506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 1022424880169648188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522863) (lf 8117360108436166410262) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3309929) (lf 8117396142730743578656) (lf 1384581)) (node (lf 3288670247) (lf 9371873825534146887724) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 1144040757645852768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 8191075021639542636556) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456909) (lf 1144009971924451374) (lf 7674692308155511570480) (lf 11879456909)) (node (lf 34637904994343) (lf 8486529190285791756334) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 1022431474555158548) (lf 52232238784527) (lf 52232238784527)) (node (lf 1728691) (lf 7674566188674247294990) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952621706) (lf 1035947770123173978) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916265447573) (lf 927841584568451126) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357961242) (lf 1022408385884373028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 6936768486617095995412) (lf 3326217) (lf 3326217))) (node (node (lf 999887088878010510) (lf 112160789856286) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8389107771) (lf 9298140910026889052236) (lf 8389107771) (lf 8389107771)) (node (lf 53332690051153) (lf 124809468690494) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211577) (lf 936831191234363414) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 8117306067439661121562) (lf 1597573)) (node (lf 1351717) (lf 9298185920734395400222) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 119860592590926) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 1022439175968505948) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 792723698531827748) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 7527082325669036064814) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 1022413881831981068) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 7674692288364302270476) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 918836583665713157) (lf 999900278654746680) (lf 14161240211)) (node (lf 1071952929991475342) (lf 9297996781644673400884) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297862) (lf 1022438071759241238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023609) (lf 8191183109130111352846) (lf 2023609) (lf 2023609))) (node (node (lf 6241624085) (lf 1135032458745249797) (lf 6241624085) (lf 6241624085)) (node (lf 828762948696850582) (lf 125356540198966) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321755) (lf 1130524463889874982) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 8191246162823429537812) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3342673) (lf 7674692296060883664922) (lf 1220741)) (node (lf 8412490009117514285188) (lf 7527082324569524437036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12349472928) (lf 786518) (lf 12349472928) (lf 12349472928)) (node (lf 135805324288199) (lf 6789068428839538032652) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590043142) (lf 10603446277) (lf 8191291207615796346916) (lf 81605370723245044590043142)) (node (lf 33538393350181) (lf 837765193974366254) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 1130491476929937422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 6936642382528994508814) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615985488019) (lf 1144016568389681157) (lf 8560280145480326545468) (lf 100615985488019)) (node (lf 3691421747) (lf 12080300084) (lf 3691421747) (lf 3691421747)) (node (lf 14027440272) (lf 1022425977399590938) (lf 14027440272) (lf 14027440272)) (node (lf 139105000063196) (lf 8191291195521168441358) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 52229017165839) (lf 6641602572536254922782) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416639145) (lf 113262180548666) (lf 12416639145) (lf 12416639145)) (node (lf 53332690034767) (lf 1044959919931719728) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 8117288050842128351254) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598023) (lf 3375461) (lf 6936714450018637217824) (lf 598023)) (node (lf 127005338443943) (lf 7527109346167288709164) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758931139) (lf 125358956118106) (lf 13758931139) (lf 13758931139)) (node (lf 128108541542568) (lf 6789095450437302304780) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957263) (lf 11543085061) (lf 990883183661137958) (lf 5435957263)) (node (lf 130304812916909) (lf 981880382318886958) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 1130525561790906382) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 5903651735997144842254) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 1135020364855738446) (lf 8191345269503022563398) (lf 50031738740763)) (node (lf 31339638464533) (lf 7527109351664846848054) (lf 31339638464533) (lf 31339638464533)) (node (lf 1613973) (lf 1130506871300915232) (lf 1613973) (lf 1613973)) (node (lf 3227907) (lf 6789122476433113088020) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615247) (lf 6863008537417445982238) (lf 88521357615247) (lf 88521357615247)) (node (lf 102816351084699) (lf 126456320278586) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641437727) (lf 1130524465366270012) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260721) (lf 7674674279463350894614) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006739467) (lf 3506539) (lf 8117414157129253093408) (lf 1006739467)) (node (lf 3825541157) (lf 1144008871808516140) (lf 3825541157) (lf 3825541157)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941707) (lf 7674584201973245181964) (lf 1941707) (lf 1941707))) (node (node (lf 14027202705) (lf 12080021509) (lf 891809487940730928) (lf 14027202705)) (node (lf 25841409253391) (lf 9298194936729743179822) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1130525562193559572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852564533) (lf 7674584203072756809742) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093911067) (lf 1135026961187028997) (lf 4093911067) (lf 4093911067)) (node (lf 846777897163571348) (lf 100062001283126) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610379350227) (lf 90166597763108) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293453) (lf 8191147083631627206676) (lf 3293453) (lf 3293453))) (node (node (lf 2214846481) (lf 113260301500446) (lf 2214846481) (lf 2214846481)) (node (lf 8389107757) (lf 1135019264605683788) (lf 8389107757) (lf 8389107757)) (node (lf 6510338081) (lf 1022431477776384068) (lf 6510338081) (lf 6510338081)) (node (lf 3359035) (lf 8117450180428713984022) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 8117315074638915878938) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 139648580960286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 1135020364117311566) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 5460875833932270125068) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 774698310208405636) (lf 3359103) (lf 6936804524210208047140) (lf 774698310208405636)) (node (lf 3959808043) (lf 9297969756748374245422) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 882782497342472204) (lf 15906676941) (lf 15906676941))) (node (node (lf 3556974613) (lf 102263507566650) (lf 8191291218610912624696) (lf 3556974613)) (node (lf 1369121227842879504) (lf 8043699249423435006004) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8781650092566125265038) (lf 1044959918186889238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1040507) (lf 8117414147233648443406) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020239933452) (lf 15436128358) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1107986125593821334) (lf 138550679928886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057741) (lf 1022420481317765168) (lf 68725987057741) (lf 68725987057741)) (node (lf 3490077) (lf 6125012669280108625942) (lf 3490077) (lf 3490077)))) (node (node (node (lf 122887) (lf 3490135) (lf 882790193923866650) (lf 122887)) (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 15435874390) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 7674512144379207122956) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 96217938911371) (lf 783720902088310828) (lf 8191147093527231856678) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 102266258800686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1022418280012775438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 8191020979543525720078) (lf 17114718415) (lf 17114718415))) (node (node (lf 100066162565254) (lf 13690830853) (lf 936857579513495614) (lf 100066162565254)) (node (lf 12550840499) (lf 9298140896832749518900) (lf 12550840499) (lf 12550840499)) (node (lf 1794259) (lf 1130524463084568602) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 6789077440436839301140) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915351) (lf 6641611579735509680158) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515689) (lf 12482953274) (lf 1515689) (lf 1515689)) (node (lf 69825498701911) (lf 1022425979412856888) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 8117306065240637866006) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3539301) (lf 6789149504627947126816) (lf 598033)) (node (lf 127005875364007) (lf 837764095133827116) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 9371981937213971415130) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 8117261023746805940236) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 1144008872278605868) (lf 8191345251910836518950) (lf 3288604689)) (node (lf 130304812884109) (lf 1144009971320143918) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 1022405086275698708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 8117261024846317568014) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776331) (lf 704517) (lf 102815008776331) (lf 102815008776331)) (node (lf 93091568025198314593337364) (lf 102266795671606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 1022425977802244128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 8117288049742616723476) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326799) (lf 100066161770526) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224218816401005428890) (lf 927853679867445324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245034143) (lf 124807857881150) (lf 122610245034143) (lf 122610245034143)) (node (lf 3473717) (lf 7231970436092025864214) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10403029131) (lf 3359091) (lf 936836688792502304) (lf 10403029131)) (node (lf 7046897705) (lf 9371927868729675431980) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9372081021903331885156) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 747674508118507532) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 837769595174993974) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 91277957943850287122169870) (lf 6863008549512073887796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945543) (lf 1130491477466808342) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523800631) (lf 7674593210272011567118) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241345557) (lf 125351037239301) (lf 6241345557) (lf 6241345557)) (node (lf 1499191) (lf 1135007169977696310) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1022431475628900388) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 8191183112428646236180) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884619280) (lf 1026907583170658334) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 126457528238156) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510223393) (lf 1044959921273897028) (lf 6510223393) (lf 6510223393)) (node (lf 3506491) (lf 8191291199919214952470) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 6789122479731647971354) (lf 155659)) (node (lf 11208532131) (lf 119857371365406) (lf 11208532131) (lf 11208532131)) (node (lf 16980091053) (lf 9372081008709192351820) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195))) (node (node (lf 13624270987) (lf 3252619) (lf 8117504229121800667168) (lf 13624270987)) (node (lf 11879653541) (lf 126455380754476) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1022395190134030348) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 8117360102938608271372) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 100064618610742) (lf 8191345257408394657840) (lf 10403094675)) (node (lf 96218744414351) (lf 100067638165556) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 1022420479572934678) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023655) (lf 7305703364793423233038) (lf 2023655) (lf 2023655))) (node (node (lf 4093911061) (lf 138547525812320) (lf 4093911061) (lf 4093911061)) (node (lf 93696104730989123407855654) (lf 9371927874227233570870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 1022418281623388198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 8560136008302017871892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3440975) (lf 8117360110635189665818) (lf 1597603)) (node (lf 125905692565667) (lf 8043564137036567134252) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685090977) (lf 139651802185806) (lf 12685090977) (lf 12685090977)) (node (lf 1062975421309026468) (lf 639588117061419020) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1171471) (lf 3506559) (lf 8117414159328276348964) (lf 1171471)) (node (lf 11611234443) (lf 8043600166933097791534) (lf 11611234443) (lf 11611234443)) (node (lf 8043708269824413548682) (lf 1022439170599796748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135037413527748780) (lf 8191237151226128269324) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 30238650343447) (lf 102263641866298) (lf 936852081955291196) (lf 30238650343447)) (node (lf 97318524526737) (lf 8043708256622689763380) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396576851988690042896) (lf 1022413882771505178) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056411) (lf 990869989521604622) (lf 2056411) (lf 2056411))) (node (node (lf 18144022454287) (lf 16912449541) (lf 18144022454287) (lf 18144022454287)) (node (lf 11511025036863824265240) (lf 8043699252721969889338) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853197) (lf 936845486160740400) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 8191048005539336503318) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3490139) (lf 8117450182627737239578) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 7600878308063751618604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1144052852273938518) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 6124994649384040972300) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 918828890909671468) (lf 8117396146029278461990) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 112161863598126) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 936826794463068174) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 6789077437138304417806) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 113258758062158) (lf 999920069864292414) (lf 2214797333)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 1022408385615937568) (lf 1810643) (lf 1810643)) (node (lf 140204511772910) (lf 5903651739295679725588) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 52228882882575) (lf 9297942726354516951070) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 9371927876426256826426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 1022439173552586808) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506477) (lf 8191102048734865047574) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1187975) (lf 3506535) (lf 7674638256163890004000) (lf 1187975)) (node (lf 8486322024707295297670) (lf 9371864818334892130348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687883331) (lf 1135032458745249888) (lf 56630687883331) (lf 56630687883331)) (node (lf 811083) (lf 720652910354235404) (lf 811083) (lf 811083))) (node (node (lf 11879456911) (lf 11677319175) (lf 8560118009296671146032) (lf 11879456911)) (node (lf 8707709974640019669132) (lf 11677728814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 1022424877485293588) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056371) (lf 6789122473134578204686) (lf 2056371) (lf 2056371))) (node (node (lf 837756402512576650) (lf 139646903238742) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103915996995733) (lf 112162400469046) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1022439171941974048) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8191093040436098662420) (lf 3227913) (lf 3227913))) (node (node (lf 720663361889681550) (lf 102265185058846) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860085) (lf 1144026463994560588) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652943790238) (lf 124809334456382) (lf 139652943790238) (lf 139652943790238)) (node (lf 3506487) (lf 8560136009401529499670) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8117288053041151606810) (lf 1138821)) (node (lf 12013854883) (lf 1134993975838244894) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148511) (lf 1135020364117229646) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1022439175163199568) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3375485) (lf 6936723459416915230756) (lf 1155085)) (node (lf 15637815465) (lf 9372080991117006307372) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1022405085738827788) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 8117396131735627300876) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 12214919222) (lf 8560136028093227171896) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 837768492509249588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439662223) (lf 1022425977131155478) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577781943) (lf 828740400922951694) (lf 16577781943) (lf 16577781943))) (node (node (lf 6241624097) (lf 1035953267681312868) (lf 6241624097) (lf 6241624097)) (node (lf 101717107859607) (lf 1135007169977778230) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1022431475763118118) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 999880487445446676) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3211601) (lf 8117396139432208695322) (lf 303109)) (node (lf 125906229469349) (lf 9371729710346070769708) (lf 125906229469349) (lf 125906229469349)) (node (lf 12617973936) (lf 1135026961187029078) (lf 12617973936) (lf 12617973936)) (node (lf 108203214782563847118798886) (lf 5682263784414951669772) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81604190059559036492267526) (lf 981871589245796382) (lf 990882084149510180) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 9297978763947629002798) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 1022399588314824718) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 5534689832924518449166) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 12483354682) (lf 8191237177614407335996) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 9371873829932193398836) (lf 11879686289) (lf 11879686289)) (node (lf 14027440332) (lf 124804905025562) (lf 14027440332) (lf 14027440332)) (node (lf 8389369917) (lf 8117459183229922230286) (lf 8389369917) (lf 8389369917))) (node (node (lf 34636831121431) (lf 17046741118) (lf 34636831121431) (lf 34636831121431)) (node (lf 12416639157) (lf 9371864826031473524794) (lf 12416639157) (lf 12416639157)) (node (lf 138553297944780) (lf 1130524464560963632) (lf 138553297944780) (lf 138553297944780)) (node (lf 3506467) (lf 6936696430122569564182) (lf 3506467) (lf 3506467)))) (node (node (node (lf 139271) (lf 3408225) (lf 8191291202118238208026) (lf 139271)) (node (lf 100616656707747) (lf 8486322023603420708908) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681079912863791333380) (lf 1135026961187078234) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257893) (lf 8191029985643268849676) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 94566926254124) (lf 8117414160427787976742) (lf 1140973581)) (node (lf 97318390243469) (lf 927837187193028654) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 1022438071222370318) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7674521152677973508110) (lf 974931) (lf 974931))) (node (node (lf 3959676955) (lf 13825515598) (lf 8191345268403510935620) (lf 3959676955)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 14832787605) (lf 1022418281220735008) (lf 14832787605) (lf 14832787605)) (node (lf 8523849825) (lf 7674539170375017906196) (lf 8523849825) (lf 8523849825))) (node (node (lf 86441664369572614550798350) (lf 98966650126366) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399648939) (lf 8486529196882861523002) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909873183) (lf 1022431477239513148) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178801) (lf 8191147084731138834454) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3359083) (lf 8191183119025716002848) (lf 1384593)) (node (lf 3825541159) (lf 981879282807259180) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 16912449632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 6789140486433576091660) (lf 1958125) (lf 1958125))) (node (node (lf 14026940557) (lf 918833285130780677) (lf 8117414165925346115632) (lf 14026940557)) (node (lf 26941189316623) (lf 125356003328046) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 1022438071625023508) (lf 52232104501263) (lf 52232104501263)) (node (lf 1126035161941164210) (lf 8117288046444081840142) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981886983751221386) (lf 14630469637) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101716973625493) (lf 927841585239539766) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357895706) (lf 1022413883442593828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 792714902438805524) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 927828390428917790) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 9371927886321861476428) (lf 4094074925) (lf 4094074925)) (node (lf 6510338141) (lf 138003608223806) (lf 6510338141) (lf 6510338141)) (node (lf 3227961) (lf 990874387568115734) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8191093043734633545754) (lf 1138823)) (node (lf 29140078370853) (lf 9371972897029367824414) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705567) (lf 9298140911126400680014) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 1130525567025397852) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112709673787531) (lf 3473789) (lf 7674638258362913259556) (lf 112709673787531)) (node (lf 3154485291) (lf 810743596210094126) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1022418279878557708) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 8117414146134136815628) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 918836587491065914) (lf 8117450199120411656248) (lf 7748434236364146507923)) (node (lf 1450033) (lf 9371783757939645825076) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 1130524462816133142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1908921) (lf 846754799432466446) (lf 1908921) (lf 1908921))) (node (node (lf 6241624077) (lf 1144039658604183652) (lf 6241624077) (lf 6241624077)) (node (lf 1107986675685277862) (lf 9371972910223507357750) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605901) (lf 1022439172344627238) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375389) (lf 8191291198819703324692) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1351813) (lf 3408215) (lf 8117414153830718210074) (lf 1351813)) (node (lf 8412526037914533249156) (lf 810742496698466348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103366442483872) (lf 138546787385430) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805324288167) (lf 6936642381429482881036) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 96217938927759) (lf 10604290078) (lf 6789194543922755797030) (lf 96217938927759)) (node (lf 26941055082509) (lf 8043618181331607306286) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 1022407284896333838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 666610814337318926) (lf 17114718439) (lf 17114718439))) (node (node (lf 819742003734659206) (lf 981896874993221637) (lf 8560289152679581302844) (lf 819742003734659206)) (node (lf 3959857203) (lf 1144013269855027252) (lf 3959857203) (lf 3959857203)) (node (lf 14027423888) (lf 1022431474957811738) (lf 14027423888) (lf 14027423888)) (node (lf 139105000063164) (lf 8191345238716696985614) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 52231030448159) (lf 94568603549726) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 1022420481854636088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 8191075027137100775446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598021) (lf 3424613) (lf 738678303980027936) (lf 598021)) (node (lf 127005875314855) (lf 7600896322462261133356) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311491) (lf 9298185953719744233562) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 6936669403027247153164) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 11543814188) (lf 999890383050096678) (lf 2214731789)) (node (lf 103915460010125) (lf 95663954772014) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 1044959917650018318) (lf 130306960629901) (lf 130306960629901)) (node (lf 679987) (lf 6125012664882062114830) (lf 679987) (lf 679987))) (node (node (lf 50031738707979) (lf 1144027564110495822) (lf 8191345275000580702288) (lf 50031738707979)) (node (lf 33538661720085) (lf 8043618185729653817398) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832672917) (lf 124805307678752) (lf 14832672917) (lf 14832672917)) (node (lf 3260675) (lf 6936696429023057936404) (lf 3260675) (lf 3260675))) (node (node (lf 122606352326811) (lf 7527091324072197799966) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126003273486450858) (lf 138550948364346) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825364418591) (lf 1022439173821022268) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309873) (lf 8117396137233185439766) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1812045835) (lf 3539307) (lf 8191201133424225517600) (lf 1812045835)) (node (lf 7046766629) (lf 981879283209945132) (lf 7046766629) (lf 7046766629)) (node (lf 126457193447558) (lf 9371981942711529554020) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941675) (lf 8117306059743079727116) (lf 1941675) (lf 1941675))) (node (node (lf 7674638256168252850316) (lf 12080685108) (lf 936845484885524528) (lf 7674638256168252850316)) (node (lf 34637770743823) (lf 138550143057966) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 1044959918052671508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 8191093037137563779086) (lf 2023543) (lf 2023543))) (node (node (lf 6241394715) (lf 1135026961925505114) (lf 6241394715) (lf 6241394715)) (node (lf 828761849185206420) (lf 1026920777310191670) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350219) (lf 124805576114212) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 6936804515414115024916) (lf 3162383) (lf 3162383))) (node (node (lf 6509830175) (lf 9371873817837565493278) (lf 6509830175) (lf 6509830175)) (node (lf 12685107381) (lf 1144026463994642508) (lf 12685107381) (lf 12685107381)) (node (lf 6510321745) (lf 1022438074846249028) (lf 6510321745) (lf 6510321745)) (node (lf 3391803) (lf 8191237156723686408214) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 8191102050933888303130) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 6715398563727063498796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 1144027563506270286) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918813498284261508) (lf 3383707) (lf 828752495550857252) (lf 918813498284261508)) (node (lf 3154468875) (lf 9371756733043346669614) (lf 3154468875) (lf 3154468875)) (node (lf 14698537163) (lf 1022425976460066828) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 936825693676224524) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 981886979388424197) (lf 8191345261806441168952) (lf 10182836929063844724740)) (node (lf 1369121227842846736) (lf 918833286473154612) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781650092016033906830) (lf 1022405086678351898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007707) (lf 8191201123528620867598) (lf 1007707) (lf 1007707))) (node (node (lf 10478164998019837231116) (lf 15436144742) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1130506872374657072) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 6789095455934860443670) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3359067) (lf 891797393312825370) (lf 188423)) (node (lf 56628003282983) (lf 9297969755648862617644) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 1135033558256894038) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 8117234002149041668108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 113810124955787) (lf 810742494416699397) (lf 8560081975002093977638) (lf 113810124955787)) (node (lf 90673421238059478307651596) (lf 9297996778346138517550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 124804099719182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 5682272792713718054926) (lf 17114718383) (lf 17114718383))) (node (node (lf 819742003734659206) (lf 13691297868) (lf 990900775847247934) (lf 819742003734659206)) (node (lf 12148170915) (lf 9371927873127721943092) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 1022439171539320858) (lf 1728707) (lf 1728707)) (node (lf 8523800639) (lf 6936651393026784149524) (lf 8523800639) (lf 8523800639))) (node (node (lf 34636696870927) (lf 6862972508620426952734) (lf 34636696870927) (lf 34636696870927)) (node (lf 1531963) (lf 1144016568389910586) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 1022431476971077688) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 8191093041535610290198) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3359079) (lf 747685503234785312) (lf 335897)) (node (lf 6715398561535624495238) (lf 102266124582956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 138553095848026) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 8191048000041778364428) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 837765192095219717) (lf 6936804530807277813808) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 981880382721572910) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 1022408384810631188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 8191048001141289992206) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820747) (lf 1089622) (lf 120407194820747) (lf 120407194820747)) (node (lf 93091568025196665124454420) (lf 9297996782744185028662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672326) (lf 1022431475360464928) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 8191075026037589147668) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 9297978755151535980574) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126002723126591642) (lf 113263388508236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202699612319) (lf 114355853721662) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506485) (lf 7305757412386998288406) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11476770955) (lf 3391859) (lf 990879885126254624) (lf 11476770955)) (node (lf 11342766245) (lf 11543511084) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 138553901154406) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8117315066942334484492) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 918834388467810358) (lf 8191237171017337569328) (lf 1812127763)) (node (lf 91277957943849737030778894) (lf 7527091336166825705524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 1022407285433204758) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986798679) (lf 8117315068041846112270) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093861901) (lf 126452897726560) (lf 4093861901) (lf 4093861901)) (node (lf 34638441930791) (lf 1144014369366655030) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066955) (lf 1022438072698765348) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 846758097967349780) (lf 3326223) (lf 3326223))) (node (node (lf 10805829777) (lf 10603905054) (lf 10805829777) (lf 10805829777)) (node (lf 139100906021045) (lf 9298194953222417596492) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738600452128) (lf 1022431477910601798) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 8191345243114743496726) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6404991a2a4f305dc0c48f4ca4831ca49205277892a136293ac4990a7a169c2c551658e5245841ee916506920d2c92547698ed201928b0c7290d120abc15891608fdf221c3f7487190e2224c41247f3909a1fca939c5390ac11d863b087c0a4e31b841eb487390e619b2924c7290dda0d241a592490b19224639485870dda0f7a3adc75b11210f6e39482ab07b549be155868aa4db030428d526b88b6136292ed25d107120fe44f883ea427019490983aa827f043409f52698e520d0c1eb52678e520d0c1ec52658a7e150401452638e521d32930c72907bd497e12190d4a4bb2224451525b8942127401446318c0618c292cc4952475495e142827f0c454956304860d04c1493e927866c90df1d84437866ca4a71cc4336888f113e21ba928c72907b5493e43a856b0ebb1d74423524d91262102925c4a52493128c01452478936125c01451a9a3522102922c02502d1490e91988a2a4830d0c1ef523f8c161834014523d912e207643d881ca4771a948f852398c0e1a6c3115237818248d615583108f9b181c34f91f08ebf1d7c3e652339112218a918c29d05f545be8b7866ca45f11a4318522d90ca21ec41d522b8cfe19ec1eb52298e3e0a7420a81532307460c3a2522786720f12912c29d06720f32911c5a90e6948862b584bb107e227c40c521f907e227c44747cb90f61f2a90ec7cb10f6229290dc0e501ce10d290cc25f0d76098a90bc04904be1aec8e7521587520194909c7f10ed321e43b45211868e1bbc0888398a41f10f423a520d806e09fc1038236813b00cc169809ca417042c08486eea4130cf41eb520786760e62902c03506760d1c0915203806a01c2900c63923c118ee304863b0d1547fe1038234a3fb012c220849508e547ee27d8530a3f3181c305845ca3ef41ec2409082a3eb1a7432a51f39aba11fc6af45098a1211e423b84fd087a1362284c50908f547c639482a50d1547be35c84950d15478602491e0a3db01241418070a3d709e41d151e9820e048a8f3c72723a6027c8f2c2a10d4a126434551e380de019c8f0c263004e11da8efc4fd0a6947760258070a3b71824392870b0ddd476616b91d2a3af041c1b78122a3ab474c04f86a505c1474e019809c8f6722343d951cd809247328e7c27f239d4746215842721d1473e024820704c54736131801300e1472e024828104c94726392870523891fde3fb88930f41471e38d87f50ffa1d843ae888f108e15b42b786c90cba1cc28e2c6bf0e8d073e20980ad039d4626390848f02a646243b087f5107e470e1e586d70ae146263cb8819231206728e0c7230d361cda8dfc3bd00e146f61d98430a3771c7437e841d0e8946e68d68731111e1d843fa887d078a19a436c51ad8cb2197c36c83c5110222243fc517182c2464a63ac71d082e465c8be874490371f0c40d917f0cd612f25fecc8118ea28648b88c5b0e9e31fc5fe91858b5246128d3c81f0cda1d7443a51858e4e1cd433a918497fb1d3c63f8727133a057c8d385a9235a1cd461186a30d422a1c0518bfd0a5e024c2cf85231d5146de0498eaaa36b16a48d651b38d82147a8d8c15b02be00a28d7c89f0fe9093e1a283b1049e0e5a8d6c5dd23571c9c29e8584a3531d6c45051a78932127c2be858317fa308c2cf85c10a4614bc8ab51a38a46122c25d515fa2be16328d0d1231d2612b48935171a2e232028c9c729054a0fe41ed517f8d3245fa8c1d17d079145e630086f50d2645e28bac72907f61cdc33b83d6a2e345c43b088190f2e16542db874f18fe1c8c8ba8bd52306468c33b868d0d421a8c1ed8bfd150e05342478093232646262fe84baa2eb1c740a99175108e1d743fe9189234e46828c4c3e12311469e3918333066e0ce45a48b99075a101439c91a58aa60dd28d0c71d078e0f2c20a841105322bcc5cc8a87064a0ecc203842ea2eb1c8c2b7848f22ea2ff28b8c5950b6e1c743fa883f23422a1c8b88bd507d2054c14c83cb0dae15b28b8c74f18fe1c8c2db871d2306468c33b86a107b62ff40a69170a3471ca43a791830e6e31fa8d0c74f18fe467e39186a3080e1cda8cec33d06f118863038620a3371e3c443877aa33314f48cac7270932162a63acc810b8a31d43a78c7f0e461ce439b86a117fa46543b0883f0b1e1c742d48c5b02a245c28cbc71d082e053c1f482990791465639187370d462a1c3508bfd0e72163c3cb81f70126464c0a885a918b5464e0ce819923120fbc08c8bd51692464619e918f87720dd28c4c723231146360a6918b825a07328c4c3e9150e1a8c39b518784624606303845b0c4d31d66408c75082e461a63acc8118ea1c8c8c04c75990231d48c3d18317a9461629e858aa3071d3c1fd8c7e98eb31d48c0c74f18fd45f6450917791261fda63ac3e10e3a45dc3fa87610f2e1f042038405150e2d2414c814f03ee45f439a868d0d361a8463a8bfd043245fe04982c0a2fb163c0ce80930b5a2ff28bbc14f22ed45ee19b83c4a2f3086430b517787c20f241e38299066e2a1c2048b48a2eb1a842d68734a2e71ddc445882ca2e3123c2b7516f912621c23a5c7250e9545b619c83caa2d70d0c1a48262a2d31c7c0aa83c8913b227c44e51678eba229a8b2c58b0dda0f728b1c093033945862c5915f8a861514014447b888211ea8aec70d0e99456e2d48584a2b316ec245846909e1) (ReplayFast.packedGroup 6 0x19ac36886650e8a21064508893108215ca1e2c72107890f3639083cc878f1c841e343cb8e420f2a398c71b0e611d1638e87448adf1c7c2b745738e3e15ca2b5c71f0ad515b638f856c8ae31c7c2b846158c02185230bc6010c2d4cb6025932ca65701149955283808a4a0a90bc27f242d48660249218813b03b404e52578c0e495a907c04b241d48de3609236827f011c09f52098e5248228ffc27f23fd48061429200a3d300d48f4534380fa476212fc04904bd0986024826084c7012413142678092099a23bc04b08ed11d6025847488e7012c2394479809611e223dc04b08f51d2639287488e8f1c943a3474d8e4a1d328aec72522b909960248264846b00dc11a516b809245aa2c4c7270b11161e39385868b1b1c9c2c645858e4e16122c5c7270b15456e393915a8e731c8c39c40a38066028a04fc033013d084e3068212888b182c2224123806a048a063c045018d032e02280ca8c8b18243224139808e04e209dc047027504f6023813c8193011406440c3808a030a062c0450189028601980a0814b00cc0524137808e04da311c6070c45189630386248c87182432146418c12190231fc6090c7d08ce01b8232847700dc11d4237806e08da11cc0370471117601c845c87af1ca41eb43d98e520f621eec72907b9189e30386268e771c8c39d47378e461cda39ac7230e694ca638d9328a4eb1c9c93a52818e4e4a0292ac04924a947e601c91f88c272e74796861290e321c433651698b9605548e391689e5b4cf442fc6730cde217a309cb9d1e5a184c99e4863a42a3f52309c67d17322dec37f8aad0d5e180c4ee813d0d7a2dc405685d508d24cfc323927d10c6222441384f70cba122c2498b6717064d1c5ca86550de201bc134861326854d1e2d3926a9e5b3cb45ce5345883e175c9934f2da67a3c46392885f8e0a1d1a309cb9916f61bfc55686af0c062774486890908f22dc478880c908d249f47968ecd10be0384094889f242a21542418612a6872ab45bd8b9913ba11e45b880c9015a11a478347518ea2003299cc0e126713c465568b7b1732277423c8b71019202b42348f10a683191c99f933da67a2e7a99fc7050e314cf63a78b8ca67720c4295533988fe14a299bc0c3010a4cd6043868aa66715e40b5533188ee182c22186eea65f1bbc08b86830d02023491f5167a172437c1c18fc890571c7435884f30e8a459c415532d89f211ea995c08701890af6349821905794ca638f871d18c54c9e35786f90e894c96245852309e54c8e99185c10b6e305a991cc1d0b9a313a990cea11f1a061483f531f82e2061472e454d8a9a1bba98ec53d0ddd4c6e1da8070a6334c640c4818d1c814c667cc81851d594c5e82d8f5f06aa41ba98ace671eb2064c83f4f959f2e3af42748f94a6273ca48a284e922814c46023804907394c3e76f8ebd02f238b2986c017003205a2985c3b906f54c2601a80392611244620a840d12214c163019304a613163c2ac53058d5e1c0498253078e124b82982c2430c5d1fd60a492148ec31d843fa53038c0221543ec861506b6191c1cf87188fc71f8c3fc5301825a1f8e44487e307114bfe84e8fb90706423a3eec7dd0f8b21ec3e252fd82f2347a8bdc29d22f5129e26084a6a5f70b1434552f98a7217242b65123a24644b2414c87b1051448e30891229f1300d401980391f1241e40c28e9ca5ef4bd4732817920114bd60b881851cad4bce11e830ca5af00d401b92d6a5e30d3437752ef8e420a7420683c4a5db0ee421a485990b221ec3ee52eb90ae22243e152e98f961fea973cee706aa3ac2972c035006e4b4e19d92d287bf0c041ef52e385560c52970c3b3072d4b7e1d98434a5bb0ecc96dc7090e314b664318889104d4b5e1dc8376a5ab21ec42c52d387660dda3b3c8870ece0192294c529254b4a9403252a980ca4aa410d478b91161e2a968c86510894b3e3938725259d21fe449887f0db11e0e44687828973122c25c52cf8bc64b247024d9594820f9c5314cd19b5e33441778d94a59b03ec09852c98e4a4b24605cc0b0b6616d42db8c109817302c60f85c71871302e2e485cd18154b26393872525923144965cc130ba630aa964c7270e4a4b14963cc310b763062962c5bd0b823022961c31f07524b063f787d2a55b106c55f4ba196be4ab45d052bf91121f8a95ec6f51103222444086d88eef222c3bb52bb8df21aac28d85190b62117c3a292430c594ae643287faa56f10345d0522d8dfe157c916862ca56b20bc3b8c88d0ee14ace1c19214a56303c403852af88224ab620a8aaea55703cc21a52a98f661d92953d1770fc14a963b3888710614a8e0228314a5431dec3dac8870f6926664cb899900e1211e074807082db1bec2e485390ada211c42887fd114e0f24332874482d705b400e816aa4531acc37d9228a53f0f2494c8572a53b0e740868138a53709cc10d51c58e4a471294cc7ff100e212241cc8891072158a94bc7250e161adc3a3527f8e0649fa911c727244549c69388746a52b222441c515b8a7a456a949c85110554a4607a8070a3871c840a9859923854a3e40387fea51b0c94186486590f62192913c7210822489a945c7210672103c1e25289a35e223a943c5390b6615aa942c88f1047227c411522f8c0648ba941c0e701894a0634086e90b1549fe096838ca4fb11a4316527b8b3e)) (q (ReplayFast.packedGroup 6 0x2e5452883e1160e167610c927085e72e645b88b7b08d211e43568b8d0256180c99383bd04ca2e344ee8b71264e2ab4056871b0e0a1c5c2ce8b950d1e3bac2978b670a46122c99290d9104a44f4179916e9dd749d42d380cb1e5e17ec3978eeb084e3c62065c083019516765b88b8d260614bc5b385230b3a45442a887470cde18829a9d20b02454d463b287d7063d4d1e1f083fb268d4d3e90f8730a69b1d3c5ce92e1268249f43508b66a69747242f553498f161d629a3c89316b949ae34e926aa68b020c06252f98cea456a943c6ff250e228a94dc32b065201c2095c12b13ba4be494d44678d36119c39a53418b22123c43953378b4e46aa94dcb8d25c22e649939337173a09045cf86ab0df22dec9a087451142493493e86750d422d9c8ad8b830a72164494d5341921e242c20b8b5d07f610bc218832925614ce635f874aa66f2e645b88b8d25c22dec23c8469264e2e742d6852f16ce148c8a953278e9e47245cf531f8d7e1d328b1c1f722c54be64ee8b8d25c22e645bd86ff25f22e7c2f386ab0e9e2e7493e86a314a216a439c83fb18ea2d7298ec5ad16ce164439b83e1080e07dc0a8819d01262942981c69d08b618822d5c6a10b561cd297cd1c902554bd6291888c825727740958b8d25c316fc5bd52cd81d2032295dc829108913d63508736891b1a8c528412b89ea2e740958b99155a1abc4ee8b7b091a1bfc5cf927d0d424a7e29b80f301ea10d22d6c6a10b5a1cd294ec5390b2e4a6e247856a89eb2e343a78b9f0e0a1244095852117322ab4357860313ba2dc40568b7b08d213d49a0882724664562929c71b053a0fb4929521584f24852927c28f0ca948b633787469e5b124c2b54613865e0cb403844678b1e488c2d68b8316ce0544247856e88c71f5c190429f81ca01c20fcc68f0e6104ae0958b9d091a0a7c0958b9d17322ab44ee8b9f027a2dec37f86af03f219bc93e429f96f6184c4ee429b853a0f32095cb7b13ba184c09542418e0a08fe35e874c82573cb438d824117322dec37f8aad0d5e180c4878909121a242c4ee933d0e0a48b49278b710d7a4cfc2ed8647051e2e0c5c680710a72164c06680e723aa117c23184670a32122424a887316ce2114421875d0d2a219494a876b0c5e49cc14f829b047e04aa927cb990d5e02b49278647267d4a1e94a855ea49f2e645bd84690c064564433929309ee12242458493267e2d9c5c1828f268e1952916cb7b155a2e644ee874d0d7a11e45b88469015a3cc4662c0e70191145e33e85168c2716fc5c64241921e184c246824090c710f423b462d9102210c2b6448d96f627743828719091a16c42ea874d0d7a2dc2246c64716f62e6455686af0c062774246866f0d1a1a6c35086a30e9a19545b38a5100de0a5c316847916e2032423480ad22b2122c662916f10c118b62ed8b83171a1c7c29c848f0b22493a246cb7b0d5e1cd424691d508d22dc4248c6bd0e8d123629c85a9170509069438aad13ba2e7c5cc890f0c2604f40fcc41f16f6175c44388a122ee229438e86ff0d5e180c93e86750d1a1a843518b6714a20a5c42b8491091a123c2458b8316e207e432387190dbe16a439c858b07c20fec0a683c916b907e614b841f0bae221c45387a3114a21943e586ff0d5e180c484890d0c5e18b49168241047e118c05382fd06322e3409581d10bfa07e4431412b825204ac3a88758a50f2ab44ee8b9f1732243c30986af0cde2dec2eb8b990dfe49f639b83fb080e2d7463a8a50a4e31bd4981522d8e3a4aea8c4c599231148960219338a4431c8494f51fb8e3e48828dcc71b2371479e0229336a3ab180c91651c3891e470a8d6d311253905b6390816ca2bf1c9c8af517b8066479a8b6c03323a9196e32d91aca2b31bfc93e489f8e4a49c2284c04b0a112236356915891171c749a24889898247ea443c71d264d2216393931c9107062498f43df8e520f7a43ec18725e921ee390917a90f300fc966487786864b8243ac71d25f121ce38f928690db00bc94d486b881a48921e4c721079118b6301862c843b00bc10e421f805e087a10dc02f0435113e018844e889b00c422644518062114204ac02b012904c601f8130826700fc099412f807e04ba08fc02d023d02be01e80ae816700f405940b1807a02c205ac03d0169091e020824684930104124424580820912229c03108a5088601782208497010412548518e4245b2236c04308d911be021846e88d7010c235462f8c0618ba3b6c89f0ed91d5e43c87568f7b21e43de47d590f21f523bec8790ef9204e43c88128eab221c3aa4807910e21aa3ddc8870f751e3e443878e8f0b221c3c247e9900e1fa23e4c8070f911e9640387a48f3f201c3cf483d90a220f240fc851103d1e8e42887a28f3b21443ce485790f621ca3edc8890fb5203e4448856900b20144074835900a20d240bc805102d2136426886c9007213440147d7909a1f5a3dfc84d0f7d1d4e446875290972234425480b911a202a3a8c88b0ea1200644588008f6f222c3db46d9910a1b623d7c8830db11db643e86d88cdb21dc336476b90ea19b2102c7af040901963b680648ecb1dac03247638eca01923acc76300c900363ac800c8eaf1d5c00647558eaa00323a9c7530019460e20a86b30e3a054c14e91828fff1ffc40388a90e89224e2e8841702aa0f1c36b871d0792) (ReplayFast.packedGroup 6 0x18b631685db0af2163c0d193f902564a140fb8b46a50b31bc60d8c3523261c0c94b940914fe31ac1fb869708d21ab45a0934d112e21943188243281a2b9a5a3c62d0af2176c5a38c251886464c94b8a8b18fe169c601888d8a4649ec446923d904620625a3c62d0af2176c2c794090b4e48f438281a327f204ac0969409252e163c8e287470cde19fc930833d06960d2409b8b4708322b445638a9b15e61a54291934d250a22325a3cfb1270e109c8c982331fa63eec2a985511e82189c7f48355168e184432a8ff2a47b2f948c983f70d2a503c59a923d26994f9613b87688c5b4f940d1862ca81f29cc606927b17c9503615591c50dc24982316cc5f0bca18b4a05c6bd27f54fe61a193f927f550261ec92510dc219fc3a3540785564982a02c48f0979500e3598ae6a8032d04632821914fd100635184010e6d4ad695a8094a7ff043409c53fd976a148c5d653fb8e1a1d1a9fcc67f24c14fde1a186eea7eb0fec1a183d70cee1cda30ac2190dea18529f9c66b07994fae1d693eaa7e31b443a253ef8e9e2f229f6c3e710f54fae19d8374a7d30eb49e053e787f24dca9f2c1a30ace4e1244fc3fb113e1cda9f1c70d23894f860fb81cea7bf101439b53dd868a09829edc33b075e0dca9ecc2a106214f5e150868aa7a708641ad53af8d2a4eba9e8c68f0d2e2a129e5c75b0e614f2624986b509ed4eee1e886eea76b46a42b753b1848649fa9d1c7ef075518b6316938526ae4eca9d0c3ed02a64e4a316d3a1276a18b29d0c62d274204ac20e858f02a21d3c9d18bc8a74304ac316858f27a64e84379874f16814e8638d874f168230d419a81510a724ec42b6538b867a4f42316d38502564e8450e858f26722714316938b13cd18b69b88a190e364f2c3a4874b139e1b8433f83350de627fc9308539029a18b2915c7490e961b8491553a18b1e04ac9e493bb17b2103c19c815527414eee9e993c90e36163c0958151188a1c0c29c856d10861d7444c93baa7ab199c2b553ad8de61a5c9d653d3867a0fdc9e8c3b923494f3e34a8bf2a79b01ec01453cb87ee1d2c33f9208a7934e149ab53c78e0e19129e2c6b315e54f0e20883ed02db054c0b653c187ee10c29a6c6f32699224e1f691c711254eee5a883350de60fcc9dd8880a77f4a5c63f539b86724e6a9dec695269d4eee32c8730a77319fc24653b78e021c0c61e53b58e9e28329c2d3850bcd4ece630874f18994ec637e88430eba2204453866123754ebe34b8a64a75b0fc439853ab8c061c0444053a987e62d429d3c40f17b14e96249848f17bd4e8e19c93a187da4e4a9cfc2ab09190bf605686b505f94e763b6888ea7171c6c0a983ed271518b630187010c59158e322845f0ac54e6e19a8b12a7331a241725397825a1c0c939539586720f1a9c9d1c7078d4e4620c840f15794e3e07584dca71b4e345a783e517ad4e361f983ed16254e2e8e3886aa7130a0c132538780de08029c2c7050e8e4e0e35e85e4913f19bc33b889ea7034e041f983ef15154e065a783f514794b06108802886434b04190537f829e0f1a9bec33d06e94dee16c868aa6f31a7c3135377866e0f2a9bac29907914dce15283d6a6df0cf437752a5a54a149a9afc2a509194d1e1529208a63b0abc1589264a32301fc8e9515b844a0b824eec70726bd209e3ce819c891b0fdc90441998c9e4c0a095c9dd171a04ac4139371173e1d3c5ce848d03322e0c24f915a833304ac4139371173e1d3c5ce89dd0b5a2d9c5bd8591268221243cf928f263a4d1c3518a5126de024c0fb8151232e0fbc0cc8b5d160e04648c8448d971a4dc45cf874f173a12345c192e1a2b619d4911448d96e22e349b88b9f0e9e2e7497084930b5a2d9c2c881510ade2114424881d0f3e49ec246931ca6e31c2c35b874ca4bb49742b053678c7e4d7622f855e904f04ac9ae9367173a182494b87070bce127c29e85a9110a162c39c811307a21014413536f8b2205448b1536d8d36193c39a936b8aa218829afc64f26bd4da63ae856ca6cf2e343a79297173d4d7e31f86430cde1aec92b935f04bd4d769ae85eaa6cb1c1c327869b23821c643118407080a0ef49b1c20b04651a9e353868aa6c31c1c3278719077a157c22f863f0c8619bc90c935f840e188a9aed29702554d6e21e8472889f202c2275359850a097a9abc7050e914d361f98730a5f311344028064a4fb1a6c39a52538b521ce28a9c75d0db1222e04180c285e7122c929412b93ba2e3497082f302562e64487890b16f61bfc8a98b9f0d561d3c5ce83b9237e0ef497c8b070e9e2e745cc86ab16f61bfc970934d24fa1d7434d86a3114e2e54528823b111608645b8847908d242ca8a9cb7b13ba4b841798b9904824ce45b88479155a11a40568f310192039407490850bfa454a97ccb8325f249f29aac2910ca94c9e18883130552098a78cc55f1dd74a54421488b8d561bfc487890b0e8a222c20b8aad16ba1b0494d80bb246916ae15583d688cf4d3c2b742f385e604ac5c68467173a1c542d585e7093e14f491185a90ce21ce42c583b9110a0fec0898827869a007c0b345ab8e2a1242233c74f173e0d8635e8f1085e716c42f285eb17322dc45bd84690dfe11e45c6812b13ba1c141798b9d0b5614bc5b38523111a37fc413882510464a54926855f244616a444284670dae1a34351873906c2))) (q (q (ReplayFast.packedGroup 6 0x205c3ca45178a2e1472a24c043007e3fe2a22c5470ddd50e607a8536a86b133c29b543381de14d29ebc12f0016091299bc0792896508a8fbc499266d47d6337867d09bd475e35293d6a0f701bc29a4f8989021d9a3b9c33b28511dbe38687488eab1c3c35d825d0c81186e351873a8987130c268868a873709d4017803f028a1da21cac39b0dc20e52253c7f3074d0b2638386ee84431524377407780ee419411080f501da41f42419450844301dc832822120f2121423e8483210641ec83e828f23ba00cc164853523be13fc28084f9286a138433b91f50d4a18e418a83308593088483c84830a6e41f2110c07720ca00e4110907d08fe121c83d9083051e4772110c5510aaa3d6483f944502fa402a08dc8650f5d01de03b8e6702361c5c18b84348237355c6ac908323ee121c242907d20f203bc265843d08ba4d6c27f84f90592029203bc11b00ee415c01b831704420064253828b00e2186c77480e920fa120ca24461b803200dc1458071004a023c05380f70c3641ec23e90790aa21874a1c845c8c3715046ab8d590c351d4608986ee8c370a2c011802508ee18d432786ef068208da253c11b011e129a110c11b011e0884253d083090a129a110c11b011e088483d847d094f513c83c42218e22129c08d808f1aae3564110811b1eb201dc82b8365032241c2253c07720ae0a2c6ab8d59094e41e42a4861d0dde082c11b44a780ee415c14580370096046c7ac808f1aae3564241907d02f2402c3a882370466186c98a819120e20b1c3aa868b0116496c2be8441094d1d5627f94328ea3046c03b9057011e355c6ac820b04431bbc2a393148237046c110421d8aa60872224c3690245046e03b9057006e0c5c8eb91e906e210b203bc05d1aae356415b945302363d647c4907908fa120c83d907d00ee11242a9854b20fe12c40cb809520e201d41b38ee90dde140431a8478889347a4110c553201608760c0907e80ef3e2483c9453056e088408d8f590eaa0a1482f820300c61dcc3b787b510da08741a7844900ae015409191e901f21d4403b900a9f13046c2aa8f588eab00d48ee907b08fa155483c411b811e046498a811b0aa241e208dd45308fa120c83d907d02363ba4280943282370884a298f8920be080c15b805d00ae0154031807505de5184436821d0236112422587550ee602527c4c049050a01c400a8f8908fa41ec31c8476a8a3514483c42218442514e84184852893514c83c422180de0adca29907908fa120c83d907d01d23ba4a2d8f5928920884a3082eb05de417c31c8261004e11da110c06328ae0882a24d45320f2120c83e80e91dd211f483d82b70c1e112ca2f86290c72417c1019448a8c3120c83e805d0f621ddca1b84e52865517e0378654a8bb18e432a545b9aae35642a9854b20fe065c0c09071201647a41b394598e221bbaa2bc3550e2e41aaa2ac3910ddd514e04794518aaa513e2a89314a89b14040748532a89750f404a544980ba018c1778075048e02543b887b8a88f13f42395445a62a132ca21c07d013d51060448168a87f15742f78c34a87b1dc43bc543b81420b2634f868b0592188aa1cc4cb262950de03a80b2a86b12542728d571ab2133c26384cd1cce41e423e907b0a0213fc3458ee900ea42046ab8d590e221c5c2d385530a8e1bbc8358f59286a3ec4087813b02720d0c0f5808902dd50d6030805d038e03ec058877b0f1e04bc1be83832402417aa19c53501ea1c5c21a543180f6038c062542f893e17742c6542d850e08daa15d25b283150a63848396a84f00e40384ce9805a00c467454259eda3d8415b8e3695ab16dc56a506781a60344833542380f202c2a10c0df01aa3b927b1c02d006200bc7b1464d8eca2134326541f822e00a2a0dc2030435503616782348c5b104c14e81cf0fee0f2214fd40d0b520a7a2b1c2a524a10e2604981a0853f50342bc862d03460a7c2f5941b18de310c2b183f90712169c5458c030126310c0d1812b025a10740fb813d283d4e2e38488848ac71bec0d1926707b604ac57b841d2822228c95f9295025a4e2c5a7833524fe08f4121856317f9506e0d1862d0bd60a7ca0685790b1e1d3c61a86fb28360fdc1fc8b4114fe4eb444a888f257e2274a088ae705561b04930924106661b84095841d237649fc355823d18d60c542878644a8371bec1ed8ae72822229445087c50eb6163c2d38bf30d2a4d345a0833d07720f741b98295054a085453f83f522fd458e1559240853f50342ba85790c5a163c0d18c850bd6506c1fb83f916a22a349d68897112a22643e292bf0f3a0a7c1c4c34324821c243418884853f0fe454683f716a20f846228c7103ee26cc4d7858f034604ac09687030b4e3014049916303420e2457c82ab0d8249841a5829f026e3ec40df8ec11c8602ec052429fa70e10a414f8310a83f3ec4725941d81d602921c4c33508320a5c1c4835522fd506e638926707b6068c0958af908323114381812d0b1e506c5a883350b4e301434a934d112a4afc94a927f047a090c64085638e0e1ae42b1541b95f204ac394833d07ba1a0c15282af0dde2a3438383f517fa099c121813d1f81506635c868aa82f01f40b45415810605a2a09c0e30149504620f940f8d661d12a06c1a30c5a179aa04c1b91dd10d763ed835c8c5b227c3165285869604da5a3c52317c9) (ReplayFast.packedGroup 6 0x56baad6c019021a40840b881792b5a418aad7c1792b5b4ad474055ab859211da3a8c1150ea156a6079957eab4f007400c801100461874932823706820dd438986eea12714742374637ab4e437c13e90f304de42e413480231b3a367c849920b0c6e1c24131519ba33604ba849d5a721260d041ba509380320044011801d24ca569c86f827d21e609d4849826f217209a46ce8d9f046e56a4131834728b156a6ad390df04fa193c87955a780461c5c8798277212609a4ad3823704661a7c1d982712172097c15082e500324ad421955a784d20ecc011871721e609c485c82630032004400e92651b3a367c1a082c8ab4b07f40c2958b1d01568e11994d1046d5686075809eab3f1c54a33559d83b204f2acdc0eb23a5566629e858aa6970394282934b0191565e0a2827d025e56561d495938fe61e4aac8c6750a3d563e0e993feab1b078c8eb558b9b3a367c0d181ad23ae3c0aac4c07b01c6027aac3c4cb013d561621d855d08d5560e14591dcab0314f42c34f8980863e22abfc011003201c2abec20b069955ee007801700e10d8e1b186eeaaf311fc2738524aaef07849ff5575a8ce04e2ab9c0f30a6110fe21f845caae321fc4308630aadf1c1c23b556d808610ec97c556b86c608da4aac6b90c81254e4aa8953256155a61b691e8aacf01fc040868aaacb187422e556385f202baa65c27f2995558627480b0aabf06e417780aeaabb06e4a11555b83b2475a236c43b0c5611b2aacc0e323a54ad601980eb00e1149e24180d5095a01d495a85268c3711f421d846b089a202c40844098812186a288c5dd0b090c1628585110d150c0618083050d15555e15b8094aaab009c2388260aa4f09bca9355538c7211eaaa8c0412a9f129c3b2554d84ea0e041d1554b8a1e11caaa4c261003e030a080c0ff0202454c2b85547810a0c04063554580f202ba43ec87d1c5e05d471b42e785c20b9c076809eaa87020c91f54ddaa425372aa0c3af1b7d54fe1819428aa7b052c959553b81a23322a9cc14101f604baa93c37f0745384ea938dfd0906384aa9bc00b043554d61ab941aaa67038c03d80c2aa6300dc01982e6aa5f181c306942caa5b03840698cc8aa570e041c18d88aa53133c04f5527890e12146fa52a984064aa2a92d525030e05d466d552599c605c4695552381ae037c650551baa3632640c28ce2aa37061ca8d5521802e019c04f551f86de36faa8ec07b018d546e0c58c88aa33139c3158c22aa2f356c0b88d32aa2b357c0b88d36aa27215c3fd83caaa2338540bb8d3eaa1f1e743fe550d8eee02baa72c105024536fe303860d29c9325e6df8dbb095a325aa85c6111ab554260a18130aa0f007409155058172146aa81c3cb0cd615c2a80c6070c1a0a2c11b54ff8a0a50c2a7ec15329f716cca7cc5390ad953de2d691f8a9eb18243058476a9e7131c22e54f1870633eaa6fc03529bd33de36e86eb073120166c18cf706aa372a229c065100a114aa77c0ef099614daa76c8a122ee0f1aa75c6070c1201a432a54e9a9d2328c0c28ceea9d306240c68c889c3338646b18ca3030a05cc67791e91a75386670c8c8f02ee062464691e9191138660c681810326347c8f48cdc9a8738640bb8d42a86b03bca1a520da41a0c32a73c15f02b648faa72c289046d4b2e39e8c0b2595538e6a78d4506aa3372a70c4e92449350e6a18e190312063467b8cab29bf041ca6ec07d247d536e424928f078d5366249856ea9af03d429a54d58d7a17848ae54d38cde19dc18854d18d3e1882a67c49f0a3553361418262a997081c11954c981da474aa63c2f9217153161a1870f073139ee73d83851c91530e11b920d05161902a60c349055e0f5a9acc64526b218faa5fc62705161882a5cd4b924e952f68098e7102f23d82a5cc5a7297152ee35282e6a11f429484783851f7152e619e86ed08aa47a42ac54b781e603d421954b59d3242a415b90f0a96703b407a84dca71f03cc9c754b181d6137a4e1cef11f6e071484049c1938217642e089c2938327042e28acea95f011c02281eea95b0584924816129564982924c6ed249152ae34482af0562457aa54c3ff0e6d4ef63848398a53b4a742cb93bca2b3180c8ac54a78dda15d42c0916124c152960968fb6a49316342529248a7ef1c249fb54a38d3e0b92a50c48b09e1527e03e9250a93b05841ec549b87f649a28f7c60923dd4fde39493f68f5f215c3d75499a5aa2112a4bc28b047552562028738a9271c94386949186761bbaa47c2990789523635093dea917081c12f51878d4a461aa44c49909461172a43c4550889462e20e918aa90b1b841b9548388b61a7431383710ab152063d181cca8ff1a7426c84e10c4203bc3298070a8fb1c24a3dc3af240d51e60b09274a8ef116c2ac547597fa31aa3f4d305048621a43f4838ca8e714bc29b80e90a3d51c6087811128b151be07982008f13018403183a70f12047aa36c2f9048951ae1aa821aa3fb11dc23991fd283151a609d94678222043c37751d780f6038c8e9809f2862030c24a86c123ad519612c94638d760c32a30c0fb023d4f1e337867d09b9138e9e3865489b7138c33a84da898b135c262868aa8b70d2415783dc8f131fcc3c454578612475aa29c62b048d514634f8622a89f1e2c3db812f048a068ca25c2eb01851e5601580db0eb118d631a84768a3b)) (q (ReplayFast.packedGroup 6 0x456aadcc0b90a2d56de0828138ab5712642c4524b8dda0d04925858cab4f161c2c485452b4b129401455878a86128c2c255718d4a1382ab6c225042555ae8bb83ccaa271c84a8954bb8d22180410c829707de21bc3e0917ea85b1a94a5d942d05c9559600f802302d1119e247859708cd527e04983ef1ce101fe051807f293d558619b83e526fd523e19b83e3291d557e1cf842e8a77180cab841018a760402164c609059150ae304942a894f09d42535559a9ea56aa23ec47d2ad94cc60259330a3f7123c8fd431383720c4aaa6c1432a991ea613887a8aaaf01e4aaf47a58bae1e9299bc0cf266d462e2eb918a8fd31c043f453a18b364e82910c339244147f635b91fc89a3133c268475981aa1d62aa3c0d92aad54d606a956088db1214236551d89465692a86c1d7040153761359534a8d700cca6e545384e2514a302c27528d50a7e2d8829e840b18141024e498a0a3922a0dc2892ad5144624f85108ee709aca0d43af875e1dca8acc6ad22b150de0679436a81b0a1ca06506781aa419aa10c0e1284121e60a0887890ef1c2443b486b8e4221aaa77c0d3063e54343e7548b80f65562a1dc27f29154cb60739546a59b038ca8e5217840e485a8ffc03723fd48ee36080c10629488614c8411078947f63859358a2e706b40d88f14a1d70d04ad34fe782a615ba7efc53924413f7694c83ca9f7346a43a24faf851a01c27d0c0ef014939260f292cc9a130ab418493348fab13b40e380b48f4f03a428281e326891e1e33a851a89f31b0428c40b381da562a058c0e71115018e8b9852480c319fc344851e80af02cc7ee84851fce015c38b84831fc2535c217405781663f742428fe71a12341c02b8fa10e221d4423e8fdf09063f84030805d09ca13f42808fe51d92018c7d785f5036a07f43d38777016201cc03a8e490eae03bc01984f909fe012c04f91d3098648ec151816f02ce00a422185108eaf03bc267944280c702cc7ee84831fc211f47ef84fd1fca12147f382410e2e012c0798fdb085e1d0c14789af00e1015e0598fdd08fa3f7c2428fe709063f840a680571e7e00d403191dd050a0a3c7e491df1fca194429a932d0aa614047f185890ad20c2c875406381663f742428fe709063f8407a80f30e2e10da02bc057029a02cc7ee84831fc203cc07792f680af015c0b88fae80af015c3ea8ec880af02cc7ee847d1fbe012c02b92b502f2392202bc0fd01663f7423e8fdf090a3f9c030828b05220a141478fb91fa23f047e4835504061e1c03c805700aa1ef43be87570872018a3eac0b31fba11f47ef84831fc2187628085348167155479f85511fc602cc7ef847f1fc253bc30e47ab8faa1eaa173c0f3284d02ce05994ef1c920b9c7d0817923f94b06147929085cf0b9c8fec5551e7d18d604580890d150b9e17385511fc50b9e173861d8326392230cc0f5051e0cc226ac0f30a6d0b9e059807d042303bcac340b38c3a10f402580391a12341c7f084871fce18d426a845d0442186405981132876392403e802904220b9c05140b38aa23f8c2aa80b31e7d135621e8fe1090e3f9c31a80391a12341cab2855109aa3f8c2aa82211e7e47f43a880b382fa3e82031c05d00c60bbc03c8247016618a42728474a3fb012c8fe807f2581569e19f80288c3b1874ab2ce49287715542a88f3f03263f8a30ec43d1a12341c30e8fe101de132c22e95650c3e4d6c27f84f92ace50ea30ec43d009600e46848d07090e3f9c2aa95650c3a0a2c31a95a70442082c11a80990051058e8af816300514a9e19c838d254e0f129b7c72926dd557607391e6a73b122c25a519ba69a0cd49ce4313aaba03fc8cd430b862619fc18555b58c9e1d52ad9c5eb0b111e968c587a5115246ea268c72709a201f49409566a303460426c55b186864f9aad7c227042553fe1a194feab5b0d0c2d555a981ca4d12ad2c021004a150c0b3858aab3f03acac5c07d23a554a675181931f1d53fe1d98398a3a30a9c04651818d4a474c26d51678b16075c2c250f38bbe1d22875cec91f820bbc2f78ade822b045421743a7874e437eac9812e822b04540378019002246fa831c69d23011ea617c87a88f0f1e1c08f4d9f840609126cec03109061da23cac43b08fa113208ac11508651d6603c9560822b045400c92b51d02041c81081810aa643ba31bc1db04010ba60f294fe822b567c17490f31eda00b431b80f9004600946ce8d9f022a418c3ca90eb21be43b406f84872b5a06147e48e81007e562c3ac87770f1604bc1be847308ee139435c916704be0bac05a8f030182475a8b3d1670e2a190286fcf6d022a418c00e90de8f2b04548318f6d003a1e5487690df830a062474090ef1f1303bca9440c58a0a03a406247a98c56092a3cacf6d0f2a56b47e447959eda567c08a906305d243cc06f802d0c6e3e243d4811520c6037cacf8f6d0bfa569208ad59f05d243cc7b6802d0c6e006400880232b5243b424395af1f9200fc08a90eb256a01c474080cd01ca1e543b28f030eee1fcc2748075286e02c417581c523a2437c1d4837d04be459a08acf6d003200946ce8d9f256a3a040bc9021022a044cad555afab5a3db2acfcf6d028205247e490df1b3a367cacf42e99eda0ba48318171204204540898d9d1b3e5162174cf6d1b3a367cad79021022a044ca2c42df85be19dc17455af8032) (q (ReplayFast.packedGroup 6 0x11dc28a56c78a061a2a8fdc5990d32024c8fd51b5893e46d2b62c59b1e594f5e8fa8551278d4aa600f802302dd1eee28a85190182179a27bc82909ed09ae13592a88f1f1e3c3dd93d6ad8701d405756c18dde1d442bd816ead7f0b34a6556bd85a602cab38c48f0d32024c25d84832809206e04986991035454e38f93410a72454a796c5390b8e3cb2410c48f02a6167cb388819104220fc3cf856f0bea0672b38c48f02a6167cb5e856f10921e7c947819d10a217f432f9670ad7b054c2cf85f50be20674b3887970cbe46bc42856bb8ff61ff440e875d0f3a17cab5cc53d0a2117ce2cf8153091e59c42b785f303395ade0a994d98b2a16d4a6c54058b325012b5ac48f10ad48e691c94cb0c8157fe38f95fea2e706148b944578d3a115aae4c2af2b911f5606a87d4a69707749a5555781a6555ab3ec6fb2cf9587e341961eac0b1774b0246158d261852a0dc20b28355ace8ee8071008a145a8cdc6f3233555460179550ad170c94b455671891e164425d4af5ace24e52569cadb15ea11a4569562dac5a039c0f656b187ca0fa45205319a632422c7af81931cd959a619c966925dd272620789c8ad5f04b460656ad83ee053c2e1886b0fee073a334c84310922204947866907955aae1f18a8ead53083413356a7881a2712b10c69b2c415a963b0917ead4703048d956a1880a1cea9cec52327394dfe19c840f26fd5a7e2068a9e90e3122c438475f8ebe0bfab4ec3b724054bbe19c92eead370a741e25699887a11722b9d177249a15ca07bc0b901ed528629e942ea3cb1c9c30486bb23c94fce29194a0871b010401f838c8ae74fcc2b956138d2a584ab49c6010d225a4ab4bc45d0ab15a5633e84e0ad271c84359829d10ad5a460a78a06ad1f5a3c0cb818f1ccd5a3e83f818b1d4146a6b3f85cd23515a361f483e514795a2e15082e0ad13030419296878d824f62b42d28f11521ff43ae85390b921d143318572ad07308460a85a924f915c60a985990ae145eeab3917aad031ac4595567f8d6217343a2567d8d62174c3a2567b877e102a54ec2a1061d209e41387fc85a30f9454e42c385860b44345411b8c06046c98254a3854a528ab3cc29d2ce559de0a98a02aceb0dbc21b5673878a59c69448730a82b078ca0a566f8d62306ab36c047008a079a1aec35d112959ae1f49220acd3090c3fc92bf070d599e0118166ab8b01bc05b9326a7ab22544478881107e4f52936c6ad2b8920ee936883a8fff1ffc1e6566590d64ae49825663853a5922b30d1cf0619597e09685cb02a249cc775856cabd31c8414c94a9891657a2904c6bd0bc21d2a1ffc3ff241219dca54565d8c6a05bab2dd2eb0579568603e95a0acb30cdc1af56578432185442cc85906bd595620b948eabf746bcafd4f6184320fbc7b0550faa1e067ab29c63502cd594606086c12386593e3448310ac9b46bc42a564b86760eb41cb56498d6a122c43756478e1a4e0e3a393830e91591606081ecac8719fc17255a5ab0e56942c256418b9227eaad6d5ad2982098290fd21f275958fe19b963d853a0f2aae8c2a1064a5742b1dd62100e158e61408330abfb0d14afe4081814656fc040858a8b13127c2ee8588ac6f0d943775065a0ca3f2c0d68f04ac6b030418556338bae30aab18c161280d58be12186308a8b4a042a2858aac5709fc13051a9a3523cb22e7d62b0b9e17642e88c128b9f31442e78c1eac5b07b40f48083018d58ae5088a030b9a27cab03c075019e0252affc603092657fa937c7250d7e49ba316c14f0c59578e2ef81612bc515162a185452c0e1a2ab14cf271fde06b483f5627892a13729a4d349026157e631a95f8ac4b06447285623824a1582b10c039006e189ab0fc6dd068649040ae931102b248fab0ec6810ddd492e19f924aac3743ac37756198d3a1372b0bc1791cd55856360851a8eeb1fcc3ba463f8e0e18fab09c48b10ad58460dc8f3685e71a5435a82f2ac1f01240258644ac1b1a2417147bd848a1ef43c8560b840e0982b04c19f06be1f6c3cc55f58c0657d2978c025004e4bc2b03c2ad055200a2b02c49f2385580e4329158ac0302dc07b55ff8d5a21ba22bc02708ae570aafec347005157ee0a683caaa0720fc8d79502abf31d440b7480390061e4aafbc153141557d637f8880aadb0cfc151956cabe71afc8ae55f1804200940b355ef892a137a15fc0930d320afaaf6c48b09793dbe7b7902302f23a0aaf5cf831d2e061483a55e98d32215a8b9c191032641d2773ceef1f6a071c8454ec79d8e41bc7d681c71dcd3b1e8b98fd9036a3b1aaf3cf391ebe071c75855e5834a3f4aa55d4ab24920f72af1d2610cfe1a243a686df0b193dce7b9902702f23a1aa1ed02f20da05cc7474571891e15c2a1bd43d286d5786ab3809eabbf03b405255dd8cde19f426c55db8e0e1902922c02124894c8603288350a494c5699093150312063471c55d99ef640bc0bc8e8eabaf19f42c655d581de562aae9c30d06161b049a255d184ba518aae7c08b00fa137aae6c047008a07b2448c8910d121622ae5c6ed07a2162aae4c3492aca4982ae3d4ab24924982ae2c7030c0611a429d86d9070a20f42b255c38c4e52fc119526d90ca18c28e1c6c124d919b6247866d10ae4a3c42291c2ab831d742b755bf80fa028aadec29d0672090c1c382fb2b771f2c3f2515b8546) (ReplayFast.packedGroup 6 0x1834b9695bc98bb3174304860d2e5a0bac1338c811b115bd6a6f80672b152a26304860718ee1a0c375860d091a4f9c5a68a8904725bd262ecdb506721824306972d05d6099cbb583e12d361fec43293052e82320c62e8d88ae8319c48cf93df2e813176304860718ee1f7414e83390d021ba4378868f2ce6163c62e8585250255dc68583831b7131763048c5caed71f7421797698dba1f74bafc7192ebb1824303924eae83181c3048c77151259345a655bd84ce36226dac6dd0fba191c38c4d73881a32065ea824315811f766da972d2eca1a0c30386710c121f746b98c81173e0ee41218dbf1ada0b84b984d738fba36d41cf972d0d061bac304831707ae32045cf8bd90e021abc20695bc8fbb35cc1dc86eb1b6a1a0c1eb83170ce21cdc1cf86072a5e5d0463d8af917b22d4419283e70fba2a326b9c6711b6a1cdcb9697650d06181c3068c8515f20ef41dc976b046e2d445ec82e107ce5cc46b94db5ae5a5d94bb484252ebe5d746cc8db51be20bb457c575dae5a5d94bb484272ebe1b7437586e30c0e18243068af9077a0ee411b93312eba320463d8b9f2ece090c2fd85fd2e86364ca798d8eaed319e43419768aed719e434186eb0b565da6212830caecf5d9c6ae54f38c0e182ca7957679a8e18ac6b557658c121834a6649a59be618446bd4913aec6501a476c913134a090c476550baa1635aabb1c15902ba48fab98cc7b2e622d42b4fd69f162d5d063038afb16a62f6c1929740aec31a0c186575f8c0e18249aa575dae5a1bac303860918da31a45758b91168a090c6c48d6d081a08645e693e71505593630a964d291d5d6e0769759aaf6474a97ed2fd2eaf06140b98cdaaeab181c3069734aea735f464884ad1af15d4664e84af1be93656049918887e336541f883eb162d5d3e17781d0ae9b33e465881ad1a3d5d2e1428260a5fb4bf466e5749850249526b7c27504f235ba672cd771b720d546725747806e1a0c33882e5045603bc038574589961172ba1cd6d0c22362aa85d50b1a895d06ba08a8f07c635cab99d73304015d0663e8219151d5cfe06c955098bb31b42c98c5cae7b322c68884ad1a195cee303860928bd5ce6304860b08e95cde303860d059a5cd61438234ae6719e43418cf703b20c42b98c21915191f7619b86f50532086415e87dd06b5550e0869542ae5f0a0421a572d8dba1bac1d983972e575c9c38c572981ca0c42b93c6070c125c961428654ae431b7438c50a786a60d54853571f891e52ea920c2b102ba4902293c2b70a4d096e013825b08e91e1e3378786ae331a7c327862286bb0d743985159a5ea4b648ac560183fe5802ac8c16b02ce14f400f95a4a2ab19bcac84f37a2ae3cdc2749154ad0b127cb4257178d6e1c2cb0756a388ee5a8aad3d5872362569a433d341178520f629c8867107a157aac1c0372b05087e09d802508e5002e0a483ab0fda1e0c3d9811f0016087ab68c33d2da1578eaf185bd0b923132af1cc350b6e30b29f7d5e327de5c64b8b971f188616f4637571f87f65c7c0b09724ae3f16c4b8f85bd12be258ca55571f93062614a5557178b623114b8b971f14395c66af197192e425c96b9289ff0b8a30d2b92c5bd0bae2832b91d7230bae174c4fa572393fe17646065721943a3114b8fc5bf18e15c6e0498c04ae33578c2d881a32e324fbc0b085b10e9e52bc4c194aca7df578c5ec971b27de2f5ab8ec32505c55c6eaf18bd9177a175c2e989e7236a2ed2af1c5b126ad575e0b095e30dc21bb4aeb571997b22874b8bc9b3135e52b28f3c30123cd5c560828136ad970cf4b655375a2523a840c88f8c904f0fa4049882726e956ee93f95bb05fd4b0e13c92c28fef1fdc0e6537587d24dd2968c49310e64b4491755f58a7257d217dc6af05f55c4e14c83e90e3e15c434c86d30cd95c4634b83f50e615c3e0c28e92ae1b069c79456858d7a147a2b9c5c90a725a142b983cd1142557e3328744a463103419c923125de0e1c18b83e12abd543ea8783caae1714f42c6570983b210d2b83c6fb0bae1d12917c6ff245d586e3938681094a586ab0ec7272c3a1632b82c6f90e8959a63809668adaf523c9bbd17d2cf9128625080bf0a3d46e60a993768d8f1b4c36386cd0daa46e225fc29d2dad12de25f865d096d45ee393917aa5d30fac34b82990ffa22642cd81530e621b2c1e542fb881a4bbc12192e905f54a36150928cae0750ec12f828306e55c061458234adff048408b56fd86920abc93056fb9d1a05cc83556f986860eb41fb8372adef0adc7dd56f5843235dab79c83f113a15bc2b686632de31b3c3a2522f8d5a48bab77c4a308895bb61428394add719749a656e98b461a549a6528d8d7e4a32b73c07d00515b960f4808303d954162969504a58f302c96354938cf2524ab71c14d0791086e139831b0fa61ed43b380030435575eaeb874cadc30fb42d09672adbf1b5c2b648718c021a444389324acc71c84b3156dd829e0f2aad4c1d52b51170e2e18c18938f10544e356db883e277ab6cc6bb15ed5b5e20983c89e3b43bc78e82ef219d142e344850b06295b5637e8744a247448c85253f18e3a1ac424588570ff622949f883c4ada720743cd4af587da104457a483b90761592b68c3f729390bce2d182f2ac07580c42256cf88e24d62b66c49f0b195b2e1fb83d89f7317247dc8874ad93))))) (q (q (q (ReplayFast.packedGroup 6 0x1da43e987911b06143c6d140b58506495417597651bb60e3c68687630f221df43d48da3060633040e280b509ca13a4b9c8df28f535d9413995411af11d8ebb28ddb071e3434141925506fa19e43418d832a72368c18881af04e6356c6bc80e5006e47b202fc6790d061e3402f976505060e3c6c1837d24aa34346ed9539062207240d781bb1bf2356c69980e52a19017e0168d8b0082017c68681411c0e36dc3b187a9137637d23d4cd8b00be34340a08e07005a01046db87630f52327406c80d7134526ee07080df1347341c6d147a982321ba4a1a855880bf017c6ed40c98e2e384a02fc05f1b161a0c37580c913460bb46608da30ef2077c20d841f082a10941eb874313aa07946fc47798dba092633c87468193362c3e880c91b4609b41248df50a1f038418f42499b1603246d186790d060c3402f86dd0c0e18243a381df0e8637e466f87b90ef2182ca238e491be63304a2980d3001226ec0d1813c819310ac2128d5b030e373202fcd8b0dba19e46cc8ddb142e376c1be87b90dd21bac371860b0192017c0a38d5b2ab2076c09c8df3003a36d43d4862b1982092c072944a8193376c1be87b9005a181c3068dcb1c0e54bc6fe8c5d1ae603241018d79006e36fc144823506d64d7c6e682491982034c06793548493011c304860b2a8634cc1e08bd50c5637cc2878474819351b41248245198218ac17581e50192143c6f9552f9b96376c1be87b9052255046bc820328da091466082eb03ca55ec0615355993a50346d14e0784e236d26e5c6070c12372c1388cde9b97033402087631b6f31746dac7171bf9366636e86eb07393616304860b0aba11dc6f94d83851a1824306826324aa0e3c181837d1bb6343466081c52a7135ce02082710ec535c6020803f1b160e3c6864d078856356a66fd3551bf932061cf978298bb12045a6d4f51be52cbe3db87eb07512bc603d94c8953f01ec04e4a8984de0e0c1224a87862a4a8c1884a179bf21d344e9c74303bd268e304860d05d60be44d149bb8c121834057956305d6268e1338d8a9227034406e8cba900b1aac54347dd8dba5caa1f8d77f034a069c65741df8c121834b9689bb13460fc40ef89d304c65db40368913142d077e1f889a3100a26ecade978515121f7433c86830dd608f41c2837f062a317468281df24c10fc64d1978515121f74b9683f1047a5dbc6da978687e326ecade8dcb100a0efc3ee8a892f0a0fc4b9689d3254619e44d1868306222a7c2168db703b20e046834a9f900a372cade967a93a7268cb96976f1b6a36624d1c60d2b7a181c40282392f0a2a24b96860904ce268c6b68a9f077e1034bba969e93471834ade8607100a08e4bc28a890fba0dfc6b889d30c125cb447689bb2f0a2a2434186eb1ae6090c93089a32ec52a7e304860d2e5a099cade8607100a08e44dd978515121f7434186eb1b0e35b41c08d01008e2a7c93094e52ec6337c1aa88fa953f5a7c54f821914c52016bc28a890fba5cb437586090c1a4f9c402826715e22b046408d8707023404bc18d8495e32a24bc2840d100a2be254fcbd3081a2bc2402ca89137656f4bc287dd2e5a19e434186090c1654bc1929689061a5db423a88052b7a18245a68b2f1b6a381c2348b36942f5cb454495bd2a5e5e143ee8805162d26ee50e8a892f0a26ec9d348059b6a20124e9d775153d26ee54497850fba5cb436e89bb07020e14bb48d8693772a24bc289bb083256f43ee972d0dba274cbb88a9e93a72a24bc289bb08321834ade86070dd61a0c1eb83f9047249843ee972d1b6a360cbba976f027e34724ddc60d2b7a181c3758a890d060f5c1fc823924c25e143ee972d13a6285c4dd82191ae20e0409f8cfeae1301140248314aa5f19e43418609239e54bc18655bd8c121834b96977304ce5e145448683091a5e34bc7838106fe3404ade8af91b0b3614bc28a890fba103420c82f113d65c2465c55bdaf0a2a24baa95bd081a2f62bc7d7730c121a0c544848d2f0a1834b9682670fba361c6b98af8af1b2a24304860d2e5a5dcc13387dd0dd65e141bb978d1b0e0e14bc58d04af1b5cb43ee8a892f0a1bac1bb86090c1a5dcc133838106fe3404bc5c1050275372e33893df15125e14bc6978b081a467c3ee972d0c0e182430682392ee6099cb4f97751ae20dfc6b648059b9620141c094e51a395dbe33c86830c0e1824bb7578d8ce20fec39b578b8ce21cdc8cf978515121f74b9686070c1a2f4c531840504722c5c10c8db51b055e261c28d0498bb298c3038bd30fba183411c8c5d162d5e1e6e5837f1b31360e6b88d8306fe5db46b65785ae5a2e7abb4d76d0e312a26b968b9f2ed22a22bc1c6dd2ebd4a8e304860d0502098a489c91300924a8aa78d4f11a9d4a8e33c86832546244abc0c07929dd244e3758912aeff33ec0dc8cb2aef700d4306860b0106041c0144a8995125cb46da977aaefb1a3c63d55f7829e57dabbdc6790d060c34bb68df0a72705542dc859327255de614c967295132a2457c5777a35e49c2bbacaf1043228babb9c7dd2e5a1b74bb8c6790d06181c30487192edf5db4927830caedb1824306976b850a098ab55d6ab16a60fb458b56ab87e60f945ed43f187e22f6cb558b52aec3340468e862b1a1d5d0633c9760ab7b0c9457c54f1a9e2351a62ec2191ae12a2662e82eb2b7a090c54455bd8c12) (ReplayFast.packedGroup 6 0x307208ec6dd0cf21d1c2f140658b42165460b406380be155402f8acd0efa134c075803d0c0e182c673845d0952018c69a8d3719b634ec06a85ed08fe06542928d2b106220b441a87b50eee0194a9a81cb1a5d019601680730012474c04e82b305ae349c691827310da047403240638382018c7008e0b01aa1d643bf88350be255e2031c1c102fa33b467580d50bda11fc0318758959b34fc2aa8cf302fa154470a44d38c0e182c566845d0efa34dc2698e0b02fa15546764acd8c12139490784e91a6a47e42698e0102fa155467549ef8702565a3bec6070c165d122c2c0a700be19e4340860917da30ac5978d0700fa084428d920f12da1b746838c9d0dd2182402f86790d02029c03e82110a36483c66f85852b3e467c01c877d0faa2b344f78af0959b567c8cf8cf31c0606546eb96bd1b62029c33c86830c1237b418882f115a6166c56649ef8e7a1ba434085851a651f5670a8e010aba34523bec6790d02029c28d86e90b0a1b744a38c09181e166c6778e151c1634540e3887913de1e44bb1877d0e9a379c5d887d51ab710540ef4d07814e017c36e86790d021ba43048ce70b0a1d346838d3310c6147a699c1df1816343696292ca9a0f33cc70a8193194d25b64b68e0f09d2380a673c55100bd2cbe6158bed014e017c33c868119ba132c28d8551165d337e303860b09a61172597ccdd0996357c6b386810dd216146b185ed165d3276023810d0a1d132e303860b29e611746b184cb193930ae5f6805f0c0e182c61594f308ba132c5ee8cc199ba358c64ec193191d30ae02f8c2b1903075c303860b08ba1a04338855109be31760758200985f03c41004c2b97da00f402f86810c0e19c43058cdd1abe03542a894f52aee11746b191f31aba33ec25484df2b9e0654274814101f6354c04e8d4b0ece20c42fb85248ecf00b4303860d0f0a1d9c08f826904e60d3c11b8d4497db155402f4bdd83ae51ba5a6c0f30a692cbe2d886dd0cf24b2c578c74d03bd25b627684ef1bfd15a64b6897f0b2626821cbc0452799017e2b486810dd22bc41cb8df70b16017c6ad80f322ce080202fc05f19ce063c0c68dcd193a5bd420191e895e30e5c02f8ce71bea15a433c86810dd219c46fb858b09b2041c21191e928d653d466085192d425d446f984e917ba16845f04a8985e253ba50bc105247d26ee2cd85950b322fd22b4c05f19ce1ea42b4805f19ce26ec2a98df6937716542cd8c6e8f5319c42a987348ed305141c18b2f151115a62b483971bed15a63b487a912d6163c2b4805f19ce19e434086830ce2313c2d18be909b2138407794df1a6605dc0c18d5b1b9a080421481dd1bb6368c1888cc105e22b7a3d4c58f0d0219c43b487a9011e13844d1c59f0b422fb23d4c05f19ce163c3b485690cf21a043418671193a167c2d0897717da537c26c8d3301de05dc0c18d5b1b9a080421481dd1bb6368c1888cc105e22b8a3b4c6710b1e1cd22b4c3971bee1da46998569030232722b4cdf9072e37dc3b48d330ad21a04374858500be339c01a860d0c161ea4022807b291600a48cf81051a1a36144accc2b0b4230ba3d4c6790d021ea4400d4f50a3d1ea66608df900be339c3d494e5100213bc5a648019bf20e5c6fb87691a6615a434086e90b0a19c460985a12d42305a3d4c7691a6637e466081c1072e37dc2b486810dd216146868d8513f207bc3b4c6810dd20e5c2c28df900be339c36e8679020e108c3b48c9d29be01f4023804b02de343428f92631b0a302c4ac476980be339c211808f0ed21a04338839709c233046fb8df90cf237d428d97510bda13b45ee4769872e37dc3b480f3031a356a3b4c6810ce20e5c047876389c214da211c0452ef50e5e02f855319cd0d4e072820080bf0d4c02f876308690d4e3d48c9d01d608046ed87a9193a0d4c3b18da300be36ec0a486dd0dd6068c211837d072e0e648f5876903b21fac6998cc10eee034c178954488471ea464e80330ec6017c08c86790dd21a0c37586090c1a182c21180490ed2099c188807b03b2507a211c1a30ec6368c02f8dbb1bb61ea464e8353029204643758d8b2e820bb41bf952715522a443f58375080a2004557874f08451ea602f876302f234cc0c28d5b0ed2362c0c98df7032237346d18dbb0dba19e434186eb1bb60c341cb82ed06fe2aa43a381df0e861d3c6fc8aaf03ae0fec99947698dba19e434186eb0c1218343b4938703aa074c188839904cd1da633c86830c12183413192552e525cca3b1c05f190236ea1a9c05f1b76181c306834f06aa0d4c6bc8dcd05ae08e2287c60d0c1600ccb7340c985020c0c92a40b58c0e1834b8084032a01017e02f80c91ab5017e05a805f01e61b7433c8ddb0402075c50b40c9816a017c0c28189193a1d5c6fb40b59a66545c0bd87a880bf017c3d9802d1bea032405a8d8b0ec61da46d189a31ab6051c6ed826d00821d9c3e982ed0a1d268e3b48da3016a362c6ed82ed0cf21a0c18686eb0ce2109c6e683d70e6e2bdc1f68abc8f53109c6e647699a0e1da40c28c9c8ed310943068607281a35e405a8d8b00be1ecc6e694dd0566532403e817b1a651d8e6fa86070c1a038406a80db1b46330464e8a9f281a2bc46e68d790566537205ac0c91bea0a0c92a80b501c203546d18303198102d605a9765071e34340a0828324aa0bac6b8802d0ece)) (q (ReplayFast.packedGroup 6 0xba4b9c85f901f2017c34086e90c1233e467f8d011a1e5d847c482030876514c5ea858b02ae1ee22fcc07b00c600cc50b809d2a490ba6031807b019a092c063831d2eba1b7468e8df105d24c7c4e98e1a84970114019807b247e03e4031975d0c1a181ca0686dd0cf2139428285010bf2092c3a689d31be1092e30680630c0e5034bae807b008a00cc91f80f909ca141428085f90efa06ac125477d8192017c36e86790d061bac3048d251a4634d423682030c5620543a692611a5e2f543df81df082a514a125c60d00c6181ca06975d00f60114019923f01f2139428285010bf21bac36e86e92c3a032402d80cd00be111c33c86830c121d34930877d03be030c17587bd2e8618444d2846d1aee18ac40a8bd50f7e104412547bd8c0e28142e489fc8efb030430680630c0e5034bae807b008a00cc91f80f909ca141428085f90dd61b74374961d03e219e4341874d03d249840ef81350efa1eb63a18ddc8efb0114019807b247e03e403180c90c1a181ca06804f0efa1d0c6c4477d80be10ec304862b08da2f5440881571aee10542088aaa82af017c01886070c12080c308875302ae314a2fcc6eb0dba1ba4b0e80630192013c02f80310d06181c3048d971b0234fc7018e1b040610ec308862b08da314c408875324c2055c5e7431d863a068c0d281b12862141469f431d80c601ec0228033247e1834303940d01f23e2418e80c900b20174066805f0bf2031c27285050a021df46cb8d8d08761574135c26b02611df607c806300b203343be9509025e0e0cabf828d1b8e15746de477d80ba1e44409817700be34fcac28d348bf318340318607281a01ec0228033247e03e47c4831d0192016c175877d0f2605dc3df8d251a4617e46cf477d81f2018c064804500b20334097877d070a0e0c6dc828d108d1df66c483811b0e0a34abf45f9806603341c283831f5e36e218ec0630192016402d80cd1afe364c69d8203034a0c7406382eb1bce0e14235c7bd025d0c76092805900ba017c27285050a021f547008131087609ae3c8881308d5018e06e80df12262bf46d4807b00c63e246d6406381ba2bf44898045031205dc67094df1a4d017e02f855100c61554a74805f0efa09ac0318551063a3074135431d8bfa382a135c06300be15442aa8c2b00be15442aa806317da182402f886304d630d4635898500c60c740a3802d182e017c2a880390312350c6d68e0104f611a4912426b8e2e17e4338805f0aa247e434084df00c60c740a3802d0c0e1824b9d86550fba0a2c4318ad30f5a30240c4958b1b8635fc6c98e0105660d5423f826a8f5b017c2a8855517da018a2fccc1700c6037c06e8da8863b017c304886300c6017c2aa86710aa247e43408ceb1902137c6048c9d19b2050c03e84a9182e338406e8ced08fe33bc2fc852b106a1eb441987d703fa068c0d68cad01c6030ca4582eb05660c72640c06300be15542a88c2b8efa53a260ec5fb00c5305e02f85510aaa018ca748c092d7a305c677818f19c5305e02f855100c606240c38dd29813017c2a885551812018a607c009048930266048d3b02e233ba604c1770312336a5f6ce0b031233b25d8cbb102ee05d46e94a17808e285a5d8cd3b031e34aa597c6f52cad1eae3d5831a95fb037406b8c9495a7010c0208d8c959b037ca9d47679b0e5e246dc44cb84ce0a4a032cd571a8a03246a3820301f201ec0718cdd0dba1ba434186eb19f6045c1ce83852d7a513c6a9837907ae1ec41ab94dd07d22bf2031c06300be019465984cb0ecd25661489202899715542658cdc8ecf357c02280390d0219c4306860b12b235ac24385550aa233748fc8d6309be05f40ca84a90bee01ec68f8d530052550cb5e80f919f6352c0a080e1007e1d9c99d49599abe1a0430386710c12182c22e85550aa21c5c66e8d6309be218c6a7802d02fa0654071948b1aba47cc0a48d1f1aa60acc02193432d7a5c9c6a294e31a96351c070826a80cb019402f42e78e8e179a032c0650aa247e410086810ce203cca5840658c12218ca7b85510aaa47e401c86790d021ba4338916705ce137c2b48cc9195a333c661851902fa019465884e71902334a2b4c60d0c16011403d8acc85cf1ba4340855122ce182443194f70aaa00e4079877d0ad22b4c9a581d9008a5d7438b877d0c12218c2a8855505ce5c9c134828b12b12b4e6568ccf0326321a2b4c6dd0e3215a48df4acd80521ba437581d903aa045a4acc6830ce20b8c375837712b234646828cff1a06336468a8c8b056e0d542f78a3a92b320c44ac8dbd1b8650fc6e349598dba19e43a681df2bc60e0c0a28cf3194e36c46c0835501f61e24b9f48319b1a364ca1f8d968ad3182402280491986335c6678cb90c5615a203ac07529dd20b627285c10b9d1dfe27285c125951d6664f84ef194d1cbe0df8c9a8b0b0e3cbb2411d8e5e354a031c05f0b0a018c68f85511ac605f42aa8cdc80c71614031811c89a7134c0bd81791931134e644817f19c5047602f8551023a1a0430386710c1611745a684de823b1a0433c80a7023a146428f80f30c6e134a2f6c59512b1134e34186eb24c21ba4340858b00721b743718555265e24bc269815312e5134e6468d3b0326336a08ec60910c5018e02f860910c61614031805f0aa21a043be8679014e1464374858b023901960328c130b36) (q (ReplayFast.packedGroup 6 0x5a740914065801a0244066806501520474019856904010326135805e8153019400680910066033410085692f060322032c00d01220194338868100be111c0668247003a02a404f42478dd6181c306815702460324a06842906e50196006809100ca055c08ec42b019354b465d80d51b510196a8f800d01220334341801d084e10ac8b6400d8122018c02f84470d021ba4375867100ca00346af80d51966055cac481170153154c26c400d80c6019468f80ff0192024406686e90dd6003400c801d022e474c08e824712b2018c04880c900ca347c07f800d0dd21bac08b80cd003a474c0548d4b01a632cc08e8d450032091c1cb8d470406017c18e8d5d0876027c254805900ba016ca78944f10121132123c06300be111ca858246872f0a14901411d803a3e246b182d70239091e03180910dd21a0400e8f890b16358c30385a10b363122054c01d1f12358c68f809d072d00360318d1f0122181c30681571966034c03c8d4b281a5d746a280a929ea0032054c60d0c0e503402f84472eba542c68f815707e200cc33c860b00924a8cba4802922c6079c4f283ed02a6354c50282d309a23e82006c05f00c6357421d8d6b009e016c0188d472ece080c0068753102e1ee423680a9048d0196048806300be111c30386090c1a019428781570092012c65980d31a965034bae950b2ece263a032c05f00c602440328d5f0eae041c13542e980be1d5c135c44705d10196048806300b2016c303860d00c90326048806300b2016c303860d019209ac6af806581aa03846598d4b02ae108ca06806484d7024406680c92b16467c02f84470dd21d5c13581070ab109ae03186090a1e055c024804b134232ccbb380d32eba352a064c09100c6017c22386070ce2183406483dd02ae32cc0698d4b281a5d74a85826b233e3e84267873487bb1ba43408091019200747c4858b00c6358c06691d3233e347cabf84d307ba0b5c1cb43dd819a024404f84a923a603fc031805900ba016c02f84471a8a0f741698d4b01a632cc18e8d5d08761134404950b0e2e0a14a788d470406513a269c60718ae165463343dd80c60e5e0c18d528193018c68f80910dba1a0c3758d5f01aa03846598d4b0192522c54f8d47233e354c1ee8d57073a0e141e08b5e84d7347c1f8860703ce28520abc0330c1a182c1cb409182ae036406d80630122357c6d4842b0dba055c06d809101b25d7c6d44091819a14d402f826b02ae03640678cbb063a369468184e50a0a36c42ae80910c3509ae228826a88df10ac38c445188565e0a135c15701b2033c03180cd00be111c30386091966352c022831d2eba0324bb397211f5e00dca85898c82af1144645805f0876055c64480fb08de157426985f90c56321c0e384ef04d518ae2ae805f087603349a284e504d6072464d45f989a615742d8805f08761b7437486eb191a58740de826b13f616d44fc44d38aba16c402f843b08be018c64786dd0cf21ba437581a304d61d6464381d50bf111be6538063191e134c2378c868a3b1de42f544d3994e055c0318c8f01a63254066950d0852134c64641579916033402f84470d0219c40ab855d194e147464380d51942154c3b1415780be10ec6458157194203546438423191a03fc3158ca709ce06f4135462b81aa321c28ec063191e11be066851c82af018c647805f0876322c02c805d02ae321c0698c952eba32ac3248ca717ba323407f872f02621e44409846f0c56324c951842b19ed1926643845f0cf21a042d884ef0a3e30320abc063191e017c21d8c8b019a1b7433c86e90dd6108c64680ff02ae09ac28e8ca70bf358743bf8af08a3b07741004157884632340dd8c9a80c70174066805f01ae034403181572a46321cbae80c91956324c18e8c9f087618ac2fc8c8b0c92323407f81a50efa11bc28e95088efb0c7464f855d194e141429a464980be0c7464f843b08461e9c6448ca70362157484988788bf3035c0ab80632a465d7465580d1190e0324649831d193e18ac32480452a8617e2324c05f0c0e182401b8649131917e60ab80d700c6034464380c91926548cbae8cab063a327c31586830dd6182464685f919320f745ea83c1193519263088c908bf317e401a8a1702ae035c03180d1190e032464995232eba32ac18e8c9f0c56017cb9b8c910c22323436e86790d061bac3038609193649840d48bd51426079405e874d1ab62bb22fcc0d702ae32340ab80d702e23222228d4f5193d055e03180df02ae2b3454f80450192373c6c784510bf21834303940d1afa537c67694dd056602ca2fcc0df02ae018c5668a9f1b9e05d469b445181be055c30680630c0e50346be8acd0192363c1018045006601ec91f80f9153e1ec42288d1107be3782228c033193a285ca9243df80b2016c0668385289d055e068815729ea330c02f80632eba335c3068607281a32dc3088033019a18242288caf07be32e4315898f1f5e33dc65e83831725114602f80d102ae53d4661843b00c65d7466b860d0c0e503465b861100660174066804700e20a0465c862b0bf2203422845f980ba016c426864887bf01249518faf19ed09ae02c805d04d50c76280973882af055c3ab805f088e0114a6f82e98dd21562125c6fd067215ca0abc045006601ec91f806301925d743068607281a013c06686eb063a092c06382eb07be) (ReplayFast.packedGroup 6 0x24c14c9188860b14f401a803906090dae8e489ae81430284270431f880a4c2a18ec60125790c2610c949e860f0ae484d43058b52156216dc69508cd0b660e081b91f6d0b4e77881bd1d8109ae376855884b71b7c2ac421ba01650247d8420d8b7e52920fed4db0ad9046e7ae9617201d028624a8534812b38dc7ab81731e95024634b9778810b14f42ac40558eaa097438b839480a718541f1965a80a3101c15086a32a61013602480450d1219f418a403b8bae17644a34003800617442ec8948800722b42e688ae8003010401e8fc71da6021400080031c9e00ec026869d23fe3efc027825b1f9d013e0739638809b00ec0018e4f11b2024c4a0403b810a1a7c352803d1da65124b4c8ff7007651347fe403b810a1a940018e4f095a2502001c08500823f1ca2480030d4a0b6c34f8fbf000a400c1068992800b0a14a2e4003807a522c7694001807a3b4c0008e4f01c6000a000c00105660244026837d007a3b4c0208fc706063f3c042800500a2015415b8fbf299647fc1a7836b0c1e187c7ec8ff723d61fb4049844e80070004159803d1da601ec8e940018122021401e8ed30002393c071807b05ba07f40504001812201341be803d1da601047e383031f9e0bac04280030002013c028805306361f4c3e887ef0f6a1dc404a803b1e8a06147db84271fb247ac302834f1f7e0b64a65403b80823f1c0268253007a3b4c01d80350236211c7fe411b895e12b47ff85571fed02460208fc7009a094c12e803d1da63f94ad680911f6e046c727819102fe3d147d38107010607540b3411b80823f1c01e8ed306063f3c08d958903fb021435288d88237021401e8ed300823f1c15982b505723efc72791ff0d3a504a048c085007a3b4c0c5818f1c9e3ffc26b9588809b00f476980411f8e0c0c04286770236473c135804d05be038c03d916c809b09ac01e8ed31fe2021416e8e4f009a0c140fe8fb7034606a47d3808301220fe40b3404d84d6021416e8e4f0d461a9415980411f8e046c8e78fbf007a3b4c1818fcf05d619d40268001009e014402a8053060e3edc20184270636086c7ec87d106aa1dc47a295470b3e048c8f4854105a50c1e135808505ba393c15980411f8e046c8e78fbf007a3b4c1818fcf05d60134027805100aa086c1a78173030a3e9c8f48f4483fb09ac159803d1da601047e383031f9e0bac027805100a60c147db87ab03f90c16135808505ba393c35186a5056601047e3811b239e3efc01e8ed306063f3c1758675009a013c02880550806109c10d8fd906aa3d148f481231f4e15040c082d38b1a16bc7ff426b80823f1c08d91cf1f7e00f476983031f9e236415b948b1c9d083630896991fed046ea2480411f8e18e4801803d1da618a41818fcf05d6013c02a8053063e1f4c403864a810b00f476980411f8e512468d8d19010a046c1838309016e02ec7f8868b2aa611ec3aa9371025626c420e88b8823700f4769808501c6393c0738fcf00de01047e3811b04be50ec1068fbf05c6096e15b88d88237021403780411f8e512408d820d04d618f4130411b807a3b4c042806f00823f1ca248d1b1a320c1412d8261023618ea135c03d1da602140738fcf1fe2038c72780411f8e346433f868922ba239c4d8841528f624b48f888d929960adc7df4085807602144558070810b51240208fc705a6346c01e8ed304d6021431e8d19060a0a5412b88e712c22434381831d047e26c218ec03d0082106c35982ff243a1d12169d44900823f1c1358d1b007a3b4c0428d19060a08341308267050a4b72042c0c700420214043863b08e909ae01e8ed300823f1ca248d1b1a320c1c18483050d16046ca24411d82b20d2ca03411b888211ca054c48726a102460c281731e8a041c7d3406580de541c8e9406385020e5202ec54b0ddd016e1a3811680b31c0408d400d80c6003467d80cd0dba19e402d805d195e08040ee805880bb0034069975d1a05016e031800d19f6016c68880e11a061b74237405b80c6003467d8091019a1ba402d8757099e50748cf826a80b71b7438c8063001a33ec048811d0856522c68180d3195d016668c874d03be1d0c685400d81520194048805900ba016c066805f088e1ba400691d329163e8400e84a9099e0b4c2ac8123069e53d4236843b08990b4e0549782801b02a4048803300be111c37486eb0c0e183418e8559001a5034169861306e60064091400d80be111c18e86e90ab20334006820101520194048805900ba016c37594f5072e11b421d83df01f2048c1a7840306e65d1ca9084a9089b113440687f30756366c0698cbc87bf11b405486dd07be1c62236cda501a6330a1efc0a919ee5db40d1805f087602a4048805900ba033402f842f0806048c00e809f09521134404878b025e54ac3b3439780ca53d400680cd04020c7405480910dba1bac304860d2b124d2c25483990a6a13940608267072d0f761c19596872f1b7433c874d03be055c07c807b085e20c416b83970f5a380a1cbc05d00be10ec30d844d0aba20246f68d8104060f7a18ed19f00ca003404880cd0dd20c72123c403024502a6032800d0122033437480a9233e091c18ec757099e09ae10085af285e55ca123c0a9001a047602f84470dd21a0c338842708560b84a8f85588153019404880cd00be111c37491d31f42005c00e84cf0ab2)))) (q (q (ReplayFast.packedGroup 6 0x90c45948bd85720ad471048b785720ad473a47758eea0eaa0fcc6f103f122ce91792432cf922be35f86b704c122b6007929091570514097488788324ec22fcc2990bf100ce19b80328ed309bc3b445738df615ca43cc6fb1f71200e381880290af1a4c59740538532014a426c595134520b639e882c906b0cacb004833892a5412285c6c10a1520c62e59396902f1664b384815881a59a2027c303009d204e386947a9023176cb42480d819e5b0a000c03f0001094e19482530615202638d919a900f09ccaa848038a72597a3f7c71f27a9040638f81008fb31c6cb0947d7806211f23eac00f051e4ac23e8c3712d7d1ef616780b28f730a1c21747b187da4dfa3d6c00f08b61504932924701321382001c0450096000c28b85b106d626cc2f3849f0a3213e435c88bb130a23a4a3a841f110e22848bb874f13561cec1f084bf07f624ba25fc14f097d1766902805c86d719bc33a8518800726cc2ec874f000626ac00c80170e6a1ce433a83fb06d51dfe0d981c51f6517a624c926a8bb3000c4a685eb11661764033877f0f5a08042f447ad8bb201143d68f3523ee24ec25795211c591eb60258047035a3fe42748ffc8bd3012c02290891de213a4842400380ce08042f487b100061ee445987ad11591ee64c28045008e1eac8ab85fd1dcd1ec64c5897b12ae16d43d6c77f0f5717ec2fb90888eff012c0228f368efb4d0495d92f48ef3017c64d84ad1bc11dce66285132ab91db62f185eb03c649d23b3c00f237d1d96272882d0b9e16d4505438f871e0a0c2c2876504c61c1ca344765871e008c09d476382920d541d147598056036c3b243b5876a50a2210c12f100610823abc07d0af205a23a6c39527ba0e62336c0c10d824b8a325d593026518ee17882ef21a9183e7858eff05da3c9a2e6c5a30b3e31ca268c3e305320cdc10c86f50d26225c44a888f0f8a1f6c8d782c106be05e41e544b3804200940b7446f8ee64a84aab43598d4a0a9c04c82e2863f28444ed841113c501b601793e480d7003c0388faf051e1c62028c00f01ea4b047d78718807304ec0128476806f450c75084ad227100d6a0e95df0865004601884ad09064be2007c06b001e4b9400880390de21a3c2688051006a00dc1dc92d706f60ccc37683e108060c7c036835911d501b600783b925ae1b8401c860f00da00521acc911261259ca035c46f001d00e600784d100d600dc01c806d06b2189c4cc87050772005600a871886b3134442f89ae802300444d440338de60d62007c64b001e24fc31d806b006600e47888535278d0d661f39678801f003c31d894e801f003c2e64015a52e1952007c64b001e4d5a009c4ef2201003e3a685b100d60144036801306621ad431d84a90a6600dc01c800f002a235c14b866d1b56425c6d394a9112e43f415d803700d618ec2548533212e23dc01a8f7106b2004425984b10e6226a2336c03705e20adc856401580663a141788e9e801f01ac028806d00260cc435a848b0c7612a4299800f018e23dc0088035006600dc01c8f2b1c523bd475c866d1e1213cc25982b706ae0d6441293cb11b5004e35a848b00d618ec2548533001e014406388f7002200d4019803700721d340098ccb1e5638a477a8eb9198e19b4259835706b23c6c00a85b109e620943ad916f0e620a741fc8932802b4d5c3254013815a1d34035863b095214cc32588f7002226a445b86f3002616c42ef895f12e20fcc94e40138c9618ec0288013002a01b43b7937104be242c23a899d0486436427790da8e9b148c4c1472f895a44ea336c03300723cac2588e288c9713444d746498d12137231dc4d106c226ba315c1b3038a3eaa30fd48f04325dda182c7050c3d004618287050022187e91687368023101400842fb853a0bea30dc6f527a500461828705113e58843918011002601b494b87470caa19bc33c92dd0e6a0d34a22431f80a20a7414c88bc860b1344182831f11f50c16268830512f216b44a2898912ce4d0442287c52c42265c02888eb233e237414b821907de45fa302c243245d15a638f866c89a313442b4919f11ad17e61f482192d4a523a2b4d6210bf215a44c845f98b5a24fa2b4c6930c020c142e682970d661c742b48971091e215c422971311ee11be237892a8ad316b418282970d661c7410c94bb07de45fc24787c10ad246bc20a887a8b9b0144472447b86ae0d54745446f806a00dc1fb919c88cf0cd418e436b82ce56ca1adc3b90e3101461b5847b00a20d6c18f88f686b713441b5405186d6014418284d080a301441b584d106d611bc01980370b5a119c30086f504320d6c48088ff120a240c37d949f22a60fec19b88fc86b70d6c4af853912e115a60198037127224841fd949e86b70cd41b586fd08ce1a4c10c86f50c0216b41f7801108de04ec38e806b006e01b418e876d0ff2210c3ec92712cd60d6c383839f239a4bfc1fd8925122e219c48e405180a211bc1b588db119e230c46496210b5a0c1418f86fd11a6231c46688c10c021bd419a915280a30dac02884d08a1f1bd48a944d38702391218fc035006e0c7a237c36b08de13464d4847b8e9e260a237c46700a2235c96e8647060a16b4972895f11ee24fc4b889830c2a11b6a4c934088cf58844c8444f8eaa097438b9428889b0c4490c830a87bf0aac8b1834304ba1c3c91d91ac872f) (ReplayFast.packedGroup 6 0x49f439a87390d46186c468834f07f61b345ae47df8e0e193c38c46cda5ba0fec32389148c370f840a983c6879b0ce40a983cc8a9b20c42d686cd11e216dc45388cb0e7a20c4a3a87070c12467c39187c710b6186c46883fb080a1ccc5d686410c9e4d942a686208c83297c5e889150432191c8bf92dd0cca5b545ae461b8b6e229c465873d106251d438386090e4651141998909066620c42db88a711961cf4a3a86090e0e23d439b866f2c1e19dc8e086cd233e1f9c3ef839f076623e446a861b160e1bf41c3823d0e2e190246acb9511aa1bf41c388fd25e523e65428a3d14ca294430086f511f1242641885b7114e232c39e94750c121c1c47a87370cde583c33b91c111e2467c42d87190c8e242448a949b11aa180449486f50c2a299453986fb22a524a659a8a9b0df6503a46acaef11aa2e5248acb1314be18545e8490991fa10ba47ad1c1233e1c8c47a46cd8b6e229c465873d106251d43838609233e1c8c1f091c10d9a23d61dc87190a8e154c47a86ee8d9b20c42db88a711961cf4a3a856707c21cdc350919f11e219dc383866f2c1e1a348e086cd1212247c2d583db06960d2403f892304720c44a0a891492470cac3b3891a923f0fbc589491b8e321f5421849159d460aec858490994be2a1451e8a65293616ac30086f514a20ccc47cc6fd22a629ca366c8a70d9a297c516949b0d665b5452846cd914e1c7447c86b3052e1d1436686fd0ed6123c5d6949b16cd23e61f78a9a91e316dc45388cb0e7a163c418947511c623c48e08707233e1c8cb4683b90a8e154c38c82c911eb0dec19f970091e316dc2c788c491c70f84462c153114e1ff41e386d7118920c6477883111c61c1c2c785b7114e216c37d85390e8a198c35486b30e9e21cc421929511e22bdc5ce86470c9e574412e8c791516592c30a8b4e9063238c383858f0b6e229c37e87450e9e198c35486b32c1e23bc29c887310864a5457b88f10ca21c5c41888fd00e2286c479c1ff086923c6383936691df1d3c62148e38b6e229c465873d28e9237e0ff843291ab1accb6a48d187f6101458948cb8d565c12462c1fd07921b44aaf48bf817207fc0f648b184fe582a40dd4730a291e6e9a081531fb91e660ff80708d93467c53a82990b5a488c5f38c3918621a6404981532d760f2a362c8630a31185e38f96b48b2f125c22244bd91b611121c4d3b91e210d7e40d83e107120fe41fb89a706be1a5c46a435f93020d7c3cf889b269a23d21afc8f5005a00ac0cf814d005e1bcc9a688950fb60d7c19a874f135a4fe448443899252266c40d8389097a1a94201859707c2185c0a6815324ea25ba30bc02b005a067c3cc87db117d165e1f0802b005e00b449888f9066e165c0cf862f0f361e6432f92d50fb6185c1af89950d9225d42d389668b2f05344b283370c061bfc2cb927512e918be015802d2a1d165e390802b005a054c3648539033e1e7436c44bd90360f8420589a711aa12f414c82971246237c8e4874f126912f634b83b9005600bc16087c30f821f1491991af112e1cc436286cb12520f1425e91c90e0a1d1c38c86a90c8e18bc11e83af11c6103448444bd935a1d3c4c0438990360f844628403127a269c46a89290d2a00ac017899d0d2a00ac01887c10f8e1f148d7881f112e165c4ac84bd0e6219ac3658389124625a44a596dd079622c40a694a0871300c4015881f096e1e7401685fd0711231640d83e1127a269c34a88c50e621bcc47a48c5912a1f6c49488bf91ea216637988d090370f84015802f005a467c20283fb0b5a206c39a927d0cea1a3442c892905320b043e187c7101e1e7440f819f034205340a988c5117e566449b48c5806223cc8bc897c917f00c4015899890370f84018802b0b52206c48f8915118a248c2478699280a206441f88731235206e0158031005a206c47888ef117e054c34c819f2da6501240dc337005600bc016881b131e232a40dc02b005e00c4016898d0f32206c0cf8153126d263614c8337005e00b43ed835f0d9224dc8bf87c7103e26324cec299058126662fe84b6932f48f497a499180fa059a4c7c1530d9258224c6c02b006224f44b786992809262635584690ba647524bcc5d7025a49744bc498381da0cc24bdc4690baa3cc2460c41b118125e62eb91ba8b2f00ac018848f0b2e12f2468c02f005a0f9cb2c4859805e00b445f88d1118a1bd419b88590c2f00bc01886f50c2d25c636b83ca8d931b2c364802b005a054c0cf95030f2d259e0158031005a116c8318ea51f220b5c1b895c312bf008c0914959805600c4af6494f837605141c088ab2b2647aa4a4c10703c6059a423c9bb109a313a007c00f108d251600797629283003cb0d493f801e571a49dc00f2b2124e600795a69267003cb59492f801e52b2496c00f295524ae00795fc924b003c8d84921801e56922a2c00f0a892476007961e922f003c9254913801e43aa0b1c00f02c5244600792c0921b003ca73490b801e529a482c00f2639240e007947e9203003c92448ff801e50aa47ec00f2535184e007861291f7003c98d48f7801e4ac2475c00f22c1239e007916491cb003c92d48dd801e491a46dc00f24c92366007923e91af003c8af48d3801e47b2467c00f23b900a6007802880e3003c03848cd8e521c9c0b548c98d6621e2463c4ad1c99230e35587a49183)) (q (ReplayFast.packedGroup 6 0xadc7124a218182534a3dcc3bf085e0ecc21980350cde3c444c785e30f7208044edc3bd0ece55fcabd89c982de52ba3dcc3bf03fe03944ed94d312822724a5a4235a382467c11a823b077a1ee211ad1c1233e1ce41dc842f050e08d410591a4943f285c5b98be314da306419c829907d21e6a50bc41116e115a61f4856890e321c45b68411182121c643886b10d5a3102438c721142e104461d8be710e229d250bc72116c62ddc5248871853221c250aca15142e11a45ba84111871285e5b78411183d28565c5841118d9282e3278bae881f04ac20e840f140301fc5ec49f9942a2e422e2c9f90b8a16fc2dc8c3093f327e450585b3140127e62de85b713f128562078bcc8ed3436c88e90b50ed23ff2509c6770cde5c22502d1c10e120ecc96e88df008e01524dec9bd1522107c4e549bd883610744de494b9442106c52149419282252a4fec031005e00ac73949fb93f62f345c8840d15d527ee4fd8ab908362d624fdc41508222aa24f8c9f1226217d483949f18be217f483b49bf958226fc20e8aa0939327c44e48ac1083a26fa4f8ca91143e0f8c55049c9882227224f0c9db0256106c20c89ea93b71054206841313c1215e383960f0ecd193e327861586c210445b3834f13a6467c38483b3113a18543498bf88c2b0f8c5f98beb17f22f9410c92710b2a054c41f887485830a641f1821924e2185416088568c9f0d84327841b13f524664fe891916aa1c244ed464f8c9e2b1a4edc3b311bd193e18a8bac86c3467c1b088a122ee193ca478a648c9f0d8445292d5069e467c327833513e227f45aa87090766276c96e49fda7ea2d9a4f8d19f14aa4fd4522464fa33e193c53249db8c8e18545d5889d8c0e238a327c361175a0fec32786e122e9193e8e08bf9113a0fbc2ce43618c9e276c1b08c0483fb16cc29c81fc91c749f434d87230e32151c2a894592b86082c313464f93b6274c4718bf3291e46bc1f183370e7a0d3c8cf89f117d616dc4658bfd0e0e1ae43278bf90b3b1a4c2ce464f8e0e193a4f8d48f235e0f8c19b873d24464b84346869b0b622fe4465859d0e0e2ff2471c9f111c62eb24f8c9f10dfa27ee5b393f5175927c64f88bad062a2fac56385b7281d27c64e9834f233e2ea41fd91c117e208648ba834904720fbc85249db97e6276c5ef49e58d3649f42a8862693b7274c4ed89e52dae2f924f2d48f0ffa1e8c3ae8c0523921c145638be50b765adc5f590f313da053c9f0464f8c9e48e24edcbdf13b601fc5d649dbacfa2f924e9d19f14c926ee5948b27164a16cc0a9848f1fbd17ce3ae879d0be526be13a87f4931f302c4c749a9a106184483c49a7a0d6415c1aa8f588f1f054c3c749a5804a009c1a6482d905a16dc2e289f093471bf48c149a1aaf655fc0b7499da14605247b3499b9f4e06b476f4999a276452c30890b0932b0a64a4792271601263e68692c718a126368408981830a3a8a2f9c0930d3217ca2b4c2990d3215a24bec611090a19324bac48f0ad614e452c8bbb161e52ec55a497196aa0cd4585496f96c20cd458b4969a162435c88a8ff10ed3080c3b44967866a290a4b2ca57161a18545d949599526107c4e6494b94a610345174941882a104450f493d866e1e6a49bc767086924d610c861525d645fa498c67724a124a68bb924d02a61f9c2b6866b12e101561ca80552e4915f62be816892475c3c7bf491b875e47fc969489f89461294014485d867e08d241ec703048611a441e922e87930a7420a83c890ab128c4a047c98bba24ba1ffcc690c8e01fc8cf8bcd15060a6419b83e30d26086430a885710aa0b0642e91af0f920f2c0bc82c080ff227c1ff807f16a124261a5815907b123e6357962e80ff0fec8e0807e91e344c47cb835721691a8e7ac818b1c7101fe478889f233e0fec39b867729361a8c529821909ea2dac1a794c1047201fca4f46a3a33e227c54683fb0e6e19dca4d94c107ae1b8447183150d4623de47b825e8d470d3c1fd87370cee0f5c1a5919f298208e4478949b0d45237e48d842e8d47086409d83ef211d0c561fd87370cee0f5c1a586e124a219bc47c86a3061a0c5402289228d470fec39b867707ae1b8402486a311ee45aa351c3fb0e6e19dc1eb86e10d46248c46f876691f31cdc33b866f261a05a40418923062123de14182850e3123c644f8c7a91c70fec92940158e0a005246ac6550e310a46145829106ed00ce206803290db02ec1938a9c90b70cdc18e47d38b7a172462747cf8d564f123dac2a32b5d002606987d30f9e1ed43bb886d001202ba418c46b06e60cfc12f452b81c214aa3f3c5951fcd14ce257853322891e3e1ef85b726d11a860a6887488d70cec1b940a984f602a2003c26d0f1e1dec0578007001211aa330c7112605190620a940e8c3710bc143837287bf16dc39e871d0ffa1f9c45388cb0e9e51d4383861b0e8a59fc33286610d521accb07864115ee30943508bd705564e7c1ef8b4f173a0cd441887df18f21bd436c853918851a8e38387190d4610c2418c707073e0ef41c3823d0c8a0c5418680e7119d1a8635083e110620f345ce48318eaa0ecc8de86a38ca223dc21746a1878a489c199844f1739190645385b70a9a1ce41f087350d421a8c93e87c710b652541fd8831162619045d648318b6e153439c859511c5186e2a687fd10b61b4437e86fb11de) (q (ReplayFast.packedGroup 6 0x1c8c3b78a0494ab28e4b3b89e29473053c0a88bc08577171415d8a111872172c6284a05a8e204e23b7c44700be16b4391876f03b628dcb4c8a050e124b7c2a88221249e1cd41c8866f0c891dbe2d6876f140a28de2a8927c940b1174012813a801709d41aa800a932714bc1f08a0513262c2c4f091b71465264eb408b07118b0ce420886fd0e8a22848bb966b078e054c51c476f918a4b8401a840529ca111c02f85ad07f6467c38483b30ede1544471898f08ba008425980a311e524c67208e9106aa39e2479c8f31d5a39040be8e5e91e723cc82881931ea523ce0bc81811f312316223805f0b5a00d4202919f118a1c241d9855111c61cd4b4c843f0cde206a462c0470b5a04ec012810d08ba1a6c329963b03fe02e40f5481785321e6a3f1ca7b091e054c2b98a3714e216dc462479d888e117402f92f08e830ce437e87e327291ce62cf814f03ee209a39bc035080a0fec30a89710c9d186630c92aa8c5f011c02483948a5352bc0f781e901ca01c227ac01d069913ae01a8405233e08eca4b83bd0e310e5e34c852f18421704291927b0d62122c70691a6871f117c4ee420b80920a14038419f91fa23cc038407f86160e3c0f34059866a016201ac7390b5247040cf8c5509d60e5c0cf8a5500fe1d0401a91c109ea1ce48cf85f91786516c11c8553041513ae8cf8a7b033f01fc39b867724a2067a1f1d3b523750c163598a2c842f123c35982970c2e211445296f10ad5067e39b866f238224c455c819f1e222f4a0cfcab9060a2954247839700fe00d439b868d0e72163c8e0833707c60a64a4787fb0ffa20743e2875d0f3a024c0a9882722fe205c2f982bf097634a42b7862f2a26067c0a3821701c213ac4c9852895730c141cb8a55006a17e449887370cde3c445004931860a24c452a803517920f7c3ae9341177924c61cb8a55006a47041f1948f0ff61ff440e85f90be63192182c7390b1e00d41cb8a55091e0c144988ab9118b054c1f295c111892ae62e485b7233e29c2498d19f14bd0c168cf87370cde0c147888a62860b467c03f8741006a0c14b58815320650e5e3a0919f147a1d0459d8a550e821cdc346919f12622c4c5a0968d072d24c603f89310e6d29563a0803509ea23d61b08b2084170fbc10c8f61202652f40b8941d20a901fe105874100fe2d0218ac53923f5082e105807f233e13d4adf8741006a470455c836084171d048e0919f0472007c011820b0629237e105823880ff01fc46f803509ea1ce42a9919f2b7e248a03fd5e300fd187e19b83e30c3d237e03f873d0bce1ce42a984f5233e56fc01a8aba80ff01fc01a84f50e72154c8cf95bf0e6e19d4337816b09662aec3a58923258e237c5228a550a2a02e447a956f00d52aee0eb86a2957329fca00949e946b0d8458c49f9a33e0d8451a49239f1e44ac0c88ea291eb075421948df8cea19bc022804b0a3d208641085b70b7a2cc2410cb390b922cca183cb45167e16cc59b42bb857658cc50142bb8ba2590215ad4b5060e0ad415d8e88860f0c1c73c46a38d46399c83881911eb11a8e49181870d451d0639b86710e720ee447a86e123490c568ba816e846b178c0ee836a81f71aac2b440358e6e19c439c8235006a0ee4a4288f4806b1ce407d88df0b52208401a8309960e27e420d8315153500d641087410e7216a407d88df2382467c55c803508222e0c5288309172922de5c08b89149a0c263008568806b2ae441087390b5203ec46f823509ea467c01a91c106120c5445b43098e822aec577830914592aee38e841b17062944b8f8b949573208439c85a901f6237c39b867709ea1854327833307ae25c230ac3370c29208639c85a901f6237c18b87370cde3c448e084f5233e01fc502882113a62ebc5f78b6b17f6054c1f48299057a1d863b088509043467c27a87370cde3c4407d88df0e7216a403f8a05046a00d48e08821150a29f45318a8314a6180437a833714ea2a86381915290430fbca4f8093043231a45e98c5910422e5a502cb4516462c5c59f8a4116125ac4049882093f32c4c2088b06916f22dc5e8440f881e28724dfc41102550c7e18f841713f1237e8cf870907664b7450288df051e019c1984919825610744f348f18dc20f5a45ec611150922de52f8b1306122eb242bcabb08362d6a07dc4f5148a03ea3dcc5a9131d03ee39b866f085e10cc45e81ff076622dc0ea94d311a6215c27a867503ae29540e991e90f7208d478891c1233e51d45008a9f0e86058407d9401137e2a8420d8b071232148c4784aa195c22b1c3be8ad8937f2b4420d8b70917b1cdc3378f11086610bc1d987b9137e01fc10080e529a604ac20d88bc81f73bdc84d8f6721223efc178838501f605040e28420916f1ee421783b3086608d427a919f0e6e19bc7888677238249444df867724a200d43378f1114be22dc58b8baf06122f4a45bc4330cee494421783b30e862a7ca698a2103ba2784a5a88b722092a7e55e8a9d88362d724f0d3fd179126fe10080e529a627844df47b98e7216a43dc48bd881e27123dcc4f5085e10cc11a919f006a1cdc33786750f7222f452a804501ca1d9a52ac51b148b52dc29b48bd885e0ecc219866f1e22179c0ed81dd03fe534c4a088d3148a22f47818fc921720be41c28aac917b22f41788aad211e0adc73d4a4587d2250245ec8bd1de6) (ReplayFast.packedGroup 6 0x56fc299823515322b5cb6b8ace8a6714bc5d489e101263a7a11ac73d09420f148c2814d233e00d41f083fb060a16b41e4928f11521d1436886fd0df608d45b144a18b624b84af14305949a28a45388a5d060a1bf4977928f11521d142d885c925c229da1e2c217006a0fec5e485ad0ede085c6388035080a0f848cf84b9046a293453b89a3145108d601a83e105320f143fd87c5080a467c8bf821513ca500210bc5ad01f600d420283fb07c2467c3b78217046a298c5178a7d14ea12e4210c29d0f3508d653d848f07be16443ae93410ade054c52c42178ede00d41fd8235042e2f0c183c76f006a10141f08995251e22a4465947516764db42fc8c54842f1a6424783df0b221d742b593410da6085c56c42358ede00d42028c6114020f8425c8299078a1fec3fe881d0be503ee2d68035080a0fec1f0919f0b624b843b780fb2bc60c1c581948f0ff61ff440e85f318c103ee07d85b70b7a29ba07dca7d0b6629d2029c717006a10142d6919f00a608d4a2f8a9d233e00d42028717046a16b429b80fa846b1c4444e40fba33e16b401a880f283a10a4202820101f61cd4337867729a6288418681d503ba263cbb5895f11e503ee8cf8035080a525c17585ad00a6274c407941d08520fec07d871707c21c4432a8285061607640ee80c10f721da44c989e10e6e0a645fd8bef17c6300434995ff0b39014e11a919f0b5a00d4407941d08520fec202801b01f61c5c3918711113a1954a4b806f050a4e1c29b84a10842048c2a680530b62263c364866f0cea1ccc40d85590dda4cc2029c533006a0fec029803507f60f848cf94750c061de45e88a0114be2f0c3498599042d1de614e969b0e264a3c37c88a90c81014e4b481d700a62b8430fc153157914ce01a83e1233e14cc3bc8a008a9b0c2c060898f10e223d2210c5ad003600d4202880f046a1c448cf8717113a525c32a8285270e01bc29b84a10346507421483fb0e46150421093530ab21534175830b03ba03043dc887112d1153601a85410036101438887230e2e467c2d6880f283a08d444e8655050a01bc29b93870346191ca4b84a108424d4c2ac873307f603ec1f086c90a9a280430f877992820a64389cc610f36311230fca8d16a231ec34c861e8c2b3e2c0bc8e9e8a9b163c01a840507f6467c37c87cf0a661f8c2a645338f9e00d41fd83e1233e25d45868abc884303e401a83e1233e5dbc0ef8779192e5cf43e78975161a0e040a284208943467c01a941d085210141fd83e10e4604ec0ed81d90072519c185851703be1de4ba987cf131e264c4ba8b0d10ae08644a54235a33e16b401a880f283a10a438b840500360fec39186150f521c4411a889d0caa04ec03794670a6e1c4a11ac5ad283a1c8c388889d0caa525c1ff806900de0a149c3853710be1cd42ac866f0cee1bb42a0853f061a4cc44fd881f046a14cc10984a1005114ce4c785331d45217e2d68711113a19540378537270e0a141ff9497283a163c40f830b01821ee448a88f4903f1be4af188c48df31bf437c86fb16f11c4ebb787128f5300d420287a902461504084872328b1203e38b8035080a467c21a87110f851f1e0f381e90182178a3e1c28f2f06238c32a471393f61de207dc0fb0f3a28c419c8a3281f71b543e1871311a20ce45808b0501f62c223e1c337066a2d722b8c1531fba15c23e0c57114ed1e7619b89668e272bfc19c8b0a87ff0ffc5a244b98da20f8419b833915222c248c18b0080a740f482084ad1cb1006e2d68035080a0fec3918a370a92006c1d987130f39006e01a919f0b5a28dc22e8021014610fc2a49699080a111c02f864707f60f84391885f003616a4911951d0b1619bc34691b522ce053421a8317249e1c1c322879d0dde09749a98333158a4c540298aef01260a5c15f87c30f821f1c40791af103e0f2c4f084b912c92bbe52f84151519014e54d8647157a28b40298aee958b4c5401a840507f6274c5628b1316332c8c585841515292b165d58bfb082a2b12589c0531759006e01a85ad146e11742a48405088e017c1fd872300362694a2c4a9d8ede00d42028a9d161e2b2c39b8a94961f103420a8b6a953b00d41fd8a9d15612c364a08299155a104419c8add0f362b924bad19f153a103420a89750c062e6a54ec03507f62a745004a1f9296298a4bac40d082a25042b48b8690e30bac18580a703ba03043b489e110e2148c50f491593f60bac18581dd01821da44c989e107fe10445c648f585d60c2c0ee89688fc71d1445288a125aa45dc3f189148a9b1dbc01a840507f60f848cf8b3b16a21c7c2c787450a9a22843ae892912e91dbe01a840511e9006e586803507f616b451b845d0966217c8cf876f0aa21cd42aa845d0042028c00d9699072a01541429427243618641b585e311e5217e2a8885f0e692c362d893570b6216b451b843f2d32263c40d866f0aa21cd2364d5e3244600d420283fb060e1b24581cbbf0b662f1a364d223006a0f8419b8c610b661b2257ed5b912652bc60bc81731eb12b0e5b2840d15852bb6526840d14512b3614c86992bd2185c60945298a52079c05c85e2918b27ec3e788c5150631b46288bcd1583180c2b448c597921d14450917707c21f8c4628b028fc70cdca4787e28c2b00d420283fb163e2fdc30a8ba89577039c0384ab987060c4a3b7c44700be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa642088a1709161ac445b85231c1a21bc3b58b83103217ca182c98f060a1b3c3688307053215c46188703170d0c1e4f091fb178d0c164c785e3060a278418a8bc7162e2efc5e9896f1c1a143a182c29904321c4c6384219866e0ce4584405380fe08d410b80fb239212840cf85ad006a10141fd919f0d82030402983050e0e0e5c99395c506160ef405294cb086a18dc10c8297980a00d420283fb0e6e2c2c2088afe843300d41fd8219173e2e543008b5d17321aac2b48b82843300d41fd821918f610445e84219860e08640498296860f00d4202919f01260a5cb988035080a0c2214bc4d31cdd01fe11a80fb0b5a00d41fd852f0d82014c383807e846b0a5c07d4217833e00d420285ad13a603ec8e483fb233e12845428601046a2a0c5208a5314ea085c53e4235846a18042088a4d149228c452586fb0f3a143a11ac60114ba28cc5218a5914b6085e3ce86f51541067e07d91c90b5a467c0cf8421042e14bc11a8a7f052b148c53542178b5a067c21080fb239200d41fd919f236a1b04060805309421bdc3838a850c021a441cb83112b8a0c2c14a8689047a14dc18287bb0b62117c54688050e8a229443286170c6229e20cfc0fb0b5a00d41fd8217236a1b040298707060e01fe1cb95c50a6d014e06086c1236a00d41fd872300a61824b07807f0e3219440cf407f884a109c03f94d32bf1014e06086c1236a472401a83fb00a60e5c38c83bd264d0c1e07d8217060a16c48e491b509420304360803507f61bdc383839706220a5434487bb08be16b43b7803507f60f848cf830718e22f2428586ab18d5142e45b874522fa4882183c03507f651d41838bc317b22ef44658539250d0c1e3b78035080a0f841838713066e2d42183c6030ede1a6418388cb0d56185c452439788520ca4195957f11fa55ec1b0c16f2cd90c1606086c1006a145c8e18689093a142c1889201084a55bc38c4217842e03ec8e485ad006a10141fd83e1233e14bc11a829713c2178c3b784a1131e1c8414c8deb13760cdca4787fb060a1c4c2fc8396860b307cb378acc842f03ec8e485ad006a0f848cf84e50a5e085c14c8235052e178c3b7898f1bd6148c34c93f118e10a5e9709223230a284c0f188fd29a508d62d682350b524b848c291432b7e075c74f818d20f9085e2d684e50a5e472401a83fb13c2085c5ea87070a6608d62f1898f2289085e27289e10a5e2ef431484e508d211e489e40fb8b5a00d41fd919f046a0c142a6852f042e03ec4f08bd51bbe378c1b08a5f052e2ad44468ab2878b1c148794297852e2ed21b0c035080a0fec1b08b0a852f0a5c34c9649078903ee11a8305042e16b42a68035080a0f8407d856b146a2caca4787fb103a1ff42fc85f32d0515ae2978035080a15ac2c885c906c22a522e4c6ad0c060a643908699091657a43b587fb2526523c97a8a968b2314bc2b58af2842f1c1c94b8533042d15ae3b786990a46377cb3183c5903249ea07dc5ad0a9a14bc1828235006a10141f0919f08420f1451e80fb0ad621ec3fd882925ea29ca2b5c523144a167c3be91430b52289a07dc54d233e03ec511454d860a08d490491b5042d03ee8cf8a51006a0f84182919f080a16b421083c5147a21ec94788a90ff6219411a88150e024c141cf86470e321c1407d82170c8246d45364421806a10144fc43c58842467c1e28a7288430c1411a919f0842085c94b920914d110868cf91b50a661c1c53443c5860a08d42d68035080a0fec1f0919f09ca16ec291852f228a10841e285a9230a450c0eb85fb20f9108638290f3252e2d245158a790f3a1082182c2350b5a00d41fd919f060a274c2a689410e0a43cc94b92090ad616442e48a2b081a293a2e4c77d14f51646512840d149115ae511840d148d153650f8a590e0a43cc94b920914b62f543be8a56860b00d41fd83050ad64b842ef854c8ad70c1411a85ad006a10141fd856b12e22e9c5588b0b174a2d545058595252e48245ea8ba304864b422b5c3050b5a00d41fd856b0e0a3c44904866f0d52164455e8bd111a22f0c9d2871f2975164639a8035080a467c44e871726d515ae182803507f6153654f8a0089431a6c93e936d00a64daa182c2350b5a00d420283e1233e0a641829209236a12845868415081a3184584893d16fd128601a840507f61282182c2350b5a0c1497085df0a9a2ab42088af88a9b10542068b9e8a67488c33885a924fa16b401a840507f61c8c44289a508ba12e629e93530ab10c1618284b915c210345c144b9853200d41f084b90a66153419c879b15b115365518aab0efa2a92299c6990532105420685331e221aa42a68ac116f115369a088450c2e1b543cd453397362dfc3be8b72897300d420283e1233e4a5c4c784b9161a1054206879b16fd12865878b190e6e2b2a182cac7081a2d9a11ac5ad006a0fec1f0919f046a27ec38290f31e221d24904866f0d5216c439a858f060a0c54299854d09422b0a2a6cb75081a2b5a299cadf081a2e02250c299091e14e42b58845159a1b542b8431597822ee45d489e106290c165768a5c846b16b48cf823518e229fc904870521e600d41fd8bc9006a10143828f110e924a5c33786a90b621cd42c78b4106c2523c3fd87fd159a1d7430186d30cce15ac62542358b5a00d420283fb07c2467c39e830509420f148da91852cde) (ReplayFast.packedGroup 6 0x110c2ac4617a63e031a2fcc1b5035a3d122f9c1ad1c9d17a60d681b31fe50436086813a8b970bb41788eb28b3b03fc4a74001800216722b9c381170d0e7601892f880030e742f8800101e20e7439286db0d0a19ec391806b00d20114025851b19aa381427489570e9e254a000c39d0ae615446fd84830aa633a46d980e11b6633d42e182010b96346c00087270e5237bc4ed8dc904f20e043fa45cb8346011cac781d900e2350466a8def04d20bc4bc045c988560dcca0682cf003e566a2e2c3b70c3515ce2fb85728b871c9c34286730e4616bc2a8938e873b172437386db0d0a19ec2e5851b01ca17140ec839911a60e722dcc5b90b85172e9648e108b93384439387250e5217142f981d903aa37946898d390b9217a42da85c1178e2e1c1e085ca8b9317142f981d51a7207646898de51c221c9c3928685238617e430b83c11ba217240a98b868b930e042e446179c2217e439387250e522c0a2fcc7270e5216dc2fc8b5708362ada2fcc411082a2a9a2f9ce110d0a19ec28d92c88bd3384439387230bd21d3c99145e98e4a2dcc3948bb70e4630a46898de507da172e1c08dd10b93109c6e045c59c221c9c39285c48b3b17242fe859c8b9338442fa8d608b531c9439385e68b3b17c46b4459186ce01722b9c5f11c2d15c61b486ee84fb09d413c909884e309f4138827b04da4322138c27d216e09c4873427d84de09f413c90be8adb4184137906c8ad70c0c140825e825f09d41c0954d0fd61fb43c587b32a6e04ba2b4d5930745153637d89788a6702540c5887c8a532e3420d8ae68a4f05ec0bf8e30812b4bdc04a450f9f46402c0d68eda834f069c0df81a903763b020d3c21b034e0694765400785de001a16cc2d305b206940d58ed285a7143c16c82d28a1f3b547cd81c72021142eacc85e489ef05e481244f5851e233a275c4550051101612185d508d21012269c4590c4912e637087190ca601c2250c13b03cd11b62d385e8889f05bcb778028889714e478c8f2c82ab055412544218a72172c2b6440f8542181c34f868a880b02b435a927f2b761f9433584f6801f011400743ff841208ca1fdc6810cf2146209ac01d026a030a044c08301120c421cbd59f020e47a49af899085b3069c16c4315aac245f4b83431382a615ca184c6fb0bae31d2183c15307964a6443a43059e9a402c0c28e58858341fc7c681712085014e00f84f4806b250450f400b8b5a00d420283fb00a6002c2d4853d230a49f4a8e91e92d2d0a5e526812d14e1085e5c4812d1865002e00587050e92014c9c2400b80a6002c2f382bb042e0a5c09e8ff0852f014c15d800b042e16b43b785e7006a0fec0b5919f208a2954142812b025a29cc39c8bbc850b281c11ac15313cd085e029800b006a0fec02a840e833f57dc4f5407f856e26da02ac9bf1231006e74884ad2239002e02985ad006a10141fd919f0e460df438483b325ba006c0cf889d02d613ac10b85531ec6591c2f382bb00fe10a4a0e8201019a5cec07280f3140a00041ca8055000a08d4142800b1f2639047cb8ebd1f2a149c7ba4285933a42d48598ef7202e3efc27483128017002c88e90e51d22446478a911b09d2149a005c00106aa002c4d78b1908961e247fb80ff209108d67b190b1222a44ec7c79145090626ba03fc053006a101438492dd0036067cb2382bb0bce085c2a9919f0b5a0ecc03f84351f1e577c4c6407f846a014c01a84050e124b7400d819f2c8e0fec8cf85ad07662274317843511fa2c645a8807f082e273a11ac053006a101438492dd0036067cb2382170aa6467c2d683b3113a13ac1fd816b0bce0aec98b823514aa0a5c1428fa102e624c214bc16b0bce0aec0b88234850b17f47cb4235a0623d4c1aa9016842f1c2401a840507664b7400d80530e461cd43389353140a1564376839881f705dc0b88f9880a716b401a8405233e1c8c029870907664b74317801b033e227410b80fb233e00d420285ad00a61c241d992dd0036067c44e862f07f61c8c3998547046a0ccc1a28297050a0e5416088fd25be076418542c1806a10141fd83e1180a193c54a8b0b16362c7437d882123050a161a386eb050a0e4432a80710c6607fcb2e8528846b0ecc38482c081f7014c1d987090e4608d42a380fb05834c1c3ee86ee81f700d420280530e124b7400d819f01f6467c1d9889d0c8e0fec1f08333068a0a5c1ff8b510e122a3462282c117a6205c62c42c18d32167441f82c110cd0a5e96e83b30e1200d4202919f23921d2494b87c328be5d2c96f8637072908d601a840500a61c2496e801b033e467c2d683b3113a18bc39182178e6a19bc338867527f64d4c2ac86ed260e0014142865500e2113c90d81ff0c324b7c28c95df0bc6263c98c419f8e4616a49118671097103ee02983b30e1200d4202919f113a03ec53d8a730df6467c542871d006a10141fd8539033e4d04422884325aa1b3442d8a3c833f28ec52e87c1066e0c7442140fb806a10141f0807f05324b7432380fb18aa24d459d40fb8532067c5a080fb1869067e14c86991b2903ee19b85390ae101fe01a83fb178600d41fd8bc9006a10141fd919f0d9a11b45de40538b5a00d420283fb07c2467c07d91c9033e08d4250821700fe014c2f1898f052e0c1418389e1062a383439f8bd111a22f0c5ae939b0a1e2ef2183c71d0d32)) (q (ReplayFast.packedGroup 6 0x39f2536c9f923a529ae24a918094d3481496e820b2851298e3738a5b8dd6164252cc39514af082c96e46cd8d9a498252ac5e70bd6127cacc4a538d82593c27c4545ac9e1512525d56f087a096a193c32722ae3ab4256914e92cb467ca4548d98c16182434086792d910c9e1938ea709563aaa193c4af09624532191c5a10b2a2b8a18dca4b063605dc0c68e5e863740440c08e6c832b0c9c191807082eb06540ba9011031e41420bac1750306422a0cad077207205dc89941878636061c0ca8f5d02ea3d420cac96503063d1a0c3c31b032a061c46c431b86363d5c4b28f828637065483a8171206d0026004831a81f7294c07d901102fa3d7a07dc0fb03123d4a529d0511f3205c48454a4faa22359a26cc9310b2219cc34284d894973ab48288173211529268c9919124c1291e5238175031e34f2523cdd502ee34b2521c49506d613621a8cf831ef60d447b2489f913e5662441c5e324ea14ba08dc11b1106290c72881931e8d290e0c0817d1c6128f6024820f09d51f0e489840b2dfa1f0a116c22d28a128de9028398946b36bc6d6805c94633aec71581791db91b1624a91f50d8a136a4b3ca3112ce06ac0d88fa49463403c7da81bd2115222e074888a945f053c0a88bc49457041ca0b493ba3ee05ba42dc85b127513be277915094530ee421b4a2797960f945a1493d85220eec117829289df13bc799480f901e3d3c49e900c901f203c49e81731c79203e4078f5a944b0ffc3454a0b941610c2511d2972dda1dfa50fc15d142f0d240144a0bad7a10d2202c4190809281603e83d102cd280600585ae929f253c83e4195832a25940be90088fc74a5c9f187e293f31a94165868a93d7125427c43f187e25d323bcd4eb0ef1220e441811b02ee063471749e5808a475c03d877889bf1a9426f855109b9276e0bc817d02f63a5a4e9c6a505c926fe15182e28d2719bcb4a40dd81ba1a4a48ac67d0cde03cc0758915271d26ee1dc8372936f3b3c78983831df9092609e870d049126bea9086132bbd223644e888d20e9215ea4993fa8493092442b49a987f6142a4d3c0ed00d5269601084768eff4f8c3bf450d8a1a479a4d1c67d2b31267604f82dd2acd26561b6871893271c1439287470cf216424c6c613081525e614884e292eb19f42c5497181ce01aa293c7df239d046e293811a91c75454676463b8ca201c2307c63b0c1e238c87c49698a7a5b324b3d051034a3ffa4b2c189031e05dc7a5495f86ca4d8a4abd36f26a51e76ab2930d02d223943ce46cd879e0ac415786cc8c03180440449539f6a0714777494f9d3e06147c548b7ab0e4912003c145000d192633b86488937126c046489d913a22dc74b8173206d252e0c181971ca122760ba818f1139250632291fd041e476a009c0131e1124f60b881851cb520164028eba926b121497c49318ce21a0426c49198ce21a04270437b86f60dd248ac55123e913ae46e84eb09792176158802886f721741bd48f58d062a1a471c2f92175211e42688470b46166c5f447798dd61ba43bc48d982f6403a469c91306e9001e1c18006808700fc02148d1867e0dda457c207115d14ce16a92fa8a4f220c7a881731c7d025629980950a4e58947a348c5a5fa323cbab8c8902e2323245bc18d02ee395a44ec18b1cb92236735817f201d21f67da907f0376403a438cd631aa6060c68f463b8c76183a1fdd4f507f521be24a957089ef13dc7b848678296484a313c53d2b0e47dcb4b45918b224d4a224c6070aaa1124313485f8ce21a0c1724449a416112402e485b802e059a42bc725027204f438694669043460404f481f8cea4e6240dc66f2c851a9e40f86a7103638c40cb8f5c903f207c0c58187031e38fa40fd5eb0312063471b481b832a45cc73546a79cca45cc7ab4147828e1a9a163c2c726f5203e0bc8e688d7f4dc435f95f32cc1137e35284de900b06140c48e2a8feb04340f647eb8c02180c63b47e5873224ac22a826a8fc71afc99347c3869600a23e0cfd122120e1486047bb8cea583227bc4f71d0912f625e80288f73269c98b81cb25ce3b82389c02d006200ac71d461b835e06b479240438086186a353c7131e7205147aa443f888e017c21f86a684e309a413282708f67010401f8fa88f5300b4017802b1c651e76041851a8f371e6c8888fed0706434a3cdc79b1faa0dfc7e1479b87020e1486246119fea40043088fbc8f170e041c290c68f130e041c2905c8a1f54cc2f092cc834f143c0d3477f8e1a1d323bcc11711b11dce30592f08c2f57cc386861729aa54ca30bc0e300f6185a39fc03f0e7d1dbe0da8ebe8d373b3c3bf8fec893b146c10dc517093a11da06ec0dd0d35069e10d81a71daa07147cd476b86fe3ea2349c6930d351ab60d281af036241120a3c1470d591a4e07086928ed3237c11c860d0ddd0f7607f83dc88a700bc308848508a51cfe020803d1d851cde4d490568e67012414080708e47244c08b471fa38a1d243a3866f0ee51c4e0a4814702823eb2369c0451575143e0d3850f036606bc75f46d184560edc1bd46c98d923bb2111c22306ed1b3646d8559022e13aa364c77f20f91ab60a581431e791a7e02280e300e11a6e83394211e110a36143828d06ed028605085368d330ab499a830e8d27034c776464fa00206bc8a44633856e2a1230dc03d1d9918669ad84730887) (q (ReplayFast.packedGroup 6 0x4a042c8854b0dc2162c33a84890d12498439a86f709b612e438487110c422e044fd966f0e8a22944f185a38b462fca2c4c24705ba155426d859903ae07740ed858907f6002c42384b9146e164439489fb1bd112e626d870918e22b9c5f98b8d083600da221c47710c6110a16ec5990852075c0ed82dd0bc607fc8c295990a7a19d43448a590ab252243ef840700e212e492b822d127a4984205440792fe256c483898b129a2304470439996363dba16ec1d70b12091c2cc842903ba07fc16e87090e0e002c362884718e22b9c5c6841b16450b760058bac84e3082c38c42478b3210a40eb81dd03b603ac5d585e307f60d7c1388555048e002c16e86db0e0e0e644ce941c8733290c4d28a6a848f03ac33e95dd1042507400e824686bf5a243609191062109c60eb8bab01d616640ee81db080e1b8452487070016292c21487090e2227ec138824b06be3fbc7938f8d227e450c87c814129c1092e1258b3885bb0fec0758429175e507404f884705ba007cab3839911ee33445734baf892a146446787190ca211dc431802114d5101e0eb8bab03ba03ac2148407175b1c641058c4d15ce31bc2cd860e975703ac5d4d2812b322e2e39386750cfa1264af045998b6217842ef9297186a313460d8c6b0dfe11a4225859b0b3231bc2d68bf296e72dcc5c5908083932e4c80581c91f352e9e9fb8343120a4982158c2b101192e96485858a9513217c2b882de84f709e413d910e85130a24119447b9c6e11ec73849bf937e3c9c7f781b9208526fe4df8edd03763b4248cc05f088e2462207c40f05424832319d123214a18cc749407980f206fc5444ba3855a126a5b9cb8b16e52e5e794904503723fc25cacb9503525c325cad04503663b7a5c5cb8b0d5a3e9c0db8fa28f671ecc73380771f6241ac83e905f172a00ac06d92b2972b417c137906a972706f40e18fb0971706a40d28ff091570e044554a0f8bf23af2501ca0f0b36280a2f9ce6d0be638b25a1cf291fe206b48404b11abc631c2508d723187228442ea8c1e94772d0c1f983f514752a0654083f507da2972540ca8107d22f2a4a9cb0d12a658a2513cb11144d2e26384949096230fb41f98b1084972e1c6278c3717962e3c0a9824a96732ce46394b878b3631325acce65030240224f1cbcb17ea2ba4b498c66844b0eb4112846a863f0c7c5e689e3083a2d62264c4c92d8d2e062e68bf696872a041f78b4296ff1c24a7f4b79859e10b2161c8fd13f5082614382c32e6a47fc198820924752dde0778fa12322130a5b9d01103763eda4f7c0ff13dd0e6636d86e707312db61d9810c96d73bdc7df81ad20b52d9e20a829a957714b43b3491fad1a247c52f405580aa2aea566c0ef28852aee09593a714391d36384874c95232b3455d44e39522138a55fcfff070a4372519c3f51465271e4e389e9083e2afa4e3c417138d2c261548b0885a30b4455f4b63a25206348384b5fa8be14da4bec27712f92d6e151802896ab29542c3484189262104b3f4b45a6821d741ef4b398b363142599cf8f222a0d5485849458d061bac4a2926095f72bec95b8bda966341147c781791d450d661ac84ea965f1dbc9e395f8965335940b98ca48e471c8c2754223867e088a593cb190aa60c6a592c09909d520164028eee96473e3482181791d412c862d0859518bd1dfe94b877f2e5e0e5258ccb191ebe39b40bc9010955717d45554b1f8b2a167c5f54aed980a148c6134acd95da105c5664b1d9d563e5c0bc904e96372c6c537ca6f05da0bc47114a6f94de389a58dc5cb02f22c3e58782ed05e23b5a587cedb05de406a2e5c5cb1ed60bbc75b4acb95962c3c5d74b1996323d4c0b98e40963306140b88e5e90bb1a74ae144b1822e5bf442e92608957017c25884ab19412c2e7ff961120a126fe0df81c51f490b661a682d9137d21f6585887c96272d3c2c98b3a961b2c340d781ad1e4d2c367f781b31da12c2e58581af034a410a585cfa503523fba584c24d061d2c1670585fd1ac52c061bb80b50e312bfe022804b0a2d2bbe0b381a695db279c20a89c495c72f0c57092ef17052b7e05b93d887770eec038407585e201d256bd17d0c812b3e00f9666959b107c55e4ac593da148c4fa40b981721d9a561cbd708222e72560cbd7082a2bda55dcbd9143a104c57c4ab7930a26cc3a789aa92bf0a1c4af4301a6560c024b8c04512e12ad624a84de955717c48434a1f88264e4a4cdc1c11dd1185630a90408edf19cc34284dc85b358dcabe42d385b20b4c4cd81b10edd27dea45958b03dd25be5558d691a42070c6ac482d81c2102a3b2c5051505173e3b285cf105a27da4a4c159143d0b660a682d882ab10440aa4219843225ba3d5c08312911d8e13a8762876317bc3d540638762018a559c14128c128160898a0491eb19e447a46d188061b42116c653045922be13f88ae9563177caeb40e185425c72008c0db002102a607080a886bb1bcc1ae4aab955606ac0db8d30955737bc0d48d408c5741943158ec5035e3b92552d6f71c952a8653e816a953b05dc0b98ca28b73173c41685b894db559c53644078b5a101c0524a99849a0c3254bc67b0d0a147a54ac6730d0a1382548c28b04252a1e1e7868a950703a429a4a7d8e524eea53cce4303263ce253bc72907a225143774a759c3e064c7584a7187020dfc7e24a6f85de) (ReplayFast.packedGroup 6 0x21c028806307c210a41049651043631c461a8bc915ce1bec8c18415053a190462688a12d9a45dcb71421b80a2021c104800b065a05340ea85170e324b74383956f0436218c25995870a3647dc2c7866f0c4231c49f78c6f07bb2e3463293cf0de22bd2196d42f1621018e028808715fe018c217821f8016184c47e92dd150227ec8954063801601440438aff03fe10bc10f81d52b1e145c0388063050e0ca4196871913f65214540956f214a134ca00421f841210bc0058051010e2bfca17861311fa4b7454089fb2066578c16e408787ba087c0b0898f02ba021ca6089092b1e07fc028800b16fe10bc38c86e10e0e16ac1eb937308f21b0c20386890662122427585c50aa2211c51d9132843f021c0ff8051130a087a1bac37509931b8438c43dd810e014421783dd24ce2424928813b265a07ba1eec051295e021c0ff821f801610bc38c87330c2623f496e8707150227ec23c912d224e449486595192255021e00580872b1e087c5bf816107f20fdc4c78c71189a30d46378b8d14fe2d042cd85390df60cd437987ef2759087e028808703aa1c6496e870708f2087c163cc71186a174c60d424782be056c49c8551089d087e6388c1b17922e342089312810f0144a57800b010e464cb65893f189a30d46378c1b168229fc2cd921f1e59021e028842903fe021c0ec871904124b7437b813b0e0e087cbc58023003a091c4c78c4d186a31bc60d8bc90b364c4c50a844a848f49d42c6809f0d1219f418882c6810f0144a57808703dd082636f8718810f1c6403886e10dbe1bdc3838087131e313461a8c6f183651d42cd80a588d2112a043c5870b1a154c344867d010e128c08b80c7153200a2028c247014a0824388842f130a0142104c1d7014a091c07984d50a6a178428181db0a6a12549818208858718cc87442098016068c2178a590e321cccbc186db0dc208241ec9485144e261416183dc8973239425e44898c7e101c25e446f89d2306a123c2470bc21774052842f03fe075c0ee81db034611bc92883d90cfe1a24370871909ea1462237c00b085e11bc3ea8a5912d6261c4ad89071316249c2cd93c288df1224217846f092a002c217871926061ccc52c86e113f60f745138a810b92137a1eed03322123f6c89683dd21951226217846f001616bc423873314b227ec8a490d520863fbc1ee911288df002c19283291502233c4f585af108e44d48949037221627bc7f1435f9d163ddc0bc902a85af40ec74d81791f0d091e05281ff03ae076c2cc85e3001610bc93a89af14b2091c1af86e10e0e1c4416b949d080e15544fd80710c260a1c5408625224646845f8435f930a01aa16bc00b0dc252741ba89fb144e09367bf903302f23a4a123c98511f902960eb81dd03b610a405280f314b2091c2cc824d06be177427d84fd08de0b5c1388537130a122425c96fd0d9a0d2c15884ea891324642aa8a950b210b5e52c800b0b621b8437b87070e2214dc4c2807105ae155443780a10cee49844fd840b06e20a4c11e84890f9e1d1445288a311422b9c5c68bc90f964afc8bb923089132ce416e904285af1b7437086db09f6096c36682d7099111be05281d70b3209341af84fb0a061774214824701e6002c0ee8bad0db61b745bb89f90a6d0d7e2f191992ae5093605280f3111250d42a385530aa210a412381db14b2002c0eb81dd049a50bc28184fd0b5e1114266898506be09c425c872909622514543435f8db61b8436e87070d1612c416bd6a9097109362f185a72ae5091e00580f303ae0774185804904e201c4370907b049a09fc8ef84d5280e0d7cb448ba3081613ac0908376814b075c2cc81dd085207fc052824706be178ca69830b047a076c3ee917b0d7609c452c86e1280e31c461a8c1b171a51d45e484111165091e052824703fe10a40ee830b29a6075c0ed800b0aa609c452c86e10e0e473ca038377105902962cc80a5048e075c0ed81ff05ae178c2c7800b0b5e154426b8a5908de1ca48c996cb2dfa29241e7885d11be47bc6388c4d186a2b9c6378b8d28022d0437c853927a2106c6ba880888df163c1f089fb18e2313461a816d17910b76628815317990b5e0ff8599014a178c16e82470852075c0ee81db001616bc2a88ab5092a4f1c32484dd14b2146434e88cf05ae09c438c95830ca212e42468ae728022e34a3a8b1b0486423216bc6e10e0e55bc9308027058f27ec1338488814b075c0ff85dd048e15d42bb872705ba166421481dd03b60b1c2a28719041629642d380a5013e0acc8b8840305ae27ec02994591aee342c65f8da11a5e3624672846e8a8b1b7438386c30a8a2674052454589ae29b2163c2c70e4e1514b7e82b10e321de4a2c85510696261403884bd0ca211e22a2c4290e32082c52c84b993f61222163d1850e4e10a437086dd0e121c1c3888479080e15442228071096227ec163837704fe12267b78b1b15cd0b1e361840b058e0a4c11e8c71183630d4459947485bb154c123c599048e0b74244842903ba0c2c02494d303ae12e42f187271346151225cc42903ba0c2c5298a4b03fe09c2244c1dd03ae1664214854b09120c2c02494d30e4e25d42a244898aaa136ca6984890bc648dc36083110d0e1cd442385910e1231c45f98bc9171a104401b4489a5020fec2f142dd848e0b742aa859903ae16c42c485e30e4e)))) (q (q (ReplayFast.packedGroup 6 0x5c471c40df8dd21b7410f40c7a2fa0f2205fc17501f6293c2c8409d87c228a45134087841e23da020c6fb16e900e63838718801f00e438b800f2f0600e402887170862003c14787112b9a002c488861311fa25c40f581ed021a010457e808710ee0ebc20540878c72555423b404180a200e4388800f12e207ac0f6810d2b9a269c47e861312221c5c21880410e5224bc53b85d9131e151c98c40418e2e1c44005840b2c960cec9c5898f25525d2c3ef891b0aa615542c884d9108e385a01cc039001e50e407a92dd018e0144ae6800b115a1ccc14391f70082021c0f496e503da056428084eb055e0d24109408780a2003c086813b010e007404e8b11164d0106ae688fd0c2627ec02081e92dca27dc0b78113020e0a344c686a28083043409d978b003a037a01cc00f00a2095c020872925ba031c02880bf03d204ec088810f24c20b2433f86890072145205fc0512b9a010449792dd018e003c0869645117e1ccc2188613016604341fb91e9028e2c4463885290f6626047c74041818e4b7400780512b9a002c02081e903d604ecbc580e7017e037e087861300e2474c146898d0129010696e80c7001e0144ae6810d2dca591445f89fb0016184c3998071150209a41438041131a1c64370828d0aa6041cb5c816e8083449c83890cb1fb642948969109090e037c020802f2a79031e028800f018e095e165871512e1031e00780512b9a4b6c12b81e903d604ec073801d11fa031a12bc051001e4b6c08681ed2c5a0ca43694059a22a01647f8400f80a2573412b83bd0596003c05c82c6859707ac5b681ec858f095c1d987150016014416381e9024a04ec088810f2c3a263c61a8c7118de306c62686fb0b363cb47759272858f095c1dc83b3001605341639329131e30d46388c6f183631345c68b410df614e42cd8875066a1bcc8d4884324da4a5418e8c6b26c23192163c05104ae2db40f684332ad20534ae6892f02b624348fb805108660ee41d9871500161d9cac4840b0e4e0f8402880b70a7a22144fd833305b2253c98a868d13c231bc5a0858f078e4a249a6425780a210d2125cc3518e22c44163421f8dd62434b0e421b8b324d5a028c1ff00a226143b340cfadd22d02030c339274101661c190d680a30164005805126ae03cc26a8535095247dc03084292f061ccc10d872904962424a6081d52b1e057439f821f009613fc46789110c2601ac0148b7704d20a1c21c8455290a27f451d8b11221a3c7c89b8fe51d3244bc0a280cf1269087e4c284ea843747dc10d80170032272210dd1f726ae2444588821e80c30164079853509aa1254028821b0e52092c0ea825300c213fc467842f07ee0f4c8f4868b099a292c165844280c3563c5bf80f30a6a135424a82530e5247dc005806122aa123421783f907a2575411086f70e224c0c61a8c6f189a31945c68b410a724f442cd860084431bbc110854709c1092e39480f30a6a52bc4a28ba7049607bca34813b0dc21c1c012926108ee0182125d6fd232603cc29a84d503b202fc280948b09d6236c1a5811724c2154c2aa86770141086e02c80f30a6a135424a805123ee4d5c0d1821b03aa563c259824b14b2095c46784772ade0b2e328871884af27ec8fb92a9092a147c35c82671622093e794911521f63fc486b800781a6001a125d63523665a8c12a88ce84370164079853509aa1254005805126ae52bc038825703de094c10d82cb04961c641388651049e00e45348443286a4c3c5988ae7065b0bc417c90bc849f2a5c127424ba3ee1c24bc589fb0496451ca1a8b30859747dc9ab8b10849f10bc005871904e251a4a33828b075e093c1ac840a84af016421780f300a252bc038826909aa47dc254853500164d5c0ec80c10a02141c52c89fb162237bc88a90fb1fe245046f6814504ae3a8c06c87d722761544125914684af522c16584c284a719e4400424784ae255210dd635236609541298038841340a474481791ee9021e93389090275018e1c8946880b307fc028808700c6191c105800b043621dc1048aff0f9224cc33687d50ca6194421783f7265230d46378c6528ea31345c68b4115ce14e437880588413086c043806303fe082c388820903aa05744c287d500e210bc18586530ca20f4c1e88a770d8611e427188da8437021c031800b03fe014410d89330ca61944123814d03aa563c28b8a5908ee12ccac391f70b1e31c463783dd1791091e043806300a2086c57f87d5085e0f84b2894a1048e31c461a82c7979231349148ae6848f021c10d94a11621086e043806303fe082c388805104120754ac78a59130a1f54038842f06160a2c32889fb08f2086c4c793131835086e23c830b13f62614393890d0a7a22142c88247067e0b1c5998b408413021c031800b03fe1c443238051295e1f54038842f051619441048c71186a306ca3a8c4d0a722622104c53d0b1a587434084a509462e2c3dd87c2810f01449ab4063810e014457f80630f921ca4005832d029a563c5bf821b08520f44b288209059231c461a8ae7189a31bc5c687cf0b36101e20d88788437075457f81592982239410d432d80160cb4043805115fe018c3e491932d9631c461a8c4d18de29fc5a086fb0b3614e437993ad112a1fbc94a833524e62e340928b7e865b021c0288aff00c61f24588421b8a3619fc478871880c7) (ReplayFast.packedGroup 6 0xaba035c06b001e02dc10c8c45001619641168c61048e2c5c5a982511481091e0058c61017219641238bd9151a094697481530eba53ea123cbdb151e0cdc14c815307964a64a7d422d801619649948c610a7232145a88a8d0d2e157c3ae887329f6199c0a6830724ce2e7a10ccc4518c2002c205800f0cb24ca429c8c8516a22a3434b855f0eba21cca7d8667029a0c1c1548b9e83fb48dc336804911f902e628383f507e6290205bc06b016e1774005825d081658148fb8a44816f02dc1d9800b0bba097420592dd085e0a3c10c40b78bba47dc2ee825d00165ae42c78c85275e0cba035c00b188a003c03596ab016e5a2405c824701720ecc10c822d01720ecc384821900de1964b558271076a0ccc1288bd918c22be414e815303f9094632c96ab17b62d4c6418c7d18c61bfc37a81530a72086e10d94fa843318bc10c4247876618bc12382198f320f220fec1fd079502e632c96ab043202e45ec8c6115f22e7c977815303fb16cc8e340b98cb22f6c6318153017103de07b81ff0ece184c21740f78c2610d43b38abb01ed02e65ed8afb03fa318a05bc5dd00d6528405b91f7076618bc38485dd0e32184c1e4929f03fe134a05bc06b2d725a2405b89b32942077c2c784010af6057c0ad87272d1208b413280b90dc21ed4492845928b2534205cd6c12afa15449bc40b7a942057c2ee849f0e4e077c35c87072c1e12e429e80b907664a7c05b40b983be1c1ca5086b92c1e12e4442815b0bba003cabe834d04a21e6405c89f128722b3416f40b98e0e1ae4b0794a102b6077c442834d04a21e64393849f0bba14cc38386b92c1e10d405c82ca81ef026c07b44b98d4a057c0ad85dd093e1c9c35c91ef054624e4492857b08e2113c263851488033214bbe832f97b232145a88af900662e7a035c401001e45c403586410cb218848c9814d29f6210c94a82a507c249a4b4493e7298219442e986ed066624242d9853926520cbc4d9894911ca11649ae8444865f1fac440872d0c662d4a035d1712d12464c9f395b107f2530432886e111ee05740a68909001e19646308c450b6612e4867913311da075c219832f00d512e69f386e12b620fe4a6088f70cb20a940ef85af24b21a942d994fb10921e7c334942d08b6589c28184ff21a223b425c4669811e133c0ce81f10bfa10cc86688ed0c2519662d0859518c5194637086b92c1e4d6423889488c83311c1f98b368c670fcc37a8c7c8c43318c1f98b3e8c0354a48a341778c0218840c681771ca5188681381731d0d18068029069030239822ecd43d0bb206340bb8e548bb3401c0c08e628ba71bfc3818b9a8b9305348c945ab8e06119a2ccc60518b516269d696e914cd15d659a93ad14e5151619a85448ac320943ad96e88abf22649d68a8d2b624f9c5cf83330e06151644c86f3269a196436c45299cf63a4a283cb5307de2a3a250c0a32916007492084a089fb1aec18844fbac4651f227ad4ed2cf9138e9578afa89af074c9de44d383aa510ca6787870a2e19fcac182e2899b0f941f48a3e84a31c1c328825112a9091e3838651048d095612a86512bb5130e14c8761057d0f7620a83dc89130a4432a424b8486092a243c2f92791115638485d927d50f762088aac84b31aec12c8644846308c4b8c404187ca01021e9c6a50f590f26218898d08690f1e35d8ade860b1a741824391891a24149b74359a6ae2dfc0f093f8867f22bc1bb431d866e054c8e3963c860f1c0c40442db8de60b6a182c45b2b850aa61a1891d174e1c249884287894a128c026802884bb0584a57892e84974ae4917421b8e4219a208ec70f04ba592a067c1e70a0a07a2063c299066e0c1a05bc70f0d721bbc28a84711255003e10d800e813b421c82681731d51003e0078c7080c71ca44ab4051aa4a354a020c41515ae21ea007c0c7001e16c4028800b013a464cb65966d128a2e9c02085e30552500c637806311421d6c6268b4114fe166c9d640638a520c12020d66d128a2e9cb6596fd001616c42ee927500820aac47e8063023a079c44f80b7017a15dc2a88071097a11e412a9462808359bc57380cf060a092c20d8040819f22843ad80cf18dd092eb3785290e89033e0678bf2813b003c14385e3018e0144b36809d04960aa6b3687c70d8223f4b1a80c10622095c343868305520ab4a3488db28a90c163a282d98df630d2143c0c700a259b404e8bc9186a031c028966d001e177493a85b105b22b9c47e8063050e079a031c1e500c50b6637d800b082a190445188a1252a45dcb4d86d706660b642b083b3024a4ef204ec00b1502184c04e42d98d961b5419c8b6f16ca0bcc5c74287816e24da031c8fd0616095c03186830cf20c42031c72700c62212063c00b018e003cabb814d0b6230d46388c6f189a1bec29c859b10ea210c3ae92950abe117c14383ed07e60fd45e48b4126be29fa143cc6f113231342cd81f918ca229c6388985001e178c2d8828717922dfc4ee9475119614a4163c8fd246d0a1e62683bf25d2092cb448a7e83c7116c48140c7801630d40ad8161001e078c0a685b100a226146388bc918de243437d83ed050e23f457380c70c810a1e5e48257110a0ccc1578ae70616083c96f8286855f19048be8b66850f4bb41a642578e2a10d210fc5c71835003e9ab800e82eb359c6798185194d05661828af11cce)) (q (ReplayFast.packedGroup 6 0x29494b80ab2d8a21144218865252a14e42dd91c915362d2430286ff08d24b445838565047a0ecc05b40aba6ae177c59d40a580d62cac036c0a518860fcc035800f0b42028c0528c0d26ae47242d885df185a2b64036831d177901b69ab85b10bbe4a5c78886a9185a472456c8c3d0c0625744b18961092619e438286f30b421c940d1835916f60cd49db8243024a1f84412884f10c24c14318864708ca1c641cf83bd27121d9ca34838b070e05742308799019a040427985ff014e02ac17b81fb2a12079c3c68791029a1d4c03694d90eba08120aec9630a4217f42918be509d24f5c95a850f1dc504962d0924d0eb653642e48574814b028c092815d001e05842ca85bb014a4efa0b0c70521e6317a0aec0a300d6003c092815d252e0f141f985a10b760584b6288490eba4a3c44c934d0cbe46e40528bd482c347249ab929712e6316c0b083b325ba288c0ed83c882c32b84571824b1705057694b83c50b4216ec1ac815d0a725b143ae8161014a2e620b0c71b0e0615120aecf110cfa4a5c1f985a102c225cc62d886103fa1d6c5f593ad03f229ec62a83f92326116ca60890902ba11e425e4161956247241ac8ae117064a5c2cc40a58dfe0292092c06b184a028c035800f0de60fcc94b8125078a2ed460a825d1845049655886f30b421c6c0928c1510862254b758872824b2ac41ac8c1516e24a5c29c83352756308a051c0a3169e028c007874f16a102de09283948147086c116821b02c201ac007874f0146178c05b41e18b2a24a205bcc250b7a1bec18383b517ae0f940cc8c5f18f21bd405b40a3801e058410d874f054601ac5eb83e5066e003c4d580a318fe07846019275029a243427a8257158507862de92f522b220a432388a525ba2b0c46540a3801e16f437d8bd700822bdc4d586090e0e028c8f28a8b2dae078456140a3801e16f437d8bd700825b6457b82550e0e18244d5852f110a1e641e483b30ece014c47e8835078e028a151c06b001e086c3a78c2484af1c240f0421b988a3214035800f0436058412b96ab0de62f64630947504bb1bfc05b42578bc6263c37986592d56095c0cc977d0e62223c41f825d2d8a318212ecbb729fa306212bcaed0551086e10d8c8483c347dc93a81e102be169c39383b326a61f9210dc25d0de6003c2d081612d56086c5ec833704ae51d454681fd2e220a64602888f2bf649d212bc72703be01ac4d9947503fa301424c91f724ea169c352876d0a12056c0af81d709d60a8c34586c3064a0c2c51e82571109086e12e86f3001e16840b082db17b22a34b8884d1112e31ec40e819904350b6e383806b001e097437985a102c25aac0ef888506660b6c8f2927503320534bbe8731111e46bc5ec963d15f10b6e38381df110a14f400785bb0de61684393852f17b226cc5768c050d2a5ba444b888f103a20a48d7939d2346111c04782db0d76574419282a128ca4f643b9834d124a482c58e81dd101d0b6e34a89b303be221419985a10e4e5aac57c832f0d6a0bccb1e83b324220d1499293f31c1a38240a680a708be15dc8e884bc84bb01ac613416180d6003c16d816111dd08b6477800e82c3003c116825d02c20c141dac5bd0df651d42348c5f1642112a183c2a90597148c601416184ba08b40079171060a058493a8c7f060e265c601425d845a09741828609001e16f437d871d18be2c8429c8f2d10864a542008b9d26c20ed2154c52f0b5e211c8ab425d801e0c1435881612dfa09748b887070c1208b42de8729270226ac5459275110a220c15482cb060e300c1a58b9d1032148c2458093113e208c27884f31d2a3a7c2bb845f014e0f3c20d89dd011a5b6421f84bc860f2a2c93d8c02860b08b461242db988a3214035800f0b42309c16d871b18c214e4b62875d0abd0b6e0078c270b4245c40b092750b12225c40e821b951a49ec60241fd8ac24bd2035d20900d502de2ca80b681ef11fc95240c787da28ca05bc539066e054c10d406b80d6003c18382db016e01ac00780f700161d3c5458c5f169e4e04590830503fa031c5eb43058016317c29c8b21270226ac5a785bd0df61c7457b816d0d6625142008b9d083621e43a2814d11465bf4182440196fe0ecc15493f729ca563c0f0854714164c62182c305076b119c63c40f7801e01ac2de86fb016e002cb44874f169e26ac57b804117ae0fe407b4307801623ba16dc5dd23ee02da168c2d107e60fb454942cbab7e507425042c78432133458a421987de0f941f98a60816f002c05b806b04320b1c9c68c2d18862f945de8b352bc6054c16d42c7843202dc007806b058e4e34123874f18be2a2c6018bd7066e205a163c8472d124e34128c74f02db317c560816d17ad0866007806b11de086405b800f00d616f42d7874f18be300c4d593410eba0f7c1288b9d08360b1c57b4251868649045bf83b30552135c05194e503c24c6210cc0b7001e211c2d7806b04325a248c993e72b620d2432882670e9e2df461f825115b5086605b800f00d65a248c993e72b6205341a486510f9e0862128c41b24bd0866423874f18be2bdc2038b9c816f01ac10c800b001e52840a681610816094447780b7048d094652296048433002c035800f0432091e3a78b4e843301ac10c8c4300d608b63a7800e84335a2400794a102c2053405bc6fb0b7a1d3c5eb8af7066e) (q (ReplayFast.packedGroup 6 0x12843eb81a31aba330c6bd8da500123772003c0510aa6182430584770dba19e43719281000e02fe05f874b0cf21a044c782bb0a3e01ac0908156800f01440b88553250203bc1f086dd0cf21a0c338873501920db44ca812104e25d740ab830f000e50cc90481df001e1d3c4778b21278205b2003d2810dba1bacadb83f103fa34546678dc31b26001c51a40c980a205c42a986710e6a4a0407786090c1611dc02f803100d6539409185e5001a0074abf8505013e09a41f884a9141a07f47008d6303f611f2028c171019213bc17480508193032400582e7061a05d446286090c1611dc0b886dd0cf21a043a580df131e16bc15d851f106601ac0228971077610d206fc6790e96077c34080e1001e037c2de85c1008a094c4a340e18cf21d2c0ef86090c1611dc36e86810dd65c8c28f8045111603a40b180e107762c02070c6dd0ce2102c3b380e12a021c62186c2e7118a05c430495770af21b7433c87470bce01aca3e860d0f4e23d4133860b08ee0d6c33c86eb0c0e25e2173d43502e305c402f84470d0219c418682e709ba12ac2a991ab0e76211c6e98d630316328a255c17105ce166425586dd13290b9e0b882e70dd61ba418686dd2c3a23640b886790e96154c4c78a4e85cf017c22381070aa60b9a186c4ab0dba1c6418683fb877201aa186c6dd09561c640b8830d07721662186c1710dba12ac38c83b90a150b9e498946a82e305c403584ab0dba0d6a0b8c2e70cf223640b881752e461d2c0ef417185ce19e40b842e78dba19e417386dd09561c6418680c90af217942f391c92a660fea186c051084a0c341fd851c861b19e434186e32a6627942c2830c8957017c22386790d0219c4255874b03be13ac2a991ab0e6a155c0078931108e2c122abc5530d0246ac46c805f088e19c42ab972309ba211c70a45578dba1a0437188d92e46154c8d58a2b017d13ae37586070c1215d433c84ab0e96077c275817511b25c8a275c679095605c63a581df0c12182c23b88d928625c8c6698d6719e6383c4b681710bfa34fc4f98c9d0ac112ae02f84470dba19e4340867109d6160c00785c90aa613742ab873508460fec3a385e3121a2c1425585d38b42250a2e4c4eb0e2e017c22386dd0aa624c4a9089a70869160e27585830dba19e42a9855708460fec3a385ea8b33154c70c458986e60a2c32a45838a16017c22386810aa60484498815728d626a2285c05f088e1a048f485530a1624c4ac483fa89d71bac303860909d615d6244806a89d71b7433c857505cf13ac462857905cd15d636e8679019215d42d382e68aeb56241fd973b2886027c471801d0a1e04e41f8427384e615d2271cba109c64ab22bacd6f1b35058e340860d0c1605940b14561835a3462028c0512a4a347c0bd8cdc84e709cc1368d6c8aaf155c6478d630302347a2afc0670a6d03de06a80f68307291c6b28d2103063552235d20708d60e54387962a8aaf2a7469d818d191915162a28d4f028a33ea2a2c14302963412299d43b11a2097a28ac8ef188903de27480f68a1f2b1450640d181a24e4409545098dc20ceca34450782e639fa068c12b2d4e279a004c0d105e20022281c4832a9d0fbe1f789d089ff1b8453144f589ea0e041bf8e471f3a05cc7d444f589ea0e0c73e905f02e6406a11bc81b05be207c3e68236835306a40dd81af200d06a67d681a91f3d13d67d88e4b02e63e8a279d6fb205913bea8d8c8f1aa6064466e44ed8116160c0b444eba9d23302130c3f307ea26d20d9c395298a09820c4c189262a06cc0e28a7912a50626402818914e9139e835838320bd135e2a98ba9058d134e233812a882b5aac20a82d089a30fcc1f689cc899b3c5c7ed81b92065131e0dc8e26882b10544e383f312b1130e13c8273213912e63048727093e5062250c1071321119e4e28a19102a279a1eec6a50a5a57bc2ab962686bf0f741af446580d62a4448f82c283fb280c2ca85a1141104960fe812488c33e3c0c2908088b310443a044539d2240c40bc8f7c887f4a64b1f43cf879e1f047ed83832195101e5908b8718dd095ea69825688030fa426143e5a15e43e415b8ea0863b0c746a643dd87ba05fc0c88f4887bb38d40bd8e54879f1f041c0837f1f810f2631c974a84ef09dc22943c783263dfa1dac78b14e23f5a1c5cf771d16064c88543879f320644756407584f201d20c4c18d03123872179c2f3205d0d66885902f02fe3a3a1a6cf3d1ed20e147bc415d82ba3df215ad137215244bc15a88bc83fb0bb40fe432f86fe3f1a182c14906090c7667e8cb51aa2001c6a44307830a3d02182c1451e7d0bde3408b8a816f3a5c05b903685e73e9476e9027000e407216dd5d905b606040be8e3485b739540c98f4884af0a8412b82e2858f223444e894b16b10aa6805817d1eb10a8e27784e709da3cba12ec0e90c39095e9ec9217061508665ae83dd173d031e1638219018d092e27684e71e0d08b601680311f25086e01f803d1d9108163b58fac83fb0bc477c41e7a06a3e040bc8e9482c32bb4638415da0de06147484125a98e3c0a080d0391f0a05e474c40b782f23e0a055cf6d1d0205e481040a5a92e0a2c34e8a2481472fac2918c1480d7002c035406d968e3032035c06d166a01b4051806b001e029459685bb252e2d2c37f8469078a2c4c2258b3c814b01b4051800f0b42) (ReplayFast.packedGroup 6 0x258c487809f276e25442258972801b05a4317806a800705a400681d7000619042d085950b9249d44bb400d809205a4035806700d2005c00c800d292a2ada00cc0170032461455b401982d2011400b806b008e012c2f1836b27be2ada00bc04902d2006400b85df06c101260b4806b00ce01a49af8049066210cc0b483cb00d501260b4806b067a0124026866d2c62178a1e5c1d72d9505a600188ba808f000c45d804700d652342af404780ce14d455b8003241222ea01dc1530795000e033804b0032005c022804703460804001803b0a6a20440b4403b8c0e000c03381a3040200ec00c8017008a011c26b91d3034e4c342c086330be6048c38284aa89af181c00184d7009a5c5c03381a30402012c02280470c1a069c9f3930d0c660ccc408895311d217dc4ad894d12fe1014483400380ce068c1008045008e16b400181a70c6700ec0d185792619181e03381a3040201140238019002e2bba0b4c169034d17ce02280470311027e4b1863312a100ee01d91f7002e068c0338047008a00640b4820105a500ee01d855f15fd00ee0d18047008a19441698019002e059c01d9717009a267c4b188e90c7e254201dc067002e027c0d186070aa617cc01d89b28ca3019c10045f3808a011c2f981cb030a270a325c1b11dd119060078a0c8c5f0eb431745ad80ce14dc2d68ab68c7f02b4025804512f518e60968fea89af1c3431c404d809a284c26b463986864c4231ac0ad08320942319c469133d13a627491028c631c0447c41138226285c0b342a385463cda310c6ed0dca4f6c1d6856106ed13a678684e9220918763858940854f0a9c2e0831511a5180e2d986028c371accb834487853a121a157c3390dfa0aba306c6c90c361a6a305cfef1c96064c7a046098d8248d2158c1650561181e03385370005181632583a28b9f5654455440f85be206c40f840e8883003c0b595f10b5e11ca21cc021088220821cec439073916e62dc85ce80bf054c02f83df0d9e1b5c3ae87e70cd6198c3ff460382a61654a7c40af8eee1edc60780ae840f473c10392190c7d174e7fe911d0706436a2bbc67d0aee1d2a2e3c2810b8d155e2bc85570e0a179a09bc43b026d14ee96e84611445121e37f8486867f204c38693fb2c960cec1d695b7067d0f2e1f691c705324ba41e5875d2dbd121e23486030e4214e4249887f0a761ebc41284870cb50e960a290df074911ae1d6846a8b93167c2e945c7a87620c22e0c2a716b5067eafb819f178d16bea6785170d7211da141c2832ba5166638481bf88c251f20bacb73037e05d2048c469012108d60a882348b2357c4139458984f20c841d4443387ee10ca284c15102a627a2003c0070a11029600380a480c7001c0314221800e08821c8c0070721115600384548ae3001c2b84585800e2e222c1c007165d15ee00394908aeb001cb294561800e16422abc007154115160038a7c8a1b001c286451f800e1c7a28ec0072bf1145600396368a17001c34c405d800e0172277c007271513ae003863489af001c93744c5800e3422255c00726dd1226003958c88fb001c9a94465800e556a230c0072ae91146003875086c7001c1b1443b800e519a211c00723ad0ff6003945687e3001c9fb43ef800e51c21f5c00709890f7600394588777001c4424315800e482a186c0070d150c0600386ee85d3171419842e78d5631fa166c29f1435098613083ef13710986035826084e7008401384a311ad09561fb937c816b1b5c05a4253ac063cb2128cf0f1df60e0c7654109824604241ec419f82a2067a0e5ca0f2bcd0726662800701ce0c020e1c49f2c2905d65b9817503921ab47d141bf836e07220d5c1ab037e070c0db81cb1da906fe0d58b95202206fc77841ab84a206ac4cd900a835706ac0da8eda84a32e54840423988c23a8a112c0070af629f20fecba51121037e0a180de83bf026c1ee417583562e4a0b8c5ef155505b6201822482c71aec12a4157859a257a097c3b314b103861e8816a81bf06bc09740c98b7620f205fc02f12f902d637f883a8123171c225405f8b2a1e3a028c4170629004635b8b48801b15e44d0400987d60242003c00708a200341dc80090dba1bac30386090b121c62006c00700d63174004885f0cf2001c02f84470d061bac30386090c1a01ac11c93870402195407292dd264e0f5c78884648013001c02f84470ce2002405a800d01e6154c050400d80be111c00486810ce2137405a86090c1611dc00386dd0dd21bac3038051001a1f7438c806b001e2b4c32a82690aa60484005930722ce04ec4268d151c02328c7058dc3028a10ec00840b58dba1bac3038609001a01ac02884890e3101461fd800d800e1b743038609270e109c46a4009800e10a41f086dd0cf21ba437580eb084e0804005871900d61d1c007820b016a100c1fb81df2e820ddca0e959f0aa6465420382510a29001e02880090b321b74003975d06b5001e0288007001228a42cc400980a2001c2a9800d0dd6002405f87bd137502fe0038a28801b2ec4438400980a205c4304860b08ee154c07780070dba19e437191e909ae032405f400780a2001c2cc860900be05c42a984470d0219c427086dd0c0e2d7c4ca400780a205c4304860b08ee017c077800723d2108ca6f96f5193a55a4b5e944326860d3c02482b307fa00342a284a904e6))))) (q (q (q (ReplayFast.packedGroup 6 0x29604185a70d3a116ca5f930320c60604b13948b02ce115c05284770a2e01ac2f3416788b61a74a5f818102ce1c5c98141818a5a011a0b3c69d08b652fcb13836b08b61a74b139063045252fc98180472eb6025c025871101bb145421b40b38aa6020a052c4950e4a1af405240838d3a116ca5f849509c249dc077975880ef0764adb407383a604fa01cc03f141a029c0e38201037a00e406680eb01e603c48958ea3228a0604213802b222a051413c94e1228211045bf8073005e451c0c9806480e7151c2a88545227655bc24184ad073900e610080eb1d4606447c780390e120ecc51b40659f1e3d040e38eb6806344ac7ed81c71e2d00be01688cd141a041cb8a803900e606340178fb100ee399c2448757094228ac83f85670b0247a49af84ab2b7e02ccaea82970e0a12a406e860d0bd61394292882f109616941fa81a520e100be0169715007201cc506802f035a00c4466818d270a15e403284232d1e3a4c1fb91e880cb041c586818f1e2e0fdc0914031820e12840b380831c4d00be50681f5119a06340838e4b09121d5c2508a2b00fa2c34198818f1fb65af450295690c563f4c13c8197006200bc7f48fbb07ee0fe410895bf00ca11b411d41979d9600f48f4855507ba0d3c7f485e9090a219a0c6c18d032e06c40da8e4b08463b2a0cbcb4308463a8a0c6d0811f62399c0e384231dd101ce2a98072824f0c0c0584073832e5c5401c8073141a049c0c681b1228d049e0168039024e5c5403988cd034a28320cbc02d2e2a00e4039803f020e233450684ed0aa6049c0cb81a58a9647a42aa84ff07ba0dc439b8625042d065e093808f020e07d40f9818d12a61e9ca0a87ab0b02572c8f4855507ba0dc489c80370c9e09dc8574127811e5a3c5b140739f6206342a98fee80735c540168a0d23d231741008c2f069e0ee406680f301ca01cc01c9357024e3fc450882bb299e145c33f86b908ee12342c84127828205140c08279024e45140e38f2483033c140e390fa828344540e38f0e824f00fc1d587f11b3a155489d81c71e4101ce7258e831d1a3a7c01f814504f20eac3f88d9d0aaa3a7201cc02d2e2a00e438285eb09ca179c2bc85b1040203940798c2f18ba47a40f8814d141a01cc7e58fed1d9607347f787a1032e12bc8bb8fdb08060dc41fb8aa514ba293497782e080e700b4b8a80390e0a179c2bc87070dc2080407991e9077230bc506818100e60504093812916e901ce03990f921c2065c13a90e906e24252039c07304f209b484f91cf218506068a190f7032e01cc89383712159050601f802b005a5c5401c87050bd613942f385790402033461791e9141a050487c8197095e43a499083f708fe57c4ab790f4828300fc37083b900e60504889909f032e0dc4884414187720d3c1d587f11b3a05041b8842e828315548554073842a0adc1b98403052d00e610080f323d20ee41a7800b185e317408388cd072205ac99981670776160403984c706d22a245408e93224e3f6c87484c3221244a48528145095e1dd4aa3402d941a198c0c081a5027a00b40e0820101ca317472c8553137e065c8198a550e0a1582016c1a5270e0dac0d28353030204f47d181a51e9a39640c890330852109c816821d1db6408c13c8141005a4e1ca37861529c240fc900803923c10876185839920360e0c55441a5830204f4506900b0cc6069c2118e5902b206342a99042830328340c0867102b25c540d2821d1ccd06960d281731c95131e3708a5a830319c409e8353141a131c0c08179137e19d42a98f408ceb28340dc85531d6d131e2638e4a8ce331745068663084619b609e81a68cc71ca4393866283835c540ba820101ca06f65cb866d038206f4765466d9db6071c7d1441f883e107420c8aea883f2aa420f8b908cc728e4698449b8c92126a0b2c1650005188e9cf83f70cc65be49f588b10c450b86a1b9606832b065415086a513a60b8404d822b008d02d6202812d0baa11a405a4245848a1efc3ac43018a820d2c1804387870e44ca335d2d925e90b060a8859b08410aa61609279055119a6360886c8ccf1ae4b674653abc631842d98c448c470eb4adb8394845f194c11786228cc70fdc1d693eb2b6e531232fc70d2c95196e5bf87090e52196c32f81ff08c1197e52b88768cb70ecc384871927d22dfc39483ef00d604e2328c7272b0e56048d5853d0602022c00141e3a4ea0594a5c80028227169c24c81e28007000c08942a780060a9a2e0c0030b811646001859084e7000c139463b800618ea320c0030f310e46001839083c7000c0f141fd800607f231fc0030e4518ce0018b248963000c258419580060652317c003113d184e00188d28c0f000c4c644bd800612f2227c003089d0f4e00183d28be7000c45645e180061f522e4c00310a916b6001893e8abf000c49c4535800624b2273c0031255135e0018924891f000c49044338006245a1e5c00312250dae00192b486c3000c48843318006242a197c0031201081600188fe82d3000c47e409f8006184a038c00311f501a600188ea80cf000c473404d80062372025c00311b5012600192028053000c0144047800601c2022c0030ecd006600c878909cd00661028fb0802f08e40ae8381065d0036a7d856f091e2f92001c00b00064d5c55b40038b6205a4006800b156e000cb8b85df0bc2) (ReplayFast.packedGroup 6 0x1194bc5818680eb00fc035802529165624352807b01c601d4067c18701b64b34067855514d5036e19296752d1501d61e0817b016e00fc0358049004a522c2b195890d4a01ec07181dd001e036c03a856b01be097406283cb2e060a84b4586bf17b101d68ad80750856171a06fd48b0ac6077406d958901be03fc3688f9904be4c7c58140ff862a18ca06fc6e10dbe5c0c1fe96ff0099036e06b8b6116062afa06bd209251a4b32062c43d087102de01f80252916158c39287271a7a37a40c18dd50782077470b807716060b7203bc7431c2d00fe02480252916158cac486a5084654cc4b287250e4e34f46f48dd5064a5a2c0cf803f02f636bc05b83f319e21344b8a836f1a2e16746e24075a2b60c0cab64049804a522c03a81f1148e108c024806a80eb0094a45958900ea34f4807842303ba119403590512b56185c0b6898f018211aa03ac0252916158cac4807500ee01ac1a793db02da0eb4a3d8813059e11ac36f842d018246540ee898f223e451c883859d1ffd01de21189650db61c9c6f48d171baa51ec01f81bb09a101d601280e300ea108c100818280eb522c03581d900934f6c1d68b78807f28bc0a34025809200fc8078075004a01ac163836d205e052c1b8901504ea0d9c72e80d7069e34f403b83a30fe2031482881e51f4a0e6c2a5855507ba411c2429052818b34f42d881e9020a1584384813a80ef00fc163802500d6012403a836d205e410c1be83812f163e9201fc02500d6012403a807720863e9401f838101bd00fe012806b00ea03940ee95810092414403b80df1f4a00fc1a78e5d00560514062855d209609744678555209a09a482380db0a0503167d28145073e410c1a781a3018a04cc1ca947b10261c3c3c9898f0fe603041d188b104ea405206fc3b9205d03161a7839f028a04cc3c987f323d60e8ca939027018a407418185c681870d3c13483b7205e05141c08604804b0d4c07f804900ea0b1c012836d205e0dc480a834f201e34f4adb8fa51cba158406f902701ce0a0418180c32a92007c387856a81bf0adc06f904281ff012403a82c7004a0db48178371202a0d3c72e900f2b6e3e940a1803f203a0e0c07f810b209a1414280905112ce412c2ae8133094e1e4a085c10b09061554823410b84ea035c015954e81ff080c7d2838304ea403c06b8143007e2a0c82680ff08fe120c825935b208d03fe122880705d63314813402580ea541c01240c584de09d413c901d202a1f44813402580ea048c02480ff018a41340128e5d201e035c03a8555208e120c256954b20961e54405882f0bfa14ac292902709ca4a0a07fc0750092403cadb905112ce17d450640d9846a5a445e1405da1aa0ed47f78383222501260248ea102e641fc072805d013b01ac100405d809201d4750817320fe01dc7f780ff02fe44a41b8836706da444c04e838321aa0d4c03a80771fde05140d181dd228e01740988429215e09d475090f907ca036202ecde90aba003c89f85f100ba18f423c85012285036606c84630f25027602480751d4205cc83f80771fde05fc894836d222605141b890af04ea0d3c07f809d03460e9a04ecea102e60d4c83f404980ea012404e94e5031e05dc2ec812300462ca4085837d070a059ca66870708f9059e28390608217012403a82c7013a01ac0bb85d90246042c0b3811900d60f840d2800b0766272c4ea89df02a60f0c4ec835d24ea1a544eb41a587e204aa0bbc04900ea0274a72818f01fe01ac0b382c7073e0e040a288ab0f261fcc0d283a904de09e40bb87d10a0e15b20d2c04900ea0274a72818f01fe01ac0b388ab0f261fcc0a28381034a09d41d4409d80920b1c03a834f06e20db42ec809d02ce069413a81972b6e063a0d2d05902e639da0c7ce4d02e63ed20b3d5b710f9027603a804902ce07940d182c706da17641a7800f0eca02742fe81ad1f69059e1638367063607a4bc5800f0bea1c246b2805c80930d4c0ec806b00ea03940b383b70091059e035818f02ce3a3c6e2835921c60dc41b3840321420adc2aa81a5222e448431288bc834b152c1ee418f80d60d3c0d181a50852063c0d6c0ff07020e920c7c18f1c990696035834f034602cc217837106ce100c13e81971a2e3f347de82b70a9615541ee86250c222a120cbc0ff070205142b488aa831f05fc7f14167885210ac1ac41478a12282205bc151029e10745ab40758236039403a80b70852109c7b982db1646059c0a381d90401059e13c80ff028a0e040dd85ce816f02dc4ed817f1c7d051e7a181791c9903b61e5837680eb3d4472e8191016e01d408d80e50852109c7b982db1646052413c80d9008e03b480a8763056e0c82076c27f203a0bb496140758232023c0bc8191016e01d408d837d01da56747d240ed9646059c1c082da80eb04640478a3101da046c591818f05b601d40a48119011e064405b811b040201ac214834f028e3dca0c7c08f0232064405b8167884e046a03ac0f100ea3dca0a3c27905e220349d1877a81db03b40d18119011e0d4c08d40ed86fa068c09e89be816739347438e5d1d42167474740a5809a5862041d3030166116c05287250cf61ca404185a70d3a52fc831849509ca1c5c0c080472c4e033407580ed01c6146428d84770bce009425981a3001e4b7c8e7813b028e0c742fe8d131b8236446668ab91a71)) (q (ReplayFast.packedGroup 6 0x100c9ab8035024a50bc329412583b2027c03f807303a65b2c0ed93572f16003c4c792750a5e0c2c3a185f1159613dc57c809314dd01fe06d842700fe01ac201978b000e03fc1bb407f80d607fc06d842700fd0456143858c81b70fec071407380d60ee403980e2817309ccb8584a5005102760d6818124d501ce0358073013a126424f81ff05ee129434481db03a610cc139853d2c3a14bc05c812106e200a410983932f1502e659886150be2003a04ec1db03a65c2c039c1db26ae001c0078403084e07640e981db013e07fc03f978b02760ddc00e80ff2b360c2c1cc8073166101fe3848271075d01ee1968f0105da3c32039c1b90b7a2b52032c2ad0a161314188404589ca11d41514039a1de3a040c98f6c806300c41de836a8063085403291e9084e0e7c035809f077a00e400583b302ee01cc03f8045159e097c06880310e2e1c54321811509a50116035946f084e01948f4821507660ef40bb807300fe027c02294c10512080c01c842707664d5c005807b013a01ac2a88206813b145c03587170c4a04cc0a1812513822be203dc06b00f500e610a806b00ca109c04f809d01e601fc01c881b103e011428d95f108e500e621380b9123e0194035807f013a03cc1de821523d20ecc0bb807301a23c5c89389231fb617c401c40b980fe0ef4032842700d6027ca60922b0512002c1d98203022a01cc09581f5211e14a415b8a7f151a1d3c545407b82e601ec06d80b8842315e49c2407f80ca0ecc0398427077a05dc005821523d201ac04f812b022a084410b94c104060a2410381f50a52423c14f807e842f01ac567933304be0a24103421180160454035812b05be206ca1d8f110a52042402a9333078e4dd208ad381271a0426a60823680cb01ac62e8064818f2c3c811406580ca002c2138109271a0ecc21383bd02ee109c035809f02460454011810929ca0ecc12f809d01ca034478b90cb099a0bbc4e24065813a03941de83b3084e05dc005806b013e031c055821128b6158c032820302560a2458d8529211e0adc51640c7818e158c9c040c780d6031c16882df103650ec788841507310846068824c840f04ac294908f03ea0adc51685cb03263c720fad0e91f920e1485c40db883a036a0bbc06b02ee0f6c04f8207042a1f8c005830b018e0844091802304c61c1c27e868708f905de035809f02ee0aac0fa821504060c2a0fac06f050505de0358acf119a027c100938701ca07d4185826324321c1c2288176842b01ac1a9421180aa09320fac09f03ea534a103c2a105ca19cc207420584be486491a4203813e530412f8263055613f40fac0e5008d070685390a106ae442a022c1c101d6011407141f39ffe43741c1911e83cb09e413790bc83c74fbc15d41cbabce17e475781b10395070615294a305be038ca0d83d6837b3114621874f186904268f48108835707ac0d58a0c837706ec60a85b3181906ee2dd85b5185906e657285b315b901f68f48107072e567cad0807d03ae4d7c49d408584b609ac1dd808503724e12042c25b0e9206e4a37938706d6136c10080e50016021442381bb0a2e1e1c15d8559088623cc70b85412aca510410241bb89b6211c2dc9157064e05845f9874f180506e6135825b00d607fc1ad8291008d05060a08fd2836b2f945f08c0716d22b244608bfe835b116c34e926b28661382041c19901050696a3c81e30775067e23486ff0215065e18f802c832b433487682ef1e35064686b90fb05de3ca20c7c33b09dd061e19c829d0d5e090c98296650fd221a40dc875e8307150c222417f89c62bea0bdc6b70c3905de4668574820b144c082417380d6098202fc5b700bd00ee2cd803a82db009c333416784fe081a031c54b00c5052e24b9486828f1ca418040078dce001a071c0e3085d050e16f82b482670b7c1614131809618fa085c5b508950416073850c81e31c9428f40e3813e10c206fc5ef1421027e04f80f10139035e1238b50813f10a4078809f067608042e2800f01e251f422a85f30c6e000204fc09f0856002c06b933d1739036e4de80db07e65b6a06dcaaf07e626f204fc09f01c603c406f820100d60df4214842b0016036c1b980ff007e5e2c1e740ff8a4e47fa071c0f1040201ac214939f26be0cf417440cf819e287206fcc2f01be01aa032c07300c9037e214842b0bc20dd206bc70501ad036e37080d78bc21c62067c74f018b002c50d40c3a8760c94a6540b7869a02dc7b583831e8102de1c0837f1e7501761da805c80f700c41304065a50a0f62018c03100ca064403bcea31c4e071c725403f807e0fb41f48a8a807f297c1fa8bd6804b009401f842300eb1c943938d3d1bd2179c39487270e4a01dc0cf403f804a522c01f8049880601aa01fc02529165624352807b01c6012401f806b016e036c06781e900ea410c894817b1f1a190404f83b70456456c8b6948501fe0a9c12e80c480eb0094a4595890d4a012401f806b016e036c06780d701be068c2b180751f4a41440ca89fb0d3e0edc061902f0b6616f42b94075807e0094024806b016e036c06781e901be0d3c0d180751fc6190413483b7032e442a06bd3712412035c96691cf2d15037eac495ab019f07740674075804a012401f806b016e036ca4584090ac6562403a81950e7a138c3a789fa819f01aca4595890d4a01ec07180ce81b7) (q (ReplayFast.packedGroup 6 0x2457c402183660f840f88119034202cc3cf91d310a600842ff852109b255bc5214269892a12a427281a3011e1384510817f1e4e410c1f29336806f139404f806b069e001c0d1941d01660a2429b803704d201e201bcf2720860f9401b9336810301ac1a784ff277a003c2a58727232a162c04094a10ac21a2433e80b30e0e0c440de8bfd050e0a263a78078850f040c103820311820852141c1b30402001c27f81c7277a01ac007809f0a9616842cf8121008e09c439391952b32127c317800b859219f4584800a838f08042a581dd03aa154c012858704e106ce1b6803080ef071c3254059a98206cc12f8283225643ec02c807705722942141c28105063f947e78fc71fb20ae41bf8a50850707147868f151e3e0ae41c08a508503393c0e28e2c84fb07f419c821484f708fc0c881f5042e081c3be81fa836b15fc2e4400b801606d20dec00b0379035e00580d684ef002c173427580160b32138c00b080d09be00582ca84db002c32c417f801605fa01fc00b007d09ae0058ac084d3002c561426180160c8a12ec00b0c0d096e0058846849b002c3e9424b80161732123c00b270109160058b84847f002c637423b80162f1211ac00b169d08ae0058c36843b002c57442178016310a10ac00b1739084e0058c78840f002c612420380162bda0fec00b17ad07ee0058c7e83f3002c20541f58016300a0f2c00b1515076e0058c5680d301a4b7e81fd24c2128c252834b0051074e39385430ee5070608391e907ee216a0dfc1c106a101d64668074833f56a401241918016317a081c00b1909034e00585ec818f12b45f240bf8e12151c2bd407180e21c6203cd71b151900ce53f829514c9004603c80c6801300443a7872b01222e7c19c840d00660ee40048a1d01c60f84b4d81bd01271ff409685bf029e07dca4040098e9e02440cf8c610206309c00880330b420ee45cf840d067226c414e85dd01a60f84201969b151a1fec004881d0f8a1bc463d896902261f7c0a68c0528ea59942008827012645fc18c85fd03f602fc25b40d38e9e024400880330b420ee45cf840d067226c44d6829d07da5a6c3fd928f0f96219444d81f918f61f7ca3a86af04861c040c882fb102a18c495382ff0c8e09ec240814501a619320cfc0910e56067c30181bc833f02443a78011173e103414e8849251e0f320c3c70702d9040e00880910e9e2e7c2068339020631842da93a082071d3c00880910d6a16845cf840d06720a741f6969b0d8e1fec94787d9113630140fc811318f500ce3a7801101222e7c08180332d5a309a019c74f012200445cf840d0e56035c1f3833902064e4c63093ed0ffa1e8c24f80330b1e17bc2fd81bd231a5662019c74f012200445cf840d0e56035c1f3833902064e4c630819f0065040e3a781d30123004494b810302562e641e2920917062dec5b885930121040e0c38103252e1c141ad8647067210340c88a19078a482462d81bb27410646982886122ee0fb49774103820618a40df4103830e00440c886af03b60f1490481bb03ca1bcc19b83e7020610345bd8b83090e2dc20f2cb07166a2cec0648b2a82071c6c379833707ce4fb43fd87f90f9621943ed885902062decafa8b8282074afc19b86af053a090c380881505f64eac9828631254e0bfc1c682790742040a0edc6af053a0bac1df871b0256034445a88b9139e0ce412187010de60f9c9f692a708ce0bec3fd87f9028a09e43e5886527560bfc98286310207040c069855b09024d220dfd2970323061c0088b9914322d2420683c524124fb462d8c3d18461ff42c9875d1e59061e94b8187073e00440d1812b07da4edc19c8413053a4a2c40a87f9260230f20c3c7050922061c2d88011034604ac20996ad181a04b41f6814f097e07dc3fb4187882600440d1812b267e191c0c38705047e4dc4b568c22802300440d1819103631c941d987090a75064600884130e9e0a74395819101ae1bcc19b83e7143e3184b70819faefa1a540898c0483231c2419d874f0e5606f40c883bb18c106460d8801187661d3c0c881bf01c600445a8833b080613bc5468c610ca600ea008c72b27f60f14a0581d9165600445898b3b033e2cd20ecd3fb0e12215c32f88af0c4106fe50e833f139d06461a78191037e1c9c3a7806b07661c2429d8a1c837f0d3c0358a0683230d3c3a78191037e502c0e9c06b143906fe1a7806b13e906462c983e70b6a124c0a9819083731c2439381be83630fb4209829d0b3645a20d4c4e709dd064621f856e82ef04f4384846082e7441474484ad21fd004e274824b0025024637f809082870fb431640cb81960092099c59b02a24d3c210412583620c1a088c60f072a044203dc07b0321044602e8aa281f301ac09540af835240b4af2906a80ff13ac2be830c80e713543fa81ea803b279c0568bb4800f0074035800700e65e2c1bc842706ed01e6587901905f23b6200ec01d00e701fc1d7806a803b076404f807f061601cc0e981db03fe068cbc5813b003a044403d806b2d962af40928079041240a48ec83c121e101e61a7813b01f20074bc5809f01a604cc21391d908a6079403c901f1ea60dfc0a4811f015e1e02099c13b021e5e2c8c741259dbe4c3c1e091d91e3d0446035813b021e5e2c8c781d32d9604ec088801d001e076404f807f061601cc0ed81ff23b2) (ReplayFast.packedGroup 6 0x14f400993330ab257c42d48177040203949c3946f0062117402187df0885010e24f80310a3213e435c874c800b00ac01384ef068e0d1429e80130b5216142ed849f003605dc10080eb01ca51bc0058a550aa2001428c84bd0cfe0232002c3450062027c002839507924b72002c71305d65a1ca69839503f2247cae1835f043602ac0f38305000a02a416b402b8402039401580270026176c00d85a902ee03ac0058043266604ac02a860b037a04b406d4043813e0c2c0cb805507320082015c0270a7a004c24f801b0b520804072938728de002c04f803101c600ac12f8265041e0b22015c25729a613e436081f901fe01948f1847101d9009e9c280128037004c9c280130b5205dc5bf820101760394075801b0062002c2ed80270d5224540158579270e099406d814d04aa07c407c947500fa06f409687a515f2092c1218fc48057099c52a40278026176c24f85a902ee2dfc10080bb01ca03ac00d800b28de1464133844280371c1c0b686b9028e3c442f3849f07760d2415880288027080407580e5270e51bc005801326ae00ac00d82bb004e1c1c35c81470a361e7424a803d940223ca013d46f0402039428b800b093a110c48a8a008037039428b8787013e02ec394817716fe00c4005825526ae0efc07589690b5e533c8fb80272b0e061c21e867f01b600f4ad182e327de04ac12380c707a2006a01ec71128be0894a5195c2805700ac9ab80da8057002c0158547010900ae005946f0402039407580130e5205dc9ab81f3007a11cc0159387013e00c402180590e5205dc5bf9565040a4d5c1df812b04e202ca02cc09f00261ca40bb8b7f040203949c3802b001651bc075935703e600f423980432aca081401882550b1e154450093d70c920c3c05180e102120162051c09f0e5205dc5bf820500620b2409580df1006028a021c8f30aa2280424d84b1069203ca01ec02b00264d5c0f9872902ee2dfc10080eb0016491409581bd025a393c7a281791f4d00ae009935703e61ca40bb8b7f0062002c12a820101d603949c3809f0a7a00ac01384a32b0e09cc2a8818308f20b2438383d107aa08ec2268058805747dc009820101d600ac0b2832e80574d5c0f9872902ee2dfc095801ba7ce06f40968ff11c9e107403c4013a6ae0804072946f007a57c40b585af03e600f4ac7820101ca57c4a37816b0b5e11cc075801b0026036c01582811d4500ae005803100aa0504300858f005605147f8402b8056010c0a09145228e450479482790aa21cbc07b4013813e3f3c786801313ea071487d401b807a0804a37816b23ee14f4466958f01d60334005809f00620df438485850ca2154413681f90566036c03e81bd003604a40b9401b80364462094c589029204a47a2403d840203ac005803d2b0209ccb8589690aee12940d481f300aa2cc201ed387006200f439293712c8e4ce4120817704ca03640958089203e40c4104c3831f4d00f604f800b28de080407580e5019a00c415d88f304122c7498784530b86154401e8177045a036406d81bd20923e9c0948483025a4852136c03101c507ceb9181f2810b15240424031877200c2134d27503ae47da063cfe5226244bc74c812d018d035e06b8b4084cf0a7c06d41a18772068205dc32b0176182212bc325086a08049c3836b2436095a131c707034909362a3855684770b7c40d94a32985087e1d8908b0bfa455a0f9ca1d188a175461341e38052048430941db8766038c27d81f8838f10449bb922683831c1c31d87188377106409685bf2e9e49fa0d9c12d0b7e07320d0c3f701c505be00c85fb00b9044615495d5262903ce376834b0b2e00a206fcc2d15c230540378c5a81a7085c09580c50406081c03781fa816b081c064819081472dec606863515b10286335922e80eb0d04b7f406f84861abc05a400b8142002c2a980eb01e6155426d807500de158438b80e280eb1c9c12d81ff00e90286037871906b600c2037c553001603ac079855509b6152c03787150e0a1c1c384978b014247a4091802304c607fc52a812b0b0e028a050c00b0e221c24bc587150aa615540ff80f30e121c1c38280eb03e2028452a814d0256036c0de84db025a51d403e80d31186092a06dc0cf1419034e7fd88c71fe9028609080f30e121c1437080eb09b6039405081c1116e216c4dd956f077e059c28b84db025602cc06f83270ba617dc5f940b383c607ca051c25b057607ca050d5812d96096c15d905116160a12044c1bb189a087c61a4081983631ac5738405186901f66028bf30e9e07d2022c74f00122f62010c2030e9e2be2005c00b0401003602e860f1559002e06d8553040201ac1fb8007001e155404f81c706e213fc0d983e10a9607c408c8021029a01f408381d726ae4ef4023800b03361e5c41f808101120b2400695870a2214bc0228c2701171d3c103400d829a003c259816f2552022c00640898ce60284000400d87ba0b2414982672d4614dc4c79157001a028a040d1f70d262a540b792a907ba0b2404484ca8017003c03585a10b2a002c8fb9483152a034c136823b048a076c1ee824d08222662005c00f0b3e168458f87272356123c288800a806f0a8c0884021932606cc100800709fe071c0f793bd0b6201ac1fb8403001e155404f8371069e0a0c04085e3006e1254010808f04d213843a78a2117b2)))) (q (q (ReplayFast.packedGroup 6 0x1acc18481bc802b007400b802500d600240de86fb00921d3c0f2800d0b620f841fb81fd0532006c0c885dd031e081c0e38014804b003c00b401d802e003c00b8009020601ac1fb804502d2008200dc53903c2180c0a988371092076c94788510029006608980830bc5005e06d8009a392005c0049297084a027c78886bd04921dfc8e5812b003217f4a6b879a802f002494b8a0d1e221c1435e80f108f230d45738c6b183601bc23480ad02563c8c32d841317910026212804923924cfc14792970caa260c323920929ae3c443378705001a177c392809f001e11249eb825b140209ec008825d004a046c0ec8533021a002402e8aac80230e24035400da6ae004404f800d002e036c9ff870912de118200bc011027a0036008800d084a027c06d8175002e0e549de947d02ae47a406b81271d8e072c3dc83550bea2daa00bc0db025607dc10681bc80230034212809f009200440f681e92d7a013c1ca801502de00642fa8553002d00565cf874f04290046006809f0022043400d8001002a02fc035401b81ea0d843848070802b05c410f4011813e07ac008813b2f16043c369828d00d5004604f801103d50036007800c80231c244b8400d884a027c0068139027a4ffc08781ab01ce54fc09a400d941a027c0ba96bd119a0044009800d031a08e40928fb1024e01da006c09f141a05d40098011119a005406b800d0cb60972006ca0d084a027c061831f083e0fe418181cb0f7206dc006401587ee166418f4013919a109426391e9277a0fdc18f802e8023027c50681752d7a10941ca8011005e47a41fb831e80230e540958019002202dc11c815d030a0e04727401182ea23341ca812b016e00640db81850319003618194cb1d8e0d545b5400ba8ea232c0814005819e04ac09681bc80070014018800b000601ac12a81ff000e003c04f947d0026003400e801b0b62077418581c101c6100c13485e3002a4cfc32380250022080c516803b15c10046008800902a60642012cbd5176a2f0c1298bbc803700740068003000e01ac00581ff28fa0014007803126ae07bc012898f003602f49ab898f00d607040718479080627dc4798547008e052c111813080374d5c0188255259a2cc40bf80470da200d43a7804500362af2012c00504d2000a00ec00d0016000c03581ff000e51f400980050062003c0d181d703aa09a404f830b26ae51f412a898f00f6093c55e817f01c6100c3a78035003700ec572400d8016000c03581ff000e51f40098005001e027c9049635001a075c0ea82690ca6027c03d8020801b0034a508002801b000c005800f013e00340ee806b03fe001ca3e80132c6a48240188255008e1b444fb80210ca62cc400d8a9f17b1006e598840d0431003603581ff000e51f4009809f2c6a4824272803104aa0d3c0d181ef0bba005400680210036011410a401b813e004405b80fd008a05fc1288399286a1e6c06a94230ef61e14559811f02923f4a00ac59504c21684008824502fa02da006c05d05e6183c30f8aa6800b0054001800b00d607fc002809f000e51f40099635001e00c400d94a1163e0094006401b83fe14dc005806b013e001ca3e80132c6a00c40eb81d50f0e011c006822f0c4e096a00ac003000a003c2a38a01285e17740ea800b00d607fc04f800728fa004cb1a92090062095429b802100f601142f8879b0429001600181ff000e01ac005947d0026011c001806b001600c41118015000a07fc2988007001e027c00d8547140200740ee81d500ea02e200ec031013e002c001800f000e07fc2988005002a01ac111801b140215442a38255003a07bc0ad815f089e070423c401d8016000c03586d1013e003c0ff8531000a005401381d7283a00740458160804f000c0ff81d7283a00540028531001e002c04f801d02c21d3c137401d89ee2c6c010401b80d6186400d801d03ae178c29e80750c5d00762af8b1f006d006e0ee819f0abe096a00ac005000607fc003806b0016027c018947d00260c2c0ee958903aa02f40238223009601d408a898f0079004e018820b0026059c13f88ce802713241bb4005a392000c007800700d6204c0ff809f00624d5c38281dd0bbe0d6c58f8a0104160032001c03128de004c2d48177000a17ac2f2933f0e0a47240d8853d07ba04ac04380031e220694071879b0cfa143c14f95ca8007004c00285eb03621c148e485a90bca14f4018933f07ba021c199812b02ee16c410080eb01ca4e1ca37800b013e07c40688003036a005400e801b0226137c1bd401d936e009c00e819507da03140568206804f2af456c8203138a04b41f68fe08037143c4f0814f0036009c568852315cd009e43587fd0f46073cb5781cc80372f7c563814303e900560d891c901a204ac2018015252e1e6c08980d30a1e2784019808100121ce45634003802600142f581b12392034438285a90bca14f4018933f07ba021c095864702ee080407580e528de002c04f805303a611cc001817b24ea00b43cd839900da2b44563915915e5001600985a902ee080407580e5019a51bc005809f0062006c013853d00560df43848585000a4ccc02184a902262ad43b481f9123e1ea410d803907160c1413c92150752015c3f687710f060164032819308f62aca032ceb51c6e5094b0340599f0606fc5594043800a006c01580270016) (ReplayFast.packedGroup 6 0x3c0c880090206085c2de86fb000e080c0058215002207f4020818f046900460078191001608541a184ee801f003c11a80090206085c2de800704061bec0058215008200da007c0090206001c00582150e120e440fe826b00bd001e0058215042e001c0628011046a003c081802b03fa105c01681fb2ba21d540f286472c9a56d4109402d818a08d435580508057002c32d8214802300448e481028023085c0058215023a07ec37f80070c4607f41d680c50bae105c13b8745114245dc0718403232e0792003c00b042a01ac1d6947d000e0032007c00b27c60852005c02b0206003c0058011018900ae007800b018a085c0158191047e00b4101841b07be1d7403585950d425b2a016c00f001603149cf806a8057003c00580c500435b44035400f8016031410b870306fa07f400481030822003c0fa823f0b7a2d140c88021040e1774a50814d055e080c0608073038500860fa859f00d62d140c885bd2cfa1ac4137848b10562294053881d105249ec97a84f103ca07ec22f82310e0e084c3489693096a12ec101853d0776111c04782590b920d04222802909ae4742007c0090016031410b810306fa07f4208827d001e0c4c0c8400f84d20fec006400b80160024081400b801600ac10b8021001e080a015c2170bae1c0c0108203282222848bb841d06fa07f413e814f05350086005821706fa4e7c0fe827d029e0084012c41d23161e943d086652ad5002e20e82170bae08d419a802503f609dc46588a3114e4afc3d1927f110e08f4101800b00a207f2005c23f083a175c09681f7231607440a680a707b6002c1854025842e08d419a841d0bae04b438180250406504401688a51146228445385390f8a4afc8bb87a3032249fc11f956103ee00ac0fe81d103760794123826305ea0afc0fa402b8bae1c0ca0888a122ee1074ab081fd07f200aa012c707042e08d42eb812d0e061aec018864508be20e420e87f9114659f41038025017619a40fe948f03c900c611a8335083a08f493f87e1257e45dc451967d040e009405d956103f9003e00783f7005500b619a85d70e3a04b4381837d2822228c95f92950b56221c2b28213071e07ea007c191001e080c20e82170a72175c38181511082081c0aa81fd017600843d2802504ed003e00781908057068c015814d00ce09d429a402b8d661e94010c1f7047d00760108ae6802f006c5ec400f842e1acc29c854c801b003407140098e0a1d1c35e9357238a4a5c00e8009001e024456c8af315a21bfc234802d0056177c00b402d8b26042a00bc7050e8e1af494b8479238a0024007801d01222b4456c8af308d20efc39289c5036204dc06886390255003e00b800f1869005e38287470d7a306a007c705238a4a5c5738c6b001e283403781b1171900263828009270600cc8e292970e8e1af411f8215040600c40fd400980124d5c2ef8016803b4d5c00e802d0bbe00d409580378cb607f201ac7050e8e1af49ab85df238a4a5c1be80d2806302d410b402d8e0a4e0c00e803103f90076382801d270600b4019c1d900d500b600e802d0e0a1d1c35e91c5252e00cc55e8bd517862ed45de80c916b900ce382938300630684035401d805a1c143a386bd238a4d5c94b85df006200cc09585a1006a27d44ff801d138900d638287470d7a4d5c2ef91c5053e01a4065813f0006254a019c65b00631c143a386bd238a4a5c55e8bd5176a2ef44f3806f005f0024095402d805a2f2438293570bbe28343a386bd238a4a5c61a8ae718d6306c037865b025500b6382800f270500ae570819101223132013c715000900960b18046803b286412180a1034a27b200bd2971e22472435e80d280130ecc002c0e3000a002200ac12b0cb6006a009cfe5225606bc83b400d800a10d2004c003086900160068009002a068c005801d0b522f64002841300aa004c192859903f1004e0108aea800b007404f800d002a068c2d48017000a05dc0d181a72666254a002c009000a027c00680150346163c52a96bd262a56dc0094005802a0024005801d013e2f640a7800d034607dc80596bd26664c5483f95b7004a3ec407a812f000900962fd85f720f9005e00e80150346003401285a9002e0b540fc804f075d0096004809f084a003400e8015034601540958025064a0b540588017032e07dc6ac4025a916013c012815909e65c5427a4025a6661eac98a401d802a068c0068425013e1ca41fc865b003a013c09580e70846005c33b802501620ca402340258e52068c93086e1026e13d4057401d87ee00540d1800d013e196c33681a3003a0934b5e91e9031100760d1813e8017002c00a81a3001a027c00d865b0256107400e802d005e5af41089314803b00540d1800d0016006c32d812b083a0fe41fb809f03ee0a7c83f85f704e241f403491e90221006e5e4874f03f9005e08281c88017005c00a84170346002400685b1084a0c5c1f0801b0016035c2f3814f232e06e43fe812b0f4608fc0de81f70365002e14c84172caa1fec94787c511520af400587df0425006e00b81e50806002406b8015082e0efc00685b1062e07e4ab0832505aa0b143fd928f0f9622a400d802100be0644005829d05fa12e4103401b882e087430d822a802f002400685b1002e1d3c53f832508062b9c06b82d90081005e00b874f02d22b9a00bc0150012)) (q (ReplayFast.packedGroup 5 0x1d3cb79888f001a4d345a0801b273e30d4464801c801b174432b865d07c500160028020801730140008c7a8007006429e800d0346002c004800316aa0a7c2d64003804e000c00580190a7a1514008837d001a068c09f800900460efc9f78727003e0a7c009800f083a06340c59080803f002c00c853d0a8a0694008837d001a068c09f872700c6068c00f86a70846254a011c1a10015003600680218012036a006c00b00420062005c009002e00441be800500aa001c0058c4518e2287404987b08017004419c8005000e002c61a8a0d025a0fb40a78459004a0e7c0f8800c800b01ac1dc8004803f001c2d085a28023004400cc00700124eca008c02f00d6063c5c680070e9e00245cf400fa752001a005c74f000d000634e906308b6000400580110032089c00f85a70112008c2a0853f009601342e0809909ba535c5a689d307f2003a011c0110016006400f85a70112418c113800126060a2c22d869d0332011c38884790136052c01184df271e52cc074800f028e08dc014854523a1003e007806b0bca2c62011c01920c64c0c145800b008e026c3888199003e1c5c00885a70112089c0008685009a0fbc228814700b6473c03585e501b204ac2298209203d007e831822707a651da00cd3030002004400c8499011219f43429063051608cc00f83ff0016116c34e80230056566c03595650bca03ea015c23309b62d3403595650235008e044802307d601ac123807f0bca0404ae481f8803306648319303051600041198023003e0044005864708b61a740d6858f0b4e022403595650bca0064a45959b02720b4c4ff89f5140e094c50c401989ba2d3458c4011a0c64c0c145845b0d3a020c02381810136589a005c00b0106418c981828b03be011a007c06b02d5002e08980892606044c00081230e22041c18a81470e4a178c03580d91a81000683191870016198400785a7007e00042a783710ae21c94041801901123762000d1870106066423c802d033211e400785a70112461c0058661002200aca458725259e00640008e1108de3352016c00b0cc2003c2d380110056418c1149303051600b40a583630a2a011c04b81e2805b151c007402ba0c608a422d869d0b0602943b783410a8210ec08b4011801e169c8c386610016418c34e84c1099e00440448b4d005600b428e809506ca0882016c725003233d465481851ad100ae981800f00222d34a6b866120c619ec2a3871701b900468c38082801f418c11493030516116c34e800f28ee1504026926b09c203bc023400fa0c608a4981828b0242013404e400ba6061c448c3808320c608a40a384ab009a151c0d64007847e) (q (ReplayFast.packedGroup 2 0x68c0018567000e054400882bb188a179c160813310921bcc378879f16a231ec0cd819d0002046404780791402100c1c34011801a00140fb8c708017003400386950d1e002a006c0050006001c00681510b361744449400d800a00341be81a30029003600281a30256107400185d10e7a001c2cd815100c2) (ReplayFast.packedGroup 1 0x9000e000c002859b00010016003800507da005a002c3e1000e0fd4002800d268e003a002c00d15190006005800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34452 : (runProg 6 (evenMask 217) (s34452,get4 s34452 0) p34452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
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
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h95 h96 h106 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2284 106) 108) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34452 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3606,Z7288,(R u1 Z8 1)⟩,⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5028 u107 107),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1535,Z5701,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6638,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R Z7458 u95 95),(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),(R Z5176 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z5865 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z6819,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4334 u107 107),Z7667,(R u1 Z401 1)⟩,⟨Z1158,Z5319,Z1158,Z1158⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨(R u57 Z3014 57),Z6968,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z661 14),(R (R (R Z4657 u56 56) u112 112) u120 120),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1347,(R Z5481 u112 112),Z1347,Z1347⟩,⟨Z2334,Z6390,Z2334,Z2334⟩,⟨Z3412,Z7131,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,Z7333,(R u65 Z30 65)⟩,⟨Z890,Z5059,Z890,Z890⟩,⟨(R Z1574 u32 32),(R (R Z5739 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2607 u122 122),Z6717,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z277,Z3882,Z7518,Z277⟩,⟨(R u117 Z1053 117),Z5208,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z6852 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4390,Z7728,(R u106 Z476 106)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5359 u56 56) u120 120),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2030,Z6236,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7001 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z678 14),Z4704,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1397,Z5508,Z1397,Z1397⟩,⟨(R u14 Z2364 14),(R Z6458 u95 95),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3462,Z7178,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R Z7364 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z930,Z5087,Z930,Z930⟩,⟨(R u65 Z1698 65),(R Z5810 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6745,Z2661,Z2661⟩⟩,⟨⟨Z327,Z4126,Z7578,Z327⟩,⟨Z1101,Z5234,Z1101,Z1101⟩,⟨Z1952,Z6070,Z1952,Z1952⟩,⟨(R u117 Z2848 117),Z6902,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4499 u56 56) u120 120),(R Z7779 u95 95),(R u4 Z548 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5399 u56 56) u112 112) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6284,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u64 Z3220 64),(R Z7044 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z720,Z4926,Z720,Z720⟩,⟨Z1450,(R Z5559 u112 112),Z1450,Z1450⟩,⟨Z2409,Z6512,Z2409,Z2409⟩,⟨Z3527,Z7217,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,Z7419,(R u4 Z156 4)⟩,⟨Z966,Z5113,Z966,Z966⟩,⟨Z1771,(R (R Z5834 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4228 u112 112),(R Z7634 u95 95),(R u4 Z353 4)⟩,⟨Z1124,(R (R Z5288 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨(R u121 Z2938 121),Z6932,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z641,(R (R (R Z4607 u56 56) u107 107) u120 120),Z641,Z641⟩,⟨Z1315,Z5430,Z1315,Z1315⟩,⟨(R Z2212 u44 44),Z6328,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,Z7085,Z3341,Z3341⟩⟩,⟨⟨Z744,Z4965,Z744,Z744⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2447,(R Z6578 u95 95),Z2447,Z2447⟩,⟨Z3574,Z7251,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7297,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5034,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,(R Z5717 u107 107),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6657,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,Z7476,(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),Z5186,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z6826,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4353 u56 56) u120 120),(R Z7688 u95 95),(R u65 Z421 65)⟩,⟨Z1174,Z5326,Z1174,Z1174⟩,⟨Z2014,Z6196,Z2014,Z2014⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6976,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4670 u112 112),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1364,(R Z5488 u112 112),Z1364,Z1364⟩,⟨Z2345,(R Z6414 u95 95),Z2345,Z2345⟩,⟨Z3418,(R Z7137 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7340,(R u65 Z34 65)⟩,⟨Z899,(R Z5066 u112 112),Z899,Z899⟩,⟨(R u96 Z1646 96),Z5752,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3886,Z7528,Z291⟩,⟨(R u117 Z1062 117),(R Z5215 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨Z2806,Z6870,Z2806,Z2806⟩⟩,⟨⟨Z500,(R (R Z4405 u56 56) u120 120),(R Z7737 u95 95),Z500⟩,⟨(R u96 Z1213 96),(R Z5366 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2055 u56 56),Z6253,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7006 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z708,(R (R Z4714 u56 56) u120 120),Z708,Z708⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5525 u112 112),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 Z2380 106),Z6470,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3471,Z7189,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,Z7374,(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R Z5093 u107 107),Z941,Z941⟩,⟨Z1715,(R Z5817 u112 112),Z1715,Z1715⟩,⟨(R Z2690 u60 60),Z6754,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z332,(R Z4154 u107 107),Z7586,Z332⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨(R u57 Z2917 57),Z6907,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4524,(R Z7792 u95 95),(R u4 Z560 4)⟩,⟨(R u121 Z1279 121),(R (R Z5408 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6300,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7057,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z724,Z4936,Z724,Z724⟩,⟨Z1471,(R (R (R Z5568 u56 56) u112 112) u120 120),Z1471,Z1471⟩,⟨Z2413,Z6524,Z2413,Z2413⟩,⟨Z3534,Z7228,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,Z7430,(R u68 Z162 68)⟩,⟨Z970,Z5143,Z970,Z970⟩,⟨Z1782,(R Z5842 u112 112),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z6787,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4240 u56 56) u120 120),(R Z7643 u95 95),(R u68 Z367 68)⟩,⟨Z1128,(R Z5296 u112 112),Z1128,Z1128⟩,⟨Z1984,Z6140,Z1984,Z1984⟩,⟨(R u121 Z2942 121),(R Z6937 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4621 u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1322,Z5452,Z1322,Z1322⟩,⟨Z2299,Z6340,Z2299,Z2299⟩,⟨Z3355,Z7096,Z3355,Z3355⟩⟩,⟨⟨(R Z754 u95 95),Z4977,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u14 Z1508 14),(R Z5680 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2451 u112 112),(R Z6588 u95 95),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3579,(R Z7257 u95 95),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7304,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5041 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1566,(R Z5724 u107 107),Z1566,Z1566⟩,⟨Z2576,Z6664,Z2576,Z2576⟩⟩,⟨⟨(R u14 Z243 14),Z3874,Z7498,(R u14 Z243 14)⟩,⟨(R u68 Z1016 68),Z5193,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),Z5974,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2759 53),Z6836,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4366,(R Z7699 u95 95),(R u65 Z428 65)⟩,⟨(R Z1179 u95 95),(R Z5333 u112 112),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2022,Z6210,Z2022,Z2022⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6985,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4678 u56 56) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1381,(R Z5493 u112 112),Z1381,Z1381⟩,⟨Z2350,Z6428,Z2350,Z2350⟩,⟨Z3427,Z7148,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7350,(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,Z5073,Z908,Z908⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5795 u107 107),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2639,Z6733,Z2639,Z2639⟩⟩,⟨⟨Z303,(R Z4093 u112 112),(R Z7536 u95 95),Z303⟩,⟨(R u117 Z1069 117),Z5223,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,Z6038,Z1942,Z1942⟩,⟨(R u53 Z2820 53),Z6886,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z515,Z4413,Z7756,Z515⟩,⟨(R Z1231 u120 120),(R Z5382 u107 107),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6260 u95 95),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3183,Z7019,Z3183,Z3183⟩⟩,⟨⟨Z712,(R (R Z4719 u56 56) u120 120),Z712,Z712⟩,⟨(R u96 Z1425 96),(R Z5533 u107 107),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2401,Z6482,Z2401,Z2401⟩,⟨Z3488,(R Z7193 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,Z7392,(R u4 Z145 4)⟩,⟨Z947,(R (R Z5098 u56 56) u120 120),Z947,Z947⟩,⟨(R Z1736 u42 42),(R Z5822 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2701 124),Z6764,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4165,Z7594,(R u4 Z339 4)⟩,⟨Z1115,(R (R Z5264 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1966,Z6088,Z1966,Z1966⟩,⟨(R u57 Z2922 57),Z6913,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4540 u56 56) u120 120),Z7819,(R u14 Z603 14)⟩,⟨Z1299,(R (R Z5414 u56 56) u120 120),Z1299,Z1299⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6308,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨Z730,Z4950,Z730,Z730⟩,⟨Z1479,(R (R Z5573 u56 56) u120 120),Z1479,Z1479⟩,⟨Z2417,Z6548,Z2417,Z2417⟩,⟨Z3546,Z7238,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z3803,(R Z7444 u95 95),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u4 Z980 4),(R (R Z5158 u107 107) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R (R (R Z5849 u56 56) u112 112) u120 120),Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z6796,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4281,Z7649,(R u68 Z377 68)⟩,⟨Z1137,Z5302,Z1137,Z1137⟩,⟨Z1998,Z6156,Z1998,Z1998⟩,⟨(R u57 Z2951 57),Z6943,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4634 u56 56) u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1331,(R (R Z5460 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨Z758,Z5004,Z758,Z758⟩,⟨Z1518,(R Z5687 u112 112),Z1518,Z1518⟩,⟨(R u64 Z2462 64),(R Z6594 u95 95),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3585,(R Z7262 u95 95),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7320,(R u65 Z25 65)⟩,⟨Z882,(R (R Z5047 u56 56) u120 120),Z882,Z882⟩,⟨Z1570,Z5731,Z1570,Z1570⟩,⟨Z2598,Z6694,Z2598,Z2598⟩⟩,⟨⟨Z264,Z3878,Z7508,Z264⟩,⟨(R u53 Z1032 53),(R Z5201 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z5990,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6845,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z4376,Z7709,Z440⟩,⟨Z1185,Z5352,Z1185,Z1185⟩,⟨Z2026,Z6222,Z2026,Z2026⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6994,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u14 Z674 14),Z4692,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R Z1390 u95 95),(R (R Z5499 u56 56) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u14 Z2357 14),Z6442,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3454,Z7167,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,Z7359,(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,Z5080,Z915,Z915⟩,⟨Z1659,(R (R Z5801 u107 107) u112 112),Z1659,Z1659⟩,⟨Z2649,(R Z6739 u95 95),Z2649,Z2649⟩⟩,⟨⟨Z316,(R (R Z4107 u56 56) u120 120),Z7568,Z316⟩,⟨Z1090,(R Z5228 u112 112),Z1090,Z1090⟩,⟨Z1947,Z6050,Z1947,Z1947⟩,⟨(R u117 Z2844 117),Z6895,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4482,(R Z7772 u95 95),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1248 57),(R Z5390 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6272,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7038,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z716,Z4919,Z716,Z716⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z5552 u107 107) u112 112),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2405,(R Z6498 u95 95),Z2405,Z2405⟩,⟨Z3500,Z7205,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,Z7407,(R u4 Z152 4)⟩,⟨Z956,(R Z5106 u107 107),Z956,Z956⟩,⟨(R u106 Z1746 106),Z5827,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2722 53),(R Z6770 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4175 u56 56) u120 120),Z7612,(R u4 Z346 4)⟩,⟨Z1120,(R (R (R Z5281 u56 56) u107 107) u120 120),Z1120,Z1120⟩,⟨Z1971,Z6102,Z1971,Z1971⟩,⟨(R u57 Z2929 57),Z6920,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,(R Z4592 u107 107),Z637,Z637⟩,⟨Z1308,(R Z5424 u112 112),Z1308,Z1308⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6316 u95 95),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3327,(R Z7073 u95 95),Z3327,Z3327⟩⟩,⟨⟨Z736,Z4958,Z736,Z736⟩,⟨(R Z1496 u95 95),(R (R Z5583 u56 56) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2421,Z6560,Z2421,Z2421⟩,⟨Z3563,Z7245,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3823,(R Z7453 u95 95),(R u1 Z186 1)⟩,⟨(R u4 Z987 4),Z5167,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5858 u56 56) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2742 117),Z6803,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z4305,(R Z7656 u95 95),Z387⟩,⟨Z1146,(R (R Z5309 u56 56) u120 120),Z1146,Z1146⟩,⟨Z2004,Z6170,Z2004,Z2004⟩,⟨(R u57 Z3010 57),Z6961,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4646,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1339 u122 122),(R Z5476 u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2325,Z6370,Z2325,Z2325⟩,⟨Z3384,(R Z7119 u95 95),Z3384,Z3384⟩⟩,⟨⟨Z765,(R Z5021 u107 107),Z765,Z765⟩,⟨(R u96 Z1528 96),(R (R Z5694 u56 56) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2469,Z6618,Z2469,Z2469⟩,⟨Z3593,Z7275,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3611,Z7290,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z5029 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1537 96),(R (R Z5703 u56 56) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6642,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R Z7459 u95 95),(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),(R Z5177 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z5868,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z6820 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4338,Z7670,(R u1 Z402 1)⟩,⟨Z1161,(R Z5320 u112 112),Z1161,Z1161⟩,⟨Z2011,Z6186,Z2011,Z2011⟩,⟨(R u57 Z3015 57),Z6972,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z662 14),(R (R (R Z4658 u56 56) u112 112) u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1349,(R (R Z5484 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,⟨Z3413,Z7133,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7334 u95 95),(R u65 Z31 65)⟩,⟨Z892,Z5062,Z892,Z892⟩,⟨(R Z1578 u32 32),(R (R Z5743 u56 56) u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2608 u122 122),Z6718,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,Z7519,(R Z279 u78 78)⟩,⟨(R u117 Z1056 117),Z5211,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6014,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z6853 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4393 u112 112),(R Z7733 u95 95),(R (R Z487 u76 76) u78 78)⟩,⟨Z1209,Z5362,Z1209,Z1209⟩,⟨Z2032,Z6238,Z2032,Z2032⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7002 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z705,Z4706,Z705,Z705⟩,⟨(R Z1415 u32 32),Z5521,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u14 Z2368 14),Z6462,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3465,(R Z7179 u95 95),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R Z7366 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,Z5088,Z935,Z935⟩,⟨(R u65 Z1700 65),(R (R (R Z5812 u56 56) u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6749,Z2663,Z2663⟩⟩,⟨⟨Z328,Z4130,(R Z7579 u95 95),Z328⟩,⟨Z1103,(R Z5251 u112 112),Z1103,Z1103⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,⟨(R Z2857 u120 120),Z6904,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4508,(R Z7783 u95 95),(R u4 Z551 4)⟩,⟨(R u121 Z1274 121),(R Z5401 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6286,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3221 64),Z7049,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z721,(R Z4930 u112 112),Z721,Z721⟩,⟨Z1459,(R (R Z5562 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2410,Z6518,Z2410,Z2410⟩,⟨Z3530,Z7221,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,Z7424,(R u4 Z157 4)⟩,⟨Z967,Z5114,Z967,Z967⟩,⟨Z1773,Z5837,Z1773,Z1773⟩,⟨(R u53 Z2728 53),Z6782,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4237 u56 56) u120 120),Z7639,(R u68 Z361 68)⟩,⟨Z1125,Z5290,Z1125,Z1125⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R u121 Z2939 121),Z6933,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z644,(R (R (R Z4608 u56 56) u107 107) u120 120),Z644,Z644⟩,⟨Z1316,(R Z5445 u107 107),Z1316,Z1316⟩,⟨(R Z2214 u44 44),Z6334,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3351,Z7087,Z3351,Z3351⟩⟩,⟨⟨Z746,(R Z4972 u112 112),Z746,Z746⟩,⟨Z1505,Z5662,Z1505,Z1505⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6579 u95 95),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3575,Z7253,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7298 u95 95),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5035,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1551 u78 78),(R (R Z5718 u107 107) u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6658,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,Z7483,(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R (R Z5188 u56 56) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5962,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),Z6829,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4354 u56 56) u120 120),Z7693,(R u65 Z422 65)⟩,⟨(R Z1176 u95 95),Z5328,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2016,(R Z6198 u95 95),Z2016,Z2016⟩,⟨(R u121 Z3036 121),Z6978,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4672 u112 112),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1365,(R Z5489 u112 112),Z1365,Z1365⟩,⟨Z2346,Z6418,Z2346,Z2346⟩,⟨Z3422,(R Z7139 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,Z7343,(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,Z5068,Z901,Z901⟩,⟨(R u96 Z1649 96),(R (R Z5789 u107 107) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,Z6727,Z2623,Z2623⟩⟩,⟨⟨Z297,(R (R Z3959 u56 56) u120 120),(R Z7531 u95 95),Z297⟩,⟨(R u117 Z1064 117),Z5217,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z6022,Z1935,Z1935⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z506,(R (R Z4406 u56 56) u120 120),(R Z7738 u95 95),Z506⟩,⟨(R u96 Z1216 96),(R (R Z5369 u56 56) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2056 u56 56),Z6254,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨Z709,(R (R Z4716 u56 56) u120 120),Z709,Z709⟩,⟨(R (R Z1420 u32 32) u60 60),Z5526,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2382,Z6471,Z2382,Z2382⟩,⟨Z3472,Z7190,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3743,Z7379,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,Z5094,Z942,Z942⟩,⟨Z1724,(R Z5818 u112 112),Z1724,Z1724⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6755 u95 95),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z333,Z4157,(R Z7588 u95 95),Z333⟩,⟨Z1110,Z5257,Z1110,Z1110⟩,⟨Z1963,Z6079,Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z6908 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4525 u112 112),(R Z7794 u95 95),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6302,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7058,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z725,Z4937,Z725,Z725⟩,⟨Z1472,(R Z5570 u112 112),Z1472,Z1472⟩,⟨Z2414,Z6526,Z2414,Z2414⟩,⟨Z3540,(R Z7229 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3795,(R Z7435 u95 95),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),(R (R Z5144 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1787,Z1787⟩,⟨(R u53 Z2735 53),Z6789,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4250,Z7645,(R u68 Z371 68)⟩,⟨Z1129,(R Z5297 u112 112),Z1129,Z1129⟩,⟨Z1985,Z6142,Z1985,Z1985⟩,⟨(R u121 Z2943 121),Z6939,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4624 u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1325,Z5453,Z1325,Z1325⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨Z3357,(R Z7098 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R Z755 u95 95),Z4978,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1509,(R (R Z5683 u56 56) u120 120),Z1509,Z1509⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6589 u95 95),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3581,(R Z7258 u95 95),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7310,(R u65 Z22 65)⟩,⟨Z859,Z5042,Z859,Z859⟩,⟨Z1567,(R Z5725 u112 112),Z1567,Z1567⟩,⟨Z2581,Z6666,Z2581,Z2581⟩⟩,⟨⟨(R u14 Z248 14),Z3875,Z7502,(R u14 Z248 14)⟩,⟨Z1018,Z5194,Z1018,Z1018⟩,⟨(R u53 Z1885 53),Z5978,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z6839 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4368,(R Z7701 u95 95),(R u65 Z430 65)⟩,⟨(R Z1180 u95 95),(R (R Z5336 u56 56) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2023,Z6212,Z2023,Z2023⟩,⟨(R u124 Z3087 124),Z6986,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4679 u56 56) u120 120),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1387,Z5494,Z1387,Z1387⟩,⟨Z2351,Z6434,Z2351,Z2351⟩,⟨Z3428,Z7149,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3694,(R Z7353 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,Z5074,Z911,Z911⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5796 u107 107) u112 112),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2646,Z6734,Z2646,Z2646⟩⟩,⟨⟨Z304,(R Z4096 u112 112),Z7549,Z304⟩,⟨Z1076,Z5224,Z1076,Z1076⟩,⟨Z1943,Z6042,Z1943,Z1943⟩,⟨(R u53 Z2821 53),Z6888,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z518,Z4414,Z7763,Z518⟩,⟨Z1235,(R (R Z5383 u107 107) u112 112),Z1235,Z1235⟩,⟨(R (R Z2079 u100 100) u120 120),Z6262,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3204,Z7023,Z3204,Z3204⟩⟩,⟨⟨Z713,(R (R Z4720 u56 56) u120 120),Z713,Z713⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5536,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,⟨Z3489,Z7196,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3764,Z7393,(R u4 Z146 4)⟩,⟨Z948,Z5101,Z948,Z948⟩,⟨(R Z1738 u42 42),Z5823,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2707 124),Z6767,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4166,(R Z7599 u95 95),(R u4 Z340 4)⟩,⟨Z1116,Z5266,Z1116,Z1116⟩,⟨Z1968,Z6090,Z1968,Z1968⟩,⟨(R u57 Z2926 57),Z6914,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4546,Z7820,(R u14 Z609 14)⟩,⟨Z1300,Z5417,Z1300,Z1300⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6310,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3319,Z7065,Z3319,Z3319⟩⟩,⟨⟨Z732,Z4951,Z732,Z732⟩,⟨Z1481,Z5576,Z1481,Z1481⟩,⟨Z2418,Z6554,Z2418,Z2418⟩,⟨Z3547,(R Z7239 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z175,Z3806,Z7447,Z175⟩,⟨(R u4 Z982 4),(R (R (R Z5161 u56 56) u107 107) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5852 u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2739 117),Z6798,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4285 u112 112),Z7650,(R u68 Z378 68)⟩,⟨Z1140,(R (R Z5303 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2001,Z6158,Z2001,Z2001⟩,⟨(R u57 Z2953 57),Z6949,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4636 u56 56) u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1336 u122 122),Z5463,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2321,Z6362,Z2321,Z2321⟩,⟨Z3375,Z7114,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z759 14),(R Z5005 u112 112),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u14 Z1519 14),(R (R (R Z5689 u56 56) u112 112) u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2463,Z6602,Z2463,Z2463⟩,⟨Z3586,(R Z7263 u95 95),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7323 u95 95),(R u65 Z27 65)⟩,⟨Z885,(R (R Z5052 u56 56) u120 120),Z885,Z885⟩,⟨Z1571,(R (R (R Z5734 u56 56) u112 112) u120 120),Z1571,Z1571⟩,⟨Z2599,Z6702,Z2599,Z2599⟩⟩,⟨⟨Z270,Z3879,Z7509,Z270⟩,⟨(R u53 Z1036 53),(R (R Z5204 u56 56) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),(R Z5994 u95 95),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z6846,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4385 u107 107),Z7715,(R u14 Z446 14)⟩,⟨(R Z1203 u32 32),(R Z5354 u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2027,Z6224,Z2027,Z2027⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6995,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4693 u56 56) u120 120),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R Z1392 u95 95),Z5502,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u14 Z2358 14),Z6450,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3455,Z7173,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z7360,Z88⟩,⟨Z916,(R Z5081 u112 112),Z916,Z916⟩,⟨(R u1 Z1663 1),(R Z5806 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6740,Z2658,Z2658⟩⟩,⟨⟨Z317,(R (R Z4108 u56 56) u120 120),Z7574,Z317⟩,⟨Z1093,Z5229,Z1093,Z1093⟩,⟨Z1948,Z6054,Z1948,Z1948⟩,⟨(R u117 Z2845 117),Z6897,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4488 u112 112),(R Z7773 u95 95),(R (R Z543 u76 76) u107 107)⟩,⟨(R u121 Z1265 121),(R (R Z5393 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),Z6278,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3208 u128 128),Z7040,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z717,Z4920,Z717,Z717⟩,⟨(R u124 Z1435 124),(R Z5553 u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2406,Z6502,Z2406,Z2406⟩,⟨Z3501,(R Z7206 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,Z7408,(R u4 Z153 4)⟩,⟨Z958,Z5107,Z958,Z958⟩,⟨(R u106 Z1755 106),(R (R Z5828 u56 56) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2723 53),Z6773,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4182,Z7620,(R u4 Z347 4)⟩,⟨Z1121,(R Z5283 u107 107),Z1121,Z1121⟩,⟨Z1972,Z6106,Z1972,Z1972⟩,⟨(R u121 Z2935 121),(R Z6923 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z638,(R (R Z4596 u107 107) u112 112),Z638,Z638⟩,⟨Z1310,Z5425,Z1310,Z1310⟩,⟨Z2204,Z6318,Z2204,Z2204⟩,⟨Z3331,Z7076,Z3331,Z3331⟩⟩,⟨⟨Z738,(R Z4959 u112 112),Z738,Z738⟩,⟨(R Z1497 u95 95),Z5586,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2441,(R Z6570 u95 95),Z2441,Z2441⟩,⟨Z3566,(R Z7248 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3830,(R Z7454 u95 95),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R (R Z5168 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u107 107),(R (R Z5859 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2743 117),Z6808,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4310,(R Z7657 u95 95),(R u1 Z389 1)⟩,⟨Z1151,Z5312,Z1151,Z1151⟩,⟨Z2005,Z6174,Z2005,Z2005⟩,⟨(R u57 Z3011 57),(R Z6962 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4648,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1340 u122 122),(R (R (R Z5477 u56 56) u107 107) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2328,Z6374,Z2328,Z2328⟩,⟨Z3385,Z7124,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5022 u107 107) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 Z1530 96),Z5697,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u64 Z2470 64),Z6620,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3594,Z7279,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7295,(R u1 Z11 1)⟩,⟨Z833,Z5030,Z833,Z833⟩,⟨(R u96 Z1539 96),(R (R Z5704 u56 56) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6644,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,Z7471,(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),(R (R Z5179 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R (R Z5871 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z6823,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4342 u112 112),Z7675,(R u65 Z415 65)⟩,⟨Z1165,Z5322,Z1165,Z1165⟩,⟨Z2012,Z6190,Z2012,Z2012⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6973 u95 95),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4660 u56 56) u112 112) u120 120),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2342,Z6402,Z2342,Z2342⟩,⟨Z3415,Z7134,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,Z7337,(R u65 Z32 65)⟩,⟨Z895,(R Z5064 u107 107),Z895,Z895⟩,⟨(R u96 Z1643 96),(R (R Z5748 u56 56) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2610 u122 122),Z6721,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z7522 u95 95),(R Z280 u78 78)⟩,⟨(R u117 Z1058 117),(R Z5213 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z6016,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z6859,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,(R Z4394 u112 112),(R Z7734 u95 95),Z493⟩,⟨(R u96 Z1210 96),(R Z5364 u107 107),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2052,Z6242,Z2052,Z2052⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7003 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z706,Z4708,Z706,Z706⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z5523 u107 107),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R Z2369 u42 42),Z6466,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3467,Z7184,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R Z7367 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,Z5090,Z938,Z938⟩,⟨Z1706,(R (R (R Z5813 u56 56) u107 107) u120 120),Z1706,Z1706⟩,⟨Z2665,Z6750,Z2665,Z2665⟩⟩,⟨⟨Z329,Z4133,Z7582,Z329⟩,⟨Z1104,Z5252,Z1104,Z1104⟩,⟨Z1959,Z6075,Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z6905,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4510,(R Z7784 u95 95),(R u4 Z554 4)⟩,⟨(R u121 Z1276 121),(R Z5402 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3237,Z7050,Z3237,Z3237⟩⟩,⟨⟨Z722,(R (R Z4933 u56 56) u120 120),Z722,Z722⟩,⟨Z1469,Z5564,Z1469,Z1469⟩,⟨Z2411,Z6520,Z2411,Z2411⟩,⟨Z3531,Z7223,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7425 u95 95),(R u4 Z158 4)⟩,⟨Z968,(R (R Z5134 u56 56) u120 120),Z968,Z968⟩,⟨Z1777,(R (R (R Z5839 u56 56) u112 112) u120 120),Z1777,Z1777⟩,⟨(R u53 Z2729 53),Z6783,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4238 u56 56) u120 120),Z7640,(R u68 Z365 68)⟩,⟨Z1126,Z5291,Z1126,Z1126⟩,⟨Z1977,(R Z6134 u95 95),Z1977,Z1977⟩,⟨(R u121 Z2940 121),Z6934,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,(R Z4613 u107 107),Z645,Z645⟩,⟨Z1319,(R Z5447 u112 112),Z1319,Z1319⟩,⟨Z2215,Z6336,Z2215,Z2215⟩,⟨Z3352,Z7091,Z3352,Z3352⟩⟩,⟨⟨Z749,Z4973,Z749,Z749⟩,⟨(R u14 Z1506 14),(R (R (R Z5676 u56 56) u107 107) u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6580 u95 95),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3577,Z7254,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7301,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5038 u56 56) u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1564,(R (R (R Z5721 u56 56) u107 107) u120 120),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6661,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z225,Z3868,Z7489,Z225⟩,⟨(R u68 Z1013 68),(R (R Z5189 u56 56) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),Z5966,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2753,(R Z6830 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4355 u56 56) u120 120),Z7694,(R u65 Z424 65)⟩,⟨(R Z1177 u95 95),Z5329,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2018,Z6202,Z2018,Z2018⟩,⟨(R u121 Z3038 121),Z6979,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z667 14),Z4674,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1367,(R (R (R Z5490 u56 56) u112 112) u120 120),Z1367,Z1367⟩,⟨Z2347,Z6422,Z2347,Z2347⟩,⟨Z3424,(R Z7141 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3689,(R Z7344 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,(R (R Z5069 u56 56) u120 120),Z903,Z903⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R (R Z5792 u56 56) u107 107) u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2634,Z6728,Z2634,Z2634⟩⟩,⟨⟨Z301,Z4080,(R Z7533 u95 95),Z301⟩,⟨(R u117 Z1065 117),(R (R Z5218 u56 56) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6878,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z512,(R (R Z4407 u56 56) u120 120),(R Z7739 u95 95),Z512⟩,⟨(R u96 Z1219 96),Z5371,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,Z6256,Z2060,Z2060⟩,⟨(R u64 Z3171 64),Z7016,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z710,(R (R Z4717 u56 56) u120 120),Z710,Z710⟩,⟨(R u96 Z1421 96),(R (R Z5528 u56 56) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2391 106),Z6478,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3475,Z7191,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3756,Z7384,(R u4 Z143 4)⟩,⟨Z944,(R Z5095 u112 112),Z944,Z944⟩,⟨(R Z1734 u42 42),(R (R (R Z5819 u56 56) u112 112) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6760,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z334,Z4158,Z7591,Z334⟩,⟨Z1113,Z5260,Z1113,Z1113⟩,⟨Z1964,Z6080,Z1964,Z1964⟩,⟨(R u57 Z2920 57),Z6910,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,(R Z4528 u112 112),Z7805,Z599⟩,⟨Z1282,Z5411,Z1282,Z1282⟩,⟨(R u106 Z2167 106),Z6304,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3263 u95 95),(R Z7059 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z728,Z4938,Z728,Z728⟩,⟨Z1473,(R Z5571 u112 112),Z1473,Z1473⟩,⟨Z2415,Z6538,Z2415,Z2415⟩,⟨Z3543,Z7234,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3799,Z7440,(R u68 Z166 68)⟩,⟨(R u4 Z976 4),Z5147,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,(R Z5846 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2736 53),Z6790,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4252,Z7646,(R u68 Z372 68)⟩,⟨Z1134,Z5298,Z1134,Z1134⟩,⟨Z1986,Z6146,Z1986,Z1986⟩,⟨(R u121 Z2944 121),Z6940,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4632,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1326,(R Z5455 u107 107),Z1326,Z1326⟩,⟨Z2318,Z6350,Z2318,Z2318⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4998 u56 56) u120 120),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u14 Z1510 14),Z5685,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2456,(R Z6590 u95 95),Z2456,Z2456⟩,⟨Z3582,(R Z7259 u95 95),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7316,(R u65 Z23 65)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨Z1568,(R (R Z5728 u56 56) u120 120),Z1568,Z1568⟩,⟨Z2582,Z6690,Z2582,Z2582⟩⟩,⟨⟨Z251,Z3876,(R Z7503 u95 95),Z251⟩,⟨Z1023,Z5196,Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z5982,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z6842,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4373,(R Z7702 u95 95),(R u65 Z431 65)⟩,⟨(R Z1181 u95 95),Z5338,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2024,Z6218,Z2024,Z2024⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6989,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u14 Z671 14),Z4685,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1388 u95 95),(R (R Z5495 u56 56) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u14 Z2352 14),Z6436,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3430,Z7155,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,Z7356,(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,Z5076,Z913,Z913⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R (R (R Z5798 u56 56) u107 107) u112 112) u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2647,Z6737,Z2647,Z2647⟩⟩,⟨⟨Z306,(R (R Z4105 u56 56) u120 120),Z7554,Z306⟩,⟨Z1087,(R Z5226 u107 107),Z1087,Z1087⟩,⟨Z1945,Z6044,Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z6891,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z531,Z4417,Z7764,Z531⟩,⟨(R u57 Z1239 57),(R (R (R Z5386 u56 56) u107 107) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6266,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7024,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z714,Z4905,Z714,Z714⟩,⟨(R u124 Z1429 124),(R (R Z5538 u56 56) u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2403,Z6486,Z2403,Z2403⟩,⟨Z3491,Z7198,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3775,Z7401,(R u4 Z147 4)⟩,⟨Z950,Z5103,Z950,Z950⟩,⟨(R u106 Z1743 106),(R (R Z5824 u56 56) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6768,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4173 u56 56) u120 120),(R Z7601 u95 95),(R u4 Z341 4)⟩,⟨Z1117,(R Z5277 u107 107),Z1117,Z1117⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R u57 Z2927 57),Z6917,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z615,Z4548,Z7827,Z615⟩,⟨Z1302,Z5419,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6312,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩,⟨⟨Z733,Z4952,Z733,Z733⟩,⟨Z1490,(R (R Z5577 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2419,Z6556,Z2419,Z2419⟩,⟨Z3548,Z7242,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3808,Z7449,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R Z5164 u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1814 u100 100),(R (R Z5853 u56 56) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2740 117),Z6800,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4297 u56 56) u120 120),(R Z7653 u95 95),(R u68 Z379 68)⟩,⟨Z1141,Z5305,Z1141,Z1141⟩,⟨Z2002,Z6160,Z2002,Z2002⟩,⟨(R u57 Z2955 57),Z6953,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4641,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1337 u122 122),(R (R Z5474 u107 107) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2322,(R Z6365 u95 95),Z2322,Z2322⟩,⟨Z3378,Z7115,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z760 14),(R (R Z5008 u56 56) u120 120),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R u14 Z1520 14),(R Z5691 u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u64 Z2464 64),Z6606,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3589,Z7268,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7328,(R u65 Z28 65)⟩,⟨Z887,(R (R Z5053 u56 56) u120 120),Z887,Z887⟩,⟨Z1572,(R Z5736 u112 112),Z1572,Z1572⟩,⟨Z2602,Z6713,Z2602,Z2602⟩⟩,⟨⟨(R Z275 u78 78),Z3880,Z7512,(R Z275 u78 78)⟩,⟨(R u53 Z1038 53),Z5206,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R Z6848 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4386 u107 107),Z7720,(R u14 Z452 14)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5355,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2028,Z6226,Z2028,Z2028⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6997,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4694 u56 56) u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1393 u95 95),(R (R Z5504 u56 56) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2362,Z6454,Z2362,Z2362⟩,⟨Z3456,Z7175,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,(R Z7362 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R (R Z5084 u56 56) u120 120),Z917,Z917⟩,⟨(R u65 Z1689 65),(R (R (R Z5807 u56 56) u107 107) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨Z321,Z4122,Z7575,Z321⟩,⟨Z1098,(R (R Z5231 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1949,Z6058,Z1949,Z1949⟩,⟨(R u117 Z2846 117),Z6898,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4497 u56 56) u120 120),(R Z7776 u95 95),(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 Z1268 121),Z5395,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6280,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3211,Z7042,Z3211,Z3211⟩⟩,⟨⟨Z718,Z4921,Z718,Z718⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R (R Z5555 u56 56) u107 107) u120 120),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2407,Z6506,Z2407,Z2407⟩,⟨Z3503,Z7211,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,Z7412,(R u4 Z154 4)⟩,⟨Z961,(R Z5108 u112 112),Z961,Z961⟩,⟨(R Z1761 u100 100),Z5831,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u53 Z2724 53),Z6775,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4186,Z7627,(R u4 Z351 4)⟩,⟨Z1122,(R Z5284 u107 107),Z1122,Z1122⟩,⟨Z1973,Z6110,Z1973,Z1973⟩,⟨(R u121 Z2936 121),Z6928,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,(R (R (R Z4605 u56 56) u107 107) u120 120),Z639,Z639⟩,⟨Z1311,(R (R Z5427 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨Z3337,Z7078,Z3337,Z3337⟩⟩,⟨⟨Z740,(R (R Z4962 u56 56) u120 120),Z740,Z740⟩,⟨Z1498,(R Z5656 u112 112),Z1498,Z1498⟩,⟨Z2442,(R Z6574 u95 95),Z2442,Z2442⟩,⟨Z3568,Z7249,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3833,(R Z7455 u95 95),(R u65 Z206 65)⟩,⟨(R u4 Z990 4),Z5171,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5862,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z6809 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4314,Z7661,(R u1 Z392 1)⟩,⟨Z1153,Z5313,Z1153,Z1153⟩,⟨Z2008,Z6176,Z2008,Z2008⟩,⟨(R u57 Z3012 57),Z6965,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4649 u112 112),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1341,(R Z5479 u107 107),Z1341,Z1341⟩,⟨Z2330,Z6378,Z2330,Z2330⟩,⟨Z3386,Z7125,Z3386,Z3386⟩⟩,⟨⟨(R Z783 u32 32),(R Z5023 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1531,(R (R Z5698 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u64 Z2474 64),Z6622,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3595,Z7280,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7296,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5032 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1541 96),Z5707,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,Z7475,(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R (R Z5183 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z5954,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6825,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4344 u112 112),Z7682,(R u65 Z418 65)⟩,⟨Z1167,(R (R Z5323 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2013,Z6194,Z2013,Z2013⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6975,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4668 u112 112),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1363,Z5487,Z1363,Z1363⟩,⟨Z2344,Z6406,Z2344,Z2344⟩,⟨Z3417,Z7135,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,Z7339,(R u65 Z33 65)⟩,⟨Z897,Z5065,Z897,Z897⟩,⟨(R u96 Z1644 96),(R (R Z5749 u56 56) u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2611 u122 122),(R Z6722 u95 95),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z281,Z3885,Z7527,Z281⟩,⟨(R u117 Z1059 117),Z5214,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1919,Z6018,Z1919,Z1919⟩,⟨(R Z2805 u120 120),Z6860,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z499,(R Z4396 u112 112),(R Z7735 u95 95),Z499⟩,⟨Z1211,Z5365,Z1211,Z1211⟩,⟨(R Z2053 u56 56),Z6246,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7005 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z707,(R (R Z4713 u56 56) u120 120),Z707,Z707⟩,⟨(R Z1418 u60 60),Z5524,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u106 Z2379 106),Z6469,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3469,Z7185,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7373,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z5091,Z940,Z940⟩,⟨Z1712,(R Z5816 u107 107),Z1712,Z1712⟩,⟨Z2666,Z6751,Z2666,Z2666⟩⟩,⟨⟨Z330,Z4142,Z7584,Z330⟩,⟨Z1107,(R (R Z5254 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1961,Z6077,Z1961,Z1961⟩,⟨(R u57 Z2916 57),Z6906,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4520 u107 107),(R Z7791 u95 95),(R u4 Z557 4)⟩,⟨(R u121 Z1277 121),(R (R Z5404 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6298,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7053,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z723,Z4935,Z723,Z723⟩,⟨Z1470,Z5565,Z1470,Z1470⟩,⟨Z2412,Z6522,Z2412,Z2412⟩,⟨Z3533,Z7224,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,Z7428,(R u68 Z160 68)⟩,⟨Z969,Z5137,Z969,Z969⟩,⟨Z1779,(R Z5841 u112 112),Z1779,Z1779⟩,⟨(R u53 Z2731 53),(R Z6784 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4239 u56 56) u120 120),Z7641,(R u68 Z366 68)⟩,⟨Z1127,(R (R (R Z5294 u56 56) u112 112) u120 120),Z1127,Z1127⟩,⟨Z1982,Z6138,Z1982,Z1982⟩,⟨(R u121 Z2941 121),Z6935,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4618 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1320,(R (R Z5450 u56 56) u120 120),Z1320,Z1320⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨Z3353,Z7092,Z3353,Z3353⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4975 u56 56) u120 120),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1507,(R Z5679 u107 107),Z1507,Z1507⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6586 u95 95),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3578,Z7255,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7303,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5040 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1565,(R Z5723 u107 107),Z1565,Z1565⟩,⟨Z2560,Z6662,Z2560,Z2560⟩⟩,⟨⟨Z228,Z3873,Z7491,Z228⟩,⟨(R u68 Z1015 68),Z5192,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z5970,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6835,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4356 u56 56) u120 120),Z7695,(R u65 Z427 65)⟩,⟨Z1178,(R Z5331 u107 107),Z1178,Z1178⟩,⟨Z2021,Z6206,Z2021,Z2021⟩,⟨(R u121 Z3040 121),(R Z6983 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z668 14),Z4676,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1375,(R Z5492 u112 112),Z1375,Z1375⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨Z3425,(R Z7142 u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,Z7349,(R u4 (R u1 Z38 1) 4)⟩,⟨Z905,Z5072,Z905,Z905⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5794 u107 107),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2635,Z6732,Z2635,Z2635⟩⟩,⟨⟨Z302,Z4092,(R Z7535 u95 95),Z302⟩,⟨(R u117 Z1067 117),Z5220,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z6034,Z1939,Z1939⟩,⟨(R u53 Z2819 53),Z6884,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z514,(R (R Z4408 u56 56) u120 120),Z7745,Z514⟩,⟨(R u96 Z1222 96),Z5372,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6258 u95 95),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u64 Z3174 64),Z7018,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z711,(R (R Z4718 u56 56) u120 120),Z711,Z711⟩,⟨(R u124 Z1424 124),Z5531,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6480,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3485,Z7192,Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3759,Z7385,(R u4 Z144 4)⟩,⟨Z945,Z5097,Z945,Z945⟩,⟨Z1735,(R Z5821 u112 112),Z1735,Z1735⟩,⟨(R u124 Z2694 124),Z6761,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4162 u112 112),Z7593,(R u4 Z335 4)⟩,⟨Z1114,(R Z5261 u112 112),Z1114,Z1114⟩,⟨Z1965,Z6086,Z1965,Z1965⟩,⟨(R u57 Z2921 57),Z6911,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4538 u56 56) u120 120),Z7812,(R u14 Z602 14)⟩,⟨Z1288,(R (R Z5413 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u106 Z2169 106),Z6306,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u64 Z3267 64),Z7062,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z729,(R (R Z4948 u56 56) u120 120),Z729,Z729⟩,⟨Z1478,Z5572,Z1478,Z1478⟩,⟨Z2416,Z6546,Z2416,Z2416⟩,⟨Z3545,Z7235,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,Z7441,(R u68 Z169 68)⟩,⟨(R u4 Z978 4),(R Z5157 u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R (R (R Z5848 u56 56) u112 112) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6795,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4265,Z7648,(R u68 Z373 68)⟩,⟨Z1135,(R (R Z5299 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1995,Z6154,Z1995,Z1995⟩,⟨(R (R u121 Z2945 121) u122 122),Z6942,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4633 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1328,(R Z5457 u112 112),Z1328,Z1328⟩,⟨Z2319,Z6354,Z2319,Z2319⟩,⟨Z3372,(R Z7109 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R Z757 u95 95),(R Z5003 u107 107),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u14 Z1517 14),Z5686,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u64 Z2457 64),(R Z6592 u95 95),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3583,(R Z7261 u95 95),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7317,(R u65 Z24 65)⟩,⟨Z875,Z5046,Z875,Z875⟩,⟨Z1569,Z5730,Z1569,Z1569⟩,⟨Z2585,Z6692,Z2585,Z2585⟩⟩,⟨⟨Z258,Z3877,Z7506,Z258⟩,⟨(R u53 Z1027 53),(R Z5199 u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z5986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6844,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z4374,Z7708,Z436⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨Z2025,Z6220,Z2025,Z2025⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6992 u95 95),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u14 Z672 14),Z4690,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1389 u95 95),Z5498,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2356,Z6438,Z2356,Z2356⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,Z7358,(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z5079 u107 107),Z914,Z914⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5800 u107 107) u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2648,Z6738,Z2648,Z2648⟩⟩,⟨⟨Z315,(R (R Z4106 u56 56) u120 120),Z7567,Z315⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨Z1946,Z6046,Z1946,Z1946⟩,⟨(R u117 Z2843 117),(R Z6892 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4481,Z7766,(R Z540 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5389 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6270,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7031,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z715,(R (R Z4917 u56 56) u120 120),Z715,Z715⟩,⟨(R u96 Z1431 96),Z5541,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2404,Z6494,Z2404,Z2404⟩,⟨Z3498,Z7199,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3778,(R Z7402 u95 95),(R u4 Z151 4)⟩,⟨Z952,Z5104,Z952,Z952⟩,⟨Z1744,Z5826,Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z6769,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4174 u56 56) u120 120),(R Z7602 u95 95),(R u4 Z345 4)⟩,⟨Z1119,(R (R Z5278 u107 107) u112 112),Z1119,Z1119⟩,⟨Z1970,Z6094,Z1970,Z1970⟩,⟨(R u57 Z2928 57),Z6919,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z619,Z4552,Z7837,Z619⟩,⟨Z1305,Z5423,Z1305,Z1305⟩,⟨(R u106 Z2180 106),(R Z6314 u95 95),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3323,Z7072,Z3323,Z3323⟩⟩,⟨⟨Z735,Z4954,Z735,Z735⟩,⟨(R Z1495 u95 95),(R (R Z5582 u56 56) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2420,Z6558,Z2420,Z2420⟩,⟨Z3550,Z7244,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3809,Z7450,(R u1 Z180 1)⟩,⟨(R u4 Z986 4),(R Z5165 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5856,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2741 117),Z6802,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z384,(R (R Z4298 u56 56) u120 120),(R Z7654 u95 95),Z384⟩,⟨Z1143,(R (R Z5308 u56 56) u120 120),Z1143,Z1143⟩,⟨Z2003,Z6162,Z2003,Z2003⟩,⟨Z2999,Z6956,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z656 14),Z4644,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1338 u122 122),(R Z5475 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2323,(R Z6366 u95 95),Z2323,Z2323⟩,⟨Z3382,Z7118,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z762 14),Z5011,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u96 Z1527 96),(R Z5692 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u64 Z2468 64),Z6614,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3591,Z7269,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,Z7329,(R u65 Z29 65)⟩,⟨Z888,Z5058,Z888,Z888⟩,⟨Z1573,(R Z5737 u112 112),Z1573,Z1573⟩,⟨Z2605,Z6716,Z2605,Z2605⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z7513 u95 95),(R Z276 u78 78)⟩,⟨(R u53 Z1039 53),Z5207,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1911 117),Z6002,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R Z6850 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4389,Z7727,(R Z464 u42 42)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5356 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2029,Z6234,Z2029,Z2029⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6998,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4696 u56 56) u120 120),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1394,(R (R Z5505 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u14 Z2363 14),Z6456,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3458,Z7177,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R Z7363 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z924,Z5086,Z924,Z924⟩,⟨(R u65 Z1692 65),(R Z5809 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z6744,Z2660,Z2660⟩⟩,⟨⟨Z322,Z4125,Z7576,Z322⟩,⟨Z1100,Z5233,Z1100,Z1100⟩,⟨Z1950,(R Z6066 u95 95),Z1950,Z1950⟩,⟨(R u117 Z2847 117),Z6901,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4498 u56 56) u120 120),(R Z7778 u95 95),(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),Z5396,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6282,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u64 Z3218 64),Z7043,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z719,Z4923,Z719,Z719⟩,⟨Z1447,(R Z5558 u107 107),Z1447,Z1447⟩,⟨Z2408,Z6510,Z2408,Z2408⟩,⟨Z3505,Z7212,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R Z7414 u95 95),(R u4 Z155 4)⟩,⟨Z964,(R (R Z5111 u56 56) u120 120),Z964,Z964⟩,⟨Z1765,(R (R Z5833 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6776,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4197,Z7633,(R u4 Z352 4)⟩,⟨Z1123,(R Z5285 u112 112),Z1123,Z1123⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨(R u121 Z2937 121),Z6929,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z640,(R (R (R Z4606 u56 56) u107 107) u120 120),Z640,Z640⟩,⟨Z1313,Z5429,Z1313,Z1313⟩,⟨(R Z2210 u44 44),Z6326,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,Z7079,Z3339,Z3339⟩⟩,⟨⟨Z742,Z4964,Z742,Z742⟩,⟨(R Z1499 u95 95),(R (R Z5659 u56 56) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2443,(R Z6577 u95 95),Z2443,Z2443⟩,⟨Z3569,Z7250,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3835,(R Z7457 u95 95),(R u65 Z207 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5174 u56 56) u112 112) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R (R Z5864 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z6814,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4322,Z7664,(R u1 Z398 1)⟩,⟨Z1155,Z5315,Z1155,Z1155⟩,⟨Z2009,Z6178,Z2009,Z2009⟩,⟨(R u57 Z3013 57),Z6967,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4656 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1346,(R Z5480 u107 107),Z1346,Z1346⟩,⟨Z2332,Z6386,Z2332,Z2332⟩,⟨Z3390,(R Z7128 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u96 Z792 96),(R (R (R Z5025 u56 56) u107 107) u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1533,Z5700,Z1533,Z1533⟩,⟨(R Z2476 u44 44),Z6630,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3596,Z7287,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34452 ok34452)
