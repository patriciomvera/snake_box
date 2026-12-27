import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s31453 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3285391) (lf 882786895388737556) (lf 548869)) (node (lf 3825541157) (lf 1015852) (lf 8191291218610912624696) (lf 3825541157)) (node (lf 121510599237829) (lf 1117012562409111610) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919390896) (lf 1022421580024102948) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253521) (lf 14227767301) (lf 7010555464011580047382) (lf 1253521)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1117012562409111630) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 1022438075651555408) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 116553870163973) (lf 8560145018799807512602) (lf 12013707411)) (node (lf 56630151028807) (lf 136355548954736) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598382910851810972958756) (lf 9371981937213971415130) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195149) (lf 8560081960708442816524) (lf 3195149) (lf 3195149))) (node (node (lf 120956615032972) (lf 1080980466318344197) (lf 6789194542823244169252) (lf 120956615032972)) (node (lf 8707854109071898132676) (lf 100063880101942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007727) (lf 1130493676355878932) (lf 1007727) (lf 1007727)) (node (lf 3211591) (lf 6789140487533087719438) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3219847) (lf 8560081965106489327636) (lf 1335431)) (node (lf 1400875) (lf 981896874993221676) (lf 8560226106682844512324) (lf 1400875)) (node (lf 52232641372183) (lf 1144026463994495052) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 1022431475763118118) (lf 2007267) (lf 2007267))) (node (node (lf 10403045515) (lf 16107233392) (lf 7969849206241004863510) (lf 10403045515)) (node (lf 136901614297241) (lf 17046683706) (lf 136901614297241) (lf 136901614297241)) (node (lf 1567320846287667276) (lf 9150548947436481200212) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 136905641107641) (lf 6051171644292049518604) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14295441557) (lf 954875280248963148) (lf 828753594659684384) (lf 14295441557)) (node (lf 5436416069) (lf 136347495383092) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 9372026979807314968678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 5682263785514463297550) (lf 3211553) (lf 3211553))) (node (node (lf 6375858203) (lf 1080981565829988357) (lf 8117423166527531106340) (lf 6375858203)) (node (lf 62127843434573) (lf 9371900852629469298742) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859787) (lf 1022408384944848918) (lf 1859787) (lf 1859787)) (node (lf 3424597) (lf 8560081961807954444302) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 3244417) (lf 8560262109091584475156) (lf 1613957)) (node (lf 1466419) (lf 1144031961552699436) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 981896877275037772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 1044959919931719728) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 125351036878853) (lf 8560262110191096102934) (lf 1171471)) (node (lf 17047216310) (lf 16643981390) (lf 17047216310) (lf 17047216310)) (node (lf 8523604059) (lf 9371981933915436531796) (lf 8523604059) (lf 8523604059)) (node (lf 8389501021) (lf 6789077436038792790028) (lf 8389501021) (lf 8389501021))) (node (node (lf 5972893719) (lf 1144026464598868044) (lf 990893079265738784) (lf 5972893719)) (node (lf 1663051) (lf 981901273039798324) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1022418279878557708) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 7010438366023221690382) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 1080989262411497477) (lf 7231952435987167510576) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 1080963974449463350) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 137999044313114) (lf 16175177957) (lf 16175177957)) (node (lf 3391835) (lf 8191237152325639897102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204817) (lf 8321859589) (lf 828744798566613014) (lf 204817)) (node (lf 34638441930775) (lf 13690830900) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 1144026463994871884) (lf 16711885015) (lf 16711885015)) (node (lf 8121147479) (lf 1022435875420307518) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 7674584209669826576410) (lf 5436219409)) (node (lf 46734412161093) (lf 139652339056726) (lf 46734412161093) (lf 46734412161093)) (node (lf 14899970264) (lf 9371972927815693402198) (lf 14899970264) (lf 14899970264)) (node (lf 211114689265784) (lf 882782497342226444) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 6107127819) (lf 136348368306254) (lf 972886377069330464) (lf 6107127819)) (node (lf 44535388872717) (lf 1080989262411497524) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1022408384407977998) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277113) (lf 7969687072256372719630) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120682653817520134) (lf 136348502556792) (lf 8191345257408394657840) (lf 88859811120682653817520134)) (node (lf 51132995625029) (lf 131948912164922) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584210993) (lf 124806381305888) (lf 7584210993) (lf 7584210993)) (node (lf 3539301) (lf 7010438369321756573716) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 990873288056242196) (lf 155659)) (node (lf 7046897705) (lf 100060793061420) (lf 8560280143281303289912) (lf 7046897705)) (node (lf 119311307415701) (lf 125352647884858) (lf 119311307415701) (lf 119311307415701)) (node (lf 958547) (lf 1022431475628900388) (lf 958547) (lf 958547))) (node (node (lf 1646745) (lf 14362402902) (lf 8117360108436166410262) (lf 1646745)) (node (lf 9076653868811560468630) (lf 12214829110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1117018059967332430) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131097) (lf 1022438076188426328) (lf 8121131097) (lf 8121131097))) (node (node (lf 14161207443) (lf 131950455947322) (lf 8560262112390119358490) (lf 14161207443)) (node (lf 98530627489893313900199942) (lf 139654620758136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644037) (lf 9372063002007264231514) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 8117396131735627300876) (lf 3326221) (lf 3326221))) (node (node (lf 6375612443) (lf 1117009263874179079) (lf 8117360116132747804708) (lf 6375612443)) (node (lf 8707854107422429315212) (lf 8043699250522946633782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 1022421578950361108) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 7969732108252646506510) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 3441021) (lf 8117396136133673811988) (lf 1597579)) (node (lf 24741897609229) (lf 8322138156) (lf 8117504250012521594950) (lf 24741897609229)) (node (lf 103367511432038389123694614) (lf 8855392030659290234956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 1022439172344627238) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 1015813) (lf 7305793441184017317910) (lf 13624369291)) (node (lf 34638576115755) (lf 119860458373196) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510733455565) (lf 8486484175180238897236) (lf 121510733455565) (lf 121510733455565)) (node (lf 1121531563521802424) (lf 7305550241306580729868) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546404981246148614) (lf 1026932874287022156) (lf 936839987327189024) (lf 84023517546404981246148614)) (node (lf 7047094345) (lf 963882476215304244) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 1117024657305698416) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326241) (lf 6789068429939049660430) (lf 3326241) (lf 3326241))) (node (node (lf 6375858191) (lf 1144031962157006934) (lf 7674737337554715590692) (lf 6375858191)) (node (lf 101553901283135817486237712) (lf 8412697182392592056374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224444023323630321834) (lf 1130504671606538262) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408215) (lf 8117396132835138928654) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 1105925) (lf 6493947550754970746902) (lf 319495)) (node (lf 3959873587) (lf 1144034160575987756) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 9150611993433217990732) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 1022425979412856888) (lf 8389566549) (lf 8389566549))) (node (node (lf 9664848006) (lf 139646432870405) (lf 792718200034033690) (lf 9664848006)) (node (lf 1515697) (lf 119860995244116) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1117009264142909524) (lf 8523604047) (lf 8523604047)) (node (lf 69826975227999) (lf 7674521151578461880332) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3825475609) (lf 117656670355534) (lf 936853181466918944) (lf 3825475609)) (node (lf 6107521091) (lf 1117009263874179124) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642313) (lf 1022435872064864268) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 7969669057857863204878) (lf 3309873) (lf 3309873))) (node (node (lf 88255274378863047984037892) (lf 1144039658604183652) (lf 8191183127821809025072) (lf 88255274378863047984037892)) (node (lf 5839151123) (lf 112155421147194) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 1022418280818081818) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 8560181040999756775438) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598041) (lf 1089588) (lf 936831191234117654) (lf 598041)) (node (lf 65425170161703) (lf 14630469684) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1117009263874179150) (lf 16711885013) (lf 16711885013)) (node (lf 8523800631) (lf 1022425980218163268) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 8191147086930162090010) (lf 11879456909)) (node (lf 97926681079912863791333380) (lf 136354072559706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 9372026971011221946454) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 999876089398689804) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 139647037456462) (lf 990906273405468704) (lf 14698111123)) (node (lf 59929625468941) (lf 1117019159478976564) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803273) (lf 1130504671069667342) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440955) (lf 747675606019473422) (lf 3440955) (lf 3440955))) (node (node (lf 127005875298467) (lf 139646433460231) (lf 7969849224932702535736) (lf 127005875298467)) (node (lf 48933972254741) (lf 963886874261880890) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 124807723647008) (lf 7583965233) (lf 7583965233)) (node (lf 3457383) (lf 8191029990041315360788) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3506547) (lf 7305649324896429572116) (lf 548899)) (node (lf 15637749927) (lf 1116992771199516716) (lf 8191246185913173721150) (lf 15637749927)) (node (lf 8117540287063797563540) (lf 136347764326458) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974931) (lf 1044959919126413348) (lf 974931) (lf 974931))) (node (node (lf 1006739467) (lf 15301640197) (lf 7674674279463350894614) (lf 1006739467)) (node (lf 11511025036863824265240) (lf 14227767354) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 126452159529038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8121032761) (lf 999920070199853148) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 9060712506) (lf 828752495148040224) (lf 1220629)) (node (lf 8486466154191170060422) (lf 981884780365135924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 1035953266943115364) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227925) (lf 7674737324360576057356) (lf 3227925) (lf 3227925))) (node (node (lf 4228128783) (lf 1144030862041055237) (lf 7305739405685070168100) (lf 4228128783)) (node (lf 61029271347279) (lf 918834387863830582) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941731) (lf 1022431474555158548) (lf 1941731) (lf 1941731)) (node (lf 3490127) (lf 7010510423617259749390) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 8117423157731438084116) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1080980466318344236) (lf 8560280156475442823248) (lf 1450033)) (node (lf 135804653084887) (lf 8043744298613848326220) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 1022424879364341808) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 17046683653) (lf 7674737329858134196246) (lf 9887652990688889487364)) (node (lf 11585104749883086422042) (lf 136353133035596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810645) (lf 9371927890719907987540) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 666609712812425228) (lf 2056315) (lf 2056315))) (node (node (lf 963853893275631750) (lf 1080976069815566412) (lf 990888681219162144) (lf 963853893275631750)) (node (lf 14564270279) (lf 112158508154932) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 124808529403984) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 8117234003248553295886) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 1035947770123173978) (lf 8560280132286187012132) (lf 2617548835)) (node (lf 14027432137) (lf 981884782647132214) (lf 14027432137) (lf 14027432137)) (node (lf 7584194637) (lf 1022425977131155478) (lf 7584194637) (lf 7584194637)) (node (lf 3539287) (lf 7305766415188206534670) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1368199) (lf 112159112134700) (lf 7305604289999667413014) (lf 1368199)) (node (lf 29140480991253) (lf 1144040757645852716) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691760790363645214744) (lf 9150621000632472748108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852433461) (lf 1022435875017654328) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731791) (lf 918834388602028086) (lf 891797393312579610) (lf 2214731791)) (node (lf 13624713411) (lf 136353669906516) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 8486484176279750525014) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443678942) (lf 8559964867118130970636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393367) (lf 125351037091845) (lf 1044939574134423584) (lf 12416393367)) (node (lf 13758980235) (lf 1117010363385823284) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1022398488803180558) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 693632410088325134) (lf 3473717) (lf 3473717))) (node (node (lf 1026913085091496068) (lf 126452763689062) (lf 8191237171017337569328) (lf 1026913085091496068)) (node (lf 14698586323) (lf 1026932871938015290) (lf 14698586323) (lf 14698586323)) (node (lf 8523735143) (lf 1022425977399590938) (lf 8523735143) (lf 8523735143)) (node (lf 3342685) (lf 8560262105793049591822) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1187975) (lf 1089594) (lf 1044917583901622294) (lf 1187975)) (node (lf 105015777091735) (lf 16643981364) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 1035945568885194830) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 1022439174357893188) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 1116992772206690358) (lf 7674674281662374150170) (lf 1204243)) (node (lf 125908377247941) (lf 131956697071716) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 8486529214475047567450) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 7969732107153134878732) (lf 3514795) (lf 3514795))) (node (node (lf 1269909) (lf 981901275925528660) (lf 999917870841004064) (lf 1269909)) (node (lf 100344827939109294114947084) (lf 1144046255204073524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 1022435872199081998) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 882783596853854222) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999046) (lf 13690830892) (lf 7674728341350577111096) (lf 1035927981128999046)) (node (lf 102762974708232082422267924) (lf 116556554731578) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 124809334456352) (lf 132507191877809) (lf 132507191877809)) (node (lf 3309929) (lf 7305604288900155785236) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 7674638249566820237332) (lf 1335429)) (node (lf 12416589993) (lf 136347495383084) (lf 8560262132181328658494) (lf 12416589993)) (node (lf 9003002018649834291348) (lf 981896874993238092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 15436128358) (lf 8560117995003019984918) (lf 9597722763)) (node (lf 12416639145) (lf 15435874362) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605909) (lf 1144050653250650190) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775456473) (lf 1044959923018727518) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980840614172431630340) (lf 112159112151116) (lf 936838887815544864) (lf 83418980840614172431630340)) (node (lf 4899528773) (lf 116553870164020) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 1117018060235931748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162391) (lf 8560262104693537964044) (lf 3162391) (lf 3162391))) (node (node (lf 4228079639) (lf 981902375571374166) (lf 7231979450987862016036) (lf 4228079639)) (node (lf 100949364644900102929465358) (lf 1116992771199713334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 1044959918052671508) (lf 1958115) (lf 1958115)) (node (lf 3260753) (lf 7305703364793423233038) (lf 3260753) (lf 3260753)))) (node (node (node (lf 565253) (lf 3473791) (lf 7674737328758622568468) (lf 565253)) (node (lf 11216124826914660876304) (lf 981902372551442476) (lf 8560289170271767347292) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 8412697194487219961932) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1022435874480783408) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270329483268) (lf 116553870114821) (lf 8117504223624242528278) (lf 9887797121270329483268)) (node (lf 69823216705591) (lf 14362001486) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1026937271595335764) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 7305577262904345001996) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 112159246745676) (lf 882806686598234144) (lf 1253401)) (node (lf 15638012101) (lf 131948912164916) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 1022401787203895308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 6051207674188580175886) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 119855693922394) (lf 7969822193439333613606) (lf 11476967587)) (node (lf 16174948553) (lf 9371972910223507357750) (lf 16174948553) (lf 16174948553)) (node (lf 7315693613) (lf 1022438071759241238) (lf 7315693613) (lf 7315693613)) (node (lf 3277145) (lf 8191210130727875624974) (lf 3277145) (lf 3277145)))) (node (node (node (lf 139269) (lf 119855827861548) (lf 8191048005539336503318) (lf 139269)) (node (lf 93091568007182266614972436) (lf 1144050653250650156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384981) (lf 1080976069077368908) (lf 14564384981) (lf 14564384981)) (node (lf 136355885383892) (lf 1130525564609478712) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 3288473613) (lf 954863185486839862) (lf 999883785980084250) (lf 3288473613)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967054545) (lf 9371927891819419615318) (lf 14967054545) (lf 14967054545)) (node (lf 8523849849) (lf 747674506507845644) (lf 8523849849) (lf 8523849849))) (node (node (lf 14564139161) (lf 126452897726542) (lf 990899676335603744) (lf 14564139161)) (node (lf 1679437) (lf 1117012562409111604) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1130488178395004942) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 7010456380421731205134) (lf 3506487) (lf 3506487))) (node (node (lf 1368103) (lf 131950456045680) (lf 8117504237917893689392) (lf 1368103)) (node (lf 14698569923) (lf 1144026463994478650) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 1130525562596212762) (lf 17114734831) (lf 17114734831)) (node (lf 3391845) (lf 5682272796012252938260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1187973) (lf 13691314252) (lf 8117306065240637866006) (lf 1187973)) (node (lf 105015642841239) (lf 112162400469046) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 1144031961552699470) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 1022438074980466758) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570207763) (lf 1144014369970962486) (lf 7305766421785276301338) (lf 5570207763)) (node (lf 8412670172895966150788) (lf 131956831289446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 9371972930014716657754) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 7231916387398939181068) (lf 3260681) (lf 3260681))) (node (node (lf 1810587) (lf 1026937272199315540) (lf 1044957166320730144) (lf 1810587)) (node (lf 121510062301381) (lf 100060793094198) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 1022399588717477908) (lf 893027) (lf 893027)) (node (lf 3260741) (lf 990869989521358862) (lf 3260741) (lf 3260741))) (node (node (lf 3288670247) (lf 15301640236) (lf 7674737348549831868472) (lf 3288670247)) (node (lf 119311307530437) (lf 117656066375738) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 127558583386144) (lf 132506789224625) (lf 132506789224625)) (node (lf 3441003) (lf 747678904554356756) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 891794094777696276) (lf 90119)) (node (lf 7046766629) (lf 17046683692) (lf 8117540271112959230008) (lf 7046766629)) (node (lf 134705007239381) (lf 119855089664058) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367650955440) (lf 1130507971080994852) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1384593) (lf 14228168788) (lf 7305703369191469744150) (lf 1384593)) (node (lf 9076653869361651925142) (lf 125356540198966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 119855089664078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577650871) (lf 1022439175163199568) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 116557158711354) (lf 7969885237237047148570) (lf 14161191059)) (node (lf 56630687899719) (lf 16107143280) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 1080983765658763354) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 7231952416195958210572) (lf 3244301) (lf 3244301))) (node (node (lf 2214813719) (lf 1080980467727859796) (lf 7231916400593078714404) (lf 2214813719)) (node (lf 8117504253868195217548) (lf 918834384776822838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 1022408384810631188) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 7010501416418004992014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 3375485) (lf 7010591491709087449108) (lf 1597575)) (node (lf 3959791659) (lf 1035940071326973996) (lf 8117540277710028996676) (lf 3959791659)) (node (lf 103367511432038939215151174) (lf 7896161338824648720460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 1130517866820010022) (lf 2007251) (lf 2007251))) (node (node (lf 11476787339) (lf 16643981317) (lf 8117423158830949711894) (lf 11476787339)) (node (lf 16711622825) (lf 13690847308) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 963886876812034132) (lf 14832853205) (lf 14832853205)) (node (lf 136904835801273) (lf 6493893502061884063756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954846693886673028) (lf 963882479503720524) (lf 855775192826560544) (lf 954846693886673028)) (node (lf 5973286981) (lf 8321974324) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 1117019159747559526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 666610812324053006) (lf 3244321) (lf 3244321))) (node (node (lf 4228046863) (lf 1080981567373705302) (lf 8560145024297365651492) (lf 4228046863)) (node (lf 62127843418185) (lf 8043744286519220420662) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859755) (lf 1130494776001740822) (lf 1859755) (lf 1859755)) (node (lf 3473749) (lf 7010591488410552565774) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 3277185) (lf 8560280123490093989908) (lf 1105927)) (node (lf 3691421747) (lf 1080983764853276716) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 9371927886321861476428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131093) (lf 1022421581366280248) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301739535) (lf 125353251864628) (lf 8191345243114743496726) (lf 5301739535)) (node (lf 1564857) (lf 1015886) (lf 1564857) (lf 1564857)) (node (lf 69825364418639) (lf 9150666041026793046100) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347548) (lf 7010438364923710062604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 116557158711374) (lf 999900278654697504) (lf 2214797333)) (node (lf 5302231115) (lf 1026937269984591924) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 1022424876948422668) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522861) (lf 7231799294908138962958) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 1080989263955099748) (lf 7305739412282139934768) (lf 1351717)) (node (lf 6107603027) (lf 9372026953419035902006) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 1022407285701640218) (lf 16175177933) (lf 16175177933)) (node (lf 3440987) (lf 8560172033800502018062) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335889) (lf 8926494764) (lf 855766396733489174) (lf 335889)) (node (lf 65425170178103) (lf 639028) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564384921) (lf 963886874261880910) (lf 14564384921) (lf 14564384921)) (node (lf 8121147447) (lf 1130524465500487742) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 1026920777309929477) (lf 8191093043734633545754) (lf 9731956877)) (node (lf 55531042054213) (lf 125358956118106) (lf 55531042054213) (lf 55531042054213)) (node (lf 14899970256) (lf 8855473100950141190230) (lf 14899970256) (lf 14899970256)) (node (lf 211114689265776) (lf 936825693675978764) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 6107389979) (lf 136348502523982) (lf 999907975236206624) (lf 6107389979)) (node (lf 59929625501773) (lf 1117018059967332404) (lf 59929625501773) (lf 59929625501773)) (node (lf 132506789388457) (lf 1130494775464869902) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309881) (lf 8117261024846317568014) (lf 3309881) (lf 3309881))) (node (node (lf 10847144912192706764806) (lf 1144050653720461432) (lf 8560280138883256778800) (lf 10847144912192706764806)) (node (lf 51132995624981) (lf 136347495546938) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584161873) (lf 124806918242336) (lf 7584161873) (lf 7584161873)) (node (lf 3359079) (lf 7674521155976508391444) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 999880487445200916) (lf 548875)) (node (lf 11342766245) (lf 963870381587218476) (lf 8560289150480558047288) (lf 11342766245)) (node (lf 134704738771093) (lf 1144039658134208570) (lf 134704738771093) (lf 134704738771093)) (node (lf 958515) (lf 1022435873675477028) (lf 958515) (lf 958515))) (node (node (lf 1646761) (lf 14630469637) (lf 8191147084731138834454) (lf 1646761)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 125352647884878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131065) (lf 999917871176597592) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 136347495383045) (lf 8191345245313766752282) (lf 12013756563)) (node (lf 98531217821732469624815622) (lf 17046683772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 1144034160576266330) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 8191183108030599725068) (lf 3162383) (lf 3162383))) (node (node (lf 2214780943) (lf 1117009264881107028) (lf 8560081973902582349860) (lf 2214780943)) (node (lf 8707854109071898083468) (lf 8486421108292781178934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 1130507970007253012) (lf 614443) (lf 614443)) (node (lf 3408207) (lf 8191093037137563779086) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 3473789) (lf 8560117993903508357140) (lf 1335443)) (node (lf 26941055082509) (lf 139646433083436) (lf 8117540278809540624454) (lf 26941055082509)) (node (lf 122610110882003) (lf 9150539935839179931724) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 7453250302387237781643) (lf 1089660) (lf 7674728322658879438870) (lf 7453250302387237781643)) (node (lf 11585104751532957909034) (lf 125358016593996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853205) (lf 8855419056655101018196) (lf 14832853205) (lf 14832853205)) (node (lf 9187586568371679461560) (lf 7674485122781442850828) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 118209782161559) (lf 1035940073407561804) (lf 828759092217905184) (lf 118209782161559)) (node (lf 7047159881) (lf 981896874993221684) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 1144046255204171888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359011) (lf 7010429358823966933006) (lf 3359011) (lf 3359011))) (node (node (lf 10551960982613844508694) (lf 1026940568519524357) (lf 8117459195324550135844) (lf 10551960982613844508694)) (node (lf 12396716465226540220432) (lf 8486484158687564480566) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941613) (lf 1022421579084578838) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 8191183109130111352846) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 116557292929029) (lf 6789095455934860443670) (lf 581639)) (node (lf 12282388643) (lf 1080989262411497516) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 1026932873548824652) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 1130512370469748792) (lf 8389566517) (lf 8389566517))) (node (node (lf 9597698182) (lf 139646903238708) (lf 828746997589868570) (lf 9597698182)) (node (lf 12752191664) (lf 125358553464916) (lf 12752191664) (lf 12752191664)) (node (lf 14967070935) (lf 9372062998708729348180) (lf 14967070935) (lf 14967070935)) (node (lf 115457101795695841518534718) (lf 7969669056758351577100) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972959257) (lf 117656804573262) (lf 972881979022753824) (lf 5972959257)) (node (lf 6107521035) (lf 116556554731572) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642281) (lf 1022438071088152588) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 8117243010447808053262) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 1144039658738401380) (lf 8560118009296671146032) (lf 88255274414891845003001860)) (node (lf 6107586627) (lf 954875276826345530) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 1022421579353014298) (lf 7584211047) (lf 7584211047)) (node (lf 3195229) (lf 8117504219226196017166) (lf 3195229) (lf 3195229)))) (node (node (node (lf 598057) (lf 12214255621) (lf 972859988789952534) (lf 598057)) (node (lf 93696104730989123407855654) (lf 15301640244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 116556554731598) (lf 14564368537) (lf 14564368537)) (node (lf 7986798679) (lf 1022431477776384068) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 1080963973643681797) (lf 8560081968405024210970) (lf 14026940557)) (node (lf 125908377182403) (lf 14630748250) (lf 125908377182403) (lf 125908377182403)) (node (lf 827491) (lf 1117010363654537302) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 7010501415318493364236) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 963886874261880837) (lf 999913472794427424) (lf 14698111115)) (node (lf 100344827939109294114947140) (lf 1144040757645852724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 1022424877082640398) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473723) (lf 792711602964267022) (lf 3473723) (lf 3473723))) (node (node (lf 819747502366670982) (lf 426028) (lf 8117423177522647384120) (lf 819747502366670982)) (node (lf 51132995510293) (lf 981901273039798330) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225344864161882050265136) (lf 124807857881120) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3506535) (lf 693635708623208468) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 8117306064141126238228) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 100063880069164) (lf 8191291221909447508030) (lf 11879653541)) (node (lf 9003002018649834406036) (lf 1144050653250650170) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899))) (node (node (lf 1812045835) (lf 15301910628) (lf 7969822184643240591382) (lf 1812045835)) (node (lf 94300641405253634983526424) (lf 14362001466) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 1144040757645852750) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8120901689) (lf 1022439175968505948) (lf 8120901689) (lf 8120901689))) (node (node (lf 46732801155093) (lf 139646432919557) (lf 855774093314916384) (lf 46732801155093)) (node (lf 1035945575462789254) (lf 1144014369366392884) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003074085041039229092) (lf 9371981942711529554020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277077) (lf 8117459182130410602508) (lf 3277077) (lf 3277077))) (node (node (lf 6375612431) (lf 1144030862511161428) (lf 7674674287159932289060) (lf 6375612431)) (node (lf 52232238784527) (lf 9371864823832450269238) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056429) (lf 1022435872601735188) (lf 2056429) (lf 2056429)) (node (lf 3178833) (lf 7305658328797149446158) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106501) (lf 3383707) (lf 8560145015501272629268) (lf 106501)) (node (lf 1369121227708629008) (lf 1117009263874179116) (lf 8560289163674697580624) (lf 1369121227708629008)) (node (lf 122610110881943) (lf 8486466156383682871372) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 1022425978875985968) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 17046741118) (lf 8117459187627968741398) (lf 9887797105876965343236)) (node (lf 94905178124557991190806554) (lf 13691224140) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810637) (lf 8486529211176512684116) (lf 1810637) (lf 1810637)) (node (lf 1024123) (lf 6051198665889813790732) (lf 1024123) (lf 1024123))) (node (node (lf 7896026202252887867526) (lf 1117004866700378188) (lf 999895880608120864) (lf 7896026202252887867526)) (node (lf 15638012103) (lf 1144026463994478644) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1022395190134030348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326245) (lf 8191020979543525720078) (lf 3326245) (lf 3326245))) (node (node (lf 2885984291) (lf 1080983764853276679) (lf 6789194543922755797030) (lf 2885984291)) (node (lf 16174948557) (lf 9371927874227233570870) (lf 16174948557) (lf 16174948557)) (node (lf 7584194605) (lf 1130512368188047382) (lf 7584194605) (lf 7584194605)) (node (lf 3178841) (lf 7674701296663068655630) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 9060335660) (lf 7674539171474529533974) (lf 1630343)) (node (lf 31339638464533) (lf 131949717749804) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048106303450790821912) (lf 1035940072803582028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712114405) (lf 1022438074040942648) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473615) (lf 100060793061381) (lf 936833390257373210) (lf 3288473615)) (node (lf 14161584323) (lf 14228095060) (lf 14161584323) (lf 14161584323)) (node (lf 139652943790294) (lf 8855419057754612645974) (lf 139652943790294) (lf 139652943790294)) (node (lf 1148555360443678910) (lf 7674539165976971395084) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14563877015) (lf 125353251864654) (lf 891820483057057824) (lf 14563877015)) (node (lf 14698504387) (lf 117656066375732) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404901) (lf 1022399588314824718) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522869) (lf 6125012664882062114830) (lf 3522869) (lf 3522869))) (node (node (lf 1026913085091496068) (lf 126452897906790) (lf 8560172052492199690288) (lf 1026913085091496068)) (node (lf 14698602707) (lf 1080976068271767610) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 1022431474957811738) (lf 7449927759) (lf 7449927759)) (node (lf 3318163) (lf 8191345238716696985614) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 1105978) (lf 6789140491931134230550) (lf 1253511)) (node (lf 101717107859607) (lf 1015860) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 1080981565829988430) (lf 16711884953) (lf 16711884953)) (node (lf 16712130791) (lf 1044959921273897028) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 100064484622390) (lf 7969822186842263846938) (lf 1543675923)) (node (lf 7822338331541218279556) (lf 136354743648356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 8855464095949909688410) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 8191093036038052151308) (lf 3383707) (lf 3383707))) (node (node (lf 14832328853) (lf 981901273039798279) (lf 1044953867785797664) (lf 14832328853)) (node (lf 100344827939107644646129676) (lf 1144050653250650164) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 1022439170734014478) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 891790796242812942) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 14227767340) (lf 7969876246530466807864) (lf 1035927981061849222)) (node (lf 102762974726246480931749908) (lf 1144030862041055290) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 138003473989664) (lf 132507057856721) (lf 132507057856721)) (node (lf 3342697) (lf 7674539170375017906196) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 7969786154746709934100) (lf 1597573)) (node (lf 15637815465) (lf 8321974316) (lf 7674737355146901635140) (lf 15637815465)) (node (lf 1761367) (lf 1080976068271784012) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1022424878693253158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403029131) (lf 15436144742) (lf 7231979443291280621590) (lf 10403029131)) (node (lf 12416639129) (lf 16107044922) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605901) (lf 139646433460302) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775325369) (lf 5534662810227242549260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981059645083369476) (lf 112159246368844) (lf 972867685371379744) (lf 10182981059645083369476)) (node (lf 5436416071) (lf 117653516009524) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 9372063007504822370404) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8560280119092047478796) (lf 3490079) (lf 3490079))) (node (node (lf 6375563287) (lf 1026938369496236037) (lf 7305766427282834440228) (lf 6375563287)) (node (lf 100949364644899552838074382) (lf 1144014369366589494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056431) (lf 1022401787874983958) (lf 2056431) (lf 2056431)) (node (lf 3342673) (lf 7674638246268285353998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155205) (lf 3506559) (lf 8117459186528457113620) (lf 1155205)) (node (lf 16174686377) (lf 1035945568885194796) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 8486484170782192386124) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 1022438073504071728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758472331) (lf 116557158711348) (lf 8191291199919214952470) (lf 13758472331)) (node (lf 8523341883) (lf 14630469710) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 8855473099850629562452) (lf 6376087639) (lf 6376087639)) (node (lf 2089211) (lf 8191020978444014092300) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 1144026463994478597) (lf 891813885987192864) (lf 1677910037)) (node (lf 14564335817) (lf 8322138164) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 124803965255692) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 6124994650483552600078) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 119855828140122) (lf 8560118003799113007142) (lf 12013838499)) (node (lf 16174948497) (lf 8855473083357955145782) (lf 16174948497) (lf 16174948497)) (node (lf 8389501005) (lf 1130525562327777302) (lf 8389501005) (lf 8389501005)) (node (lf 3293529) (lf 8560145012202737745934) (lf 3293529) (lf 3293529)))) (node (node (node (lf 204805) (lf 126452897726508) (lf 8559982887014198624278) (lf 204805)) (node (lf 11363716796102272647188) (lf 139646433460268) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762043093) (lf 9372026965513663807564) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023543) (lf 1044959920468590648) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 1044919782924877850) (lf 5435957261)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 14832836817) (lf 8486529212276024311894) (lf 14832836817) (lf 14832836817)) (node (lf 8523849841) (lf 792710503452639244) (lf 8523849841) (lf 8523849841))) (node (node (lf 972878684850667668) (lf 131950321729614) (lf 999906875724562464) (lf 972878684850667668)) (node (lf 51132458688581) (lf 119855089664052) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 124804099473422) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 7231817309306648477710) (lf 3522871) (lf 3522871))) (node (node (lf 56628540153895) (lf 1144046255204073479) (lf 8191291214212866113584) (lf 56628540153895)) (node (lf 14698569875) (lf 116553870327866) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 1044959918455324698) (lf 17114718439) (lf 17114718439)) (node (lf 3424613) (lf 675621310113693716) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253509) (lf 638981) (lf 8191093041535610290198) (lf 1253509)) (node (lf 105015642742935) (lf 12214452278) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398278171) (lf 1026940568519524430) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114783959) (lf 1022439174492110918) (lf 17114783959) (lf 17114783959))) (node (node (lf 5570224147) (lf 112159112134714) (lf 7969849208440028119066) (lf 5570224147)) (node (lf 8412670172896167501956) (lf 136354877866086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 8855473103149164445786) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449))) (node (node (lf 1220749) (lf 1026937272333533268) (lf 6789149506826970382372) (lf 1220749)) (node (lf 114912724033677) (lf 954863182198292534) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 1022401787740766228) (lf 893003) (lf 893003)) (node (lf 3293509) (lf 999877188910317582) (lf 3293509) (lf 3293509))) (node (node (lf 3825541159) (lf 15435874348) (lf 8117459206319666413624) (lf 3825541159)) (node (lf 119311307530389) (lf 1144031961552699450) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587536) (lf 1022408385884373028) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3457387) (lf 792714901499150356) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 936830091722489876) (lf 155655)) (node (lf 3825606697) (lf 8321925164) (lf 8191327247407931654200) (lf 3825606697)) (node (lf 121510599237781) (lf 1144034160575987770) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085497268139327664) (lf 1022424878559035428) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1646737) (lf 14362001413) (lf 7674638250666331865110) (lf 1646737)) (node (lf 9076626847213796245654) (lf 131953610063926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 1144034160575987790) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 1044959922079203408) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 125351036928005) (lf 8191246166121964421146) (lf 10403111059)) (node (lf 56630151012419) (lf 139654083887216) (lf 56630151012419) (lf 56630151012419)) (node (lf 130307766132933) (lf 9372026973210245202010) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260685) (lf 7674674273965792755724) (lf 3260685) (lf 3260685))) (node (node (lf 2214813711) (lf 1080980467862077524) (lf 7305703376888051138596) (lf 2214813711)) (node (lf 8707800064226900869260) (lf 7822338321638029361206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 1022413882368851988) (lf 909355) (lf 909355)) (node (lf 3293511) (lf 7305649321597894688782) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 3391869) (lf 7231952420594004721684) (lf 1204363)) (node (lf 3959775243) (lf 112158508154924) (lf 8560262135479863541828) (lf 3959775243)) (node (lf 103367511432038939215151126) (lf 8412670172889455689804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 1022435873809694758) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 16644087928) (lf 8191210135125922136086) (lf 13624270987)) (node (lf 16711622809) (lf 116561923440716) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 9371909876321398472788) (lf 14832853197) (lf 14832853197)) (node (lf 1121531563521933528) (lf 7010402336126691033100) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 981896877879017548) (lf 882796790993436704) (lf 1237015)) (node (lf 7047028805) (lf 139646432919604) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 9372063008604333998182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 6051198666989325418510) (lf 3277089) (lf 3277089))) (node (node (lf 6375530511) (lf 1117010364392734806) (lf 7674728330355460833316) (lf 6375530511)) (node (lf 12396716465226540220488) (lf 963870384137617462) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056395) (lf 1022413882503069718) (lf 2056395) (lf 2056395)) (node (lf 3490133) (lf 7305739393590442262542) (lf 3490133) (lf 3490133)))) (node (node (node (lf 122887) (lf 3309953) (lf 693636808134836246) (lf 122887)) (node (lf 3959857203) (lf 1117012562409111596) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 8486529206778466173004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 1130507972423172152) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961593089371192508422) (lf 126452897726516) (lf 8560289131788860375062) (lf 9961593089371192508422)) (node (lf 1564849) (lf 17046683726) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1080980467123880020) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 7231799293808627335180) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 116557292929102) (lf 882809985133166624) (lf 3825410069)) (node (lf 6107537483) (lf 1035944469373550644) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227497) (lf 1022425976460066828) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 7305586271203111387150) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 1117018060974129252) (lf 7674674293757002055728) (lf 55528894341157)) (node (lf 6107619411) (lf 9372062982216054931510) (lf 6107619411) (lf 6107619411)) (node (lf 15906676941) (lf 1022408385213284378) (lf 15906676941) (lf 15906676941)) (node (lf 3473755) (lf 8117459183229922230286) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598033) (lf 8321859591) (lf 882787994900365334) (lf 598033)) (node (lf 31339772698647) (lf 14227767348) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 981901273039798350) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800679) (lf 1130525565012131902) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 1026920779524898870) (lf 7010555466210603302938) (lf 11879456911)) (node (lf 55531042086981) (lf 126458467762266) (lf 55531042086981) (lf 55531042086981)) (node (lf 14899937488) (lf 1035945570361720918) (lf 14899937488) (lf 14899937488)) (node (lf 211114689233008) (lf 972854491231813644) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 50031738707987) (lf 8926494798) (lf 1044943972181000224) (lf 50031738707987)) (node (lf 51132727140365) (lf 1144039658134208564) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899593) (lf 1022413881966198798) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 8191048001141289992206) (lf 3359035) (lf 3359035))) (node (node (lf 100616656707747) (lf 1144050653854679160) (lf 8560289146082511536176) (lf 100616656707747)) (node (lf 51133264076869) (lf 8322138170) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584161841) (lf 124807320944672) (lf 7584161841) (lf 7584161841)) (node (lf 3408231) (lf 7969669061156398088212) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 7010501419716539875348) (lf 286739)) (node (lf 11879653543) (lf 981884780365135916) (lf 7969876249829001691198) (lf 11879653543)) (node (lf 134704470204565) (lf 131949717749818) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007735) (lf 1022438072698765348) (lf 1007735) (lf 1007735))) (node (node (lf 7379454317793767374980) (lf 14630821978) (lf 8560081966206000955414) (lf 7379454317793767374980)) (node (lf 66524279136309) (lf 13690830906) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 1144039658134208590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528305946681) (lf 1022439175700070488) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 136348502523962) (lf 8560289133987883630618) (lf 14161240211)) (node (lf 963880284776317062) (lf 918834384642424884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474179749) (lf 8855473108646722584676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 8560117989505461846028) (lf 3178773) (lf 3178773))) (node (node (lf 4228128791) (lf 116557159039060) (lf 7010591500505180471332) (lf 4228128791)) (node (lf 52232238784583) (lf 8855355989767643299894) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 1022424877485293588) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440975) (lf 8560027918612425900046) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597587) (lf 3506557) (lf 7231979442191768993812) (lf 1597587)) (node (lf 11068532859376786292772) (lf 963886874261880876) (lf 8191345269503022563398) (lf 11068532859376786292772)) (node (lf 119311441748119) (lf 954875279510765644) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 1044959919260631078) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 1015815) (lf 8117450180428713984022) (lf 1155085)) (node (lf 11585104751532957909018) (lf 126457528238156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853197) (lf 9150566961834990714964) (lf 14832853197) (lf 14832853197)) (node (lf 1121531562716496056) (lf 8117206980551277395980) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118209782145171) (lf 1035940073541779532) (lf 855780690384781344) (lf 118209782145171)) (node (lf 13490512069) (lf 1035940071326974004) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 1144050653250683000) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 7305577264003856629774) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613441822734) (lf 1026940570734198874) (lf 8117504231320823922724) (lf 10551960982613441822734)) (node (lf 12396716465226540187664) (lf 8855419040162426601526) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194661) (lf 1130507970141470742) (lf 7584194661) (lf 7584194661)) (node (lf 3473751) (lf 8560117990604973473806) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1171591) (lf 1089580) (lf 7010456384819777716246) (lf 1171591)) (node (lf 12282388627) (lf 1080990361923141676) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 9371972922318135263308) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 1022431476971077688) (lf 7852564565) (lf 7852564565))) (node (node (lf 1187857) (lf 139646432870407) (lf 855768595756744730) (lf 1187857)) (node (lf 4765294659) (lf 126458065109076) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 1144030862041382996) (lf 17114587355) (lf 17114587355)) (node (lf 140204310257855) (lf 8117243009348296425484) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5973155865) (lf 119855693643854) (lf 990896377800671264) (lf 5973155865)) (node (lf 13758980291) (lf 1144030862041055284) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 1022439170599796748) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 8191029986742780477454) (lf 3391797) (lf 3391797))) (node (node (lf 125905424130211) (lf 1080990363466727526) (lf 7674728336952530599984) (lf 125905424130211)) (node (lf 6107586579) (lf 963882476215304250) (lf 6107586579) (lf 6107586579)) (node (lf 8523751535) (lf 1130507970409906202) (lf 8523751535) (lf 8523751535)) (node (lf 3244381) (lf 8560226076996030562318) (lf 3244381) (lf 3244381)))) (node (node (node (lf 79791760605869320014184452) (lf 12214902838) (lf 990874387567869974) (lf 79791760605869320014184452)) (node (lf 93696104730989123407855638) (lf 15435874356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762026697) (lf 1144030862041055310) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986798647) (lf 1022435875822960708) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 7010591495007622332442) (lf 14027202705)) (node (lf 125907840344261) (lf 139652607492186) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 9372062999808240975958) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 7231862344203410636812) (lf 3260675) (lf 3260675))) (node (node (lf 119857170497674) (lf 963886877550231636) (lf 1044949469739221024) (lf 119857170497674)) (node (lf 100344237589254090412032012) (lf 1117024657037197364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 1022425976594284558) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 828740400520101902) (lf 3506491) (lf 3506491))) (node (node (lf 1035920284480454790) (lf 12214255660) (lf 8560145035292481929272) (lf 1035920284480454790)) (node (lf 102762974726248130400632900) (lf 1080980466318344250) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 124808529051680) (lf 132507192074449) (lf 132507192074449)) (node (lf 3228009) (lf 6493947549655459119124) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 6789149498030877360148) (lf 1138821)) (node (lf 12416524453) (lf 116553870164012) (lf 8560226103384309628990) (lf 12416524453)) (node (lf 9002984002601856041108) (lf 139646433460282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811091) (lf 1022418281623388198) (lf 811091) (lf 811091))) (node (node (lf 2885787659) (lf 15301927012) (lf 8117396137233185439766) (lf 2885787659)) (node (lf 11511308765289750265880) (lf 14630469690) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 131949717749838) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 1130525567025397852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836929063844724740) (lf 139646903238714) (lf 882795691481792544) (lf 10182836929063844724740)) (node (lf 1035945575395639430) (lf 112155286782004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8707908163813707907236) (lf 1080989263216902244) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293461) (lf 8191246158425383026700) (lf 3293461) (lf 3293461))) (node (node (lf 6375858209) (lf 1144030862645379156) (lf 8117396144929766834212) (lf 6375858209)) (node (lf 52232104501263) (lf 963870381587415094) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 1022438071625023508) (lf 1941707) (lf 1941707)) (node (lf 3211601) (lf 6789194530728616263694) (lf 3211601) (lf 3211601)))) (node (node (node (lf 172037) (lf 3408255) (lf 7305793440084505690132) (lf 172037)) (node (lf 1369155862660481064) (lf 116556554731564) (lf 8560280160873489334360) (lf 1369155862660481064)) (node (lf 119311441649815) (lf 8855401037858544992332) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 1022431476434206768) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 17046757502) (lf 8191246163922941165590) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8855464092651374805076) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 6789068428839538032652) (lf 1040507) (lf 1040507))) (node (node (lf 963870386017198214) (lf 1117004866834595916) (lf 1044931877552914464) (lf 963870386017198214)) (node (lf 14027399365) (lf 116553870327860) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 1022398488668962828) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 5682272792713718054926) (lf 3162407) (lf 3162407))) (node (node (lf 87650737709102135901454371) (lf 1080983766396960858) (lf 8560081975002093977638) (lf 87650737709102135901454371)) (node (lf 14027432081) (lf 8486529194683838267446) (lf 14027432081) (lf 14027432081)) (node (lf 8389501029) (lf 1022431474689376278) (lf 8389501029) (lf 8389501029)) (node (lf 3211609) (lf 7969849201842958352398) (lf 3211609) (lf 3211609)))) (node (node (node (lf 335879) (lf 116557158711340) (lf 7969687076654419230742) (lf 335879)) (node (lf 11363716797751741530148) (lf 1144046255204073516) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691900403601495359512) (lf 9371981929517390020684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114389) (lf 1130524465097834552) (lf 16712114389) (lf 16712114389))) (node (node (lf 5435957263) (lf 100064484245558) (lf 972862187813208090) (lf 5435957263)) (node (lf 13624729795) (lf 139652204838996) (lf 13624729795) (lf 13624729795)) (node (lf 14967087321) (lf 9150566962934502342742) (lf 14967087321) (lf 14967087321)) (node (lf 1148555360443547838) (lf 8117261023746805940236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416393365) (lf 125353386082382) (lf 936856480001851424) (lf 12416393365)) (node (lf 14698504331) (lf 1144031961552699444) (lf 14698504331) (lf 14698504331)) (node (lf 136904835916005) (lf 1130485979371716622) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408183) (lf 6493947546356924235790) (lf 3408183) (lf 3408183))) (node (node (lf 125355399856260) (lf 1144040758115811430) (lf 7674737344151785357360) (lf 125355399856260)) (node (lf 14430134467) (lf 1117004865827602490) (lf 14430134467) (lf 14430134467)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119)) (node (lf 3514795) (lf 8560280120191559106574) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 13690830853) (lf 7010501420816051503126) (lf 1384583)) (node (lf 135802102669463) (lf 17046683700) (lf 135802102669463) (lf 135802102669463)) (node (lf 9150562459341049888920) (lf 1117010363385823310) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16712130775) (lf 1022431477910601798) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 100064618840118) (lf 8117396139432208695322) (lf 1812111379)) (node (lf 8412634141899923931268) (lf 15301836900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 9150612001129799385178) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 8117315066942334484492) (lf 3211529) (lf 3211529))) (node (node (lf 1269901) (lf 981901276059746388) (lf 999920069864292384) (lf 1269901)) (node (lf 100344827939109294114897932) (lf 139646433460276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 1130525561790906382) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 936826793187606542) (lf 3195205) (lf 3195205))) (node (node (lf 1384489) (lf 14362001452) (lf 8117450199120411656248) (lf 1384489)) (node (lf 102762974726248130400518164) (lf 981902372551442490) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856689) (lf 124809468690464) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359083) (lf 8191048004439824875540) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 8117360107336654782484) (lf 1138823)) (node (lf 15637881001) (lf 139646432919596) (lf 8117459212916736180292) (lf 15637881001)) (node (lf 65427317923927) (lf 1117004865827618892) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023669) (lf 1022425978204897318) (lf 2023669) (lf 2023669))) (node (node (lf 11476770955) (lf 16107044869) (lf 7305766419586253045782) (lf 11476770955)) (node (lf 16711622839) (lf 16643981370) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556749) (lf 8043744303011894837332) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238745) (lf 5682236762817187397644) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981059645284720644) (lf 954875280114745420) (lf 990882084149297184) (lf 10182981059645284720644)) (node (lf 5973286983) (lf 119852807700532) (lf 5973286983) (lf 5973286983)) (node (lf 65427989127207) (lf 1144039658134405220) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522847) (lf 8560289126291302236172) (lf 3522847) (lf 3522847))) (node (node (lf 4228079631) (lf 1026938371845161046) (lf 7674701308757696561188) (lf 4228079631)) (node (lf 1712209) (lf 9150539923744552026166) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 124804636344342) (lf 1958091) (lf 1958091)) (node (lf 3375445) (lf 8117360104038119899150) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 3539327) (lf 8117504222524730900500) (lf 1220741)) (node (lf 16174686353) (lf 1080981565829988396) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 8855419052257054507084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1130524464560963632) (lf 2007157) (lf 2007157))) (node (node (lf 13758505101) (lf 116553870114823) (lf 8560226081394077073430) (lf 13758505101)) (node (lf 8523341879) (lf 15435874382) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 9150621005030519259220) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056411) (lf 675616912067182604) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 1144026464464650316) (lf 936849882931986464) (lf 2214797335)) (node (lf 15638077641) (lf 139646433083444) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1022407284762116108) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 6493929531958414721038) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 7305766428382346068006) (lf 11476983971)) (node (lf 1080978823225868432) (lf 1035927978175676470) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389500973) (lf 1044959918186889238) (lf 8389500973) (lf 8389500973)) (node (lf 3342681) (lf 7305793436785970806798) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335877) (lf 131950455947308) (lf 747680004065984534) (lf 335877)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 119311441764505) (lf 1117004866096398412) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523817079) (lf 1022424880303865918) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 981884780365135877) (lf 7010501423015074758682) (lf 3288604689)) (node (lf 55530505150531) (lf 136353804124246) (lf 55530505150531) (lf 55530505150531)) (node (lf 122060556402896) (lf 9150611998930776129622) (lf 122060556402896) (lf 122060556402896)) (node (lf 8523817073) (lf 828739301008474124) (lf 8523817073) (lf 8523817073))) (node (node (lf 1269787) (lf 131950455947342) (lf 1044942872669356064) (lf 1269787)) (node (lf 51132458688525) (lf 1144034160575987764) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915977) (lf 137998239006734) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211577) (lf 7305604285601620901902) (lf 3211577) (lf 3211577))) (node (node (lf 10846928731713944436742) (lf 136347764326405) (lf 8117540266714912718896) (lf 10846928731713944436742)) (node (lf 8043744303020015894674) (lf 117653516173370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 124805575901216) (lf 1974385) (lf 1974385)) (node (lf 3457381) (lf 6124994653782087483412) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384581) (lf 1089614) (lf 8560027923010472411158) (lf 1384581)) (node (lf 135802505322647) (lf 116560447045686) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961290) (lf 1035947767908483150) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783927) (lf 1044959921408114758) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 8926117946) (lf 8117423161029972967450) (lf 10134659219)) (node (lf 1630279) (lf 15436054630) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 9150621008329054142554) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 8117360102938608271372) (lf 3326217) (lf 3326217))) (node (node (lf 1810581) (lf 1035944471454072916) (lf 7010510435711887654948) (lf 1810581)) (node (lf 130306155323533) (lf 963870381587251254) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 124804502126612) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 1044913185855111182) (lf 3342661) (lf 3342661))) (node (node (lf 7046766631) (lf 16107044908) (lf 8560181064089500958776) (lf 7046766631)) (node (lf 121510330785989) (lf 1026940568519524410) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085498367919587504) (lf 1022413883442593828) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3506539) (lf 828743699054985236) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 972858889278324756) (lf 548871)) (node (lf 7046832169) (lf 139646432870444) (lf 8191345261806441168952) (lf 7046832169)) (node (lf 134704738771141) (lf 1117018059967332410) (lf 134704738771141) (lf 134704738771141)) (node (lf 974965) (lf 1022425978070679588) (lf 974965) (lf 974965))) (node (node (lf 1384601) (lf 14362386518) (lf 7969786155846221561878) (lf 1384601)) (node (lf 9076653869361651826838) (lf 136351656640566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1035953265466703950) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440295481) (lf 1130531063778312272) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013723795) (lf 125353251864634) (lf 8560226083593100328986) (lf 12013723795)) (node (lf 56630687948871) (lf 16644014200) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 1117012562677792858) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 7969822179145682452492) (lf 3293453) (lf 3293453))) (node (node (lf 4228128795) (lf 1117009264746889300) (lf 7674638258362913259556) (lf 4228128795)) (node (lf 8707854109071898132620) (lf 7896125297933001785398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 1022418280415428628) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 7674584203072756809742) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 3416479) (lf 7969822183543728963604) (lf 1335435)) (node (lf 11476942986) (lf 1144026463994478636) (lf 8560280149878373056580) (lf 11476942986)) (node (lf 103367511432038939215052822) (lf 8486457149184428113996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056439) (lf 1022438072832983078) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 16644104312) (lf 8560145016600784257046) (lf 11476885643)) (node (lf 1116994424628641944) (lf 117661435084876) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810651) (lf 8412697198885266473044) (lf 1810651) (lf 1810651)) (node (lf 1121531563521933496) (lf 7231763265011608305676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 981896878013235276) (lf 891803990382395424) (lf 5838921751)) (node (lf 5973352521) (lf 112155421147188) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 1144040757646032998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293473) (lf 6493920524759159963662) (lf 3293473) (lf 3293473))) (node (node (lf 6375858199) (lf 117656804884566) (lf 8191237164420267802660) (lf 6375858199)) (node (lf 12396576851988690042896) (lf 9371909859828724056118) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1663147) (lf 1022418280549646358) (lf 1663147) (lf 1663147)) (node (lf 3359063) (lf 7674674275065304383502) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 3342721) (lf 6125012669280108625942) (lf 188423)) (node (lf 3557187619) (lf 119855089664044) (lf 3557187619) (lf 3557187619)) (node (lf 9076798001593970114710) (lf 8855464088253328293964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 1022424879901212728) (lf 8389566565) (lf 8389566565))) (node (node (lf 79174434898054) (lf 131948911951877) (lf 747682203089240090) (lf 79174434898054)) (node (lf 12819308721) (lf 117661971955796) (lf 12819308721) (lf 12819308721)) (node (lf 8523604055) (lf 9372026969911710318676) (lf 8523604055) (lf 8523604055)) (node (lf 8523604031) (lf 7305586270103599759372) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972893717) (lf 117653516173317) (lf 891817184522125344) (lf 5972893717)) (node (lf 6107553867) (lf 1080980466318344244) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 1022431474018287628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260721) (lf 7674521152677973508110) (lf 3260721) (lf 3260721))) (node (node (lf 88253503491431971867082756) (lf 125353386279012) (lf 8117396151526836600880) (lf 88253503491431971867082756)) (node (lf 5839151171) (lf 1144014369366966326) (lf 5839151171) (lf 5839151171)) (node (lf 131957302001868) (lf 1022413882771505178) (lf 131957302001868) (lf 131957302001868)) (node (lf 3490139) (lf 8191246159524894654478) (lf 3490139) (lf 3490139)))) (node (node (node (lf 335897) (lf 425989) (lf 891795194289324054) (lf 335897)) (node (lf 34638307581975) (lf 14362001460) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1080980466318344270) (lf 14564368585) (lf 14564368585)) (node (lf 8523800663) (lf 1044959920871243838) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 1035927978779656246) (lf 7674638252865355120666) (lf 14026940559)) (node (lf 97926090784102505085681668) (lf 131956025983066) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14765719760) (lf 1080981566635507798) (lf 14765719760) (lf 14765719760)) (node (lf 211114555015280) (lf 990868890009731084) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 50031738707979) (lf 9060712526) (lf 972891874627551264) (lf 50031738707979)) (node (lf 51132458639373) (lf 1080990361923141684) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 1022418280012775438) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 738668406630514702) (lf 3391803) (lf 3391803))) (node (node (lf 127005875314855) (lf 139646903238780) (lf 7231979461982978293816) (lf 127005875314855)) (node (lf 51133264076821) (lf 139646433083450) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 138001460477984) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424615) (lf 8117243013746342936596) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 7231862348601457147924) (lf 548883)) (node (lf 12416524455) (lf 1035927976698888236) (lf 8117450202418946539582) (lf 12416524455)) (node (lf 9003002018649834406084) (lf 1144046255204073530) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974947) (lf 1022439172210409508) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 14630838362) (lf 7010591492808599076886) (lf 1138699)) (node (lf 66524279119897) (lf 639034) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 1117019159478976590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032793) (lf 1044959922616074328) (lf 8121032793) (lf 8121032793))) (node (node (lf 7748434236364146507923) (lf 8926494778) (lf 792723697592205344) (lf 7748434236364146507923)) (node (lf 1035937878814244998) (lf 954863182198259764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497435301) (lf 9150621013826612281444) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 7305793435686459179020) (lf 3195157) (lf 3195157))) (node (node (lf 6375612439) (lf 116557293256788) (lf 7231952429390097743908) (lf 6375612439)) (node (lf 44535523106831) (lf 9150503894947532996662) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 1022425976996937748) (lf 1958125) (lf 1958125)) (node (lf 3457359) (lf 6789149494732342476814) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597603) (lf 3539325) (lf 7969849205141493235732) (lf 1597603)) (node (lf 11068532857727317475340) (lf 981901273039798316) (lf 8191345275000580702288) (lf 11068532857727317475340)) (node (lf 122610110881991) (lf 9371900864724097204300) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 1022418282294476848) (lf 2056419) (lf 2056419))) (node (node (lf 42334217707533) (lf 1106044) (lf 8191237156723686408214) (lf 42334217707533)) (node (lf 11585104751532957843482) (lf 131955086458956) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 981901275321548884) (lf 14832804045) (lf 14832804045)) (node (lf 1121530463204868280) (lf 8190993956846249820172) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 819738705199775878) (lf 1080976069681348684) (lf 936845484885409824) (lf 819738705199775878)) (node (lf 14027399367) (lf 1117004865827602484) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 124807724097604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 7674512145478718750734) (lf 3227941) (lf 3227941))) (node (node (lf 158331889188880) (lf 1026940570868416602) (lf 8191291207615796346916) (lf 158331889188880)) (node (lf 12396716465226405969936) (lf 9150566945342316298294) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389533805) (lf 1022424877619511318) (lf 8389533805) (lf 8389533805)) (node (lf 3490135) (lf 7231979438893234110478) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 1105964) (lf 7231817313704694988822) (lf 1237127)) (node (lf 100067571941522) (lf 1117019159478976556) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426882121) (lf 8855473095452583051340) (lf 66526426882121) (lf 66526426882121)) (node (lf 7852564533) (lf 1130517868027969592) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973581) (lf 100064484081718) (lf 882790193923620890) (lf 1140973581)) (node (lf 13356277955) (lf 131955623329876) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 8412697199984778100822) (lf 17114587351) (lf 17114587351)) (node (lf 140203773386943) (lf 8191029985643268849676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893333) (lf 119855827861582) (lf 999903577189629984) (lf 10268893333)) (node (lf 14698520779) (lf 1080981565829988404) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205487591464) (lf 1044959917515800588) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424565) (lf 8559964868217642598414) (lf 3424565) (lf 3424565))) (node (node (lf 92370051022980) (lf 1117019160485757030) (lf 8117450194722365145136) (lf 92370051022980)) (node (lf 14430150867) (lf 981896874993221690) (lf 14430150867) (lf 14430150867)) (node (lf 7584211023) (lf 1022424877887946778) (lf 7584211023) (lf 7584211023)) (node (lf 3277149) (lf 8191327224318187470862) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1106053) (lf 12214919222) (lf 999881586956828694) (lf 1106053)) (node (lf 101717107957911) (lf 16107044916) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026649) (lf 1026938369496236110) (lf 136903762026649) (lf 136903762026649)) (node (lf 7986667575) (lf 1022438074846249028) (lf 7986667575) (lf 7986667575))) (node (node (lf 936845489248256140) (lf 1116992772072472630) (lf 7305739400187512029210) (lf 936845489248256140)) (node (lf 125908377215173) (lf 126459138850916) (lf 125908377215173) (lf 125908377215173)) (node (lf 811043) (lf 1144031961553010774) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 7305649320498383061004) (lf 3416479) (lf 3416479))) (node (node (lf 10403094669) (lf 981901273039798277) (lf 990910671452045344) (lf 10403094669)) (node (lf 100344827885064449117683724) (lf 131949717749812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 1022431474152505358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 855761998686978062) (lf 3522875) (lf 3522875))) (node (node (lf 8486322021408760414342) (lf 475180) (lf 7305793459875714990136) (lf 8486322021408760414342)) (node (lf 102762974726248130400632852) (lf 1117009263874179130) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 124809065988128) (lf 132507192074417) (lf 132507192074417)) (node (lf 3260777) (lf 6789095454835348815892) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 7010510426915794632724) (lf 1204357)) (node (lf 15637749925) (lf 119852807700524) (lf 8117540274411494113342) (lf 15637749925)) (node (lf 9003002017000365523092) (lf 954875276826361932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 1022421580158320678) (lf 811059) (lf 811059))) (node (node (lf 1812062219) (lf 15435874309) (lf 8191183113528157863958) (lf 1812062219)) (node (lf 11511308765289616048152) (lf 15301640250) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398294605) (lf 1144046255204073550) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643491687329514818043960) (lf 1044959922884509788) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981044251920580612) (lf 139646432919559) (lf 891802890870751264) (lf 10182981044251920580612)) (node (lf 1646665) (lf 5234966580) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 9372026978707803340900) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326229) (lf 8560226075896518934540) (lf 3326229) (lf 3326229))) (node (node (lf 1812127759) (lf 981902372551442437) (lf 8560118002699601379364) (lf 1812127759)) (node (lf 100949364644900102929465414) (lf 981884780365332534) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 1022439171136667668) (lf 1941675) (lf 1941675)) (node (lf 3244369) (lf 7010555459613533536270) (lf 3244369) (lf 3244369)))) (node (node (node (lf 303109) (lf 3441023) (lf 8560172037099036901396) (lf 303109)) (node (lf 1369155862660448272) (lf 1144030862041055276) (lf 8560289168072744091736) (lf 1369155862660448272)) (node (lf 122609976631447) (lf 963882478765523020) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 1130517867491098672) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121270128132100) (lf 5234917381) (lf 8560181045397803286550) (lf 9887797121270128132100)) (node (lf 4228341815) (lf 14227767374) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 9150611997831264501844) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007707) (lf 7231790286609372577804) (lf 1007707) (lf 1007707))) (node (node (lf 963870385950048390) (lf 112159112527948) (lf 855785088431357984) (lf 963870385950048390)) (node (lf 14564270277) (lf 126450682937396) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 1022399588180606988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 675618011578810382) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 1117012563415990362) (lf 7674674288259443916838) (lf 11208532131)) (node (lf 132505178579089) (lf 1026920778920919094) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315693645) (lf 1022435872735952918) (lf 7315693645) (lf 7315693645)) (node (lf 3227993) (lf 8117423154432903200782) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598023) (lf 117656804573228) (lf 8117261029244364079126) (lf 598023)) (node (lf 11363716797751741530132) (lf 136347764326444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601361141784) (lf 9150666036628746534988) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16443547861) (lf 1022439173552586808) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214731789) (lf 100064618463286) (lf 990876586591125530) (lf 2214731789)) (node (lf 14161600707) (lf 119861129461846) (lf 14161600707) (lf 14161600707)) (node (lf 14967087313) (lf 981902374833176662) (lf 14967087313) (lf 14967087313)) (node (lf 1148555359906676926) (lf 738667307118886924) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563877013) (lf 126452763508814) (lf 972885277557686304) (lf 14563877013)) (node (lf 981896882577490058) (lf 1080983764853276724) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905372803303) (lf 1022401787338113038) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 6789095451536813932558) (lf 3424567) (lf 3424567))) (node (node (lf 125355601207428) (lf 131949717749767) (lf 8191246178216592326704) (lf 125355601207428)) (node (lf 14430134419) (lf 112158508154938) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 1130524463084568602) (lf 16175194343) (lf 16175194343)) (node (lf 3375461) (lf 8560289127390813863950) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646727) (lf 13691297868) (lf 7674584207470803320854) (lf 1646727)) (node (lf 105015642841255) (lf 12214288438) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 117656066375758) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1022435875957178438) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 1144014369836744758) (lf 8191183115727181119514) (lf 3422724115)) (node (lf 8412670170696942895236) (lf 139653278580836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859747) (lf 1026940570130219098) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 8191102043237306908684) (lf 3227913) (lf 3227913))) (node (node (lf 14832328845) (lf 1026937269984591877) (lf 1044956066809085984) (lf 14832328845)) (node (lf 114912724082829) (lf 918834384642457654) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 1044959917650018318) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227973) (lf 972855590743441422) (lf 3227973) (lf 3227973))) (node (node (lf 2751782949) (lf 14630469676) (lf 8191237175415384080440) (lf 2751782949)) (node (lf 121510599237843) (lf 1080981565829988410) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507057660081) (lf 138003608223776) (lf 132507057660081) (lf 132507057660081)) (node (lf 3391851) (lf 738671705165398036) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 8191147083631627206676) (lf 1204359)) (node (lf 8560118009301034123428) (lf 954875276826345516) (lf 8560181070686570725444) (lf 8560118009301034123428)) (node (lf 48934106488855) (lf 112158508171340) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 1130512369261789222) (lf 2056437) (lf 2056437))) (node (node (lf 13624254603) (lf 16107217008) (lf 7674701301061115166742) (lf 13624254603)) (node (lf 136901614297257) (lf 1015866) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567303803656110156) (lf 8855401042256591503444) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 136905641238713) (lf 639588115048153100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295408787) (lf 954875276826345479) (lf 999889283538255904) (lf 14295408787)) (node (lf 7047028807) (lf 131948912001076) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 1080990362728530022) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 5534689832924518449166) (lf 3178785) (lf 3178785))) (node (node (lf 6375563279) (lf 1035945571099918422) (lf 7969849213937586257956) (lf 6375563279)) (node (lf 44535523156041) (lf 954863184882860086) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958059) (lf 1022407285433204758) (lf 1958059) (lf 1958059)) (node (lf 3391829) (lf 8191147080333092323342) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 3211649) (lf 8560226080294565445652) (lf 1351813)) (node (lf 131953274978448) (lf 117656066375724) (lf 131953274978448) (lf 131953274978448)) (node (lf 8191327264458147414166) (lf 9150566957436944203852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 1022439173015715888) (lf 8389599349) (lf 8389599349))) (node (node (lf 918813498284261508) (lf 119852807651333) (lf 8191327228716233981974) (lf 918813498284261508)) (node (lf 17114325175) (lf 16107044942) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 1035944470850093140) (lf 6376087631) (lf 6376087631)) (node (lf 8389566557) (lf 6051207673089068548108) (lf 8389566557) (lf 8389566557))) (node (node (lf 3825410071) (lf 1144026463994478599) (lf 972878680487821344) (lf 3825410071)) (node (lf 15638143177) (lf 963886874261880884) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 1022413881831981068) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440941) (lf 6789077437138304417806) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1035953267681312868) (lf 7674701309857208188966) (lf 12013854883)) (node (lf 1728595) (lf 9371981917422762115126) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 124804904779802) (lf 7315497005) (lf 7315497005)) (node (lf 3359067) (lf 7674728318260832927758) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598021) (lf 136348502523948) (lf 792716001010778134) (lf 598021)) (node (lf 34638441930791) (lf 475188) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 9372062994310682837068) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 1130512370872401982) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 981884783251111990) (lf 7305649328194964455450) (lf 5436088337)) (node (lf 55531042021443) (lf 14362312790) (lf 55531042021443) (lf 55531042021443)) (node (lf 122060556402896) (lf 1026938371106963542) (lf 122060556402896) (lf 122060556402896)) (node (lf 8389599345) (lf 855760899175350284) (lf 8389599345) (lf 8389599345))) (node (node (lf 6107127827) (lf 136347495546885) (lf 936857579513495584) (lf 6107127827)) (node (lf 51132727140421) (lf 1035953265466703924) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803301) (lf 1022407284896333838) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227961) (lf 7674539167076483022862) (lf 3227961) (lf 3227961))) (node (node (lf 10847144904496058220550) (lf 136347764326407) (lf 8191327243009885143088) (lf 10847144904496058220550)) (node (lf 1744981) (lf 119852807864378) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 124805710135328) (lf 62129856913489) (lf 62129856913489)) (node (lf 3506533) (lf 6789077440436839301140) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646725) (lf 1105998) (lf 6789194535126662774806) (lf 1646725)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1080983764853276750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 1022435876628267088) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 9060335674) (lf 8191210137324945391642) (lf 10403094675)) (node (lf 47834058006599) (lf 139653412798566) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 1035947769384976474) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 8191147079233580695564) (lf 3178765) (lf 3178765))) (node (node (lf 1810573) (lf 1035944471588290644) (lf 8560036937906308562980) (lf 1810573)) (node (lf 121509793800333) (lf 981884780365168694) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 1022407285298987028) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 6493992582353198022670) (lf 3162439) (lf 3162439))) (node (node (lf 3288670245) (lf 16643981356) (lf 8117504242315940200504) (lf 3288670245)) (node (lf 117112149942421) (lf 1080983764853276730) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 1022418281489170468) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3539307) (lf 855765297221861396) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p31453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc01e80410a6a13ac35e86bb0d6218c430f86471c4621523fac8070fb91f1e01e804109d624f449588fb126e214449285d1044616d43238e1f12321f1c25e8347093249b43fa490391c200f401d804125ee155c29a89ad09d61af435d86b10c62169430f8385115616d43238e4b10ab387c3e3c90310aa24744c9897d12e2088c2e8834509361f1a725c8771c47191c2da84eb0d620b9424e84fd0fb6206c41486c29c3f11a420a4e198ba2148237bc8150dee01b26d6c3ad1b534bc40364da38fb6206c414499982a20232470c9ad25ee2664470859b0c024bbc313861f047a4b6c9348e949ad34c0422a4d6388c2139238cc81f0e3123fe239808c91c3166c30085570a6a13ac16488e09017209c405861a91c3014402786bd0d7618cc313861f0d520a1447088ff1b52368c12f82c51b5923fe35d8d6312d223fc15c8d6904ca0b147224d6980a20b1470c4d639c3e01440268d6904ca388c1c78d629ad3393c1c78d689c3f014c0288e4b04ca387a470c44911f2238447488d70ba212f423088db078a0c1c94d4999a5ee155c97786270c3e266435483bb26220a74161889b0c62013c313805308861aec44488b510e621bc15c92771cbd4c46313861f24d21aa2987c0dd035d4c2e01c83e91c56045c3da870f90421c3a93bc30710fd396622b87b78f6e20546aa47018e0249dc11c4e2b8646115a6d9d2fb0de9355639181ae93330eec351856b08e61364230930924ea013c02689991b7635546d9839510fd2666715804f0c4e18cc0288285261e26649858e58933310844cc530f809e189c3198051050a4c2c72549998d7a1aec4a589a9097a2662715c051009a013c6b18da31c3e38ac986c421072a252a985c26510dd4c2623992e28eaf206c3ab53078c9e4c1640d880d0c351d36413874ca60720543db470b903e1c2a980c7b7102a1c8a94dc66b08464a6c29052ff892e318297ec79525f7208438052dda5f612e496e52fb99ae130c64152f78b3617f430f862725cd4bbe313859b0c3e15a42fd92e986761a9274ac4730d5126b630f862725de1a9c2b4856b0d524ba457a89ad0d76272c4e4859b08e64bac96d83bb0c0126b630f86270d4e15a42b586a90d7a166c97d860108e6118423484d909b60eec4d68c6f1d2a126497b49ad935e26b40464c6f897212f463752fb88e6225444992daa5df4ba4977821d0ad20a942cd82c90c020eec449889501194be622b86f980da1be43dc52f7994e126c1d98c24a5e34bc437b52f5864e052c22b92f3875e1edc978c8150f2d4bbe2cd92ed859217f2397c8150e5d4bae4e489cb01194ba6313859b0c3e157c2fe92e785921a9a972c0e701194b8e1dd808ca5c3056404652df8ad211cc96d52dd897a31da96dc23d0476023296cc223055d106615792d509091046208862308314b5e16b82cf081d4b563b787730f914b4e35d86790bb61b4a3d5c81b0f551fde2e783a10b1a1fdc1cb52d18faa1e42967c15904324b36076808ca5971dcc3b747e9900e1fa294bc6b905724a5a964c6b904920adc15552c7a4b2208a94ec4ed25394b1607280c6a587168431a8490a5830c1c29052bf8672023295ec6f900d91d7e40a875ea57711ac27047f78fee209c3c547bb8f761d8e3e98762a5730f1421252b78ff6163295ac5d90da120963248b488ddf1bbc41252afa55e1eaa3dfc8330f7d4ace2ec86d6a563049c8524445820a04da21fc4450c5610fa957c81b106d14962768524a55b19ec36852ab8422082c28952a989e613dc0f647f58f7e1fd423e86150b191bce37987f50b191f1e361858d104620cc3fa46f18de21f1a953c46b01194a9641387c0a4af495c3e052a389ea13dc0184787900e1e1a950c20904064632946c3c3092e11f2418d28d10614a7e40d87e6a48b49142c6529d860e149294dc7e9100e1eb294cc58d0f8a201c3fd529784920aaa94ac153025d4a4e1e08422a3cb17a42f191e4a523032c06480a101ca44b4840818321c94a3e3df928d9066208a945c0cb019200940408130a51303f4091528780a207aa942ca070db628123b0c29500da1d8437cc8010df14a0e167830e8a4f014429381ec83a300fc10581d0a503014410681eaa2cf0f4c24651618206040431d442b885610c431d515fa2be458418d9166a2bf0c74193915ea2cb00f40aa808c83a306dc0e8515d9bd60c6c6f65153a2a6459418c915ca2a70c7c1929152a4ff06f4113523ba4760c4c93ec32d065e0e0293dc051041e023293cc4890b5149de4108744a4eb014c199808ca2db17942f4916c8e5b2084396527380a208340f8477f903e1dfa938c3b1011949be359926b09020ab43df860b24db1bcc41186c2a4d71acc3b2876d0de61bc441187c708fe1204304857b0d8549a615182a50119499e35a8669057a1b2a932c33d0119498e32486b50cce0f04930d2610d86208c379876510120aac2c4861aa4c315e42be861b0556497e406881b0ed14976251846909c1496e3c4858d0de21ff292cc8330ec9495e3778834a48f13ac32785b9248d49562788510a4a708c411652518d7a0d3c248524f866e1a92926c1630565492e27882f10a31492641a8767904e1d9a923c1c50a05491641387f6a4871adc1e1849908f9490635b8163055d48fe4198830a47b1bc441d523b85aa0c522b7c22313fd15b62b6808b0add) (ReplayFast.packedGroup 6 0x1ae415744fd89d613f208ac035022914862768520839300dc0e441cb806e072a0e3c037038d0ba601c82e885cf00e417340b5806602d205bc033016d02c601980b0816700cc05940b9806602e2094c0470251046601a8118818b011406241df8092077a0f0c04903c1077602481dc823b00d408e41e38092078a08dc0350235045e01a81168617012c185430980960c22291c4ed0a451e7e413879e8fb3209c3ec472b90661caa0dac83303691f8e41987e28f4f20cc3d340139002004a3bcc8010ef11c1640087048fab20043f7474790021d1a3ccc8010f311e0e40087828dd720543754777902a1fb23b9c8150eed1ce640a87388e232054388475b8ee61d6a3a9c7730ea51d0e3b987428e3b1dcc38e47af8faa1eba3d2c7d50f491e263ea87888e371f5438d4807900e4ada3edc81b10311d3e40d874e8f43206c3d047d190361f6a3b8c7710fa11df63b8877c8fe71dc43f947bd8ee21ef23cdc7710f351fc63b888468fa71f4c3f847498fa61d2239dc7d30e751cc63e987308fff1f4c42247cb90421f2a3bac8210ee91ba640f86e88e6b207c39a461b9026186a3fec8110c351fe6407861a8e57202430d458d8ffe163237ec7fd0b191bee3fc858c836b1cac0da406d8dfa01b237ac6fb00d91bb637a806c80271bb400946eb8dd6004a3b7c76f0ee64c9e41e86ca8f83130415d8163055a186435a82af0b16184c2c286cb106a209c3e0848485571ae415542b38d720aca156c6b905590ac635c82b08d871acc36146cb8d6a1b2a240c6b70901121635b848488fb1adc23e447f8d6e11fa241c6b7090513fe27584fe8a0313ac280450389d6140a16ac05305a94c660269318a52b013c94a4e5f8d76397a481c6bb12054b1602692c491c313cc4704e238b86388a959c6bb25654ad635d92b4a55b1aec956532584164a1a955c4f125554a2601e9288a507014c9414445809e11128b3c6bd22cd07b602881ec83df01440f741f380a207ca188c05306210c560298314861f014c187430d80a60c32189c05306251b5635d86d48da71aec36946d78d761b5a368c6bb0da107c602881f0891f1af4247448d8d7a1232249c6bd0925122e35e848a89231af424841c189ee070216cc4f505b1032e02680ca8a6713cc2994131809e04c2099c04f026504de0278136826b013c09a40c9809a0322063c04d018d02fe01d80be824700f4091412f809e04ba289c4f10a25145e27885168a6313cc298452f89e614ba296c4f30a59073e01f81ce83af00fc0eb41d3807e074a0eac03f03a90bd602082f485e7010417942f980820be217bc04105ed0bee02082fa8a2b13c428a451989e2146298bc6b3262d4c063599300a28f00fc8a347c78b821f1a961c6bd25854aa602892a8a647058c93592408dd31ba4009532181c20c6c6d6531fa63e4c842f1912f1f3606148735321a1d644d40c28fa0a63f45b42f285e91f9a061488342d7862213d416b863aa63b168c98e530b828e4c2a98ec5a101564a8a91ec4cd06ad1e4635a85d507321b2c91e879085ab0b54187531b8c4218a43525319814a031a98bc6b70d72300a98ac4c9098e31da989c6530abe1a92988c5b9038a08b2980c6b70d6a342a97bc053087d4bc627584ed1a214bbe32a846f0d513396332866719c90a7e150829e8a23194c927851088cb04ac23252778cea195422d86a88d5f174457e46ad8d5a1874357526d8d3e1a740ad525f89ce23fe23888fea4a7054c0a886a887fb19541fe863a88cb119421f429f853e0232909d11f2016094c8a15211a00a3c8c1c79002a28f01d401081d2a19f3ee4909838f2421392e8a38f6f071e4522406c04f00a20a223b2cf7120ca065c86743e1a1ae41b40cb8f7880df21a402087c7112622ac358806f109a16f43258e5f038a2034121887111660ae4334876507c20a2c12a480d8d6222ac037884d038a397c436887111660a7412282bb0ecb21c411185bd0d660aac3b2883305961cf492941eb853a0b2a037c86900821f1c44988ab1c9621342de82430c9601bc03e801904ba07ac6d982b50d6600f402084eb038a21c444c8223055619b43b287691066206c4118e95101a1b0c441861b092a19541df84169c9721344348e4b10d9479e0a287609c9701043e388930cee192c2de82b50d660714438824504460aac3b288331d2a479c32a88828fbb00f40208e4a87c313ac359803d00821d443a988070ee61f7441788130a061b0c30d8495077e0f844418655082d479e27587d70e9613fc12a853505161a9a74ac6470b6a13ac35987d70e96208c281825b07d61b0a6d9c4f31b65397e33889029c9f1d443a0c8070e81392e23484109c4700ec02083b30715387e1a392429b67155c33988e093cf175c2fe478f900e1e3a4e8c24f0c7526e612a89ad8fba201c3a8498d8fb6206c39f497d8b3e18024b8cf6d04a63c8a49ed02d04a6479a49bd25f0c3524ae1299138924b07dc716491d9b6601b248cc06d1b6602e2487c3b30bf5240e2ec86d291c3175c297486387a212ac20b48518cea118435247fb853a19dc35347c789e21f1a3f3c7e710361e323e3c6530abe1442358c8e125ee26b448183b3007a01042ab84eb0d7a1aec35886310c3e1f1c2db88511372279c48789d110c60d1411185d10b1a1fec40387c51c3e25944c684bd2519215622d843c90a3)) (q (ReplayFast.packedGroup 6 0x163c3015497877613641dc92690d59243e2e1890e902713b440954958bc60e5aa49c2430cde1caaa48c1510269523e26693c4a91b0f4c21e4d558dee35529b9d3730849522e16d84fca497195c92551678996459a40bc81709fd52262659332a90f154c2eb85faa90b17649565483899e4e2aa40c8070ff151fe23086a8a8fb4e3417982cf087951ee3fa87c4a8f313f41b594778f121f7a927c2fb0672493aa3ac4cd0da151ce10b81d6a8e30ce417d546f8aaa1aaaa36c78f072d51ae30586070c1218f43ab87ab04da109414584490d5151a611182aaa8cf143420a48178fb2205aa31c4f528c551962b5806f0119518e18b84f11cf60bdc18c8e70a8c3041c084945f8d3a1a6431d413382664f0608481070c7515de2c7859d07090e2e2b893c10aed0e0e1c585950705517608a945b852251663b18714a8870c64166811728860b9a0efc51f03bd515e00180b2a8ab509c37654538be617b42d447b780d6019c03187b708a150e619c85c3287151462e08572a89f136c300544d859a0b9aa25c2e70efa1c22a24c333062512a61a784a8a88f18743158412a88b163c2ce8386816f4bec05b54438efa1c5aa20c6a30ae90df618f86f686ef19f436a428786ee0df42d4427f850e18b413f429383620184031873b0ec61cc40f082930a72072aa1fc3f9080e18eaa1ec023011950ee3f487f8a873141417a541581c65052a1bc50d05ed50d6085863aa867039c063543181e6045aa17c50b03a509d613a826f0c7550b63978703016150ae07a8116a85310e418654278e1e045aa12c0090165508e13281b103c15086284840705ed507e04c80e3018d507631b86290509506e10981d2a83308540e954178cee0a0295fc041257d360601a80371b01505604c80bea8270f4c220541187ba18eaa07c64d0c9e19045a4540d878a0f04657540b8cc619845d2540984922082a03c0d301a244baa02c0df01aa3daa1d5c035007200dc80743a5874a01941d543a983ee0ea2a01ce771c4a147c747540184e204d29ffc6f50fa615429fec3c5078232c29fdd3fb16e6194466553fb8c8619145a64847865a211a9fcc5350d594fde1c78428a7eb065c7b753f38e9e095a9f8c24327594fbe1298edca7db080c95e53eb8c924ef29ddc3c127754fa6324934ea79716dc9e553e78e0a1c4a9f2c34506e54f8e0828130a7c3090c13653df838a193c27f46138c261b2a9eec65f26094f6e12581eca7b30a7493b53d78afa1b0a9eac16305614f4e0e28254a7a3195414e86a8a79f0f0c23f53cd8ce211a435253cb85ca140a9d8c249056e4ec2955c65325554f262c3847ca78f192c9a7479f8f3e1ea29e2c6710da94f0e04c8030a78319cc29953bf8baa499a9dec5bb0d854eee09393b9889a10929d3c249274d4ede2dd9350a76b049c183842899c719b43378ce2a767053c09753b18f921bc4965883b101e161493353af8cd21f0c3789305107615fc93353ad89da19b498253ab856e303a964c22325914ea631f864919854e9e1218b1ea573049c95c53a5824e19bc95c53a384920ab29d0d26b05594e7e0a98134a73b0adc54d539b841e07c29ccc657065a0bd29cbc41308224e5632b82f4a17f162c2424fcfa17e062c7e753938e1e1bb29c8c223048a0ac29c7c3c107d936a61a784ad09210ea66d483a88147028c0655333869e4cca955c67325554e3616982f2a71719e42ed86d0a55f194498247a7a55e1092211c2e50b6e19341e083ed0f461e743fa87a709fa108c29a82fd0a594aae2aa92aaa70b12c427352ab8a5a14c42c792ab27094e261e8840ea70f06ec0e75385a50e06dc2895383859e0c329c0c5db0cf214cc29682110aed1576238855d0d494dfe1e7840ea6fb0bd4207537b825e0094065537984224a1a9bbc4a709b94dd6173877d00d94dce37787a88a23159428853718b8a0bb492a536f8d6a0aec12286cb101620d23fec6f10ff94c261729308a6db0cfc354446d8caa11b4354536b8dde205a9b4c10526cf05440975365843a15c29b1c21d0ae90e6e1a383c50fca1fac95292d10f5e12141cd819708514d8630e862b26bf12c4209535d88464d6e3d587c2a6b34d44240476f85761dbc3e05357848a0ab29aac0a10195493637a8749046d48de2db924ca4171a4c347920aa40b48dc9025309892e4c243f65353906a4a943f65351a51e1b0a9a7c5bd0d85442625984e6a1e743cc3489108a69b0284962534b8142031a9a4c6710da14d1e23486aca68b19ac41c88370fd21eac40484230a6a112435644a989524d0e1e8848aa68313f499fc3ed267b1e943ef533b8b8a195c1789254a673039c06452378d2248da99bc3c509364cd61a2847ca667129424553318b3a1b42997c2050ec14cb610981d6a657086c2b8532987864c861a3847ca6130fb497ac7a10f854b663df9242a58300b409752b7820a04ba94dc6f50e9208e2946c43f087a0f5c097528b89960f4c24552618436194c2b8524d85ca13f291dc21b0ae938663c687ab0845246607280c8908f0b3c188484589aa1b423f6c3450fd920ce0259320904f00cc48c44198d7210623fbc3430fed20863599260903f088c991481b89da4a6a40cc3b9261114462788510902b037c97a48138cd64b02408c0532475203e35c924c901313b470c48018d724b623f7c04f25151fb635b928c855f) (ReplayFast.packedGroup 6 0x123c1ed95c786aa00c21ecc3d906a6122aae2c4f312fe4a8aae1c6350b5149c61da9270a9d71ae4a7555278ce21b4aa44c3d329114d661a2849b26b14b8e1dc92e2a8d30914a3444ff8c9e1dac3b487f50e9e13fc348825499671504659542f843a50baa91c1432a451eee0a687baa95b0534a5654658ad25192a1ec04128794e661e79398a8bb0c64a934001809600029ddc14528b90e6e25f839aa75f1ad49d742d780a60b5a3fbc5b10fed4a460269290a71f19249c753098cde4eea3b7c4c10edd482e3269308a40b482c90255bd849256f2addc5db2b7555861959560ab3b0514ace5517828a545a293c2110a4d54460729510a883050c08b41df83fa077a9e8c21d28811576339855ca76313049d844ef8cee4f420dac4ef036954ce0a79532aab30874aac55c182aa048a409c5d31025521e2e09486a8530cbca14542186725082a03c0d5280d50160709404a8030544a0053bf89924efa404c6651011533619b94ccab7f0cbc16a46b18b261ac2992c1b726494a0e1969282ab7b088c15c82aaab7719e4a514fab8316063c7d555b98ce24ad2adbc67d256956d696a82b0ab67157c32987faab631a0429952e184324b82ad7c2f5005202faad6c213039d559e179956705ed56ae19d8474881b0cbc18943ff87fe103431d55a9808e050437b41c983fa13ec0d881c8ab4f194c28955a581ce4d2aad1c461087d50f61d983bb287a0bcaad0c14d0ded567e1f28e2aaac30534ab0400780721dcc37b800705cd5676129811cab374e042b6559980460bdaacbd2fb2a6956563a38724ab2719d4223556f81d655ba932c21b24c9564605480a70b51563e32b9570ab1b03b410d85f9047d4e66a23841308224e64221558b8b760d1424d836aab13162c2c2878f0fd20e5c2f18520a71f12749c7558786860daaac2c6230c561aa2ac1c4f509e618d4314843d18f30cbc187460d8c1a31e425f8cd88c1b131425d8c848b1b183c306858cab03155c356557f89ea13c417b557d82124f8c248557b87a6134424555798c4a0a0aa18c13b286155de21c8130aaeb0544138812eaae74af43dc8454aae31704289556f86f602faa1ac10d286955b61b29569812255a2ab5c56d249717149255569819e02caab3c5c50a2507760d881dcaacb00e419092bcaac71a6c3509160aac31a5422b555f8d1e1152aaec253052d556e1db82f4a8cf0094063536ba6d61a5aa17d55903a650bca33555982b21a8c1535557865e0c32aaac52b06660c3aaa9c33905ed55461998310aa9f0564351833f08e95536199830c9ad335a40d7554b883604d2a13d4270f695526167832d05e5551e06d83610165551604980b2aa8712acaa0c3d1092154fe33e86d2aa7b157c2e085fcaa774f04098553982b249eaa9bc331061954d639081aeaa6703f4098553187a21232a97c04b06f954b600b801f011954ae0dd824e802b005400e808ca8b30c6c1c683a6a897516408e400f801e00241b3944b016554a61b380b2aa4f012c1669374a85708742b9409f828650aa04ec09d013e16a2a92c4332a39548e01a81af0e421c8c38795218dee001408b47bb88ae1eec14b5437867250da105c20b294d547e041808b017e00a41795455806a5152a8ec15327c54bfe97f8d0aaa3703d4a8cc3eb2885545e07a8253022954560a984330261544e02487638dea1d8c1485295810e022c20682f7086f00b40914109886e04240984783820a4a5220ac1f70362072a184c3cf08b6195420a40018f064af40008308a7070cb49c1526581da4992a88c1ed004e031aa87c41f1b7954363ec87e4aa1702849515509809e0144a0e54ff81a235baa72cd7d028e37ba659c53b19652cde28f8b3698af13cca7f94e505ca315ca83c53718a153fe2a08539189e0b9465d4b6189e213cc5af8b630a762d82a7dd4fb1ce60c847424925a9fe249470855058296050c6c9550381ae540604980b096db13c427b941a96d32db45b454ff840607f46fd54fd807200dc70254fb86520c9473554f7a9ee1bb2a7cc0d701be351aa7bc70f023953d604c80c6a9e753c472081f91c5953c610381fd1c25532619894c8a9df17e49b2530b81ea4c2aa76c5dd26c953ae403876b056153a61f48d96a9cf36241f48e5ca9cb13c42798cc3197b32dc29b8cbca9c730ac613853918492db629b8b6ca9c313c427b9418a9bf49643a54dc99c9a391c1b08d409b8737246e182531af5537627d8de8a9b7012c0238db0a9b318a431a84f309ea0c3c22154d7a9ae1a3c3488e50a9af396c3498e8ea9ab162c24154d389e213dca68c21703a54d062db82e52681533e6f483e91bdd533627884f508020bdaa65c7d30de9532627984f5085e0c42a63c379298b0cd417a54c38a6e53067088d9904a6396aa5fc8350ece0ab2a5ec4f109e601dc03a8570a9773a142f48e40a5d318a4310833d25d152e632784fb04a952de6f18ddd04a635f2a5ac20d03d920ce1c78832a96713c427994b18112021c2b854af8f924b2c156416982d605a401846f98df21142a56c2950f76114aa55c153086a0cc423a54a9841e07ba944c14f2511529e0db81cea94b192c3238a6aa94714cc9bc852ca943146410b9254a93f17dc2f885a8a93b0f14242549b85ca51e2a4cc12f087d4ede99b849b276d4f3632a93cca92f525c356847108e6181696d86038c0a))) (q (q (ReplayFast.packedGroup 6 0x4c2432186d90572198c1248585078659c436e88352d7e32522c2c6dd1a05070e98486430db20ae43318249038656f494b8617148e28a42c295d3097a5a320e1c6430db20f7c15c866304921ae43b492cb0e9e20f4b6383c3260a4f74275857f0d9612d425e92dd2d6e2cec6488c8b051a09542a996a70b82070cb0856c7a59620f436c93bf19055afe2ea84bd0d954c2636c9308ad7b175426186caa6135af432182b90cc65afc41a87a90cc64c5436585d5261231dab5fc2b904921d9cb3895bd078228fab5ec2b90cc6092412e84cb2d7a5afc164823d2d760324253916709c205743c182ad259620f436584c916760a347d556bfad7e5af426583d304ba129cb3e84e1059616542ce95590bf95afe36296c6ad7b1b14342825d2d7a5afc04182c12d415b1e12e82c0ad8b5b040ac84e0ad7f132c25396bf2d795b0e2ca859d0bf95b0627095ab09c55afe07684e2ad7b522426584a709c2138c22f83bcad77175456156b98766180ab5bc4b32d6b0ecc271435181760d441c356b38cfe11029f0c28d27c15a9e2eb867f0aa614b295cc663089a12ec95c5625803e5a9a159c2490d6e058cb0e962505655ac696382aaad5f4b24963d2c70d8553562eb94d4ad5b5874b0056ab897624da1edc137088a0f6ab54c74f04a95a9e0398122ad4b020411f53f3a7e620a2b51c5390b725a4ab50c0812d3f0a9c1655309898e4c229e4c82910464c143df93c8ad134f0409b53d78ece1bbc9eb82aaa9ab1704b4442b3a9aa0acab03c6b904460d0cb0341f1842207c249bc2b704921ae41e181632c3a1214407c58b0b0e24dc407561d856e09240b1961cad3b14ec290569b931a4c42b4cc24504b55a5e118828b05955a5606e8d54ad2707149ef89ad04b5537e1228223038a0ac4a6f825aad230aeca34568f85765a3ca34857f126d5a3e15d84c72ce25a3641a86ca89ff16e427f447da60a1f0c23e44ff848a51a40e284fead1749643eb56898aa617f29dec49d27795a1e14d82caa663170492a43538c724cc41a98492ab8f0f64ae3848aad0b05ac1aa8492aca70904b29563189da58c2b41d3dd0f854f5692c93d4ac5b19f415f8902a663092cb1647b1891a123c31593308eb709b43ad87b0ad03092498483c12ce21ea2b3fc7670c2e4912b3ec48b02f2124aabdd57b0b3a4ab2896d12d2102062c7cb567b897a4ca2b3cd2a5279159c635c87672ce11a0634088e0acef495c99043b7876e49eab3ac623088d59ce220843f07aa0c3a956c4d1255959c630b880aacdf154c2ff566d9f6e428c0c5914cacd70cd417d566982c65772525ca4b0a722932b33c5db0a59561e19b82faa4b7496cac356238786588ab32c041007e146221ec67b0879482e1e1920a87b70f6c6d456638766170cb30c4a52cbf0d3c1c3565d89da174c1a3880687af04b41eb810ea7bb13b49ee401380261c4ab2dc49d0932310a1d8c38707620e22b25c2490c92592ab2cc1110301595e32486b32cab0f04b1046178b12185c155564b8782592aa09c4610cea504ab29c12503b20a22174c4fb05d1594624c93ceabb71264aed55cf8ca6573a9fbc1270cde4fdc0d650b78a6e42daa73d4e71cc1593e339852cac9b1ce40f0564b8cde2082b24c05100a614caa04c6632811591e24c9645897e4ca2b0cc3c32c31590e97e83a6836f06dc1425373878219842269372ac8303d408a563f806a00e41f9560182c65802ae8c66b09da0d1c25b83072ba21bf2b10c4ed2c412746016802f13a158f61d09586a67b4cf428145df85ca19342758345092e16c43fa8787100e48dc2ef836aac770fa48b756398b7213f2a3bd47727c958de27685d3100d58d61e9863aac67132ca4656318ba61bca9f2c49727c958be095846302b558b61268030ac57120cb14c58b055d589e17b83829e0b3c141af8f02ac4b1da424185872609588eb0e95dcac4319ac982561f8bb619e4297561d8d721f0c3e4930525961624159561ba5120602afbc33705e5577624b95f6a287058c20c439b860e0e6c4095025a2864094aee5619868e120ab0bd1791efa069483855d5abaa05b2169c2d32c2d4ee633093b887630ec417b561786720bcab0ac02d02d9584ea1a816c9e1347fc1b08f08ac23552428a5089a2623e740c59088ac1f0d0c1b9560d81d202fab05c44d19dd582689990c90336417ab03c5bf100d3dc67b881a520c947ce83581a51eed450eaee83e707d647ca84bcf7920da06948ba4fab9f56425a812d02507ca409a84bd14320c206947b64fab9f56425c0c98f3ea0173f6c80581a51e4558167748e9f034a3af2b01c183211d58061e184bf2bff0d1c24255fd897e1fb2afdd1e1031e4222694cd291a2a14e468f55f98a82348a817c3eb205d57de1e18345090557d639587d6abe7163caf8c59d070157be19b82f6abaf573caeb82f2abdb0b4417955eb894e459aaf4c6530aaa4aac28bc5130a2e0cb416785c505e5579e0ab8122abcb083c0f655e382a604c2ae1d5c30915578629d8d12abbf02a404d8386abbb480c81483e923e9576e1e1848299db342464c84b719d95766a50857524a9575eae7808b0672073c28945258ba60c1c1cd8524abab00a41ee55d38d6e0f0c40555d18f5e10a2ae7c5192942073a8eed1dd203a0fa48e755cd856e2e82ae5c24902c60f1449b93a2ab93129c1ec8169091a) (ReplayFast.packedGroup 6 0x8a292dc2e524b55bf624c849b18555bee18d83aeadf3387c24c9350ac034b54b00510987664422b55c66f2d555bde2b98602adeb0f0c172849707e512b625683808c271ad42ea8343100e1dac41c8613055551de172947727955bce25384e2ade31b6c58056ef8a6e204a1cdc66b07355bb607683bcadd712ec99b56e982c65b9eaee87c50fea1e1cb7156e5893a48dc6d186c2adc70b9491b85e32b155b8625984e2ac4709ec29943f5806a00e41fa4d158bb251d2661c6230c3a1334b119474976f0afc5db4cbd8dba34525dbcbb7079a302265dc5cf158932d665a8cc30a7232ea659ccb319795b7e29d85371a315b7623496db8caa1aa2a45c4cf29155b66338829d057e1aa426a93c4adaf176433894748a23194c28856d58abe180a114c22906e514462ec86710a21532ea65854eaa7b1fb4a3d93caa59f0cc418845118b82157ca9e93130a2217ec96786a6ac275644b0956d382421042a50c65705e20e0ca509270ada30ecc1c156cf87a2128c24556cd853a19dc35456c788d2139aa45c46129155b1609a812f0cea4f02b5ec3370082013407292e08c2f051c07a8616ad5f00a401395d6ad5b48dc1729476ad534f1c0e296a910515a061e284b72641584625b93b6aa27170cb67541381e65152a04c345100d0ba619282e8a72717049c953df8cce5af29e5c64d27954f462659412a46f193491b53bd8b724f7a9c7c33f27a126e601b9512926f16e49ef81c5137120be29c8d168fb70b949c7475b95be2bf41838ac2891b13342c7859507b751d4315848a879b0f3432183df0cc61a1412483db0eb624dc25384cd09c24e2c224957b2812176495992b5056a18ac246848b02ba165416293a30bfa1da496585350fb620bc34b828d277a2ca4b2b8b2ca8131334253957b2c2124de3ad83db0c865a04a429409056e24dc24e964b2d5a28e249bc75b2d02521449b9409ad021d6c1ed86430cc6092435c8579281212d415a92b2926f0f3460c8c31098a24dab46c49d2c95502632183c309325022b40c3db0dbe190c33193b915cd59be24c849d18791d6e1ed83cd00261d6c24e8ab48eb7004c1ed966f056e0f3432196810b761d6c253824922ce0574361882324b20adc156475b84925ac4b25875aad035ab4513566f87b6190c33193b92da12cee64684b719c10f6e59d83db07be1a14a429681094e1334b6284e109c65b0499c81531f560a3453943db96760f6c1e683df0d0a59bcb4084a7099a5842b40c3db15d559be575966787a613449569623894e54c62ce848aa7930c1c262881a9677004c5854937879a5a04618475b844629021edc6430cc6092415b81632c462acc1e6c3cd07b6190c33182490d721d6ca4296b7096a1334b638579878612649e486c30af215ec98287c324851d6e1e684b30dbe2cec1ed828d0c860f7c331868527725abcb3384b52d02133449b43cdaa620f6c59d828d07be198c34282492d9a12cc15b9667096a133466b83cd07821d6ab33c4e12d8a138cb60933902a63eaaa98c4770c86198ca9896ab2cdd1d6633c966687b70adc3ac825d058212cc1d984e710ca170c1a8968d16760a341ef86852da252241ed8475019605647d191370316423ab68c01315d91d66b4687590dbe004c682948919d2325c2629680ad1b1d64321866327730f0c24c82b28eb32cec146801304925a3468582b70cc6522467783c1024e326c13684c50eb21ebc9dc56cf87661802b66d48915d516263e187c9260a4b2c2c482b0ad970cdc23a4b3b967629cc24c86df2d965abc5339681096a1314b5b8b38ad931334b6456cb94e6004c59d84990dbe2d745b894892d6e2d5425a9680ad934ad43159332ad8f2b5cb40c2b70c86198cb4056afa912521457355318c86198ca448aeb2a622b0ab46c0130c86198ca988c9a96775a3459d96a7856e592a59dd6a709665a341e0841b0c86198c12e812705662d6c26683db2186131459d56a7802629d23adc75b27715a3653386430cc65a9c36f94892d1a52145ab953116715a36a4486430026198cb468b5cad4f5224b534937926e334ab56c5bd2d5d5a9e321866315d65a361e182b2acef1334999566f99ae54c463b561189c65b04992c0892c21145e99285168a2b154c28a525b8686496ab08c081077957c68a5818b1f69574e1ce84e485670adc1595485899e5212a98c3c32d59522e272867b087e0cbcb3953dd859e0bd2512c5b114494e4e2eb966ea6a714d4a4544ab895654c2953c657082e104c17792a6a62b104c20b846705e94c2626580fa94530ecca434a058b3a0e22487c6b9044616cc40348658b860ecc19f83372be2243a430d3530d951616b5f84bd2ced0f360938cd681f712c407d43cb85b6105a1e3c4c104d74ec4240422586561bda0e1c4410cfe4a0a009c585262a004a07dc45909c1004e36c81c30572198c124886510c22814514828d0c8a03ec52396bf106e20d43a787570ece59c412b825504da09ac9d183cd079650c40d88167002503ee51485d50962218443282b904924c243658837106a1d3c3ab87672ce2095c12a826d04d64e8c94b80fb286206c40ae82250e1a459c37483c7147d4c562c295bd0572198c965883d0db24c5498486caa62b1b64b5d5309896212d427084592629185e9c981188b0b070c36c8a35038656f4965883d0db24efc63541c38386)) (q (ReplayFast.packedGroup 6 0x18841c3841301d24592bcdc31f063a3a3aa63c4f109ea531abcccddf0a3e37e2bcbc325065639b2bcad76925115e4e27984f729515e2627984f5061d5de61878e68a99f533c6be577587d23662a7ecbc31602303c1e68cc69197232c6fc54ef8c9a5de2a61d7751c7152ce27884f329de4d9419e94d3059252cc7048dfd0bd22c12a59d7890d4613c427994ef26ca0cf416494bd2ede0874a5992bf29a653f418b8685017613dc0f78d1709ce05e40be979303fe17a473f8e211bda0124a6157939c7238c4bb2cd852616371a68bcd172eca2dc2a77d79329de5e0abc9c8b52f120a942cc85910c020eeca3254ef89e213cc19e94eeaaeb0544a969574af1313cc278856d043a5e22bc8cb93185e317c1e68bd8ad174ef4b459468af1f0cfcbc5578d843a5d52bc5c21b2e655e067048d3d06c238124e4cd4306ca39aa05dc9c92f02087405d829d2f135d54bc1c5990b220b243005781939202ec976c5990b224bb2bbfc4f109e6087419c8572aef316d4b7242a185425192bb1cd3b1bc208ac6ee57519b36355c0c58dbeadd308440f65583841a4aa24e4c9c9140629d405d8e3f05960ad455084f128d21dac3fa93bd15ed4df62cc863509e2164427a86212a261804ac1833d09ae4df2b4ac201040a37f2aadc4f309ee08ec0f654dd8b32164430054c382965a52a60c20501ba08e2a31c37b05e9507627984f5086a0c429ecc51f29953846204976a9393272470880bb1c7f18a431b823b25520b141404e118a6a02ec5b5c5990b2217f24e4c535017616642c889c90bf9275602084f109ea0cd4aad829e93930a2c29a80bb0c52166431b84f10b2213cc118821913aa0a6c1638b6b0bf6203470889c925c53846708853915325d8c5284e1194b25d8c6094b5d895e0bd24eac5350c421fea4dcc4f309ee52d4a0e48cba9ba377205dc0bb16151aae36f8c1281772c1405d829d2ea213cc278856d2bc2538470886ab038a1b7c52c40bb960a097427884f709ea542405d89b91196275472d8d99028a38a4a608e1116ca080414893bb0eba03c407a92fb0e1e4a8c6ed811d02d2026c0508b5d164a353c6bb96e92ad138a627884f703a9275658289b92f01232e27884f3007e232c4e494c313a926e605d94d32eee5dbca5984f309e215b412e862909ea1884354936d067e15c499581f527b238a423095510262547401280bf03021354253860d137138a627880bb09e618a42b686210d520cfc2b881f529a65ddca59825d08c25de24dcd4631b2e395c7078e3f1c5235340a2825301b226e2bbcc635026254740788da909a618346cb8e571c1e094c9dd53d98c5213cc27896dd0ad91aae58284f10c421fecbbc40bbaefe02ecbbb84f309e215b49ec9532817700f4a84977f023e4a8c58297831cb61aac2588df925863a5c0a480bb0dbe342424d8c5e8177023c1ac80bb1a9e035cbc3d59701655e1601b82011aa95afe2d085912d7d5e0e58297818c421fecaf0577f960a13cc27b862125125074bbb81ed010e048c07f87fb2bc236f46ed81831bf15df6582977b8dbe2c221c5c33f07154b0e27b84f525855de636f8d1aaeef5dc4a0e57759b0a0fa47185773838a3842bb8c21125515dbe27884f32edb02140418570abc313ccaf052c382d24b0abb5c3372afd5da60b8811f02f64c72af0d5e10a8214dc69255e189e213ccaf08d1aaecf329463684b719611aae314862108d21aaaae8c3c52ba15d960e28a54ac4358843b45763848a193c11181c52622393c12a576180125102bafc4bb276d5d76354833f26555d6ea6b8b00aa170414a855759841a0b2a9b6c62909e213cc310856d04224db2babc33f0ae14db69b68570aeab0cf4b994b6b96e62d9429c8b6aaea7165c2cf85fcaea31b7c5b956f18db25bc2b81d70319914b9619d92e4a7e74fcc361574f88b61a92ba6c5690ad60232ba5c81315315d2633d83d32e895d1e2ed86792c91593e2ab964e8233046400681caae8b013c029844692bb25744ad8030a8ff19d4a3f45178ca6155428b53b381fa4eca94bc15127c508b641a8767106e1d3c41c87410fea16e411182450c9e07149de9297045a0954b88825b0a060c9410391e6ac5358a49375743843208faba0c4c5024e42d2b9fc4cf0da95cf626695c8acb306147dc40ad815a5962affc3c52bfd5c2eb858838ae770cbc1885739848a192cb5857378cce131c365529d8cd64a72b9ac6650d954926a34924927bd4abe1e192aead7f02ec1c443758b1a5afa1b6c3750af60db2b99c4f309e215cab98c82b2e5f1fd49de572da5a607b2b95c4eb0b6e0d0c37e5729845641d2b1ac7bf247e120423f85830c221b2a94ec5d32539525604d8030a48b1af4b1a478b8576132436546fb8ba60c1c27686fb248a4a7c3c594951025145e33c85db0eb2145c2975727857e0ddab92c3cd15315c8e7bb81a320d55c8632f866317795c7e1e68a94974b5c7c5d24bc197820f34606571f879a2fe22a3c2e30a8e13f2b8ec3c502c61212256c38102fe0e121a7c34f09595c6e60a83cd178d5c6625f8d0aae2f129c9455715857e4b4ab87d70f15315c4e56b84c315755c4611780d904595c3e0098bbc96f72ddc24e8b7aae1b1fb490587c50d1e5c2e3fa9236ae130b1c30157078baa2a3ab82c39d09cd5c0e36e8cc4ae0312fcb7c56ff950e0ae454e42298b16) (ReplayFast.packedGroup 6 0x39ac026800d1b1a0a443a28e6f007a03f409492a31ce2023c04c8d431392036c05987090f365164734833128390b1e026800d1b1a5e9c1634d2f9b9e060c6f442919bd238146e782911a5d381600681711b1934be3a284e68f031a942fd868f0bc62c023a2c00d02fa363238cd50325f61c8406b81ae8e1b18a431a8547809e014c2214311809a4f0a0e5c0fd254504a607e9514822b0134bd3401189e613d4b9d400d801a0044723820504025e62006c1cb0022391c0a2800d1b5e03cc18881150f0204a2188c0111c8e13c427b82531c6104a607980471cd600447238145006a13cc27a870d0e261c6495e831729f60c6c7348311083604a412e82652e36386a006c1cb1cd600447238145006a013c2a38d2f0e261d140068d6b008a1bb497d8e291c0a094ca8b81151b9e03c47368d432ad2272472e4e6d89ee13d401d9494801b13c427b800d1c630754702400d9a5e1c4c7368e31039639ac3a28547009e00447238145006a094ca8b81151b9e0014006950b0dda00ec3968d430456071a736c0111c8e2db47029517269a373a697c1cb0f02072c73585470022391c0a28035257a012470d8d2f01164aa2697c035039639ac2a380111c8e051495e804b2f1239a22a3c317064e0c6c96f8e6c8397072c163cdcf1bd20a460c293391ad5077604980d90161072e6f481cb01a256946b541cb8022391c0a281af0022391c69784e90e4603dc70280111c8e2db47188205028a00d427884f309ee13d4a6981d31ce6022ca97977881ef1c8c3af87210e5a1c3c0a280350402094cace8115052e0a44002800d01f203dc33186430dee071c0e5872b0b721f5c2a34011806a0b1ca768011059238c46f4814301ba4c3c391937d1ce60874baa829d054a2f0c95b8e1b03ba07e46aa547989b2122aa0cc5b728f14df61648e31040e37a406e814329da00d49be86f69ccf081ca9740119bd2373ca0c8d4300224beca818e67059238c29bed37d03b953b602497712f26386aa0ccde91b9e507c0c28d6a858f00d439b8e1b00921e041648e3103f237a40a18e6b0bd20b1c9264e6789e213dc11594191c0939760bc8e6e8f0339ac3a2c0df1bd10b1e18b82c68023004439bc20f2551077627984f5062e0b1c0ee82d71ce60c7cbbc42d7843a1a8cbaa41dd862e18a431b862f09e6188416b8e6c8023386c0088daf0276556c02480350e6e077216bc31d29b20b5a39bc085019a1bb416380e72f290b1e27884f30e6e39aa0eec0112f2e36ba008c0111cba07741638e3083bb077406680d901a6399a0eece1b03f2004472e815103ba012401a87450f0253b437681472f4639b2a76c31726fa39cc10e95748f03386c024803509e213ccbcf86ed062e4df4a158e728e8b386c0fc8745006a1e04739937d2f3e5dca3c0d76f0bba08da39bc32729f639b4351942a8023386c3a282c91c6207e40088e6b01c217a411b40119c360b2471881f90b320ad40a881dd0e8a18a427884f30da602ec3638e71267200446b58e7301a60cf4a76823680234df439b878109ea50a4734851f03be0044aa5830a83bb386c0ee979f828637a20eec25d0e6e0774aadc0632ab55e667028b6d1c610776a7081dd1c095e5ebcb9795af2a35aabcbcde903064d2c6e75795831637a2bb9c04903fa1bb2bb8c049008e386c1398daeaab71c840d78de8aaa3026406680c6a6fb0c5cbcb831f25bf50747344e679ad653d46a142d785ae39a26b2c0d101ba3592721c5990b22556cbb885fc9c2f00f4bca4cbdade232f468c4dab89e613c42b68b011a46295cb6f9772978f0844baa4bc3853a5e4a5dcc6290c424db43534b6b8a7214dc58048f98316355a417d7a9095b060c0c28d52817712b4bcf80bb151512b66d580bb178e02ec2788dab1772191c2da88f90c52188441786a70d5214d42d0859109ea2dacb6e8ba12aa65b942568b9296d702ec2798bbf105e18a42d0863509ea5b7423084d909b62e845d3955109162ecc24c8e79060e2e6a47cc0bb1b5623e45e18bc691f302ec2788dab17722f1432084f3177e14e447c85990c6a164427a862116d6180419e8e17178e16d41d98b9305ea2e6cb728ba126fa103c2518ba72c222eca70bc5990b2223e430080bb09e236ac5dc864109e62efc29c85a10c6a2f1c2da83b3289e13645c98b9b09165b945d98ba12c2211645d348f99b5620bc05d82c511f2385c5e248f99b5602ec47b88f9105e18a431086a70d524b7cbae4bc381762f1436f8bc29b5720bcbcc8dab058a2c2470bce430d22399a6d5c0bb2f3207bc41786290c4222d445982c51c86385c353975d04ca15a496d92531b555d7631484f109e61884bae86a683df13cc27b820d03dd5ea66ce81971ab51aae3558c0eaf4f00f427b84f5014203fc01857a584925ac611196b0af33280c2788af70b3216445508a752d1614d42fe9798af47118409a571b89e613dc10881ee9ccf390c73386932f160cfc73054b3ae363332417d4b325da5e6441797a32ed60b24a5992ed0c6a13c47398b0515ee2b54a5d82e5156a136426d93331d2e2c2c24c8aecaf4752cc976882f160a2c2c36f846916115e6627884f315fe2c1429b8af6905f52cc31086290d4a5e6441780bb0586399cbd0ca8b2f3f0adc5505799a9664bb2af0d7991bd520beaf084f109e62c044178d20af3b08642d086350b22)))) (q (q (q (ReplayFast.packedGroup 6 0x6ba139c33909e213cc9b289d52efd08e6006804100ce0ce427884f505ea18d4310955308260484a6985910b420e1c1db8115016e36347348b6106b20f7c27994d91c8e211c1398db71c1608ac05c87070e9208e472894c10bba062c0c1976f1ae24d2c6ea423989e213cc9b285dd04710ede6c684f109e607d4b4a81ff03f215c46ff83b71bf509cea6d82730456367c1198e0684e7565c05c411580ce003419c859109e213d417a85a1070e04546a44233863a36aa08ac00d0672363469f94d31a7a07fc5b08114841f06bcaca8232822b02dc0a5800d0672363473484f325063514025831d1aa9019e05b800d09ce0b1c69c806701ae4ce46994067801a010427382c70c6a188419a957f0826048408f86f9025e097427a84f7009e00c404784f105ea0d6405b84f3022a019c0a58b671a92538413992830166382c71294030e0606c4b264115801a010427382c70c6a188419a957f0826047c37c8d3909ea13dc0278031011e13c417a835907be36bc08a8d771ae234cca99832b0166106c10784509b5f0034020804f058e4ce498e4d39801a139c19a957f0c6a188420986f9009e030470b46f989ce13c427b8d3903aa02dc06884f3001a0cd4a6c88471cba391ca6d957f07be0b1c5b08daf1a9e352469b8d451a7a107c10186f89b5f00341638b61016e034427884f5066a0bd41ac95690e06292c37b4d39801a139c19a957f0c6a1884209811f024205c405b800d058e0cd4abf83df0c6a188420984f329b2211c72e8d39008213c470e8daf228e4c7270ec0b701ae00cc279800d066a536442394db09e213d417a8359058e010427b804d01ce00c4046808f03ea387269ccd331a6e045469c4e6981ba035c69f4e1d9c8e387272ed79b1cee0cac73e4e47829604f46db4e1d8dda4bec0598d371a73060c69c4daf96c2536c6bb8d711abe34cc6a98d6d0656052c10180d71b57107c37c4d6b8096012470e4d0d9ad639e25b4c08b00ea0e9a5b3c14b029239425b0c037006634f2525c1f5255224923dac0df29fd11be747950f1cf90e9e020863509e2164427a86212afe0bd42098351023e4a8a0e9c4f11b56346208dcdbd063e36c207ec4f316c22da45b5854116cd02de1d3800d1ab603f408d81d3016d083e38287b883a737e4314859909e2164427b862103a62db410a8de10bfa378c35385e5041d02de07e80e7058e531c6ee80b71c224d2c0c040b781fa046c6fc84f109ea0cd417a83592afe0f7c1638d3b298e039c02680410c6a13cc3108def08264c6c34781151b7e0ecc0499283160204842f28b69011a378410682192bc2378c6879561038a02dc3da411b858e34ec01983352afe531c073804d0c6a13cc3108d8d1bc2036408d846f1bde104c08a8dbf2a021c0c9418deb0096534c6ee81ff1b5e378c3bbc21d22c911be16383351b1a046c69d8de101b213c427a82f506b255fc1ef8e1105ae35f46f1814501721c0c388811d29a652da08dc4f109ee5344bb140fd809a01042d084f10b2213cc27b84f51bda03f419c95530e8a391c17a83df08b611bc3518e11299a211c6f18d7d070e37ac8ae814501c602640259465011a00c499581f501e23784070945481fb37b402680410c5216642d0859109ee13d43108df901fa17ec2f18e11066e5334bb58d7d1a860e1c1ef80e3013200c4078811b1bc25af46f186a7041f1a44580411b86b237b46fc832909e213cc0708207075e1e5c38887770236045ca188139028a36740468de3283a083c10a95e11bba34342a781c51495391e27884f506720bd41ac87450d0a554c1ef8ded009a18a42cc859109e618846f786a9064e4d942ee860101ca5e74a32837f027234ec22b80db25e538c62f194ba96d313cc5b48b609c5313c42798cbd2de24b747468e990d1e2dac69144538d1e2c021d3c00d08a60e9a70dce85071e39f2229c4f3250637ac1c783951bda37d427884f5066a0bd41ac82c71a7655a438187112afe0f7ca6386350c42114c6be8413030250c4a928d9c88a74c0c1638d3b019e00cc19a957f07be010427884f71c2237bc18e8e1b1b3a107cad4814103ea114c0e986851bba5ccc1018df89c3703040279768874f003427983a7250637aa702c4f325051c2e9418e74874f00341d3870a9bd318d4310935e9b9f04eca094d8d89e213cc6c64daf863a5682385c4f109ea37b419a82c705ea34ec1ac8091019e02cc37f80c58e1603126c6c5f926552d761399792874f00341ce83a71be2533407e84f109ea0ce45ae95529ad73a2420f8db88f2b0f041f943a7863600341d387949a8718d427884f50c420be417a833708251e566df81750f291f2e2ee85708f2b035469d809106ca590c05943a781820e9c24a863509ea13c41ac82f90c420bd419b841300ee0104bb443a78636067406a83a70f2a1f2c3cb87111a863844bb583df093e057c6f28d7d0586045c0a28de29a870e74314859909e2164427986211bca0b0c16280fd0d5234be300856c93935bc405d4781ade24b723a2c59909e21644279856d2f161802163c4f109ea0cd4a3142919d2639e42108db88253013c0828e6c81fb37e46f78ded0c5216642c886210f0100366f480fd1ce200340c98d6a81fb03f46e7800d1ad60a44a928de9031636ba07ec00d1ad606146f4400d81fa36bc026800d1b1a5e9c69740fd858e) (ReplayFast.packedGroup 6 0x2dc021814306b25dac1ef8337008202f493d82390396373c1498dc70252369223cc0b900ce05642c8800904e6046c00694cd1c22350c2d08387016e010c0a183592ed60f7c19b804109e60df405e927b29e20a4c22c88471c650df60068067066e02dc73e94c9283a1c52149c0350652179c1d787970e22548205cc06702b216440048273001a53347088d430b420e1cbb58337008213cc71a8e85040e02f493d8e2100920a4c18f80b91ce90a4e05b800d00ce5334708811b0b22350c2d083870086050cbb583df0396373c6e981291b6909ce033800d04e61a8cbbf427382360034033976b066e13c4279837d0ada15c422d81f5042e211c13980b70086050c00680672ed60f7c0d795230e420c6c387829284e7046c02184e91a62393470480f704e50df600494dc8527010c00680672ed60f7c703959d1c9109ce08d80b703bf010c0a181ae8237002405b80df01ba38d2021c00d00ce5dac2798043017311644234043801a019ca668e111a860d6405b80091b0a03746c780431b220c6c05c83af0f361ca42c885a1070e06bc09e8d79025212b205cc009001a019c70885e91b09010e05b8009001a019c7088d8501ba53346a1835909e213dc1638d350086366416b8d87029206bc39092fb017208aca688d7e808700340338e11299a350c08d8d87076a010a08dc31f001200340338e111b0a081c1638d35006602dc02580dd04e5010e18f8009001a019c7088d85040e0b1c69a80b7299a012c06e8d4306b201040ac80431aa2013497282151afe08ac4138181027a542c6bc4043801a019c708833702b2010493d8d830a3e34d4a668d4306b213ccab4870311361ce404681df042a06c46bf4009801a019ca668e111a860cdc02085a10b220a4c1c380ed1b1a00246cc83b71b1e010c10481fd1b0e54e46c14043816e002400680671c22010c6c38149052634d406b8033066e1644a668d430b420e1c6c68d9901da0d64a9787032ad255146a8934b1af5010e05b8293001a019c70880091a6a035c01983370b2253346a185a1070e36346cc80ed06b20104b5e92e11aa2013c02180532ad235e46c78703027a0df2004c00d00ce0cdc2c894cd1c22350c2d08293070e3634bb580b70012035c0688d4f1a665af45b68d411a7a094c1d9846901f9002600680672ed60f7c0048479299a38446a183590e121dc425085910b420a4c1c383b30b22003403394cd1c22350c2d08293070e5dac314859909b211a436889c88013003414984f30e921c1c00492831a8900263a487070df202dc0a1800d00ce0cdc2c894cd1c22350c2d08293070e36341ac976b07be010404f95690166023c001800928aa20540c7811b009e507495181051ba1046e279928302352056033800d09e6205494195a51ba120566b694c91ae51d260068067066e1644a668e111a86168414983871b1a0d64bb583df016e353c04f95691bb656946bb47159d32063c6de4707809602dc0a180350b22003403394cd1c22350c2d08293070e03b41ac976b07be0cdc020831f0df2373c37694550e1e00240598d3716da013c69e92e12b3a350237cc00d00ce0cdc2c894cd1c22350c2d08293070e36345b69583124911e60068067066e1644a668e111a86168414983871b1a0d64bb583df016e36546a58e97076e050c06b8e7900960c7c23c80b30012560ca2a8b6d124911e60068067299a384414980b71a96035c6ca81432b2d0ede702800c813f035c04f93e72a890a4e0ba80e909ee13c4a0d800d058e019ca668e111a860d64bb583df066e02dc02086350c6e0edc06f87b51d0236447048dd3009a0264ac196bd013e4a8c7108e4d0e2a1c5c08782530ee2054c24f808d08f2086c7418e8508660a4c12e8134876f05d400680671c2202dc1db84ad9af6507c0c28d50876f03a4a7a817501d213dc278941b001a0b1c0338337016e01041db92e1095a1be40c28d9b09ee13c4a0d800d00ce38440748041066e4b840ba8dc3058e374c2798153283a023410d820d1b8a37446ed838f166d1be605b8143001a019cbb583df066e359c6ab8d6f1abe354c100941d1ada012c18d81ca895b02dc09284ac876f02dc02783b7095b12b447c43b7816e354c0c28d9a875335bc0c58db4874f0c6c95e42f9823a1c3ca9a42738292355211cc4f109ee53cca0d8924846735ac5ae94da839703d4a2a406780ce003427884f5096212cc17c416f89e213cc2a0853b137d047e02781ca822b193cb494067816e0034020863509e213cc27a862100ce0ce4aa982f507be104c090835929a60454163816f017a2da41d397330ae249d4027804d0086014434285dd1c8e1ed408f8e7f1c1639dc6b88e25063600dc1c783a8823f20546e981831b690456033863509ea0034278955329a61884209811f02420ce417a80b70b4216441c38b611b1a39a408a82391c7237f40a582732e3608cc0fb8e1284e7003419c859109e213d417a85a1070e13cc13983b326c908ce19c8d8d1c7213d4278955307be13ccb8d812f1c2653646d28049108e08cc7194273801a0ce42c884f109ea0bd42d083871b1a02dc7349553023e0d6402084f72a1200c404797868473045405b8067001a0ce42c884f109ea0bd42d083871b1a39a431a95530c42104c08f83590242010427b8239009e04bc018808f01664bec390827316ce)) (q (ReplayFast.packedGroup 6 0x1f7415f807b002e04bc01f806f061601fc00d830f003200f403e887d10ee2264443877b060e049c4498571216d01063ee82bf10d900ee01d8041278a549c2c7859d0aee135c1c4403f807a227a00cc03f007a256c4b287dd00de01e400c86df12c1006643489650fba01bc4ab84ed0c961acc00c80410ce2573c185858f12921b4ca3a866b056a0afc47e894d2b96235203cc03f12ae00f44ad89650b7621a432587dd00fa01fc2b889530a6e1b7c4b093cd2dca250a01fc07900fe00f41ac83bd0fba00ec00d803f00fa22ac44f83a1047e213436f88a5061601bc186888711320c1c78891a90456475237cc6df11490e561ca91d48a2b06440d1905e86fb094c887430b8ce201fc00d806f061e01ec00b81b1099e1184a4c406f8032006c03f97150e0e56ea01ec03d061600f4434884d11061f7472f82b5115601bc2e185ab00821f1c1be87852e72127443b437d920e1df447d403d902a209c4348515007a01ec03c807d00fe22941be92eb0e5e1cca1bec03d0df21704b32837d0c3a345228ac515114a211c44186f91125211e1e688708a2b00f447288f311de23dc46788df0df2170428a96650c96091446c88e70c3a12641e1865f12060ad4410472f99861cba413c827007a22ccb16886c904f21a4327801900fa09741219287114a0a3441389371099209e01e88b30a6a14e4b0f8898902b58b43eec03d11651f4e33e82bf0da51ed632793d28f0b088c4264707a716133c186403d807a22aa184c365239900f636d8785007a260c18596f0807b1b643838785007a01043da87dd114a1954184872f0fa51f763c288828f6b191c32587b48fa7221c38a888c8f67175cb2747078f0a1c1c4c1892f2de212bc3ee47078f661b644c3870712651ed645d86f911851e1644f878500821f1c44987b510d21df442647b58f0a1ece03785c310ed1e1636c88a48a2b170401f80410a291dfe24c86490b764d443f6477d85ca12743b8477b8ca600fc02085c50a310ae615c97a48ee34f1c6d192468e9311a4277473b808e373a399c97911ca0f3448347318d261a4491a472f807a0104431471589724eda385d4b9248d1c1e2578e228df300fc02086570b8214622a6c4eb260d12b62dd9358894b067c0cb906e89433dec0cd8f36882f1874315841688ff43349fa906288f3058c228d4af08fd10868ac963b201110560a49026876f0c1c949437d91ee264c4f183cd12290cb62de96b0862311a432a86a4861712c43ee42e98c9a4d02163c30f088d0a4eb4d93bc83c30914328849d0b760782139c2e5248d078696382ac83bf131c264894a839355a41c79642816b036411581c90e661cbc3be870305d2002c05a40e781ce0ef20e5c32d27b9029605280ca83630afcb9f41298b6e526a05cc6952959019636c8b4a80c718a42cc86d10176002416d94e70d8e53a47464011802205ec00881750022003431a8637021e01844178dbe80c300ec27b84f50621004603180d901b6003400482db0b421644279806100ca04a400884db09b236746f08deb1be237d4033958308420d9caf08389186501966f686290c6a136405b844680c3018c06d800d0c5218d40308443016e37b2030c06301b2003405c81b100ca37bc0308d9c80cb002416d86290b3216842c883890766135c2528de10da2019c05d931b1c51018606c800d00c2019400484f109e637846f580672b060b3420f95e1061630cc66d877f05ca1ecc22841b180c604a606d800d1bd902e627984f50629018e69d800d801a035c0688d33267253e2006c00d2aa21ed2006c4f7001a13cca5a80d12aa2018c6b880b71ada002400680671aee13dc278941b1abe13ec31484f30c42358428f80b90d4a343a05cc0670d1e35da031c0d12aa202dc6b68009001a019c6bb84f709e2506c6af84fb00760334279833b00c6354c05c8d610a3e26fc97089b91ace09945da4063867600240689551016e35b4166800d00ce35dc27b84f12836357c27d803b00ca033431484f3009e054c970808d1ace08346b0851f190e018c3bd82e906b20ef426c92b50f0a35cc05d84c30615018e0d8806500c61cec39887d303c21054146854c817301440f792e1137102de27984f518f1019e19e8d8c8087002c173400d9aca507c7344009816e010c0a180350012003403394cd1c22350c1ac976b07be02e41638e6902520edc0e587210e46046c69f8e671a89072e05b800d01720b1c0048e6903bd04a605b800d01720b1c0048e690086050c0e581292a6a02dc00680671c2253340048e690086050c6a183592ed60f7c387811b023a350412994d31a7904a605b800d00ce3844a6680b9058e002473480430286350c1ac976b07be04a20e5c0b7001a019c70894cd01720b1c0048e690086050c6a183592ed60f7c16b81299a9e54d408dd2fb0e1e5d8405940b98012003403394cd1c22350c2d08591070e046c13980b903963a147208129040a396a0e5c0b900120a4c0e58209040e38ba149c00d09e60ca418f870a8397046c006806700865dac1ef9523016d02e62c882730236003403394cd1c22350c2d083870172072c149812986fa012c18d81288397002427984f703ea07b4a794129816e010c0a1800d00ce5dac1ef81cb1b9e376c0948dbc852702e423c831b0096019c0ac8591001209cc08d800d299a38446a185a1070e) (ReplayFast.packedGroup 6 0x238c9df883700ba25dc23483730c96230202ec6650c9201741b9c5d10cca00dc01a874f253e148429a86ad05163584460436f80b2238c33284ed0072002417e83071336118433a836d118226ac3258243097a09644bb865524ee0f3c03f82a5088604bcb6293b3005650bc6c042598d660f0c3fe8e1e80b30a7433b96dd12ee1924264825905fa0c1c4cd846106da01644d54259853a19dcb6e89770c921744332805d0d5a14d446085210fca1d346ab890480bb00e401a844908c2266c1e092930f3e0fc202dc6db112e228c12c84c3060e194c332805b0a6a157c40987eb0f5e0174475829d0cee1aa4b6e84492526260202ec813253e20dc9df405b9146194c3fd86db112e0964000805b277e21aa02dc4c3060e1744332805f00ba20e441b87e90f5614842a887d50f72016c093886a80b7016c02f8429084e0f0422b4259910a194c23086750d524c4c145829d0db600dc01a88eb118e192c12182590e9648fc9df40599aa24bd470f4001912e13b442485b70002277435983e30fae257c2e983430de615bc4854001909216dc1ac84f9112e00cc01c88a90c8e0f8c3ef87e10f121d4c43a88b90f2a0004234865500b2128c9c481cb06da251c1a1970506dd0db633a963280b300dc01a899711ba49dc45f828b1ac10006424889711521e542db83e30fbe1e2445c87a50fae1f8c32380330072212c1b9836d1a8a0d042c1800112d65c5c4b7400180b2016c02f805d007200d41fa83f308aa18443dc879900020eb429b85209097125424e896b12de118433a928b09965234adf84dc8f2b16dc1f187df0f4a1e243eb87e30c8e225c01980390f2a21ec1a18d452dde204c1b784950a6a0e74273846908e611c44258605130123562639266917300cc01c834509360dca3cac039006a1e5243ac8a90c8e16dc1f187df0f121e943f087530fae1f8c01c803510ea22e43cac49d0f2922e633b829d2dba191c45c487590ea19dc14e96dd11aa22e645c8d571201235602c805b00be01740198039093a0dcc6a283f50b06112422a86ad0f7214d4000852090eb19dc14e96dd0c221994335887513221274b1f48758cee0a74b6e80392c5a06c44a389a112d6127446a4849914622a401c80350b6a191c1f187df0f4a21d44248d67089211841f883c11109359e2da864707c61f7c3d284b31aa21f5c3f188971aca22744459489110a5bbc43d48498966220423488491acb0ecc2734849896611a4424889d1abe5b7433886db1161358612182589abf0a941518c8709cd354624c8d509aaf00dc01a96989aa700dc01c864f0a0535461e1963e9a97096c727822e9a9313342544d45806600e4b0743e3806e00e4323850281f303e41f1811683bb03640fc891d03b9350e33583070ba612dc1a383c51c320e5a08fd22906c23c4a00bc017023d350600b92e49a7f005c9614d3d802e5d3269cc0172e7934ce00b94a08a23005c2884605802e1812698c017254d336e00b95c686a7005c1a94cbb802e5722643c01724e1315e00b95c4976b005c9714b69802e4b820b4c01702d12d9e00b926496c3005ca4b4b5d802e497a14fc017053d23fe00b88fe9033005c40c4b37802e4b6a018c0170061023600b808c93cf005c93449e3828236aa184c9e3061247641b091ce86130d9c18449e39dfa3bec1af8ef893ab2ab4551839b1551274e1b08ecc939318b435449a79376269c4b3839b13a526e60fc8205236d26660548356879718d41e58008932718d431586310c465a224c3c01706764b322bcc6b30af1260e2e995d0874f012c1d349798d6e4aba08dc0d702350ae62de82b892cb5bc4b814961829206ba4adc6492e0108a62be822892af192cb5449538c925be24a6c649277104562dc8114908f012c423430b87420c2a0d8c67b03610a4e111829292930b2471f4943873a38c23c5c5d50f1524de32696f48737174c1cd49338b6e5ab2497c5b728ed245625d93a490e3065443849078cf65cfa47ec5cd19750f5e12683d691270f3c44944d189a25d2247dc4c527ed23e635c95ca91ef1914b5148f38c9e24da477c64f29bd177e35b85de91cf1af4ae148e5877250f246fc03928b9236662b800891ab16c4b1e400386c2001c38180b30006002c00d43a781be0e9a467d72f1071230e0c28f4a91770f3c22d872e916706440d1906891570fac079813b2885229630e86230885227e773916906c2456244cc30721692236029804f07a62232449c053009e116c446c6750885221e1b28ea691073b141b290aa90fb014c02783d32b2521de85a838f217521c6026804f10db06440c68f4c90d3014c026916b1ef60e3c8b148638fda51ec91b485588664e7a13ac151021209d4097813508764f02426c55b13cd211e18f807c904f0c8401c80df02921bb2412c4092bcd20561e7867510a91f9e04280830ae91f7633085cf060e14ec3c2c5210fce0e5a3bdc27f27b60a0a399c63f0c962092397c65508251c1e06b95448df30c84194921e8aef00d40198eb086170d0c2e7839680ff19d432a974e80fb00dc9f6407b802e0234970821b0d4d01e689e8f6d071e44ea037c5c10abe569a020d4b5050900fe00b804f133100f6324849926a2576a01dc5590bf5006e01c836106424dd200cc18b1d39005e00c803f115621dc37c801700761f7200bc017007e1be445540178082))) (q (q (ReplayFast.packedGroup 6 0x152e0c58191104e423a29fc54b0a8a14fc687404386c2010caa34ed99db206140c18f1e9db33f6c0cb8f229af335cc6bc8191031a3cd2767c5e321193b167cd85e31f413aee78085e31df53a7674e80d701be3bea74ecedb01b644ba735ce6b1ed6033c76d40d59d7603547624e939d3a3a4a753cea71ee9035606d80d51d3d3b1677180cf1ee93aee06b80df01a23aaa75cc4a51c993a9e45991489d4706440c590a31d8655b484f4e9d8316063c7cf4e939e7a064c8454e8d829204f47ef4e73a80e50147cd4e71a25e178c89a4e11a042178c80c4dcf9c22373c78f4dd5866a3752423cf391e9e211c7a24e6f9ed6417c0d291329cdb14540c590809cd7035c0688ea291f319bc47c4dd581d63752734c339059e072c2aa830e93cb22bc2ee96f10dbe27922d2c5930b4a0e1a733d0051fc6062c7974e5da00a3fcc0c28f2e9ca33f7c7fe818b1e51385e0a18e169c9f0514a2582969c9b3c847f5818b1fb1391e0698f749c8315d4ba3808c9b8709946e14e3f9ebe38ce0c590529c6301147a24e2981a6036474f4e23a1b641c40cb8f7c93c7011c4f14e1f8326062c8624e1d8326062c7f44e1983163b3a70bc147027641aa709c13d02963f92708c18b03223f82702c18d1e9d37f60c58191214d375600a956e9b9f063479542f982860be26e3c5e91e2d37162f4903e9b870514a2d811c9b6f194c92a4db580724dd26d7c5910b420e126d5c049008a3da26d1c04b0092449a6cdcd9b238e07fc8ca4d9b840208148c44d919b22366c10381f92375366e6c891b303fa472a6c8c1fb041208148da4d8d9db207ec76e4827808a3b0c84d90a7213e0244104954725f6209a6c2c1492f09360e100955c80b3199c02c4d81857a29e233fc67f088535fe12282932d2e23ca6bdc345228535e682690cd03163d626b9cd73033a061c0cc8f369ae711fc0c281831e81129625084a5030606247a644a19ae612942504d739ea241140d290d89ae30e3c1d6411f873a35c408f921c9ae30d941af8f0e87fb18ec1fe82d280070c840014d67878a4d74b404d6182c61efc92c90bf2481355e33783c509360aca451c8a307720eec40c89e704760b2a2cfc4992ca24a3c9f443db8b4e167c26683da9a8301346a046958656082434a9572837306e40e74d51828e052c0a68ffc8233051412981189a8b04eca8c4b6788c62d9a252c18509492d9604396a4837713c428c95cf005606eca084b218ca25aaa58acf552192062c8244b1389d6091435c866b2bea22024c6c1c5262226349e54abda34247ac129903093bb0f0433793b4939f0c1c40587a925251beeac486fa9303009c4c049c1824a0f840c1818b1ec526b68aa83671dc526ae78583612401268687b8ff504a6438a4cdc24504922c4a4cbcb0d04922c52286c50d28e5264675d8f0b04a63bca4c0c025049d25de1a3929884230144108808c91cb231caeb82f311c925be0eb947305461ab24b5c1bb03a9257e12288b092a3173c2e58abc928f19343288b64927b1ed44d69246921f0214045823e9217242c2f485e5220d242e87385e321d524162f291da920300e401b80331dd923ae55082bd14ed23960dd851891c719c472f82c30d511c2e122968b28d214d43b587690d5a1fd43a7828b0e1523764f8923713e5235689b911304a63ffa469c02f044d231e016802f049d230682c818b1ec913ee45f84fb127922fe819825323d922e627d832527fd22de5bb8243162922c658e824316fd22a64bc87c291470eec1dc89e70d5a17e4165489d819603240138083250d22461028d54911718ec20782db00112216a3687c4910314dc9de487b85ca4cfc9e54875ac92273a2a6c2450a9921aea078b630ca232da3fbd5410922040c091452b8a560844a88458385e60bd432b84128aff13b418387f688fb160c2bf847c90cf088c487876b055d212e27886530c7521263398555102f194c35346198c320ab23fecc0716424ef450c47eb8ba25cd23f1c499068e00f4b0c857d2b69027604e80be83cf079c2ad86808fc3086c10688e08fab2cdc30047af8c82205c34b47a78b8218023cfc6b728111e7634d96ca86ff00cc01b8039006a404c759837f201d1e567898ef50a3e3c6a3c4c55f0bf51d4e33a84612625154632a84690a4319c435443f581d60ef21f9c033006e3bbc778841f1d7d0fc699284de80bb0eec273405baa1a202202cc4c7024e1e9c46a40019152228c000805900b6017445888970072002435d8671279a224432987fb0d4a1124238846106260dcc44288810cd61acc2768039001200d432483c107e21e8c3ce87e90e56090431d83f311a6090c45b43f3806600e401a8307102640d475c938d0bc60dec81c405d80b60174448436f8b3a5b3a02ec8b10aca194c44b803900120174189836f10f6133429a88850736222a1b7c6530b5e4f1415f836f273e221443d886b060e5d021f1c66d12990dce8b095e686df4f1415f86710d520a2c2708495006a21ac433864b04864fca02ec6710d760dba02dc897116219c402d853500ba157c44e436f88c206c4267967324a65b1202ec9511382521468a899b073626aa02dc671112e4f3402d89c112ee521468a962d133626ac48288e30cd6253202dd3cd0ce2194c35286a708e60a8c44e87c70b82176447285fa80b321ec4518001112e016c264836f00b2) (ReplayFast.packedGroup 6 0xb0c2f347079b8e024c80995290e0e0c2481e85e5244138fe04180c89b8f3aec2f28dc69ba7179485e4c3789aa374c08084d9186e40cc80c85dd0302507c98f833f1c82054c7ba4e119e4245a261bc4d9186d15de2bb8e70986f04042ee84670302507c83e939f057e30dc6e2d2d326c60b2a61bc90b1ce2061c7aa81851f2d209e70885e51b8915de2bb85e51889040e61b8bd717225aac6204101904e0404a9982c502ae11a40918025258a11fa080c4d9104e54cc35d84691f9a055c0918025020604046c68e3f0bca031c041907928be230c7384fcdaa66055c091802501963f3281ec5e90611404e834903c9e4317a489847658eca3c840c281831e853ff673886a328e617a41be4e3f9ffa404c71f482789aa209c6e9c181282a583401295e3058a11fa413c47309aa136433886bb0302507c83e9515273e04240168107109654dc4138f5528c235bc6f681851ba53d56738890b030a3e6a413c4d90d7641fc367827b0bd242047aa85dd104e050c8459461071600240fa8e72a117242c0c28ec4a10339c4a3085e91bc141fe35d95270b325184738890b030a061c7cb507d8302507c7bacfcd1ee941a62f490689187230c48550798bba13cc278975712853dd64e08f751c7d3f362f48b149f373e6c2f28fcc9eeb404c7ba4f978bd23e5a1fed24f11ca0ff2834c5e323c540f68ec85e524613fb68d68fed2079417e10b9386a02706140c185e91e8d3ff62f489c0962b2c547bacf75030a060c79e4f759ed6065c82f4e3581ca01ea4e0d0691eea065c86948c3830642f223cc3c508f10f8680989c111860f82127c08d2a5a15c4010824f1095250ea5d89430bca38d2738d16d1ce11006885818321850fde7fe840307ee10046d7863a9ffb0f2c7fe4fd7a0da068c7bc4c45988a44040c190a69e9f387c7eb8f4ea0ef44140c790508137026c05f5073aed6416a0dec24b037a505a838c047216541969c182f127010e561ca8f9aa0b716442d08380871316442d08388a09f41c48bc819b21b54126a0f847e9f7b48bc0c790b88e770c6c39d956503163ef2718c0471c6140fe19b95ec9faf063c7eb50198116406281ac07700e611d2819c085010211d2810c33f0aea40660438474a027270482b4f1187b23e3277dcf11031e060c8744ef39de63bec8c082032395403e0ac82a68263054c0984e8da0da45340cc90d6988b061c0c6905a82631aec098939f0cfa4f022a0c5410a76311209dce8d0275401619883129ffb50fc1c14ffb844653aa7fcc4eb09da344a00ad52d002a05b24b5c1630959219e0b18866917f22fc8d143f992d654ac42542f587f2274417a4ff5864a0c7c90d4ff38cfa0a0205ac36701693fb612991fe9fcb3f94802437d9ff60df48954feba03247141299186944b16bc2d98a2492e3235490981a912e23d9a7f4d6df2bf234427f2d13d04a644627c9cac315be2bf46a18aea97f32a645fc8be51a86300a7aac04b009201147c94f35804e3cd2771cf5521793ade01a803900663ada74ece9d1dc53ece0c6818b1f653f8e09e8149213138c60258e308e770c6c19090a8827704ec7ed813f1ff915de2bb8187030642022bbd0e5031a412229fc53f0a7a1cec2bb90910e1e3f622f3c5e71e5d3bce77d8ef28bcf04f40a4907f0bce426277ac3671de93f66a18959d20ed3a7606e8e9c9dc73a7407080d91dc53e867c683569da31c3c08d94311da13ace01a803700663aca7c6c0292c293df67be8183031243127bed05b031e44327adc8cb2ec627e27aac7210e1e1c8c01a94312a5e42c237ccf7d0df241c2687d0bd031a485237cc1a322a1152618d86f88a7b150c2a4853d1a1d3afe75f8201041246c22bbc6ed0e7615da1e5c621079535e61308267224111fe6bc847e9e73089c79ac02b02d93cbe09e814921213cae33e877a93a313d44e840f5827603d2760c0471d813c867ad818b209d3c6e82c8f1783263cd207ad4550e7603d482248b39e8e22cc84f4edb81be0ca46aa4e738072037c76d4d7381ba39ca23fc47f1ae63d440d190449e27097c82e4e479c8e39ca788d0490312422a787c183031a063c87f420f81ba083a746c1431d193c2e0ff82052221391e0708e469e03086c7204ef5800e3bd40054efb840e07fc1028eef232d3be60e7802f0619002e01c86f70e060d9ca94800b26e93bd638194569de73bbc7764ef1ab2200c24b5c96b03aa13dc31d4eef83ea529c6c84eed840208248c54edb8642355276bc20104a6393a6a2c98102d903ce07983671a893b0602480451e753afe8ca8203241100660c180188ec7011c3b1491d80a20834046407da7de3b5a02ac05506523afc129909903163eb202ac91d00aa3b0403e9099040641ca03ed4310e26062c7d6807d1f013b0610082091d7f41f40c58f8c923b00d439d8ebf04a6425479f8ec12ada011448e4ebf8e7600d475f8f3920f20d94022811b0dd93b667d1818d1e7d39360228f4a9b870f141594d8da25e439c0c19084904f3fec7f681851e4d1de676c8e4c882b1cec20a8763808a3cda2bbc0451e8d105601a94f6823b354420a404381aa15dc6d580431fb640147fe90011ff204fc132832103f61d8a021c13b023a1c4c3bc8043225241a489e81fb1b851de68329139224a03cc13281fb2775010e3bc8705064255940218d8c827705140a1813b20c1)) (q (ReplayFast.packedGroup 6 0xe8c0bc80f2882f129c00a40f380864f141d1951d271640149aa8e31057e057423493490b1e0ad433886850d761b142ee8f112bee3adc161813b144a3eac07990972bf630dc10285e90bca3ef419d83bd010606bc6aa87230e4e105c3af87ff0d3a15c414b82950dc2239412186b30c96212c36183bf1052208c9d69259055a2a62079c3a300864f149aa86c5271619c480293490b1e11a4a8e82bf05863c44afb8fab02763adc71889510d0a1aec22485dd08e2138c1de8083019a03cc0d787270ffe1b8474982050bca355420b869d0ae2239442583bf0a0a127455b8acd086e2b1a282c95115462a9c5568437898a0c0c40d420f840a083a20bce1f1f920c647e140f3ac0a402c0798f7106ce0fac61184c5182d03ce8ad916301e641ba1fece931cdd0e8e02193c5058a010c1d1869d0302136c1fe840b0fde3d521fec90b1ce206248f243a380864f14162818109b6010c9c5847308e211a49a485990b1e4f1433886bb0bba0afc16181330d4e0ff41d180c91ee90fde25088c30bc63df21d1c0ef2eda032c01395ce87173becb0441bb86323612080c6492d5501561b2835f1dc1010e0808171020205d40809355008606ec08085dd0966015426c8d8d0cf2176c27986bb07060e2c9c1841687170e0c2e285092cbe584a02ac0430966136408080430a0a1aec1c182db0012133402a86cd1f1a57bc20383f7286a10da02ac04307064e0c2668337288a04040dd95250da619f402a81590f3a0f7c80782190745015608095250376010c1ac850507064e0c266813b0a0e373c02a8f8d2bdd0156283854b071600d43ac80d507be06bc17c932d0e42015429f8ed08a0b010c1ac81bb2676136426a8383066e11d409c81590a0a0b142a445c79d92062c755454981aa39c46e381af0e424becab48ebb1f3514162ee8b650595105e19f959a85ef374c84240438202133479a8f8d2a6e17740dd84d92a4a4d5406a8e310086406481995f71d6e0bdc36686cf05860afc162813b294607b48108d911ce235542a48f9b1fea062c85e42f78bba171c11f8e710a960e2a021c4d50796119c23583df0202133479a8f8d2a6e17740dd84d92a4a1aec06a8e31104e566c2e386570d9a1b3c16182bf058a584c17b813b29465ba42828eb30aea07d402181af1aaa1c84392870f0e76399ca188fd92121010e20b8042904f035479a83a3058a0b24ad6813b0a0e06bc390872525f61c3c6e78ea32862211a287c1b90a1e16a21d1c0d51ce2371c077801503ea209c0a19523035e1c84387811b28620e8c77145c7a5a60cfc91d8dc48a9717a42f28d0e8717141c7368ec4837704040ba810103761a8423482c3099a19c435d95270b3250d4106863b053a35120ddc47108d2135426c84cd0ce20404a9286bb0bba0e2c2c785db0d9e511480293551f1a57dc165854b0d3a06ec995454b81aa1a1409d8db7265a141c6e781af0a961c8c3928ed9108e1d7c6c1818d1f05141e37c85e31d4d0e2e1c586530c4211a426a84d9099a040435d85dd1f1a57bc1c189990b8e564479c85a8871719c435381012a4a04ec239847108d2135426c84cd0d7617747c6953705ee3acc28384f100125daca6d80112ede5d745dc838b269607d42f38e111bda35f47fe83eb0085179e0048d551ce60c6473a4507aa4e040433886a708d2133435d9435041a517c21bc2bf1a890bde10b80152ede584c28381d10715083624395d48203177408084d909aa08340ab95331ae61b3417b8437067e363423a90650706507c2f38f74886f54cc0ab85dd086e40648198475066e0e0ca0f823f1ee910dea9981570bba119c2048383283e02f44618f750eca3d7c06f891d047e00e41908ec103ea08647908d5485ef1aec234847120e610dca0f8f4720e6391c17b4437886e401423486bb20e654cc7a38f75118638c423486bb20e611c42ee8e4705ee02f4780823f0d4e07d494a87651ebe3c847394f5f8bc6388a21bc4690d7641cc23881571e8e1d6421b830c9e8f1a741b94f219fc6178c79742f787060bdc01695e69e0311a4ab195c09c8f194c8b095c10d4d35ce106953302ae135426c81011ae638a4a0f83831c831024b654e29aa6611fa6c6c33f204215d410b956a9ae7135426c952720925112106c4d91c52507c10682bf273e390220bc37d0bd23f92106ce29020202f426a8e47283e136420b82c90419105e96985dd05964e3c4a18d73082e101c098847e9ae7056480c8475054e0cdc33e8d8c841b35cc23f820d2a2a4e7c0838ff29d9f0094a8a4d739ae611fa75dc5e91d8935cea8a8153273e54b433e83371ae5391e714810108e211cc05e8e47009e54549cf89e7020e0afc165891d282d391e714941f09b239021fcc3f92acd390623f8e33858a3dd2714c4d503013636af982c30da535ceaf986d28af319242bc482f905e5d4261bc0dd1c51105eaf984170da528162c78a04938335cc72348c39382230c0c28e3291873d7c0c18f468e0f0a7415f8f2a8bcf03a4780407b81d201ea205ce711216060c20585778bd23b3a205ce711b1a17944614101986e54cc08083fb858a246423f4101986e055c2ee810109b21aec26a95330aee0cfc23a8dc50e8a102c1fd86cd057e18ec4c080cb1ee915dea9981570bce11d419b85768bcf54cc204857782f639c44858e9d0e0e4bec39081af0aee) (q (ReplayFast.packedGroup 6 0x4f48494633a1b2066483746278c4e18cc1414ee18bee399a768cf8b20f6062c88f440f8c56103a762cec51da11cbe1e8872e9da34eac5424ec5857a2a1275fc64b0c922d323bdc6770ef53aee71a8b04912f06340c88f488f2b00cc3ca88969d7303ac04d4eab827e41aa751c6490c8e192c5a14ea1853a1ab2676c5bd19d93a4e15d82bd17013a36a598d2c9ceb0a6c14c808c9ce72f5c62e8013172139be15d8a9e9cdb13ac35c82452bea491a2a6c6b90a9939ae32a93889173080c45c4e6781d60272637c56918dd39967bd81a320dd391e15f92d31e565d6413f4e3585762a6a70fc20703fe07e48bf4e138bae360cb7b4e1180120d9c1af8d469c0b072c9c992829bcf3cd47c681051de1374e18f8325243937368258f570316432a6e0cdc11d1937166e2818d03163eda6e2d0a303223d2a6e0cdc1031a060c87e4dc1a0ae061c8514db786360c8490e4d919b2244c406c8ee69b23037406b8efc9b1b3bbc75f4d83867e0cec3014d7580120c9418c8e7c813f0d8404f4d738c8a190c5a54d5d9fa606148854d598b2a16743004d45ac021f02588c249048a2c4258ecbcf142e2ff43be8b1c9a1f16d44a9483190621faa676c5b513f1337655a94ef15ed31d62ea85bf044651a430992cb0c1e4c9a637c55f2b3234f21a6c34d070d31260268e34858f14bc163434d869a589a46dd09711b6430c0c58fd29847067c7b74ba9a3f240e412991a8967723047b98aa3a0ce065c86848c191823d740c59050918306140c18f448943129425088c1031e3c5a2bbc5771bee37040cf8d5c8aef15dc6ec81931ab115de0c281891ae9093e0b1824e83a3080c1048d9103a2460217bc57705ed0d4eb42835291d723ac6fb8dc10342379a001c0db0005072618d81c893071adc4c1411d82860472252c15d0949289635b965c8a4b19ac2924a0583ee508a4d6c2051dd925c60a18e1286db11841b6490b842a073a30bc0350c2d1e162e987848037036c00d41c981b60722482d17703263f52475c8eb031206546e648eb9cca061c6ec4515a25a145479e818d1ed52396b948ec291bf0aec47548db831e064c7a548d78312064c7b148ab83ca0a1237cc6f91bfa381244fc04b008a3f12423d1c704a646221fcc9d107f1209e02590708fcf085c0e0479d8c3a59d22f4ceef1de515c676f822b2225152632a86a681a7034c7bc45419e4e3e541298f7e8a7f479448292328a7b034406e8f9c882b1c3ca18811b1d8d102e785910f040244aa202d6ff1611039e2a080e6880333b420084bd097231d2200cc81098633521fbc3f7080231bc5fe840380262ea2200cb3b19f10fde6448cdd096e33d202ac055113d0e16782836506ce47c21bcc20b270e0a0202ac0551359086e0a1902882ef00d48f34131826210040c4818f20ad04c686b906d033645d2079d5a509c5039ea838c488087010c0798157271617740bb80e70262086cad596c102e654cc48c83f6843703cc0bd80f3080a10242ee804301ce14fc50282c50dad039e0bb80f302ae039cad585dd00864e2c81096c102e654cc20540e782ee010c9c580f30bba086ca99941f108e039a10dc0f3080a10240bb804327161774a99837901cf010c0799533080a05dc9c585dd070a039c10d8566870b010c079840509c50de66c68383076a1e7210dc33f0fce17a2073c33b01cd05de1c280f302fa010c9a4859901e61aec33884691e8e010c079953309c64ce42b340f381e6010c4134131867e48ea079c5dd01e60de426d804302622464074817707ee086c11f437980864e2c201835901e604c4802891906f20dec0ba83e11d721294250876520ee22ac78d44038262010c2ee854909c50e1602182c5278904c6079813109b6507c0bb8f7482630de419d804301e60e14098938b0bba507c42383bc870b03cc021938b0bba4f14a0f9005070a0cec07583bd09b60d641bd83fd02ea128416180dd1f5608141f08eb9094a12843b2814320ee0fac46f4385808603cca0f8f7502ee138a098c0eb09c503ce02186bb01e615c420a8153273e578c33e81070da21664098840308ea0cdc1c244038b3250fc2018a04882b15c425980430bba03cc9c585711b1a105480c90330a7a08fc2b344158086105429ed33909c510562b885dd01e6010c9c58d8d267612a41ef88d709c6119c23583b5123a3b040c082c50592005479a95ad03ea3acc2a58fab0a7a1a4420a88db1b9e034406b8ed71d41236e7d5900b12e2393a20ac13b1aaa402c4b8841491af15c42ee80f300864e2c423cd8d0acd15c60218571104f5c9c9cf48178962138a2b8c0f30bba15c440b84b1203240cc11f48178bba15c42a483788ae3010c9c580f30bba15c481990210f3b03242b3457181e6010c9c585dd0ae20cfc3f384b10bd30ef427145718962010c0c093550acf0ff42f2854b9e9e585a2a4c33b2dd914fe27184672dd9141e7be904e886f474c2f4922086f3010c271424f87861142079c043271611a407985dd26920e149e282c3057e0cdc2ce858f12a20ad433886bb089210dc1bc818108e60ed40ae8f110762141c32985130a6a159c643824f10e60efc29f88db11ae4f24474453fa7461dac3f4887f1112204c44d4507abde50dc40b43858b3a163c50284db0709141661b8e6a886f010c0799349096651121d1c345007903ce02193c5058a) (ReplayFast.packedGroup 6 0x5142f348bd82f200fc26d803f0d4616642c885fb29c21a1431485a10c6a13cc27a846109aa21149678493017608cc45e896d99a61b6c96e48bd801200e46fa8e831d32365c707800d0bc63caa3dcd5831ad5185e6f48def1afa36fc6e588bd0c2d03660068de101b234ea150c3e507d6364a0fcd7751d1d03860068ded01c2378201fc6290c421aa401f82a102aa377201fce091ada002416d862909e213cc31086a525d2019c10e9365077602dc01f82331ab60044a698bc30f7207e40fb94c31c15248e00484f1124625b4172899c854318a431086a91ada0a840aa862909e213cc31086a525d208749b283bb176a00fc7174e0186861e12150c6290c421aa46b686850c5213c42c884f309ee1884a7086a525d2019c10e9365077602dc01f82331ab60044417804d054252a470087b89ab739dc00441c980120b6c6f68d3b00aa37ac0e48d5a9bbb03fc317812302e6222a0fbcddd03ee377a705c685001200e40d78d550e464c0c7158e0b03ee3892717c04d105d1ee67048685001200e495e8d550f7237bc6e58e2a9c0300240fc97651c7137fe700969503fe37fa710c00906420c8c73f4e09aa0a53926b6c6210c521aa41648d6c9b97002416d94ce9b1332bc6358cbf0736328a6b6c6210c521aa42cc85910c02139c0bc817d0586549c6b680bb1c6a1b6c7374d6d8d0a00247308d892616372a37ac13f29b6004400480391c121bd418c8d6d1b62062c6f54e098ffe1b92700d6951c5d1b1e70786c71c0137ee71081f71c1107e60ff81f91bf5413e28f899e9b4f16642c8904f0bf9367603b80752e6504fe6d38de3027e36726d3c13d0292369a828d7832f1a4bb2827d78d0c01412e2ec9028814b521c81440a38bb2170c05180a48f4f17643d35045a73a2a12821c5c10b8650e4a6286029fe708240fd820122fd3e2e1938ff29e7f3e2c5f84dcd8d7a49e2052c0a50b5106666e68199031a432a6e6d061030e412a144cdcd05123db40cb9060851306140c18f3e85070a241414ebd83463af281ed13704ca448a229c5e508a540e61f0876506be230a6fecfbb1bfa4542817c08901160a9a815c68f0d2647b2814c60328a2180273bc319064639da739ce7318c13b8e3008eab8c06175c2b9414d829a3b8c755913ea04f085c99881d483db0b040f686830509405693e830e92fb4054349897ca0473164b788c5aa0432ecc6025015a04e1a3c81544558d2611525e0cb0129fa5bc45e0500fa2de1a3c8bb50058cea5614221497d8d2241022cbc59712f93ff6129911684373ff40a4821a9ffb45040a290089eff2c2c7bf8a9e9d6b00d40198eb49fbf3f7c80a826720453fde1e784429feb07fc10281f922f53f6e115929a92e307e410291b8828325c40a04f998c3a188c2204f17a08648d41f492269c2f0c6418e922281a714f40694d51806a00dc7fb41419c2e3c5c0a08fda823b04746a88f98829b052c0a64b9b97362f9a7cccff5227d0e4e1c9838d1f313fd60a28149200d3fce18e832324353c4e78990609fd3085c0e74cc595a62a241e68a9e97832f046624eb195362b3c1e68a8480fb01f47584f8f809201147c741bf8cfa09fc14181bf2e593f8e32883c12c410ede33583b69fb3088c35c9630915322a49944fc99f925a2a7e9d0051fa53f3629a8fcc8f1317043c445658ca615949b84cd399a612f425c8c7299a731fc2618cd29faf5c4c25c84bd15713f5633586611a492d4631f864b16a13f4e96b83149f9b4cec6944cd598b21b7462e46fb860e1bea5b9c63f16e6192c6964ba3974632741e68cd49f930ad46bf4bb39a120f345d94fc58cd60c1c25b8d67089a2a727e1c5352e953ef61a3834517912e5e64083cd172d3ee6a5f93de99d713ac92d4ba599d62e946514d299fd234a27dbcb0b16061b745834fb582a204ca7cec6ad2b1a0b2a201c40319e93e5e36c8c009f2b1b646404f8b9992004c5cf4f7f9512004c5834f7d98be30bc1e68b929737326463683cd17353dae36c8ac09ecb023459b884c9ec3341436f8d089ebf195c99846198c3258aa7aec3c50cc212dc18393211ace1f143f4868f102512162c4848492f320dc41a967912f10a26af282889eab0cac97c4f4f860e1e127a5c2450c8a162635c85889e8f1a3c34891e8911718a44454f3d878250ea79cc6730ca651ba799c66f04924c12795c14311713c9e01795369e4316542ce85fa9de718b435349ad8c4618ac35341d1935a07448cb81ff239518ce3198ef3229d3c6e0cd90cd034e411278bc9711c2e401a0e8c20703a136be00482db1b5d08368a0900904a64472086c10d0419222e31086370c6a222a053c0a71e713bee2b1856101193ba677d8f6c937307fc10289b90416464a5b1cee922963ba486a819d1eed2d660278151053e04d25a4cb6316b22d244318b2e9e1706440ce90d68c673bcc3194f0588220cd49cb4f018aae5ba2455c62b0c7222aa44bc8972e450a1e00e8021044e0a1a77ecefd030e596277ed0ff03223d92779cef31e1e41640ca904c8337066c0d090629df7432c0ce9136820f041c13c81369dc317c47704ef3830e060c8524ee99dd243ec0c28fb49dd3061c0c88f609d5f38747994e199dd238647574ef19f7242940c5914e91632c444584dc59b8a3f5cb364eefa05e48320a6c14102993bb6104952e829b05348304ee38292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc03385fd0f7224645b694b5124a002ca0094d710d632846568c6918565844664400b801200e4008882f257a002c0ba87131a6a50c469b409f80063a240048d9507d239e40258df1001a38242ee80390b32164403385fd1d2e2db434788b91c19018e00184e71a7e138405b862f111618a431a806309a64a2422140638176000c2738d3f001e138405b84d30836027c05a8e09007e16642c880670bfa2db4721905112920b1449294d72dfe018c6f2409f800600246f88e89013e3652033ce091ab600fc033978d178e534c6ff8d6b039237bc6be8de3296e1a4c727400f8006138427380b7073a12d40fd80bb099e003c26780d9aa6605c499c882e801f00fc27984f10ada356c31780031116002470480d9001a07f405a813f1b1239f46cc82332886546c0078ddb02ea353a119c03f001213cc1ad849b18ca32746548cab0fba32b20fec03f09e613c42b6862f0006222c0048e891d2e36541f4813e83f700fc27984f10ada18bc001888b001207dc0fc83e5021e3a3a0fcc03f12c907de01f84f309e215b4001810f1d2d027e1f487b7013d07760278053007e3674386892308de13c40e9816f11b227120e9c70d007e3674029804f09e213cc4d189c3139a2dac237417381da0cec5b440d99bd2372c09f8df8813f00241f48323001a548a031cd5b0f72072200dc03f09e213cc0878df8800705f400184db09ae006c03380b71ab61ee45b68e091bd200fc00482db09e20b14164806329ae292c65b81c91195006e0be800309b600fc00480390b321644704801b077217f46d39733178e02dc0fa82171ab635ac0bf80d90dee1c8c00184db016e356c7048179035e077200dc4db0b3218a426b86d1017600fcb7884f309e215b46f4800912ca34a40fc400382fe000c04f801a821f5bc469440fdade2335204fc5990b2200fcbc785fb1b5e18a442280bb001213c4258809e803705fc3148599000621142c8944f007e13cc278856d128603f42f4803f01765bc427984f10ada36bc00482db197a408c69489d71b920b9416e8df91d0a353c0a4801a81fb00fc27984f10ada250c05d96f1058632f46948a5316de35fc606400382fa000a04fd6f1197a25941728cd4800705fc25884b3094e00fc31485990b22027c5b682c505921b4c27280bb096a000c2fd94d701fa5bc40e940039c12388401f800909e213cc3a2856d0666177472187b9021e37b469d8dcb03ee000a087c00905b600340b997811b0a372204fc17902fe12c425984f109ee075401f800905b618a42cc84f10b2213cc300810f0ada0b0c4a18f5b0da6027c81180bb05ca32f20eed4b70c2d027e004813f1d0a36646a7809f1bb504fe01f84f109e632cc09f40fd807e13c4279856d29ae03f45a441c9801200e40068d5482e705cc0fb81af0e4a1e641d78dfa82e7002401c806d1aaa1e6c1d78dec827f00fc27884f31969043e01f859909e2164427986010ada250cbad40e187ca278a05ac2a1001101ee03d820903fa385203dce5b03f638b2030c173094100fe00482db01c2043c05a810f007e05c40ab86290c4201842388c490b4601ec2d080ab002e20ba087c06101c200fc31486210796043c839806725cd043e3148621021e04fc97686a6827f043c2ee803f00c201ec07084730c5218842388c4909e613d423092cf0f722db4342800900721a8c03381c901aa124c0d785e70e421c94393806b25f61e643ff86e70d6622f470883af1a8e55a46b7410f80c20b24bae407b88e211cc314862100f60074b0640b582f60e22030c0e109e613d401f8461259e002401c82db0c5213c4310846900c2043c6ba86a7046605ec39b94e125120364a798f5b1aaa04f46dc8d371b7a36946cf80b51b41043e01f846900c205c427984f508c24b3c00480390d46534c6ff817b01b24a2409f94db2eee5c6c0878de11bd636fc69d97631bbe0c640ee410fa9b6002401c8d55063236c40c18dd081e330a4b378c5880c300fc23480e109ea11842d084f10b221bd426c80f10d8e0ed41d881750c521884353803f08e22d6431a8637021e018425046c789e613d401f8461259e03c431486210d4e08cc23986f508e216442cc85fd29c213649a480bb0d0a002401c82db09e21fec15182c31a821b1c9cf83f507fa00442a58f5b0bca22e40a18dce81e3166401f86f509b24d2407085a10c6a122c980847108d2118435194d3117a03c42b588192a1224c616082ca81e3534c6ff84f309ea4b3c00482db09ee52f4bb7936d1ad60ef4b5f803101e224c46be94b707d62992498c00d0926002401c8d55035e0c643908d8f0e1e0faca2046f58c52166431086f50d4e24c416195269263038401f84690b321644300800905b6416c37a8943126234fc271846109a524c600484f1130a24c417289c28deb038427185990b22180401f84f309ea118496786850d46534ca5e976f1bfe34fc26986c52a4e010c15f939f01921bd245ec4e91be2394c6ca8e0d0436003407b81ae81c305f401f84db117a18a431080e10d4d124e0a181491b0d038601f849302f20382249c59909e216442798b6d042e1804bab40e181c222f401f975d067e18a4310847318922cdc027882e81c322f42cc85910c0237fc07088bd177200fc31485990b4218d427984f508c2135442292cf092602ec6b5896d001200e46fa8e571b2e) (ReplayFast.packedGroup 6 0xc14344f180063b82274c0031ccd124e0018de68917000ca9d447d8006143a099c00302650276001809c86e7000c1b9446f80064912215c0032d890ffe001961287eb000cac843e380060ffa1e5c00328690ec60019562875f000ca4f43a980064f021c4c00328c10d6e001945e86a7000c2154333800616a2198c0030c750c8e2de85bb144d0bd65d18bf485bb31c45ca8c6307c62f720b9cb0716062bf43ad817283b7076c58042d7a77e2b02150d725177d0a464bc926683ef4b740fb4275800619d493b807f04ea0966734844284730644847423393e22aa440f8a8c841f3e8c7c882651e8107f62e085fe83f70aec54e41f993124be20fbccef0976342a0f7d02b1e8e48620eeccbf246e34420edcd05175a004c5ff41d3ae1e349a0b9c65f02e507263e187572e420f147ae8a99177a0924b0e8127056e1a2c13641bb824e23ec829419d8cd61bea0cdc1db0a450626757900a82e7172cb4e416f82de47cc0c9818f1e9105be7e79170827f1b1446f4119898e4ac205ac633016a3c6c787904c821f065478d40fd81fa043c0d0819503523d42087c0fd1dfa43640ce8f7a81fb03f40878c232199043e0c481931eb103f677e914e81ef34b4b058ccc81e318944e440e78db62aba070c0030d3e09d2004c3210011036681381ce8177193c73640b78c720d4a01fc4af007d02d60c4819a815318fc6b9409f80d61cea03dc33705e9019e3278b1280cb160423e40418c92096201fc5c51a6500e615b88f8803702a47d040178292083a008c4b71acd003e26289dc801b080408c400b8c9a21ea004c36101b6551c97e83ae800700fc31485990c6a13cc005800d001e1364ba286d1206a02ec00d8003076603f2001c00b001a003c26c801b0022166431486d10176168431a97450006122c01f8009002e0d9c01c80f11a9900e60058071003a02fa00dc053009a18d43149745007e36740278dbd1aee39f49868e98802318d43149745007e36740298051009e000c2798e971c4e39e4148904e801f00fc6ce8053009e000c004862f09e21c34445801b00220ecc007892308de00e424e82e5138d00e600f801d007e13c462b898b0a7225ea008c01b0c5e000c445803f1b3a014c028804f001218a42cc81d30472004409f816f07ca500c43a40119aea004400480391d1e36f40708e7c80371c3401f8d9d00a60144027800309e63a5c7138e791a1a413a006c03f001636742cc85910bf6003200bc03f09e213cc49a892d0a7224a2007c053009e00fc6ce862f0006222c386892308de01442798935125a019c2269402801b002c001800905b6416c006804f009a02d400780e706be0ea46f6400f809a014c001800905b6416c01f8d9d1d0a35dc1af8e1b12350036001862f11160772005c003007e18a42cc85a10c6a164427984f70016003c26c848b0da202ec04f8065001a37e400d83b30bfa02dc0b994b52bc2378c3488d2318a2126c67e400d80ca003c005809f002e02dc6ba85910b3217f43dc817306762cdc0068009007218a431b84f309ee04e40a9804103de01ec6aa4017800616842c884f309ea036480a80d90b3218a426c86d1017600fc279801708b203dc07ed6f11f9903de2cc86290da202ec2d086350006122c01f87811d31005e2cc86290da202ec001803f00120b6c31a81f907d603dc0ab95ab088e5afc00b40f7807e13c4279810f1b3103662cc862909b21b4405d833b001203641b383f5007e13c4279810f1a9d036601f80fc80cb027c2cc800b001e18a426c86d10176168431a8003091600fc16b9755010e07d410b80b701b237d4032845901e101966f185990c52136436880bb0c6a00fc00495ab088e4a246be94b707d6019472740d9801e00fc5e3800b016e35acbaa82170b320b5c31484d90da202ec2d086350006122c06c845901e200340048e7b1c1e06ec72b40f1a5ba1b6420040d9801a00fc5e38d6b2eaa085c0fa808705ae168431a80030916166431486d12602002401c84e92b56111c94484931aaa06bc18c8e071c9203dc6c7409f8b32002c007862909b21b4405d8003001200e42c884f309ee37c40fb800d0bba02dc73c804b0632027c74b85fd02e652d47298e2700f6052434893d8813f002400180b71cf20c6402585dd1be2003401f80392f1e0b5cbaa8e3b1ca607d40a4924c801f002c27984f5001e0cc4187400f813e0364001800905b6416c2cc8591001e37e46f6835f0bf6039e01f84f309e2039c6238b6b189d003e00184e3001a027c06c800300120b6c82d800b0c6a13c427a8621001e0f7c22c9315039203c40bd8e1081e316642c885fb00120b6ca7d800320b6112401f84f301fa02ec0218c1b03f630f46278d431869003e04f85990b22002c2fd80d90006002416d905b007e07240078e8506be03c407e80bb099e010a0fdc03f001213c4279835f00c6311c627879716d61dcca268e7c8393000c69f409f813e002a06cc00b016b000c04f8e971d0200fc31485990b2217ec0fb85e301762c0436986910586394a04fc03f0b3213c42c884f32f1e34ba033c03f09e213cca71406386be0eba007c03f09e213cc694813f11b2127424c8c388017000c27084e700c6133c06c800300c6139c69f800f016e027c31780031116139c00783b3016a382431485990da6138426780b71ab600fc278859109e6)) (q (ReplayFast.packedGroup 6 0x19e45db844d0846040a0e4d485094e12c45758495174a2c1c56181c92d0108ce02080e7097a56e472f84d70466155c1354233ab72135c25384b12b72397ca42826b0a6a36241598aea8083039c25e823309621ccca4284b300820b7430b8aa5276e12b40b18be885bb12c42538ac88083521425884b3092a18d402084d7256a4e2c32d82dd0e6612942fd8b83170e2e3c7ae8b8a894b25343bf86068083521427284b50a2233b4020877f094a2dda2fdc7ed0de220b49a7863a808333b43bf84a517a22f245e688b709d619bc02045118bb21704a4385fb0a6a14443bf8b83170e0e6c5c5463b9422283c5048f5d141514463bf8511129a181a31ac4a70b6108ce07384bd094e12c425984952b72135c11945118cde19b461942338a223a8c72f82b52b7212d4135853504662b2431d896b152108ce31a877f046518d64588b1d065a1a2a25ec4bd161612f42588ad3097a2a2424a84b3097a19a431a83c309821b446c08585183d1b463f686f110764efc5614635894e2bac25ec4b10c6a12f408046c795ee521c57f46ab8b76256c5f344bd8c6a12cc25884a7097a1aaa29ccafb290e2bca25ec6d91582175425e85388d57129c353c6d915d11a7e36c96fe857330045d782b914891a3655a93eb10561e1cac582e515ed18d607384a7096212cc31a867a8d172884a7789f88cf70b0445184e51592145c197417387863a8c3bf81728c772f2c40f8a1e8c6f2fccae686368c6b039c16086351146139231ac4a7096212cc24a84d70c6918de5f9881f146d18d631a95810aae0b243014635896a4c0431a8637078619243bf8d8102e705cc54c881f144518de09f89f3103e2a4231acad50b031dfc55a45178ea6134a1e3cac9065f2aa457189f70efa29a2135d70916c105ce33287eb0b0a20dc5c193f1164d04062c08b0881cf04041e3810101ce05cc19784a70a2e09aa197c4a715cd05ce08080e709660cbc25384b1092a05ca2d8ca812e3e2ba2135c6df15d105ce5648a8115ae5a9c54a410181ce04042598ab30c6a09ac28b81b12e2a16c40b987ec8c6b12cc19782b304d516c625d84bf18ed05ce3e287e902e50ace56f8a89153e2c84539426b89622b4a083cb9f0cc6328c1e284bb024e4cd43e187570f5624545f88249056e0acc346826c8203039c25884b3092a04040838b0104d606c4b939715096a2b3c3bf8c1b186a3d74627426b89662a1419784b127522c04259826b079a2f4c5fb96eb26b64ae2135cc9f17da355c61441078202039c25884b3092a16bc0839727096a09ac3bf86370c521b7c597426b954a1ccc4b5826a820f039c2598107065f133c33d938b09ca4c94946832f18f24b04b394107820212cc08385b10c6918de36f8bd48c6b1b7c5584607979a2f247e28a9885bb12ec25f82dc8b63192436f8a9d15ba355c5434107820212c42598107154909ae36f8bee820f09ac31f8ad08203039c25884b3092a145c2d88107150a181c6148c3502022f4a303ca85159e16ec54d86490c525aac5a745b18ce2133c9c584e529164c94097928d005a31e228bc29d1d425c5415f96d90596194c487932a820f12c42598495020e2a942d78a8d094b19243148b0d2d562ca2083c0e70ce21aec25884950c0e4e2c27293c52672041c2d884a52dce577428b87c28b6316c430bc4bb097e318a303c6710962125425a85b10fda1f143e187f50f0e5b8c28bc5af0a2e2a5c3148a6a8a2f19242d786710a2e194c35285350c0e18a453396ab14b9181e32483c30d6e2a643038b7d27e22c6a303c39b2cae2c5c1218b788b6309ac2d886090f864cd22d8c26b0c962c3c58c8b3f024e0adca35426b952229f46ab8ac681cf129c073826b15d50f1e2538aea84d7039c2538ae70db6129c0738aec8343198c9f040e7894e12c425984950342039c55980e7260209ac5698b030982173436e83c705762184303865b160e0a7475086a90a6a194c30b8af4878f304433b829d1d422c8c35485350ca2194c30b8c0884d70d1413583c7181a2a149d89668878f0d1413585b10b9a0d1474984c10fda2184378860f0cd21bf45c08223142509ae5f88b9f02c60f1a073c0e704d618d432486db2de219dc14e86ad0d5214d4329861715e118d62dd834509821b6c5f68163057649ba135c26b0c920f0c26086db0fda2a149d393ae84d70d1426086db150a2fb40b1826a83430684585462198c2333433b829d16ea1ab435486510a6a194c30b8d1c8343068425884b3092a2b543108c5b17b216bc317cb330c53058c32482450d8600f4411858b27a9188656a85bb068a188435585bb068a192433b829d0d5a1aa429a86530c2e302c310c1630079185e1a282e510c6506425a95d2834312c425981a118c230bc5c98bd90492058c3f18c2083432c2c25881a08bff058c0f08b7083432b543bf85bb068a17fc0d0803c8bff2a8453a816303c117a64318d1c8bcf129c26945a9999a168e61785a1969a3294325975e8b3316dc2df89f88b231f0c338946a8b032b5455083cd151514e654386692dfe2ac4574886115a1041e4c99491026a041c356884b296105be0b785390d1e160202dc05b246d16069b1854a8adb19ac7a7453982de1a4c7d54523ade23d82201c40317f9143e142815b042113de0b1926e8007000c6e644f58006514a051c003014513ce0018fb4850f) (ReplayFast.packedGroup 6 0x19d4230833108820544137842a877f1d4c230806f0d6219541e78357039609d440a43578caa1184258937e845b118403786b1092a08b432a83cf26fe09d4270422d95d6118424a856b069a138425a805d16ba1a142ab80010ea6521424e8973194e32a45a08cb111460ad43f58a2f045a2faa1a6c5690ad6155c29a8753290a118403786b1009e0134011801d00e201cc2de8893111a12d41ab834d077e135c27a82210dfa110c2c2849b093a25d22c2c01507c1110e35a8921123624b44948927093259ec2ea84ed0b6a25da1dfc06f0ea614d44498461111a16f425a9485069a013c33a8053088618e41df855709ce1254399891b125a249c3328585056a0af440688d08e671184273849500de52143a98535112622342de84b5069a013c33a805308860efc2ab8733056a1cdc99a87c50de21fd441d87eb12fe48dc4df4737935e26c44ba970b0fd51cce230888d009e01cc038804d0ad215ac386c01508fd1bf64e3898f1376218c49c434d928226544de8863139501be2598d65069a01bc1d985c308e611a437e834f017a31ba37ec6f508c2134cb5b46f58ce2240c2ec86e7858a544a1a6c06f0ad2157c1d985c309664424234834c8dbb12cc5ae46d395322fa45f5839b17b501be1d98f210966170c1c084e708d21b4c03a8023004257bc0e7806e8da75ae41d984b309ce11cc2388b368da3133c31846ab88c2133c270468d899e1164318468b824e068231dc46b08ce2cda31bcac12bfe2b7231ac66f1b8518ce7588b008c630104270462f953a186636f8a9a8c2f1184021446da5de11b459b45bd809e4bda148c3a9026d0196032829088f7174c27683470d7216f41118ffb1fb25204411847b269d18365da87d48c0f13b43358f3d102516a629d839a8b430f1425d8d608a23290c0218a48895b187c318841288471b6c550411982323eda119c24914b90466b78977c80c309ac08c8423047608f422f823309ae0ee499c8bb51cea04ac030815a846709ac211823308bf117c2318b36884704642d18495096612c425384ad07760ee473a82cb056a108a256c4ad0467129c25985a309ca12d40de82330a2112b613584590b46046439984db094e12cc301853509aa1124341849508460ad4165828b02f223ac087842d04de0cc432c9487095a1b640fd44ad86462c2457f86c30cbe4daa211c73308461b643998ae9098208cc256442386461b0c41187bf24b2108c5f98c050d562f62211c42315d91606087937b01f90466135804108c6117c26d8b370c0a0b0408c44bf897e130464c44a59b7637dc0c18dd884d702d4135962d2e4e0ae626a80e684d7129c25884b30b46125416e82b9037a1b64399826b09490ae616e81bd0b0216a205ac0b5008213542d184b1094e5bc430b977b29f90466aac82ca816b12c408c85a30082135426d84a7016a406425982b919621684bc841198b46010425380b5092a112426a84db203212cc08c82b98bb24e2c36b82c50bfd04663069020816b010426a939f0b461b1409f82c1016a1b6408c40b58b4604fc0209033094e13549cf84950c921b1416080b50db24d2c15c84c11de117fe6c1904a82332e7408c8ca08b470cbc07385fb09aa5c9c23484610966129c30c85ff0b4632c22ffc32f01ce135423084690bf65c9c25984a70c3217fc5fd8bd90c0e30122ffc32f01ce11a42fd84d52e4e12cc25384610c3217fc2d784a709aa5c9c24a8aed0c5229d22ffcc0f1d76331c62d85ff1a09186636d8acf15b619245738715155d17ee253832f01ce11a423084d50bf6185e9c58043150a2b9c5678ce3129a2a6a306c60d0c3218bc15b86168c5f18dc25d8ca48c332f645fd84bb266e4d6c48a46178c920924b55832d148118365d08b93174e181e324975e8bf70cbc0738461273e13541608179021d145e0bc84a0865f0acc2ab832f1d420acc2ab832f0a2e11c423986048a2f136c1dd83b9053e1ab2197c2b31b661ecc2ab86730082136c23086030fc23c9c94342818c4a0a02087c633021e02d2008c30700210b76306832f2e250ace16e84d508e611c4234846109b62cdc30285350d460b2c15a96d5092a12cc25382b2865f130430642b39d4633b4361882324b256e4159832f15a9108e0b18618856733b475182b30c1a1604361882b0fd2108ca778ae28847306461d881318610b7602086772626129c25884b3092a58b416e829d1d42139435485690ad60e741dd88a3011a05f415a926d02560acc56a868d15d90ace7518ced0d86208c92c82b3065f2b243e08a9085673f5c7518ced0d86208c92c832f0f820aca16ec0e7094e12c424a82dd084614462588ad10db22b52256cc2b12d62fba252cccb18561c546504423896a145c7518ced15222b2456a86c30576208c0b1963485bb039c02084950966129c08384b505ba08ce119858085bb129c0de4107896a145c14e8ea101e233b41978581020e0ad41598629103e27aa159ca991f7a1fac92b9242820f0a7416585ef020d09ae13582338db208ca135c3230efe18bc5ec42338efe2ac20dec1bd15d107262e99480837b1b645764107853a1ac4324941705963c042fa86c3037a0ccc411834125b1040e5d88d07079a300a020c0e7097a129c25884b3092a010411981c92716135ca43938b096a4b4c2ec9485174a2c1c0548103195e041c6164103a816))) (q (q (ReplayFast.packedGroup 6 0x273420b84cf099a268c0b684428b0b010c26784d10a6f007c00e804d009e05b425041bb8046008400e801f12ba05cc4b186df12cd05ce00f801d0042008c2de817312ba010c4b384e509ce12d426684b30962253c48d877f128905ce2de974702e614dc4cf4173803a007c0b984cd02da12d42c381bb08870c1c22141bb803a007c0b69747009e2a644d88163068e0f14a4e87c30f921eac38e81bb0b0905ce2de8053009a013c2f484c502e6049c311441780e601c4026804f00ea01dc27184170941188e0289747003e0074026804f00ea0b1438396f311da05b47ba45e99346010c27245bd80a6013c26795a28a6f222433888a1008614dc1cd888f099a4dda028c5872e8e014c00f801d120e01449e284cd10e6226c444887f02da223c183816321f1014643f80752e8e01dc2ba807300e2014c026804f00a217a42de909d1f62065c0d290f9219e133400a45bd8a3e16f22f4d747113516f67dd838f242914de29a85370d4a194c44a4587915e161c36f88a08b0f5d1c027807510e6229c15b870710dd1616ba3804f00ea1c1c474438d90fe0e34457405180a601440268584871b16f42f48623071a26a436c84c90b0e26921c6c5bd003e0074026804f08fe0c1438687330e6e0e3437e867a8e6f014c026804f1e8a06347b9473380a6013c1c781910346419a386c04d009e16f418280531c961c341c7818b21391c36026804f0b7a0c14029847f003e00747d8838d219e1bf6265816c8c4716f438645878b0e1bf4439458780a6013402790cf09a601bc31184a71282161c6e2849d13291c362f4804d009e11fc0ae8873109e088c37e82af259620f49ef88b48dfb0aec45a467b809a013c778887110d119a622491088bd317a40398071009a013c03a80770e1917a626692b28b7b01d403b85e92e8e16f4162904a8b7b17a42de80572dae0b1430185352e8e222444d839b111d13de24d84f68bd316f415a85e9116a188e02b806f00a61ecc2ea88791136222442784ed27be20e4b0388728bd322bc45386d9116916f64b385e9056a16f431189690bb21e244aa86f5123619a4b6b88931296191c9db894e8cd32514b6b877f129d188e02987b312b2008c03b87eb106e20d43d092a512ce01bc02b891b12964cdc4a78587094e251417984e70f8e11243ed89548c4312c4b6345e992ce258c03a80770bd116f603a80770b7a258c4b385e98db225a41629747209516f625a95b912d2015c0ef45b59362126c4964587894e5b1a2c2cf91237a0e3c8df456980a6013c43e83d313c2111c48883cd0d0623d226fc053009e568c1e9948910e6111c49a80130d062342232c49d11b5103e20791d688ab11642de445180a601442eb95b08887014c026804f1675072e32b81ca88833dc40c9818f1e8510ae2649718881f3e7c1c791da81d703ac05f4233848a08ca1eac6512ca90e8626687b08733173c1a183a107310efe0b183c504920adc22843a388d65b4a1b6d15b1f82062c85741c3887e3e641e781c326fd0d8607384de869b0524197c0dd11210c167538fb3116504fe09f97a0860331148a842fba0920602170c223057635ea032c651078619a41218064857b058c47742b388b6010a14fc587293908b62dd83a2844b1874207421982960892108c33d042107b61e78f0483bb02742e095ae833744e476e8361227905ce43b8f4c820f135402040e18bf2139a061c49d27d5016eadc85d90ce24c4c26c878880af118433a805710a2188c2a386ad00b6180c1dc83bb13cd016e23080570d5a086433a88510c46151c75082a500822ed427340578aae15a402d805700de030c620834d00ae01bc0618753187214d4230832f09ce2cac03788a3179e0ad4b458a20818715ac1a6856901c2015c1df85570a6a1d4c230806f0982041c6168c17184e309448f8647065e17541a386650b6a0174273808d073a04e43c282fd06020c140b98b85277e0af441c87910fea1fa406184fd033636d20b9c29f02564012083c05700de2acc07084c1069a1adc1df85570ea65214230806f09320cbc11684e7020e228c15a817281c3015c1df8753290a01bc6268c2f18c216d44ad8c2080af03841df834d0aae15a42b5948508c201bc358805700ba139c4f385f30bda228c078809d05f64014187802f03d9015e1a680e100ae0d141df85570a6a1d4ca42846100de125415984bd0c42130473781dd0fda12040b18bf083bb1f143fa81dd0de220ec17042fba512124c0c042e184de1fac2f442d58b763a8c361426f999a1fac65f422d88c21382070c5690aae016e1b682d52e2d015e1a6855708c2015c27382b315d5015e13784b5045a0efc1a685690aae14d43a9948508c21ac41ce83bb2602015c4f3900505fa0b5427a822101c2016c6808d0b19f232142e985bb19d5016e1708c7b00b631f2170c3430baa0e5c3c692d1253e5cac4048cf081c332a46588c650cca380202bc34d0ad62ed40a7826f08721ac407084d7027217e4116806f0ea615a41df82fb0d0a155c000846108360f5421091dd204a03740d782050e460b84981804b00ae115491543d5869a15ac5da812b08c20efca42806f0cf632ba170c42123ba03746aa8e1705c24872137c34d0ad611841378f9909ca18c40958bb484df19d423086b10d5209bc1ea834d0ad6155c23084e50c622ed463c846484df) (ReplayFast.packedGroup 6 0x19143208b428617133cadc41fd8abe07f217ed533273e04dc09a899308261044016808927290bb625981df069e597c17682d5817a014a02cca5f05fa0b542668aa10616016216aca8f096a2a5416a8a93078a134c1cc93210de220b454f93c713dd0e6602c8685153e126424d8a91151a18bc1d985c30bb244242fd860086171b6454f42fd85fa0b5454984c5151d0bf652f8a9f06162a5417e8a8d266618ac02c86850c5e1b6468a8aa085fb2a7c02c82fd14be2a7c1858a9505aa2a4cb93938b14ee2a640938399092a0f641d08a8f062a111444c439994be5c9c53b824300b20a3416a8a93153e049c2dd86450cc21b7c54d92b3056a09b43aa86ef0d850c2e35980590c8a0b5454983c506162a3424d93350db21f0c5509727271629dc9f88a988617016418582fd06af176437392b28617186402c42fd8db22a8216aca9f00b21a1431780590db252145504059953a0c2c54883571536015c54983c105aa2a842638a9f04d62a3cb83805914ee0a743188a99060e4d149ef82b505fa18ec165405984ba0164160844905f90d5e54f82d508450c2e54f82d5154211a43a482c105fa1b6c54d42fd80ae13442c242d5951e1b4454a82fd290a016c37a8a93151a0c2c9e68a912bfa125c3788a9f105a0b52185c5350aae0e6c54c42fd9536185c36e8a9105fa0f3c2678357087a4e2c94142fd8dba2a449e685350da22a5454982fd151a12bc1cd860515310bf63688a95152612dc54d86dd15222a7c9e685350aa219c499b849b0f8a1e3c3f4830b0732204c17e80c11532176c969938b0fa6528ca0081071e6a0f8236ec6dd10461efc54f86d12c8e2a5236eca9b0da22a5454f85af0932192436146d1899a599cadc8a9b00862a7c2b484e08d4b0f04276866b139d1a3630e95788cff193499e83ec89034f3c24083451549161613584e68abb194c3fd855d10922144af492ab05463be201dc03b0bae151c04185848077175c1dc803a8cf7180c273863b847a08ec03a46318aae079c14e8ea102de01cc2714623a73e11fa306c19720510c4633983108c0b11a4339846d88ca5b7200ac01508d917ee00a863a8bd3005436e45bd802a1a32083c015020d16d600a86308b4700543684061802a018225ec015097902d600a80b488bf005422f4587802a17ea020c0150081161600a860c84d700541354569802a168a2a3c0151ec914ee00a8efa8a6f005473a4493802a124a05bc015016d137e00a8b6689a300544514465802a357a22ac015130d114600a87768887005469e4417802a34e201fc015007d0e3600a86048683005469842bd802a336a143c0151975077e00a8c86832f00545da4169802a05a20b7c01516c1023600a92be80ef00545ae4075802a23fa039c015103101c600a8b36806300540184053802a0232028c01513cd013e0278d792079013e7899062809b063c7b74021a08e062c7a9401f8bb20cca00ec9ad28f100564578015003a0aec439401d90fe014401083b310f20d0c00a85d5003a007c1ce805327be20e43c78397060e226c22887b310de229c00988728043228436d8014803b0074444401f80e2007600f8053009e007421f80150d8a0144026802108aa568c26d898f13ca26ec4ec83b31272125c46d4021803e007422a8569131d007e029804f003a10fc00a8051009a1b6422c801f10fa262c26d846509bd007e029804f003a10fc00a86d908b2014402695a309b6262c4db849911b50076010801f003a1bf2010c0150d8a0144029804d009e136426b84cb07c2008444983cf13ca19fc2a3865b0d0601cc1d996f113b101ce00a80750db21afc53885b5136e258c48688f110be008e121847a8043013402783e100a211fc00a86c500e6007c00e802313ca00841d98286804300844ec402380a6013c16190048043007c00e802100461b6c36089b512ba256c4c2407591ea244400989e080e3077c00a40679ed2065c8634015916a01440398071003e007403a807700ce05bc1d996d71cbe56e426b8015047e0a1e09180eb030108fe161855082df019c028807100ee0ef4259816f00e601c403a8077002a13342708617114105be03b805100ce01c41de84b3009e0134250847f0d9e05bc0c082c30aa25892033c0670bb2521402883b32e8e0e7411f8287099a345425383db091a239c32d85fd068214d444d888910fe13147a74287911e22bcba3887910fe226c24d88891eba229a11fc0670bb201441d986bb003a008401185f7058a4acc91e82270665019e0388075047e01dc0288071077a12cc039806709c214dc26884a92b55019e03b807100e601340278075099a005403382c308fd019e03a84cd00e601dc0388051077a12cc00a84d9099e5d1c2ba86bb05961b3c14381810222589499d82bd00ce0e344db83c513490af654c89bf1362231415e885a80cf1334267806710ba216442b885f0b52214a033c4cf071a26944e28a711602019c486438d899a133cba3801f003a0084011838d088625721c6c53b0dbe269a0ddc4d309c105ce27686fb0ff105be35d828700a30e344508051116a1b6c4574051871a014420b801d003e05bc27284cd02da01340278e3282df105c0dd81732e8e01340278077160205bc221c9092e8e2734029801f003a133c26689a3136a05b4183839b02c61a3c881441783765d1c00f801d0b0a)) (q (ReplayFast.packedGroup 6 0xb741708059072217443b783c685c318443328667153228ec55382e119a10d3e1a595b3002a015c23483ed069e0d821f6c55703ce01cc30143619402016435c82452d1651a465c8d111fc6337a1a7c34b2b66016c230805900de11a41b08391069e1fac41c88350fea1d9cb4888dd13f10e465668aad13f61df4577434f898e132455c434bab66005414e96cd0d5a5604277863d0a6a0b2c15a806f06960d3c02c824507220dac565870b13e50e46555870b13e10dae24e94ef065a27e21b0ccdd15a90d3e5008af50e1601621a5ca7300de015c02d85690b0a13841ce84b506962cfc5a28aa506c22cd21a5c34f06962d5459e8b3306c30d0c2b6434f96be53bc596434b8fd620e441a87e90dde030c5538813164d0c2e6058a1d0efa2f6202dc671256a133402d805885270a94149405b80de0c2c02d834f06962b2424e8aa8869f016c185806f0932126c1a58aa480b70c2c24a806f2c5a016c575834b0d560d3c1b08c4b17222a94275864d00710d8624b8ad2869f2a9c24b8ca286170d841a7830b15bd0d860378671256a12d472f82b52c5a0d840b1838124d64e8c53c4361869e0c2c56b434f80de19c495a84b51cbe0ad4b16805b069e0d841b583811592592c54043818b760d1427b436b8ce24ad425a8e5f056a58b4575847904922a221b0d62d06c2092454483610c16016cb168671256a12d4037834f276e2c421b0c671256a12d472f82b52c5a016c23c8aeb15022b8c093866f0c8e4f5c3aa826d05165b721a7cab314f22aac55486470c690d2e32a846911c50a4e151819680eb33b44ad4015802a0b1472f4015847608f400a829300e90bbe9508ff323d90bb63128ef285c71ae4799424d8b8a0bb2031c32100c507f632b82ee83af0d3c4354105849a00ac0828282813f037c04f407b880e01ea052c1fd0149038623e81d680eb01d425e80e10d590a4e00a823b047a0a4c03a804100ed0a4e152823b032d0056162829d0cee0054ad9823b047a08c41718535088617e42ab877b0256054c2c285e909ca01dc2538293096a0ca473786af19ca2acc1a4c86115d50ca668e800b1a150b8e14e823b047a0b8a177c2ef0a764cc2173ca7504cb0aec02c41d383a6348a130c2b700b1097e7ef825f202e09947f0425f84c2097c7ee42818c3a0a020fdc1fb16110a4e65c8bf116960a4c51a42e380ea1ab2081c1031591070e22c81c285bf055c72042db879605b2166c5b509c2039c25395b705b909a607384e084c70cd4a62958f05e50956166831905cd08a611587188407080c564849d19fd080e24b849b197d078e025831d0699071e22c81ec836b373c7ff41679dd2061c0c88f5682cb17342e78c9a828f5304aca930e815f15542ae406d857631d2005c00b096601b41d985c315aa11dcb5a84e7096a11240a396b91ab214d41c082db015e296c6878a2a815f0f0c27c89472c721f7c3d280af07d9051e25983b309ce5ad422f84d282270ecc0378eab2a2501b60368aa0815f1264585406d94ea2b541e184f9128e13ac35b8245015e295468b89db0b72088c69584990d86036c3b88957065a01b4415882905c6082439587410e9e1a1c131971102ee096a057c00b0b5a13e456a8947015e06cc52d40af848a0d6411193d5044607142d682450fae1cf43a58e951aa64ef4b88825b13d2150c2a2811302cd02561a4834b0dd101b61228e9480170254036864f09d61adc56a83c3001624fc49d8a2717b216e40e282450446051c0e393112e2208bc1038167015e02cc089870304b623bc39c87510e9605943fa92590e56140ca3482df0dd606d413481e2838f09140e285b90c9e1cfc3a087d10e9e20ac281825b07d64f1c6304167844609140e285b90786193c37b870302ce071c117873f0e7a1d3c2a6925904aa51a4343826302ed078e28e81e2838f02bc0594167844609140e285b90c9e23bc6a581670165051e1e1832b064a19fc24c8c60815f024c1a5842280172b541e1809500da193c1728497140607143be8273125e54f400587df006602bc3d28147182a27a412280bb127a107434a4095812a2ad20d9c4990c5104a625d971c812b01b404a8ad50786218c24b82e90c9e0d140948449073a12d40d9409595aa02540368c610932289c06dd731278d0256036923712661f5c3df95dd092e0f0c17483450c9e04a419380db012a5404384879b038d02560368497246e1f5c3e88829278e326c3df95fc80db13e45998b4d068a125c4a383c300da12d404a8933246e0ba409480db0fae1f7c2248327073a1efc3d295dd126e051cb2087130f3206cc0e3d5fd075906ce2ee8360812b2ccc59e8b4d012a1f14aee87a3126e13e44a381472c821c5c3de82e50786125c1f6832b2d02557a04acb4d0b6e125c17283450fea1e1c9e5836b27ca080c06d8329038e0254114942d0365071e5a682e50b6e1e1c9f28345092e0dac06d806d09f2251c46488cd09d61e7c2ef83911b5a2dd40a387a110521b0a0a3c3c3092e0b9449b814707d901b62db8b4d092e0b941a288c9119a1fb4431920b2a7a1f143e1820306561e1c3d0836b27ca24dc06d81470dda01b439687f30366177c6d68a252e1a153a0d9c1b30452071a211c3c30446091447782b10ed61db43fa86f1248e0fac24141e583ca0702148c29107334e7c9d9944680cb1304032434f8c86) (q (ReplayFast.packedGroup 6 0x19ac0084119843a17fc9c740ad815a0fc429684bb02320efc02c411987e214b41e284bb083602b408c84dd0a8a5c54538864b02e6058c122863715f619ac2c44173815a137408c854514e2192cb8a82bf07e214b433e83c5097616bc3598be315320d1c33584290a4a594c0b9454589ba2a1a297c4cd2e4d14b61f881190836010c2ee852d09ba2ba21bcc37915910fc6056811909ba177456e948303620fc43178afb150e2ba4336894d0b7a2b42296c4cd04d10de61cc837886eb088c1a386b528d259fc965883506e90dc615d9142853f5bbca868880815b1374583403d868a12641e18649007a1b0c0ae882b10521e1c3d08371015a0fba0d0c2430c8a1adc3318127078a06843aa92a5053e202a20cc22310ce185420c44dd89ba04662ee81188a3b15d42a544dd8dbe13740d885bd1989137602c86df0a06133426e851d15fa4b4c162852d02c62baa296c25d0cf2176c2a186df15be049c296852e8a8704d409b8087005a00ac943834e8a5f176c33c804320aa421c7c68f350bca0d3cadd9555218114b633186b90d121404575451d8a06133436f851d15bd137626686df15be14b426e451d8a3a2baa296d715151114762d48ac28a07010cb9385b489bf18acb3b44dd95862bac2d48afc86f33f4c84e421384260de2085c6390496042c15e4429868e0f142d786b3060e06743d68428888f12ec1dfc66f0d660efc35f8500887f10841f283eb200d0b1e78b82c7244a0fac82042c787ce14720e1c4cb094e459c28184a709960a1c1f893d103865bccabd82c717810f4e2dd863f26d61b0a163c3b907764a2c2ce85a70b2a132c1ec83d3087e118c0cb84dd058e18b44268c79088d13762ce85a7058e5b0c10887e6858f137c48e8213058e18b40e043f187e25c5c2ce93d10bba4ab408c443f89960f641e996b3087e31e426e451d87ca40da1f8c5dd094e132ca4491670f060fc495b45038f0616d2237c68308dd140612482b7078a203c09483c52c39131e55f84c715f113de65f8ac918d6328c263c347060e12dc442949c82cf3ba40b390ed030a3e8a0ccc19921da580c89b42399db2062c11c42e5aa660602139c9f90016292205dc4eb05ca0d142db822307861ae413981c501761f5ca9e86c90de5130e12294ea897b285c52284b980262832257cfe703163cc2241c04109cd0d2e1a58ee688fb099c356447988f21a4c3478f0c88f33c1c3488f18887b126424d8aa4884f0fac1928ef4872f3eb43498fd08313402c70e8f1f031e0622081c4230206125c1cb442389360e7e24e8ac8872f3cfc746436382e2117c1628e28803f1aec00f4361858a4aca176c015059502be17680af0ad239bc176c5690c2e2c2a057c4610ad2129c30b81f7096611a422485cd05da2a9c651836110c202bc67242ed8b9a11842b484a70c2e07dc259849508d25034b9b8835254a4cd4559429381ce139a137caa7098a3082133c29307d907660238e4c803b076400e8469092a0a4c27341d9803a11a424a96dd268e511c2b581d90242065a0ecc621003b108c24a806f154a0764133849b0039099e24a842303b2099c00ecac90aae0054203801d2b01099e211849500b6333402b8ca303b2155c0378aa5097219ec26882b5169628d46358c7517e10766211843d03b2016c66641d9884610f465f85d108f2015c651866b00de2a943428c6b06860c1c26181d90a6a157ca38944910261e1465c87e506be0d8c1cf87d923de13f428086090c9e08043dd881a83b3125433d847900ae108c21e8ca3197e19ac0378aa5073a31ac1a183070ba611f466684c30ada0e5c29a878d0f1e1ab417687ab253e20e4224929d04de109c0ec82b504ce505c5cf447d88f210f421180572dae56e426c93f91b1111e624a8406887b10f400b842300de2a9424d8ac92dae0b04268443d884601bc552849b159210f41f686a3002e5b5c00a8930887b125433d4423892a0f7c20380150596016c00b82c0880f015c15282a3080e065caa783ec803b180cb61801c883b11fc209817107d606d2209d09b1f5e062c8a24407854a065c33d43b7abe24282182c30506ca0e367528ec303163b7a19ad5f705e60cd426e42e98ad21354adc84db092a11a4224806f00ae104c25382e91a1633346308cef07864cd490587c31a3a1eaca438c9b076e349a174c4a705d10d8666b8aa71946482c66f42e9882615a426d847108e611a4224806f00ae0ba466b8aa71946482c20e8cde85d315a426d849508e211cc234844900de503420e83611592310467b82e90a6a0e321b0c05700de1124234847308e2125426d8569083a199c20980150c0614d42ab8d89080e0d840088c8a883b157c1c644138ad21354adc8057094e07da203ccff1a22482c62943ed89ce0f1e00b804087630b7c1d88824845f09ac27140b3ae2202cc11741cba88e104c20881cb0a590e6e36c8a708723136c073436190c62a9c629839b183d0d3e299954d0a5d0d2e766818b03063ab4ad28ed4861717340f5c6670edd005e02d8015069607ac15a801700ae01bc23483ed14e629d45368a6514ce2984263883101850b865a68b7501862cca0f5c01503d5005e1a78535002a180c1ce829d135a19dc2a496c306961124ad9805b00ae01bc1f6816f09b659f416e8f9319da0b8456a965b06165ce48ba920723c2088c00b42e180b6) (ReplayFast.packedGroup 6 0x11ec4fa420f833a098430e8447024e0c1c2d88378833b2b642238ae481d312d402c8a7f14f62a0452e8a87078a0d1c0b18f4b2939013e076804f150a03a41648e4681d3241c1ab890706ee0ae433e86bb2a6606044878b65059203a41b0404f81da4b4c483825d160609ac14f804f16ca04d2027c91908fe09748228b0312323cd412e92731b8a2b9c24c82c902e256b4107804f0346097c068818b05f2094c83a40ed8bba02b49e282b9120e010c273819d01da5d0c1b6419d8bba02b4a47819c86db02b4a478671120e010c2ee92d3033a1ab4354833d24c10d8648e828109150d5e9f18b652d0d0a7e26686d50dae18aca98423981ce13220cec90700864b4c05693c505720d5c2d7819d00b22ae455d8a63088e06cc53d84ef156d067648392d3015a0d5c2d793c5096a4c5c02c823913ea27dc4fd89eb078a0d1c276866b033a192c12287f8847316bc4838043015a13249e284b525a62544111823915ae2b94534857f053e2aa4571865308ca148211cc223068e058c16582a5053a04d41198dc529d61afc11c435792a22b0c02c8afd15d6280453984ed068e058c11185b3098507c60f892732d85075e0eb81c2837712c40c0406380ae06ea003c0070f2e018a186d0b913a642b20d2c0ad0a46340a026c1a50099028e1ef80a285eb05d430183b92d720bcc480810709b212e4760850509a25d4cb6185dd061a134c362801f0a2a37142e08e1f05ea1b8c42087f10dee1ca4987915285eb0c8c21e88b115920bd40518b1c86475bf41cf8c3e85af05c40aa87f6856f0cfc0ac8052830f375c6f981871cc5092e220836c836f05d423f40cf819e06dc90783e7205906de1f483e52061033e77792168163092c0db40918122033c38080b085431fbc9aa810e845b08b40568b01056e0a8432496ab05ae13342d842d788364e2c1ab836102e62ac45608afb15d212742628307094e48b215bc2b7150d0a8611682a1098a2e62150c0ad06462e640568b0105422ebc68a865b05ad0c8e580849d093210fcb648bae85af19241e08821048a29c2150d3230afa254a116ca71015a2c0432483c107be09141168bc5173619bc15b8127098a0f1cb4687a91efa19a4212422dadfe199c32483c12ce220d49ef82d71731028e29286d90cc219241e082a1079a14645d984990af2208425a96b7056a3df419180a304590f3615083cd089a19840568a850c920f0435985d907aa12d42bc8b970d4a2eac96982b5058a2084a89849d17110f562ec864925660d8415a95131042127424c8b8885430f3433083c1015a0a8454284cd0c925b2495982b51042127453c42a18db20f3433086490782146409f8821093a5e444f69663044605d415040a38db20f340ae80ad048a028c0b18bb281471acc328841b0d764b4c29683d51052030c3618499175a2e241d980a30c461612296cbab177615e425a92b285431b641e680ad048a1acc1e0865110420aac24a849d09321da41ea854d15060a841d08bad171228a45d542a18a325e4451482a08a4b29c45328059079a297228cc0ad17811156270845509c5144e33e8d14818303044608aa28a034a4428a44c9a672139a25cd5a509cd1206349932e88df133c2658c83190a1b6c36c8c7f00ae320221fcb8d003a2e3a097c27b025d0ea61d495e2883f107c79b442b841651cc47042a18542349220fcf77083e3dca214d3bd1505108628985190ac257b2099c15302650b8e1e0864d05c5103eb4581c50b72193c11182450ed61da43fa87410e9e491c98897110f6a096c192820502ed0f1e1229670847318543078484834708e48308f6d034644da1dfc6b70a010ef60a98433011d0726276865f03910dd62ea8374844b5b6c356935304490d560b184c10f824b5424041e58972285a036c4c900d904b61aa85a70c4a070c231819703ce56fc3ce812d03ca00c21c8c897076d0e16045808307790b961c28f0923e9075e8b384cb021611ba047d3e305c9004621f842122ae0f9c80040098962004400482b9094e023c0308aea811f0ae426b84a726020e4c25984b5092a023c2e094d50c0217240eb8391193634b46668b7527f63054693932907860914b41439195a612d455987ed0de220ec58384b50cba39bc36541d780c20ae2047c2b909ae180c29a84a7096612d41c980610652023c65c8c4b1916302468c85d505761974430408f83ae2b4c27583c310c631745eb8c1f166219742ea936e80130e44008808f0726129c03081f7001244cc27293391f3e05e40c290e887270ba41e3400989b60022047c39100ae129c2598011096201841ca800909b60eec1dc804123be14dc34191c928fa05f434991d1203e0fa46644009894e00441c88061096612c4272839523b61774004839315850026a0f80cb1dfe00a404795f7001247421c9c3fd29560e4a1cac42b1906130464d4393881e0e4c1ca4391872200442588293077e10a405780ac88530efc25984291a56316c2dd8c0f198e34ac0d98b70885310a458143bf894e0efc6828d03085315a4b7843bf894e02b42b48aea802312c425383bf057210a415c938b072212542b482931ac611240218ce71a3e340c0088c9489bb0e2c9aa83fc88530efc05697270c650efe1f895b9077d0fc6b168106877f52149c592b5077e19f402043bf89b640642ff4173a8920c4c1dc86028023))))) (q (q (q (ReplayFast.packedGroup 6 0x1b64569805907821ad4122822305aa2b0c57a86a5290e2bf2073cadd01ce27fc55881190c96059e3288cc88233016435a824515a22b04583877d0d4a14e2073cccb1826317c9fd8c991a5a29643be86b9048a346c352826a81bf0b1400d80d501be179c27340e1a76e1dfc65240df89ae035400282c50036035c11e84d301921af423f84f12c3503560678005058a006c06b8015047a117c06f81fb07f64a2406480fd16c6132c21d80d50bee17c426b8181160e13a4191818681ab117c16480d72512047420d82c50906139c095821302fe01c446a80d5062e35a206fc45f000a0b2411e82c50192059a067c2c500360b2400a8a71019e117c17381ef0bf2139c0308a72819f035c00a8005058a08f45398a710036032423f80fd0db2049425a8b5505c24dcc5a64005819e17e40bc84e3269a05c4002845f058a006c06b801501be038413380a380b22a945538e73014608b206fc0cf0bf205e42718171000a0cfc2fa85ef059208ec06f82c501ae0054313827f0d1a0fd4105927f0666000c21085730a520ffa070c2c5003604fa067c2c902e208ec0bc800501be0b1400d80d7019e0cdcac382f3005e56b4ab8868d027e005406b82c5003605e40b8800508be0b2411d80df019e561c19b82f3005e56b4ab8868d0bba04ecaa484f9047a00a40638e3102ea3acc81f82270c3e0ebc940852501aa0384051826709c5038620288d5117e0bbc9ff8edb063e2ea2051c52500b22a945538e73048a028a06fc1532a4a1152067c17902e2001422f80d7002a0b14a8e934d019e0b2416281a30d221be40cc40cf80362b446e281fb08390016162801b0592035c11d84e109ce17e40cb83b902b6001435e84d31e6a3e3409595ad05e604fc72281ef1b16033c76b8e02800b1384164823b09ce065c0ad83b90be217dc2fc82c50036035c11883f50926132c0018445044206e4113927f005e0a041799571000a07bc1328a0315ee2b5455a898d14e9001606b8015058a29c40fd88d5019e001427d8cb681af08ec2fd9385076612c42fc85f70be2065c27080d702e20e8c25681bf07ea0ebc0708119044d035e11d85fb270a065c2f885f7076612c409081bb095a13a2068c3b92709026632e8d22809721845694049865605da002d19f000a22fc02583272b1a4672002d19f0092463419582090009012e806918d233e012417c82f521ba24640c28f8280930be480680d101be035c7c1919d1dd605d404c90dd2ade4c2c8cc4005a33e0be48c6900d028a001455e804b00921ab44ef801b00c2039a025c0351aa9001601a83e725f2115c00294268093012c0248045233645f42958f8285f31a4c8c642f5822223541298145233e0bd40bc8abc85eb0f9c72c400d8e1e1cb4006402395be2b6455c8ad714ce29fc4fa80590cda192c01142e38936036a16ac4eb26221d0c30d42d188c21ab20ccc2d1269a0664348830085a337f434881a282cf059c3498b6285530a0c186429f935647da141c88306ce0d7c76442759d3a5694282426ba90e3492133c2672c1a3b3c0db4267877a0c146e24263880e11a41334261a9aa158c306425f8d46099a120c0150c05085630b80ac841f137ca3a403f85aa00fa0dfc48905a22662033c37b2a3e3752010c1bf00ce060c01041bfa0ba411c0c28f3a83431b64522419f9176195422c937f079e0ce422884e109ce0ed413a419da90a05b6267845904d104660178262820b041486b8f79033e45d2082c8d71ab903b627582e281d311842678268816b11a4236408b858a006a027c4b5045d006e076801b0cfa240c581801b06ee133433e890301da2b9c00d867d25a602d4082890306ee0ae4266953f0b1e03b4483816d011603a41ce95df009d03a62e4815d0231022e05a801b06ee19f4969890702ba022c48182b92a7e172407680e905260e7408cc4c715b503a6a928dc4816b022c00d867d12060ddc15c84cd2a7e163c07692d3120e02d4573805902c643f47858f62816b12d435f86c1016a2044573805908fe058c0928af9157e2b6c18383470cd60f144c190f90552121205ac04f15cd022e00d867d12060ddc15c84cd2a7e163c07692d3120e1aec362941f26721fbc9aa80cb019208e4a228027004a02140418081050606fc3128241030202d408883b108d257645808dc1009e33ec2888b5711ee33ca027c49b155d006e00d808b278a0ae4027941f26724d5406580c90c42009404080b582460602027c90725a603b400d808b291e4f1425a8685009e1b14372883f0e1e2a145738ce31606411416593a7292215e428a89fd036e11fc79a8171121606d4a1888e4811703b4483801b160602d448392d301da013c00d80e916060a7c573904502320b2c04581f5042a0874a4883131b8a14544fe81b71bfa11fc24c857111ca14140b88dcf2a46062c18f8fb0823303a482282cb2d3e5244044815926c614046fe8453076d03a606480832d41006e95983f1120e4b4c0278e5f0596524400d847f09924ce408c860280374b4c165939b120e5244481862b0c3a4acc26683f10bb2544c72f8f8d1e6a05c400d80a7121640bc00f85c128564c5430182f509b20502027d2d3120e013c72f85d92566240ca9f83f1099a196c25a80e904c201640ce8a73160e2bac56f8163034106760ce8ab9088e2aea0cec19d0466196c1078ad716a2) (ReplayFast.packedGroup 6 0x3d7c0324305a0860192180c4f500c9067e0cf806485f340a403240a5814a019206cc0d900c90bd62cb806485df151c03242e78a760192170cd5900c90b567028064859b384c03242b99b06019215bc5dd16c90ac62ee94b080bb017403242afadae01920f3c1e700c90a46b61806485031a04032427f88860192137d51300c909b6884806484d734540324267a90a0192132d6b700c90966b168064832f065c0324257ab720192124d43900c905be0b78064847b513c032407380e6019211dc6b100c908d695a80648463154c032422f8ac60192116c56100c9089e2af80648443156c03242138ab20192105c55700c908262f9806483fb17b403241fb8bb201920f7c5d700c907ae2e1806483b7170403241c38ad601920dfc3b300c906f61dd8064836f0ee403241b38c0201920cec5fd00c904de301806481ef1be46fe40df826a04dc040946680cb019406f8b03018e2a1407b844700b103de56d80f7033a019204fc163013d02d610480b4834f2dec5c040d188ce0342026c1a7009906c62448998821712c41d140b7821602da0d2c08903f9068e00296b8833f00143d341998cce3f520b6c21d056d051e1f882b8813f49ac157857d2c5101a6034809e80f701ecac340d78292051a05cc4b5059902d619580b880cb2c1406f84c100ca2c0c05a8bed0576058c5a38245274228c4360837518cd02d658196f10e9203dc58180b501ad01fe22c84b1079e01fa05ac45909620f3cb78927700ff19d432a80b500fd035e36280df08ee2c0cb78846901ad03de0328ace81bf2b9c06f819f04ba2c0c07b8ec503325bc460780df033e2c045b8868b0eaa1d9c9648a5481ef2c0c0b681a3099a128c1d080df04ba03dc1cc86791a92006c0cf8b0126aa0b0c7d585b5045e119c1c286910a39068e0cf8b0101be0974758419f833e2b9c338806501ee2b3a0cfc1a308d2067a0d1c0df00ca2fb46638c67277e20d43b392c91461067e06f8199024e19bc12e8ec515ce1af40b68b030caa128c3978e6b052204449c1819f181e325c12481a304da1d543a68b710c96095a0d1c1270d0a0a2cb6e93470ce614d46908307102642743f286e5058a1d9c421908325921d1c1028234833f037c0cc81270cde0974762819f17c24efc41c88370fd21d5c9d3826d05165b749a386731f85067e55f80df04920664093866f04ba3b149df8839106e20d43f487570ece09b4964828b2dba4d1c3398535102629320ccc16d01be2fdc6748c73277e20d43b392c9147905b60328199159205b40cc80df04ba076c03281991592116c32a8675079e037c12e8b0300fe49dc2c380b5816a067c25681a326fd06660cc80de83474ecc12c419984ba070a06fc0df175a031c0d280650e922b2207bc4cd06de51d206fca851606037cb78852f1609037e0328749159d035e26985b480cb01640328b0501be0f0458186490d6629bc06a89fc80cb037c06b86bb00ca2c0c5738417099a330c253802f004e4e2c18a80cb15f22afc18384c5245a3f1c24e8aaf2cee18ac27091630752062c85a40df80ca2b6a06bc0651606035c5fb80e7169d035e581801b0c920164b5582bf150901d623084cb04d1019603280d71606037c24c807516e2130436c8b0108c25b3458f8b390ca60aec0b1834719da49ba03acb0301ae039c58286d916021184b668be10ca601d2073c163036609142be857b05624b54aed40df81ae039c6828b712912303c75d80df18b5039e53780590576037c0739489155d039e52189b300ca097458196910db25bc4207846119e6194cb6640df960607840ae95eb15cd019606f8b0309322a1406b80652c8a1bc441d93bf1609037e54281c301ae34145ff8c7f277e20d43b395bd1485019606b8c9700ca2ce206bc0e9160206c41ef8eb081ab199c122968e818f0afc00d4071863647ec8d58253207500160388005076612cc22f84e680e3022c00285c3047a0b141d996e10966139c1a88865018e01c40a984d3036e5982067c6d913fd028eb5d86ca81331fac04c40158cba199c56e400581aa033c162801b01ae005411880df0146039c002805901ee061c0cc864b2c221b6456e41998baa07ac56f4187837a2baa07bc2c5000a006c57682c50036035c00a93fb019e035406f800500b2091498080e7030e34b467780f7199a0ca497f8661096e1a944548e911d16349c26d9486830f0b1400d80d7002a4fec06780d501be08c4051800505ba0382002c0df000a08f435e84a72de6123c27884e126320d8c0c040e7858a006c00a8ac515821b6456140a380362a9405180e7183a308436c8c1e81cf27c402c82450d72088c0738119830e2ac2073caa70782194400d8c5f089a198416a8c4d04de3184352857918aa310c2a9868103d20a1a06fc0d5019e0b1400d80d7002a08c425a80df0892136407380a90232066402c8aa5154e289c61086b9048a088c1e086610d4a0b5462a94871899066606b82c50036033c06a84b501be112426c8231002a039c08c8b0b01ae0b1400d80cf01aa12d406f844909b208c400a80e702322b1406b82c50036033c06a84b501be112426c8231002a039c08c8a0301ae0b1400d80d5019e12d406f844909b208c400a80e7023202a457086b300b22b54122877d0d4a1b1a08cc1190db22b7a0c3c6d915650466054811902ef1b6450041198cba)) (q (ReplayFast.packedGroup 6 0x2ad2060c4cd0019017655986db0db2017400b8ab080bb046455986db0376016402b801d154e0c9c0608263056a498c55284692dba4d1c02e9447024209fa059c3270582030204ac57b012a1bfc0594195836604dc0ed9472827b07ac1c3412da76611fa08bc33d0f9503fe367801a8063070401840df81fa01341b7929680d30b2c15b81a900d1030613182ec8027004c54140b785160892058c4cb0019029e763818b1d51027600282ca8107003426593550192550c819407b800a4d54032c17501dd00ae25381c308d21cbc735805d02420232006c00d094e075c1ec9717050e138c270930908c2118c32c802b025a07340cb402b86de003603d8477094e0a1c01396f32866128402688db001a01940de81b7058214dc16284e102e205d40c4813b031e1414015824b07d60d9c08b402b837e06f41ec8335298a4d0c23582e70521003625384e1050e009cb79943300f6128425388db009a00ac1ec86bd2a6e010c19d8e3105820b1412e80b7015a159c26e868524ba11cc14e867706b6579c7d580b1050a22ac0c4813b040a05d475981e901060a540c785050ec21f2c125875d063213e41f58367001a046c88b4083abee0934af7407b894e0a1c01595e309c101a69a6804c80471334134402182c6106200fd141003e3ea49aa80df21ea060c84a401f830a062c87a844521290066110821300a5001e133801b00ca07ec35d801f028e1b3403480190302507c002825900b60b0c137802110aa001c1f0402180ba139c05f809d036e00a4012898103b6077420883dd01fd001e0fd800504de096400d86cd028e1aec26c8855033e27043bc88c3162a04ec144807b040a1d9481c832107d6001a00cc01f0036099ca9980690d9a051c0fd86bb0d8a001412c805b04de05ec1618019026e067426c933903b6053414483e1162a14141028023081a020c0108765298a59ac46383e28107388c348800115ba1b9420f88411dda0302011c289029a099c362851b066e1d649c18765120200843b18e230d220c94a654021835e1c8c39393030ffe08d437290f30d2206141cb401980b60964002801f028e099c0fd801909924ce444e80c901960ae40cf8083005207c42b9401980360b0c0bd81fb000a09bc02d8259003e099ca99811100d2051c15a806505120f8458a80a709b2053401081210a4a0c8c1468693015227b40d39469048a1da43a7825b04563b2c00c8ee4804308240db81bd09b200142828b150a6a12d40cb821105de085c7608021081a008c10283f3027a030402c875b13aa49341c082ff060631f209ec205083e23040d78d5503c61c7c1818f491f121cd450240a780d2001400f82672a6605ec29a81fb04de016c12c814700ca120c077815705be0ae481c8053154e08844ea406982e2007c0328f8d04ce051c03484e72aae029c3ac8f3509ce06dc02e8267003607ec0028259033a11140f981db058607540ad821f00a5029e00f86bb00ca051c03484e704da3e340d880a7060101a60328f8d0036007c366814704ce07ec35d951d09b254dc0b88175032a092475b820f00aa0aa4162813d06124c3c392935506120aa4023805501de0d8c034816d04af0d3417242499f1a508412483fe841f065429a801f028e05d413380651f1a54dc79a8315154e0964add89d4837701641228996832b007c26c8193800a04da00fc01f02e206542da801f02ae099c9cf938b04ae07ec2508005057238fc189401f803e099c0ca85b5273e12849c58257000a507c0dd81812032136c186401f84ce06542da939f04ca006c03286bb1f1a00140bc81750586138c053813b26aa13744cc801f0602062446d818f1f56141410283050a96109c1254065899a00149c582af0672099c0fd820f00ca16d415c939f203211d417c815709b64ce40c483a107b20cd446d817504960fac5528367031f581470c818f03263a6a0f8c679069d0136026837481ff1964198406584d6006c36684a90cf219c433e862d0c3a0f440fd80050956128c24680652d9e13841ed83d9033a06cc0f8846b04c2065c98a821701fe070415e4091a2563b747b69111045602421bdc905247108d6349959e832b19f411a4117893e1f343e787110e0a509408b404d832a01320c8c1911d790b3ea2384111fee0b3c9cc404d809a3d040c9906286eb0dd477843799e4620cc80140d18d060f3c044845d024204ac20880d1272d0c8e1918d0718ba125c664437788d202b21bac86d1cc90c7618e832b23f906a61b793e2832b01340ca81a91e6d0ace33882b32db50dbe056846104d10db6423901c86c7171c1b1818b1f7e0d9c7e54363850642e21b0c9ed1436004c52b43118aaa0c421abc42913d903461678ff680eb177403a406581a20192130c26100c9097e12f8064800b0014032406380c601920f8c1f100c908e62ee823886a3563c03240e98bba03a219cc51300c90cde2158064866717741c2417382e60192194cee300c909a62ee8268825b04b403243278726019200ec01d00c9098e1318064803f007c03242ed85da0192149c5dd05250c7e1f68064862f11f403242e985d2019200bc01700c9016e02d8064834b06940324315ada20192120c24100c9068e0d180648227044c03243138c1a019201dc03b00c907760ee806480df01bc032405780ae0192030c06100c90c362ff8064860f) (ReplayFast.packedGroup 6 0x8e42b480b105264ce40dd823f054a0a8c010949103be11fc02e8171093a1cbc00d423f9f3a02b211cc007028d039e0af946901fd039600381b0804308540dd9491267259b2003c021000e02c436d80e480431b6c53940078db6001c15d80ad004217345ad80e708c2089411c92670fd62ec467f829d1e72291c3858cf6847300840038b5b106a1d9cb488a46800f1b6c0108b23180602c400340e58b9a0392010c0210db62b0a010c4770042039e016816304d1008603f83470db613042e680e717e20aec0108a3481cf351402c407f815a19d43a4807f2db9011e0738160808b011c02281ac846b12d4260800d1805004e0098c088317116416740e98506062c24a836306be221a003c00701d102ce00380b2818f001c063402b800e00aa09fc007027d04060038100830f001c0c34233800e09ca112c007072907de00381f68207001c08141d3800e074a005c0070015085600397a080c3001c0304213800e12fa108c00716e5083e0038f7e83f7001c5504199800e06620f9c007080107c600383f683d7001c7fc41e9800e266a0f1c00711f9077600382dc83af001c50e41c1800e2a2a0ddc007058106c60038afe8353001c5fd41a7800e2b820d2c0071925067e0038be68327001c5844189800e32620c1c0071a1105960038d2482c7001c2694161800e29d20afc0071809051e0038aec826b001c66c4129800e3402093c0071909046e0038b0a822f001c52c410f800e280a086c007145503fe0038a4881e7001c52040ed800e294206ac007181503060038ce08173001c64640af800e2bda04ac00719f1022e0038d128087001c5f94039800e31b2011c0071949007e0038cc08037001c56a40118a2e236a007c1a500a5001e003808b001e085411c400f80360b0c007801105a202b2008c00f0586010c35680ac801f02b415f82c3012a1a742d1800f02ea05fc00f80c10586025432982b30ce20afc15a801109422c5425a80ae803f030416180950c7a0acc15f89ed003e27dc16180950ca627e427582bf13da18f41598023142a00e45164023858602543298671093200441f0400f85860254329869d0c7a0acc33882bf056a003c0118503028e02e400883e1162a02bc4f6801f13ee12644f940af8bc20164119822305561da406a8021068e02bc56140d595922a0456b80ed15c502be55c8abb088e29ea00fca47146a286cb558a3e80230afc09a82b10bb6150a007c0c10586025434e865312de05c475982bf088a05340bc815d0a0a18f415986850a6a0ad43628f8d1e6a554c9bc8ec10a060a4c07f954d03e20e7408b81f506660d6400881af1aaa003c3918e17003e12bc3af955d235500464a8801109ee2b243698ac70b42111c3eb8357161d003e0a681af0e421c8c39387750ebe1ffc370800f204a394420a811b04aa3c0a007c295052e003c56486d3088e2b1a007c243093202bc156800f0ed227e40768a38815f4c5c5fa8bdf0c0e2a62007c8012d161da463d8ccf19e21eac00740958ce251fc02186a880d3088c500402d821a01a4a8e802d0fde15da016c0692bc65474056810d071200b415080fc805b0ddc03495e3005a54dc06a804305ba02b49cf8677021a1124162827b012a14fc29880e9161602cc1ce8bf906162d4a034c0ad06ee043406a804300d2043c25082c507160b74a0f85e5012a141c05986990d3a12941b980af030101a61bb8051021a0354021817902e205d479a8069058a0b7407983fd1c323eac2b381891fd23b4411582532509043606a804309a5025606a86db01290356056810d0db601640218a03001a049c2348051021a12d425380430892091432586b315aa2b1457080d50d4a2bdc4248afe824f043402186db14e90436539804301d3059458580e59cde2b7cb9b80e3906a1d9c02c80e1a8d2280206ac2451f9207143be85351d2a01744d6925901d2494204ac04315da11dc36d80ad0086014406a85af0892002c75f80e117f62c945f989171226302c25d93fd276e1264424859f0d862a640b0815f105620a441187410f42595c3df83ef048e490c128858b012903860b180e116aa2d3425d859e81c3039c56a40d58db6281c50e80e7146d02ce9808ac916b6342c66b8c03148e1944a0680d480b7005c02d80b281bf00a47c680bf0301031e564976701c10146028954f018e136c0c940c780a2056406382b904c611d2063c00500a302b407184db2a9e129c259856909aa0144063810d058a039406f410d9fae14fa071c0e3015a0a8c14e86a10d360564aa7805108e2077c27180bd0b4a0e0c1d88181021a0f2c1fc40e3815a056415180e31a82136416180de81c70b24151829d0d421a6c02e954f2026014423880e3024e561cafb802f0252164c0e795a682534e344e840e3aa9e39c41b3835f1b8e038c7cd812909e6062c17b41299d0e179471b405188e20142093c4370bca178c8e641199da6060c764403f8aca492c99d82f1042e042c01f40e982ba4e4205bc4eb0d66524c12187d70e9602dc3da40c7961603a402e80c100360ad402c80c715122b7c5758063097619bc09383bf015a164409440e981d202b2031c343068a320a02ec05d156500ae23484b1062e00ac031405d80b20174060800700360ad415f8119154a02b430b80e9037602e45548499049d046602e801b000e08fc056405d80ba))) (q (q (ReplayFast.packedGroup 6 0x12540028359037e09bc0f794452be6507c0ba817b0a1a4a0c4e08031007a01e47f28f6d21960e9404b80c50f2500f601e81431e5206147f7403d800e00144e081af0e4a1e64025803d21de06147d2404b9f4e06148784031800e00140df8009092a09bca22941f03de57cc941850d02f605d41ac80310096052472e8007000a27040d787250f3200f479681851fe1012e0038359037e002424a800504de5114a0f817502f657cc28681ef250600c4015837d1fca102c6a8921106f20a3c5604031800e001401a814504a600c41be8fe508163d9c41991168063001c1298145000a27040d787250f3200c401e90e1030a3e1a01ec0072df500c686f81851f0900260038005001212cc0df826f03de5114af9941f02f61434941889f1382086c1bf820d1fda366c0388d548013001c04e82b5005600c4058800d096a002408d801501c6028a004c02b0012033c0874009800e0174004822f0b32192c361882324b2027415a802b0a6a036ca3480d50db2301a018c00700ba00241178599005a00c4003805d001200b404e82b50056043c36c8a19148a084c04f402d800e4c5c11785990442027415a802b0a6a046c031822525e25aec01688390fea201c01e8069143500f69de8af4805b046c04c80a28027001c08d822f0442027415a802b0a6a00b400980c303a500c6003864b0d86208c92c809d056a51a402c4009800e00f401884e5067e012c0bf817d02f2001400484b1094e0174030805b044a076c03296af019603bc008815300a5019600380051d3a142c28489912426268414f809312c20524390822925f6469caa391ae8063001c025817f02fa05e400280090962129c01e810709aa01840b1962f0062016c0ed822d04620b9c07780cb00525abc18788a480b7001c030811b0962129c02e853500b60d5467b8fc9148d00c600381632c5e0f5c08e825d000a3a7417a82e100ba0274abb8109025e09e4018808501de032c014802705e63fa475b80651fea3e2c039819b1b461202039c8ad1aa9019600380051d3a25c40398007000a3a748af911b1dca368c7ed4031800e023406482e705b202aca3980308097001c01e809d0056001427384e3067e12d4025806500a611ac0a9800700ba027415a802b01920f840ae807b00b24d5c0f092cb02365aec41e80150d9501ee569864b0b761b0c411925926ae2fbc36c804280cb001c002802b013a00f402584e709c60b8481981632a82020c032406f800e139c81984e3000a0b840b1807b2a81012e00384e7067e138c02e80b108b210c421981bb0096163c2cd82cd00de189428482850a4e009c79a80cb207101beb5780cb05b60f82025c007086210bc22c80a505f206cc29986590b2609dc1a9403d800e0174002839d03fa08240cb806f089208f426c846b08c6001c006809d056a00ac025864b0b761b0c411925901ba039c01e80c681bb16ec3618823247e1b640f98add276e4f7c7ca404b800e003404e82b50056046c96e804a80ef0d24569406f800e065c02e809d056a00ac03784a7096201040be815b00c20894095811b00975aec0598015009501be00381970272001403b8df31c7a395406e81af040a01ba03bc007032e01dc0a7817126720f82066c4c907c101de0038005041207f42748d9109c2065c09c815b0302124c00181b91b3608341b68073835e01be3928747046d00ae003825f00ae01bc11d801703860c9c03b81fd041201cc0cb84e9267200ac0ad8445030100ae003802b064e0074944817107c101de003801d064e001412f822728e6366c342820b0002015ca2481c3002e08ec0378621063e01dca38869d0d320dcc09980cd04363fb410688271b6e3552061c8cf0fd502de6088c091436218c0e28bf10f5e11249c2404f800e005c05b8007002e013c04a86d919e9013e325841b009e4eda05bc64b016e3f240618715276e08cc25a881681530914325968b0152030e0d080fe81531c540548661022d02de32580b70e2a126c06d81d6816f3e5c0af40ad8806025203fc2430cde192c03f968b015212f407f40a9878a126c410407f8c9601fc50b871503ad01fe12180db11e6126c1468c0080eb1b6409a82e301e5016e08d8bf11806302411a8862809b02a40b38a70808f5244026403f825a0602009c11b00263462016c36102350086003805a801718441b84007800e046c0038021001600b400d85af015a043c0b094a5015e15a43a4807f08d207040d383c5016d00b602c8007015a002c010802d0936017401f801a805b001c016864b02c100b600385af0016006c05686c31056043c016831101c900b62e584ed004216bc05682230f3e00fc02e400b8042001c3248499001600b402381e9042a0cb2023c00703f500b6003810e8017008400380ad053a0f7c005804701aa194ca3f802d2d99011e0108007008d0086056802108c200b2010c0210472001c05684ef2d9a194c00d863d053a56140788ea10ad21384149823f2b1a0e7429a80070b5e078c03a85eb100a200c3e886ef0d86030c057805d09fa36a41f283eb02e2406a03ac0ad053a01d415a833d2b1a12d4a398535000e19dc12e868503f605840d3824506d601746d483b502ba05c40ba827526ae04742878eb30eda049413d871b03563fd40d68045261e3554390872308964bec3af9569052a3c1a010c007015a) (ReplayFast.packedGroup 6 0x61a016c02b1ed500660038009043a065c00282e109ce05b4011805d002a08c4009802b08920a2c29a811b0032049c0c481a50936197c1e94023800e02f409e4019821e001c0158013002a08c408d821100b209140a381930362197c23d4015800e004c0158009043a0a9c0cb84e7067e001429a811300ba005408d804f015e53bc00c801b08b206a200cc5351f92043a00ac02b002a27fc0bb8015805614d400a8fc915ea1b645794015800e002410e8005032e139c19f811300ba004c0158535002a300460382e318210056003802b001208740cb84e3096a139c19f8013000a0ca42d5811300ba0a2c29a865d0db202dc6014013800e00ac004821d032e139c0b680b100dd0026003802b0a6a002424a803100ba00640de81b703fa082400980b1001a005424e802d008600ec0118039021a012c7e482e70171008e0038009092a00c400c80130162003402e8015093a00b401d853503fa082402184b5036e06f41ce809d056a00ac1a1802300960b9c02a856d0116059427f80ec80ab2b7406084ff01e5012e043803d0ae5008e011856d003d00f604383d102420d0201dc00709b208240fe809d007600f400d4043800e136425a839d00ba027402181a9033e0d0c2b68a99007600f608581212706056c9b0962305f900b600380150026003425a8031016200641ce805d013a0ad401585350db22b740168be306864f7c2b6883915321fd411887fc805b005436c802b1582001c1228013016200ac00a80310db22b7402e8009093a003425a8019041207f435e84e9073a125404e82b50a6a0d0c0368fb90ada28cc0ae8a4f0302048401d401580b2001c00980b1013a0ad408d8adf158649245004013800e00640db81bd006201740048495013a0ad40158013002a00f408d8225005a014c06883230cba028c5698835092e1d9c0708c02807b001c00a8013003206f4018805d0012125404e82b50056126c21180d105ce1a9c013c18302be025427f80fe802b001c00c81bd006201740048495013a0ad4015853502c6138400a849b084611ac17380270db204d40af80a90129009e0038019037a002424a816309c200c402e8015084611ac173849b005600f467a4015800e002424a801902c613840ee81b7037a00c402e809d056a00ac08d96bb005a00543658053106a11ac95280b30fda2b4a009c03100ba00240158103002612d407d81f7000e00ac009803100ba002408184b501f607cc00c81bd092a138423582e703e214d402580748027001c015803100ba00240818019037a125401380df038e00ac018805d0012040c24a81632576001c00c81bd00620174004802b0a6a065c1738013093602b40258a391f922fd2025c00700620174004849b013a0ad4015853500fe02a45bf403d800e00c402e80090936027415a802b0a6a30040548adc804f001c015803100ba00240818019037a14d40888121032e0b9c009849b12be02b401381151489009e4af811503ca03fa00cc0070012125400282e109ce138c00c941f01960094050818102ae048c3fb845902c500660038009092a001417084e709c600dc018805d00560064a39850d20be085c0e781950a16009c2cd8353007a020405f80e900a900f6003849500de0b9a01bc153007900660038005003200dc4e0804b1e5e06bc3928747001200c424a84e700b608dc7f5405b800e017424a815702f605c402f82e50612035c08c83670456469201bc9b9230e08048e24019800e012c00289c10012125427184e705c200c402e835f00b601cc01e80191c6200dc032806b02f604ec038406b9202095a01bc49500d60c6c01b817b023d00660038009092a001417084e709c600c4025805b00e600f402e835f085e05cc00c80ef02ea1d92039c007000a270424a84e700ba020409c846302a6055c038954d005202fc074407187560d7c718803700d6019419781ff231d01960038005238236148c1405b800e00c402e800906ca012c00289c1092a139c16a805b00ca020409c846b02a6055c0d795f7006e1504392802900d61e6405f83ad071e029a032c007001200c4025805b000a0b544e0849509c6139c170805d007a017c718813b006e15040d7806b0e4a1e641d6838f238636148c2405b800e001416a805d06ca270424a84e309ce0b8402d803d00be04ec01b81af00d607fc10287251f0246443cc8d7080bf001c0bd840901de0b9ca384037800e04ec0d787250f32019401a803700be40446b88f2480cb04ec0d7872506ca0e9c05381751181016e00380051382139c19f8087010204e4235815302ae06bca3895f70e4a0294014802f017e149c7598ff5074e029a025c00700121254273803100ba0014205804b00b60df47f28d5106ca0d7c03e806500e601c4040846b017e00a4afb407392564452038c0070012125400282e109ce138c01e87630062102c025805b06fa3f946a8805d06be01941b2807d02ea270401582d500e20f7c07a831b1ffa44ea038c007000a027424a82e109ce138c0ba84b5067e017415a94712a3e0b4c11880a50922172419182030846197c03b811a80cb001c80082d506f1016e003805d02ae05ec077805505ce1024a38404b800e00142058009092a138c27382e1006201740158139007a04ec0bd817100aa02443fb8409051e0c8a01ec4332afa058a018c0070012)) (q (ReplayFast.packedGroup 6 0x2400180b12c5e07b4211806700232b4c8128691058d00360038003000a04dc0de81a3001e02fc012809b005a0174000801d092a003427084a12bc611642118ad3092e061a007c0070006001409b8031005a02740d1805d00021254004800f0022002c23c84d9001a063c13d81530502023c22c84350846080c1128ef71e3a147c78a400b800e0014018809d056a000c0d18001003a005402c82450ade0aac965800b107a0034b9b832301f62b72005c0070002007400181a300ba01642b78015096a004c1a2800b0edd004e0038001003a00140188003002a027415a81a300ba09142b782ab259620f4b9b8add002602c42dd8d06802b17545604013896a5cdc3658add0c1e184c2374011800e003c0018005026e00c401681a300ba000400e84950236126c24e801108f2064a008c4d9001a063c564815301f6023a007c059000e0014001800f033a076c01881370522000400e80110236068c02e809d056a126c013849d0036550c0b883d1092a003426c8f05005e07540e881cb03d604740ae84b501621acc108802d0a0a09149ab80550ed21db40cc871b260a01141e4819312fa03e4a2a870f089e1c840d791730d220242008c007000a00c404e82b500261dac02c82450021004e02c8007000a00c404e82b5048a004c965801180220aaa009c0070002007400985d51ed65aea009c007107a1ad40018005001e06740ed81a300ba00041b4835d003a0044403858d09d61e2c64586d9191100460038001003a01a436c856e801f001c00181a300ba00041b4835d000a00c404e82b50b9207bc02c86b9048a003c08d8069055659fc3b592cb106a201c2c684ed0f163242007c00700b2091435c81ef0b92000c0d1805d00020da41ae80050062027415a801d093a003c36c856f055659fc3b592cb106a201c2c684ed0f16323a007c00700b21ae400881ef0b92000c0d1805d00020da41ae800f00261dac4038223021d004e00380050062027415a9469021d003e0038003000a04dc0de82910002125427681eb0252007c183803d05d6003c1a881cd02d2550a008c00703de172400181a300ba000424d811b15fa19943b780588003001c001802b026e001c001800109b60c5c26b84a70022002499c801304e201841129205160d004e0bc80fc8003000401580308003001c0158003026e0044000953325121164270800700220004a998439029e065c0fa928908b20f7c20d802b002e004c6c8941f0a79004e00180152412480c009868f029635a200ac149035e1c8c3af8014802f002412e8003228245dc05a916e8003001c01580110012000c01981bf013a00b413d8d8d002e060408280eb09b200a4a1480010a7a034c8984001800e000c00482810002227c10d80190045000601a897d0001005e00380030012004404e827b050200ac6c6827904fa086c0168291002e00cc0db81bd037e3ae46c8803b02a600dca8e845900a60034788803905e6087c79a861f01b100ee10d8003004606bc391875f002a3ad49048f8f0432480a00ac00904ba000c00a40239b56008a01cc00709c20dec788951d08b210b421a95f706621e5444f8dd30cb2355427c91410d224ffa019c007005600ca008c007000a00c40084033800604da018c0070012000c14d8299032e04da016c007000600b2008c0070006004448c802da67204da008c007000a0042015c007000900460038009000604dc00884d709b2033484481d91b1a05340ba8171186e0d2c0ad8033032e079c0118019081a31e40588f8c8047002412e8003228245dc804916f201e012200cc00904ba000c0d78d550e461d7c00980158e620a52009c31d2405002600380030012015c00e831708d20144120816f00261e0cad280108027001c02b82e9003a4e7c0984009800e000c00281a3026e0a440dd809d0012041c0098023002a0b5c17d4015800e000c0d18005026e06ec04e80090026008c26c81070032001c08381bd02f60052011c10727660604075802526cd0066264803e8027001c0018005034606ec09b800909b202749b481bd01364d2c13a81710282008c1ef8013020e10449c18e3101ee006428a83910066081c3478f548047001c0dd809d00124da40018005026e13640b88141037a4d2c0d1809b04ea041c09f80f70032371428a81b5072200cc10383e70d1e0cac0fc4013800e041c0de80b10029002600380050376027400181370346017400685b502b21604ad2804708b2040c10781010d3e192c02c8101048a0cb4067400380120b0c003800900260564136802b0112020414d815102aa000c2da8041002b0bec9a5805d1b8a058c0c581028007001c136805d090608240fe85b500821af427482c303024ce40b584870006371400a88d30b0500661c681911d36063474f4015827e0e341b384128027001c009801500c2046a00ac007002601840038a01002612c4015804d096601742538063002a4c5c02c8aeb15a62b0c5838245017601a41e181c915ea08c457e4015802612cc018805c8027001c0028009043a065c17084e708920cfc0b68013002a08c405285c90046017400c802d006316ec2df8a00805b4c5c015802d00c62bf42768665160e00e440e8031100e01a45f2403980120a2c29a86450d2d00c640e963700d20162016c02b005a1b6457d80590cca192c12289ff08f6) (q (ReplayFast.packedGroup 2 0x40b0400394e600060038003000a068c0188137052206f4007817b017e026c014800d00020024005400189b201740008495023600440b181ed08450046000805d0236127424a95410035002600384d9037a026c0db8001092a000c00481630922550436c938d0021002600381bd017e00a402e8001092a) (ReplayFast.packedGroup 0 0x8400080030736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31453 : (runProg 6 (evenMask 217) (s31453,get4 s31453 0) p31453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h64 h78 h87 h94 h96 h103 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31453 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7074 u80 80),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R (R (R Z5071 u23 23) u86 86) u87 87) u126 126),Z7720,(R u4 Z984 4)⟩,⟨Z2173,(R Z5563 u93 93),Z2173,Z2173⟩,⟨(R Z2909 u128 128),Z6366,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4213 u23 23) u87 87),Z7229,(R u68 Z168 68)⟩,⟨Z1389,(R (R Z5214 u23 23) u87 87),Z1389,Z1389⟩,⟨Z2319,(R Z5729 u103 103),Z2319,Z2319⟩,⟨(R u121 Z3040 121),Z6658,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4381 u93 93),Z7368,(R u65 Z421 65)⟩,⟨Z1771,(R (R Z5307 u23 23) u87 87),Z1771,Z1771⟩,⟨Z2583,Z5831,Z2583,Z2583⟩,⟨Z3373,Z6827,Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4573,Z7501,(R (R u78 Z700 78) u80 80)⟩,⟨Z1971,(R (R Z5429 u93 93) u126 126),Z1971,Z1971⟩,⟨(R u53 Z2727 53),Z6116,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3644,Z6948,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,Z7116,(R u65 Z26 65)⟩,⟨Z1023,(R Z5130 u86 86),Z7806,Z1023⟩,⟨Z2207,(R Z5662 u103 103),Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z6426,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4240 u23 23) u87 87),Z7260,(R u65 Z212 65)⟩,⟨Z1430,(R (R (R Z5234 u23 23) u87 87) u93 93),Z1430,Z1430⟩,⟨(R (R Z2374 u14 14) u48 48),Z5758,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3094,Z6717,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z479 78),Z4476,(R Z7412 u80 80),(R u78 Z479 78)⟩,⟨(R u4 Z1831 4),(R (R Z5337 u90 90) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z5865,Z2634,Z2634⟩,⟨Z3470,Z6885,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z721 15),Z4605,Z7535,(R u15 Z721 15)⟩,⟨Z2033,Z5472,Z2033,Z2033⟩,⟨(R u117 Z2747 117),Z6182,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3710,Z6980,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3889,Z7165,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z5164 u86 86),Z1235,Z1235⟩,⟨Z2238,(R Z5685 u126 126),Z2238,Z2238⟩,⟨(R u57 Z2948 57),Z6486,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z281,(R Z4289 u90 90),Z7285,Z281⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z5265 u23 23) u87 87) u103 103),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R u15 Z2417 15),Z5782,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 Z3172 64),Z6753,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4512,(R Z7440 u80 80),(R u4 Z555 4)⟩,⟨Z1871,(R Z5374 u90 90),Z1871,Z1871⟩,⟨Z2677,Z5986,Z2677,Z2677⟩,⟨Z3531,Z6908,Z3531,Z3531⟩⟩,⟨⟨Z859,Z4677,Z7635,Z859⟩,⟨(R u57 Z2086 57),(R Z5504 u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2780 117),(R Z6236 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3735,Z7013,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4181 u86 86) u126 126),(R Z7191 u80 80),(R u4 Z152 4)⟩,⟨Z1347,(R (R (R Z5196 u23 23) u87 87) u90 90),Z1347,Z1347⟩,⟨(R u112 Z2274 112),(R Z5707 u126 126),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3002 57),Z6582,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4340,Z7314,(R u4 Z353 4)⟩,⟨Z1723,(R (R Z5284 u23 23) u87 87),Z1723,Z1723⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z5806,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),(R Z6785 u80 80),(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4542 u103 103),(R Z7469 u80 80),(R u15 Z614 15)⟩,⟨Z1937,(R Z5404 u90 90),Z1937,Z1937⟩,⟨Z2704,Z6050,Z2704,Z2704⟩,⟨Z3585,Z6927,Z3585,Z3585⟩⟩,⟨⟨Z941,(R Z4724 u126 126),Z7682,Z941⟩,⟨Z2141,(R (R Z5538 u93 93) u103 103),Z2141,Z2141⟩,⟨(R u64 Z2868 64),(R Z6302 u80 80),(R u64 Z2868 64),(R u64 Z2868 64)⟩,⟨Z3783,Z7044,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z7078 u80 80),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z5091 u86 86) u103 103),Z7728,(R u4 Z990 4)⟩,⟨Z2177,(R (R Z5575 u93 93) u126 126),Z2177,Z2177⟩,⟨(R u57 Z2917 57),Z6378,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4220 u23 23) u87 87),Z7234,(R u68 Z172 68)⟩,⟨Z1393,(R (R (R Z5220 u23 23) u87 87) u126 126),Z1393,Z1393⟩,⟨Z2336,(R Z5740 u103 103),Z2336,Z2336⟩,⟨(R u64 Z3064 64),Z6674,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u93 93),Z7390,(R u65 Z428 65)⟩,⟨Z1787,(R (R Z5311 u23 23) u87 87),Z1787,Z1787⟩,⟨Z2600,Z5836,Z2600,Z2600⟩,⟨Z3380,Z6835,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z709 15),Z4579,Z7508,(R u15 Z709 15)⟩,⟨Z1975,Z5446,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6134,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,Z6954,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,Z7124,(R u65 Z30 65)⟩,⟨Z1082,(R (R (R Z5146 u86 86) u103 103) u126 126),Z7819,Z1082⟩,⟨Z2215,Z5668,Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z6438,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4245 u23 23) u87 87) u126 126),Z7265,(R u65 Z219 65)⟩,⟨Z1458,(R (R Z5250 u23 23) u87 87),Z1458,Z1458⟩,⟨Z2379,Z5763,Z2379,Z2379⟩,⟨(R Z3101 u128 128),Z6724,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z517,Z4492,(R Z7417 u80 80),Z517⟩,⟨(R u4 Z1837 4),(R Z5354 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,(R Z5869 u126 126),Z2648,Z2648⟩,⟨Z3475,Z6890,Z3475,Z3475⟩⟩,⟨⟨(R u15 Z725 15),Z4620,Z7546,(R u15 Z725 15)⟩,⟨Z2053,Z5482,Z2053,Z2053⟩,⟨(R u117 Z2752 117),Z6192,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3718,Z6988,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3906 u23 23) u87 87),Z7176,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),(R Z5171 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z5695,Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z6506,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4309 u90 90),(R Z7295 u80 80),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5269 u23 23) u87 87),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u15 Z2421 15),(R Z5786 u126 126),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3228,Z6758,Z3228,Z3228⟩⟩,⟨⟨(R u4 Z563 4),(R Z4518 u103 103),(R Z7455 u80 80),(R u4 Z563 4)⟩,⟨(R u53 Z1888 53),(R Z5379 u90 90),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2683,Z6010,Z2683,Z2683⟩,⟨Z3550,Z6912,Z3550,Z3550⟩⟩,⟨⟨Z887,Z4690,Z7640,Z887⟩,⟨(R u57 Z2099 57),(R (R Z5521 u93 93) u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2806,Z6250,Z2806,Z2806⟩,⟨Z3741,Z7020,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4190 u23 23) u87 87) u90 90),(R Z7196 u80 80),(R u4 Z156 4)⟩,⟨Z1359,(R (R (R Z5200 u23 23) u87 87) u90 90),Z1359,Z1359⟩,⟨(R u112 Z2280 112),(R Z5714 u103 103),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3012 57),Z6602,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4352,Z7340,(R u68 Z372 68)⟩,⟨Z1735,(R (R Z5289 u23 23) u87 87),Z1735,Z1735⟩,⟨Z2507,Z5813,Z2507,Z2507⟩,⟨Z3317,(R Z6790 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),(R Z4552 u103 103),(R Z7475 u80 80),(R u78 Z632 78)⟩,⟨Z1944,(R Z5409 u90 90),Z1944,Z1944⟩,⟨Z2709,Z6060,Z2709,Z2709⟩,⟨Z3593,(R Z6933 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z958,(R Z4731 u126 126),Z7700,Z958⟩,⟨Z2151,(R Z5542 u93 93),Z2151,Z2151⟩,⟨(R u64 Z2879 64),(R Z6318 u80 80),(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3789,Z7050,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,Z7088,(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R Z5099 u86 86),Z7779,(R u68 Z1006 68)⟩,⟨Z2184,(R (R Z5584 u93 93) u126 126),Z2184,Z2184⟩,⟨(R u57 Z2921 57),Z6394,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4229 u23 23) u87 87),Z7242,(R u1 Z176 1)⟩,⟨(R Z1415 u32 32),(R (R (R Z5225 u23 23) u87 87) u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,(R (R Z5745 u103 103) u126 126),Z2346,Z2346⟩,⟨(R u64 Z3070 64),Z6689,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z440,(R (R Z4416 u93 93) u126 126),(R Z7400 u80 80),Z440⟩,⟨Z1815,(R Z5319 u90 90),Z1815,Z1815⟩,⟨Z2607,(R Z5855 u126 126),Z2607,Z2607⟩,⟨Z3415,Z6863,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z713 15),Z4585,Z7515,(R u15 Z713 15)⟩,⟨Z1985,(R Z5452 u126 126),Z1985,Z1985⟩,⟨(R u117 Z2738 117),Z6146,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3686,Z6962,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7141,(R u65 Z34 65)⟩,⟨Z1182,(R Z5153 u86 86),Z7838,Z1182⟩,⟨Z2221,Z5672,Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z6462,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4249 u23 23) u87 87),Z7272,(R Z249 u14 14)⟩,⟨(R Z1472 u30 30),(R (R Z5255 u23 23) u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5767,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3105,(R Z6733 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z541 u79 79),Z4500,(R Z7430 u80 80),(R Z541 u79 79)⟩,⟨(R u68 Z1853 68),(R (R Z5361 u90 90) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z5931,Z2663,Z2663⟩,⟨Z3495,Z6897,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),Z4632,Z7562,(R u1 Z814 1)⟩,⟨(R u112 Z2067 112),(R Z5486 u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2756 53),Z6206,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3724,Z7002,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4142 u86 86),Z7181,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1296,(R Z5186 u86 86),Z1296,Z1296⟩,⟨(R Z2264 u48 48),Z5699,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z2956 57),Z6514,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4324,(R Z7300 u80 80),(R u4 Z339 4)⟩,⟨(R u65 Z1692 65),(R (R Z5274 u23 23) u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z5791,Z2439,Z2439⟩,⟨(R Z3258 u128 128),Z6762,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4529 u103 103),(R Z7459 u80 80),(R u68 Z580 68)⟩,⟨(R u117 Z1907 117),(R Z5387 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,Z6030,Z2692,Z2692⟩,⟨Z3568,(R Z6917 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z913 u86 86),(R Z4702 u126 126),Z7664,(R Z913 u86 86)⟩,⟨(R u121 Z2115 121),(R Z5526 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2817 53),Z6266,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3749,Z7029,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4198 u23 23) u87 87) u93 93),(R Z7200 u80 80),(R u68 Z160 68)⟩,⟨Z1373,(R (R (R Z5205 u23 23) u87 87) u90 90),Z1373,Z1373⟩,⟨(R u112 Z2285 112),(R Z5720 u103 103),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3026 121),Z6618,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z387,Z4360,Z7347,Z387⟩,⟨Z1755,(R (R Z5299 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5823,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z6801,Z3337,Z3337⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4558,(R Z7480 u80 80),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1948,(R Z5414 u90 90),Z1948,Z1948⟩,⟨Z2715,Z6082,Z2715,Z2715⟩,⟨Z3613,(R Z6938 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z5061 u23 23) u86 86) u87 87),Z7706,(R Z968 u87 87)⟩,⟨Z2160,(R (R Z5549 u93 93) u126 126),Z2160,Z2160⟩,⟨Z2895,(R Z6334 u80 80),Z2895,Z2895⟩,⟨Z3799,Z7061,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7112,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z5112 u86 86) u93 93),Z7789,(R u68 Z1013 68)⟩,⟨Z2188,(R Z5655 u103 103),Z2188,Z2188⟩,⟨(R u57 Z2928 57),Z6416,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4234 u23 23) u87 87),Z7246,(R u65 Z202 65)⟩,⟨(R u96 Z1425 96),(R (R (R Z5230 u23 23) u87 87) u93 93),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2354,(R Z5751 u103 103),Z2354,Z2354⟩,⟨Z3086,Z6702,Z3086,Z3086⟩⟩,⟨⟨Z464,(R Z4470 u103 103),(R Z7405 u80 80),Z464⟩,⟨(R u4 Z1822 4),(R (R Z5330 u90 90) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R Z5860 u126 126),Z2611,Z2611⟩,⟨Z3422,Z6876,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z717 15),Z4592,Z7531,(R u15 Z717 15)⟩,⟨Z2001,(R Z5461 u103 103),Z2001,Z2001⟩,⟨(R u117 Z2742 117),Z6162,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3692,Z6975,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,Z7152,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1208 u32 32),(R Z5157 u86 86),Z7849,(R Z1208 u32 32)⟩,⟨Z2233,Z5681,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z6474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4273 u90 90),Z7279,(R Z254 u14 14)⟩,⟨Z1566,(R (R (R Z5259 u23 23) u87 87) u103 103),Z1566,Z1566⟩,⟨Z2413,(R Z5777 u126 126),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6741,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R Z4508 u126 126),(R Z7436 u80 80),Z546⟩,⟨(R u68 Z1860 68),(R (R Z5369 u90 90) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,Z5966,Z2668,Z2668⟩,⟨Z3501,Z6903,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z4642 u126 126),Z7583,(R u65 Z843 65)⟩,⟨(R u112 Z2073 112),Z5498,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2760 53),Z6218,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3729,Z7006,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4160 u86 86),Z7185,(R u4 Z148 4)⟩,⟨Z1312,(R Z5191 u86 86),Z1312,Z1312⟩,⟨(R u112 Z2269 112),(R Z5703 u126 126),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6524,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u4 Z346 4),Z4330,(R Z7304 u80 80),(R u4 Z346 4)⟩,⟨Z1706,(R (R Z5280 u23 23) u87 87),Z1706,Z1706⟩,⟨(R u112 Z2485 112),Z5795,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u64 Z3265 64),(R Z6780 u80 80),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4536 u103 103),(R Z7464 u80 80),(R u68 Z592 68)⟩,⟨Z1924,(R Z5394 u90 90),Z1924,Z1924⟩,⟨Z2698,Z6040,Z2698,Z2698⟩,⟨Z3578,Z6923,Z3578,Z3578⟩⟩,⟨⟨Z917,(R Z4716 u126 126),Z7674,Z917⟩,⟨(R u121 Z2126 121),(R Z5531 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),Z6284,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3776,Z7037,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4208 u23 23) u87 87),Z7211,(R u68 Z164 68)⟩,⟨Z1379,(R (R Z5210 u23 23) u87 87),Z1379,Z1379⟩,⟨Z2299,(R Z5724 u103 103),Z2299,Z2299⟩,⟨(R u121 Z3036 121),Z6638,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4368,Z7363,(R u1 Z396 1)⟩,⟨Z1763,(R (R Z5303 u23 23) u87 87),Z1763,Z1763⟩,⟨Z2560,Z5827,Z2560,Z2560⟩,⟨Z3355,Z6821,Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4566,(R Z7486 u80 80),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1961,(R (R Z5420 u93 93) u103 103),Z1961,Z1961⟩,⟨(R u53 Z2722 53),Z6102,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3637,(R Z6942 u80 80),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5067 u23 23) u86 86) u87 87),Z7712,(R u4 Z976 4)⟩,⟨Z2164,(R (R Z5557 u93 93) u126 126),Z2164,Z2164⟩,⟨Z2904,(R Z6342 u80 80),Z2904,Z2904⟩,⟨Z3805,(R Z7069 u80 80),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R Z7075 u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5072 u23 23) u86 86) u87 87),Z7723,(R u4 Z986 4)⟩,⟨Z2174,(R (R Z5564 u93 93) u126 126),Z2174,Z2174⟩,⟨(R Z2910 u128 128),Z6368,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4214 u23 23) u87 87),Z7231,(R u68 Z169 68)⟩,⟨Z1390,(R (R Z5216 u23 23) u87 87),Z1390,Z1390⟩,⟨Z2320,(R (R Z5730 u103 103) u126 126),Z2320,Z2320⟩,⟨(R u121 Z3041 121),Z6662,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4382 u93 93),Z7378,(R u65 Z422 65)⟩,⟨Z1773,(R (R (R Z5308 u23 23) u87 87) u126 126),Z1773,Z1773⟩,⟨Z2585,(R Z5833 u126 126),Z2585,Z2585⟩,⟨Z3375,Z6831,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z706 15),Z4574,Z7504,(R u15 Z706 15)⟩,⟨Z1972,(R Z5443 u103 103),Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z6118,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,Z6950,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,Z7119,(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z5133 u86 86),Z7808,(R u53 Z1032 53)⟩,⟨Z2210,Z5663,Z2210,Z2210⟩,⟨(R u121 Z2933 121),Z6428,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4241 u23 23) u87 87),Z7261,(R u65 Z213 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z5247 u23 23) u87 87) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u112 Z2375 112),(R Z5759 u126 126),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3098,Z6719,Z3098,Z3098⟩⟩,⟨⟨(R Z490 u90 90),Z4480,(R Z7414 u80 80),(R Z490 u90 90)⟩,⟨(R u4 Z1833 4),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,(R Z5866 u126 126),Z2635,Z2635⟩,⟨Z3471,(R Z6886 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z722 15),Z4608,Z7537,(R u15 Z722 15)⟩,⟨Z2042,Z5473,Z2042,Z2042⟩,⟨(R u117 Z2748 117),Z6184,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3712,Z6983,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z3890,Z7168,Z88⟩,⟨(R u57 Z1239 57),(R Z5168 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z5686,Z2239,Z2239⟩,⟨(R u57 Z2949 57),Z6498,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4290 u90 90),Z7287,(R u15 Z290 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R (R Z5266 u23 23) u87 87) u103 103) u126 126),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2418,Z5783,Z2418,Z2418⟩,⟨(R Z3183 u30 30),Z6755,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4514 u103 103),(R Z7441 u80 80),(R u4 Z557 4)⟩,⟨(R u53 Z1874 53),(R Z5376 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2678,Z5998,Z2678,Z2678⟩,⟨Z3534,Z6909,Z3534,Z3534⟩⟩,⟨⟨Z864,Z4680,Z7636,Z864⟩,⟨(R u57 Z2089 57),Z5505,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2782 117),Z6238,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3737,Z7014,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4182 u86 86) u126 126),(R Z7193 u80 80),(R u4 Z153 4)⟩,⟨Z1348,(R (R (R (R Z5197 u23 23) u87 87) u90 90) u103 103),Z1348,Z1348⟩,⟨(R u112 Z2275 112),(R Z5708 u103 103),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3003 57),Z6588,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4345,Z7317,(R u68 Z361 68)⟩,⟨Z1726,(R (R Z5286 u23 23) u87 87),Z1726,Z1726⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z5807,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),(R Z6787 u80 80),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4544 u103 103),(R Z7471 u80 80),(R u15 Z615 15)⟩,⟨Z1938,(R Z5405 u90 90),Z1938,Z1938⟩,⟨Z2705,Z6052,Z2705,Z2705⟩,⟨Z3586,Z6928,Z3586,Z3586⟩⟩,⟨⟨(R Z942 u23 23),Z4726,Z7683,(R Z942 u23 23)⟩,⟨Z2143,(R (R Z5539 u93 93) u103 103),Z2143,Z2143⟩,⟨(R u64 Z2876 64),(R Z6306 u80 80),(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3784,Z7047,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7079 u80 80),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z5093 u86 86),Z7730,(R u68 Z999 68)⟩,⟨Z2178,(R Z5576 u93 93),Z2178,Z2178⟩,⟨(R u57 Z2918 57),Z6382,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4221 u23 23) u87 87),Z7235,(R u68 Z173 68)⟩,⟨Z1394,(R (R Z5221 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2342,(R (R Z5741 u103 103) u126 126),Z2342,Z2342⟩,⟨(R u64 Z3065 64),Z6677,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4409 u93 93),Z7392,(R u65 Z430 65)⟩,⟨Z1789,(R (R (R Z5312 u23 23) u87 87) u126 126),Z1789,Z1789⟩,⟨Z2601,(R Z5837 u126 126),Z2601,Z2601⟩,⟨Z3382,Z6836,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z710 15),Z4580,Z7510,(R u15 Z710 15)⟩,⟨Z1976,Z5449,Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6136,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3682,Z6956,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,Z7126,(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5147 u86 86) u103 103),Z7823,Z1088⟩,⟨Z2216,Z5669,Z2216,Z2216⟩,⟨(R u121 Z2937 121),Z6440,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z225,(R (R (R Z4246 u23 23) u87 87) u126 126),Z7266,Z225⟩,⟨(R Z1469 u30 30),(R (R Z5252 u23 23) u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u78 Z2381 78),Z5764,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3102,Z6725,Z3102,Z3102⟩⟩,⟨⟨Z529,Z4494,(R Z7423 u80 80),Z529⟩,⟨(R u4 Z1838 4),(R Z5355 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,(R Z5871 u126 126),Z2649,Z2649⟩,⟨Z3477,Z6892,Z3477,Z3477⟩⟩,⟨⟨(R u15 Z728 15),Z4625,Z7548,(R u15 Z728 15)⟩,⟨(R Z2054 u48 48),Z5483,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2753,Z6198,Z2753,Z2753⟩,⟨Z3719,Z6989,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3934,Z7177,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1276 121),(R Z5179 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z5696 u126 126),Z2244,Z2244⟩,⟨(R u57 Z2953 57),Z6508,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4310 u90 90),(R Z7296 u80 80),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5271 u23 23) u87 87),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u112 Z2428 112),Z5787,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3237,Z6759,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z564 4),(R Z4520 u103 103),(R Z7456 u80 80),(R u4 Z564 4)⟩,⟨(R u53 Z1891 53),(R (R Z5380 u90 90) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2684,Z6014,Z2684,Z2684⟩,⟨Z3563,Z6913,Z3563,Z3563⟩⟩,⟨⟨Z888,Z4692,Z7641,Z888⟩,⟨(R u57 Z2100 57),(R Z5522 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2807 53),Z6258,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3743,Z7023,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4193 u23 23) u87 87),(R Z7197 u80 80),(R u4 Z157 4)⟩,⟨Z1363,(R (R (R Z5202 u23 23) u87 87) u90 90),Z1363,Z1363⟩,⟨(R u112 Z2281 112),(R (R Z5715 u103 103) u126 126),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3013 57),Z6606,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4353,Z7341,(R u68 Z373 68)⟩,⟨Z1746,(R (R (R Z5290 u23 23) u87 87) u126 126),Z1746,Z1746⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5814 u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,Z6797,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z634 78),Z4553,(R Z7476 u80 80),(R u78 Z634 78)⟩,⟨Z1945,(R Z5411 u90 90),Z1945,Z1945⟩,⟨Z2710,Z6070,Z2710,Z2710⟩,⟨Z3594,(R Z6934 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z964 u87 87),(R (R (R (R Z5057 u23 23) u86 86) u87 87) u90 90),Z7701,(R Z964 u87 87)⟩,⟨Z2154,(R Z5543 u93 93),Z2154,Z2154⟩,⟨Z2882,(R Z6322 u80 80),Z2882,Z2882⟩,⟨Z3791,(R Z7053 u80 80),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,Z7091,(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R Z5100 u86 86) u126 126),Z7784,(R u68 Z1008 68)⟩,⟨Z2185,(R Z5585 u93 93),Z2185,Z2185⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4230 u23 23) u87 87),Z7243,(R u1 Z180 1)⟩,⟨Z1418,(R (R (R Z5226 u23 23) u87 87) u93 93),Z1418,Z1418⟩,⟨Z2347,(R Z5746 u103 103),Z2347,Z2347⟩,⟨(R u64 Z3071 64),Z6690,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z456,(R Z4417 u93 93),(R Z7402 u80 80),Z456⟩,⟨(R Z1816 u103 103),(R Z5326 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2608,Z5856,Z2608,Z2608⟩,⟨Z3417,Z6865,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z714 15),Z4586,Z7516,(R u15 Z714 15)⟩,⟨Z1986,Z5453,Z1986,Z1986⟩,⟨(R u117 Z2739 117),Z6150,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3689,Z6964,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,Z7143,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5154 u86 86),Z7840,(R (R Z1203 u23 23) u32 32)⟩,⟨Z2222,Z5675,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6466,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4250 u23 23) u87 87),Z7274,(R Z250 u14 14)⟩,⟨Z1473,(R (R (R Z5256 u23 23) u87 87) u126 126),Z1473,Z1473⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5774,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6734,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z543,Z4502,(R Z7431 u80 80),Z543⟩,⟨(R u68 Z1854 68),(R Z5362 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,Z5954,Z2665,Z2665⟩,⟨Z3496,Z6898,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z817 1),Z4635,Z7567,(R u1 Z817 1)⟩,⟨(R u112 Z2070 112),Z5487,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2757 53),Z6208,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3725,Z7003,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4148 u86 86) u103 103),Z7182,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,(R (R Z5188 u86 86) u126 126),Z1302,Z1302⟩,⟨Z2266,(R Z5700 u126 126),Z2266,Z2266⟩,⟨(R u121 Z2974 121),Z6518,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4325 u103 103),(R Z7301 u80 80),(R u4 Z340 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z5275 u23 23) u87 87) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5792,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3259 u128 128),Z6773,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4530 u103 103),(R Z7461 u80 80),(R u68 Z581 68)⟩,⟨(R u117 Z1914 117),(R (R Z5388 u90 90) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2693,Z6034,Z2693,Z2693⟩,⟨Z3570,Z6919,Z3570,Z3570⟩⟩,⟨⟨(R Z914 u90 90),(R Z4704 u126 126),Z7665,(R Z914 u90 90)⟩,⟨(R u121 Z2121 121),(R Z5528 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6270,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3756,Z7031,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4200 u23 23) u87 87) u93 93),Z7204,(R u68 Z161 68)⟩,⟨Z1375,(R (R (R (R Z5206 u23 23) u87 87) u90 90) u126 126),Z1375,Z1375⟩,⟨(R u112 Z2287 112),(R Z5721 u103 103),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3027 121),Z6622,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4362 u126 126),Z7348,(R u1 Z389 1)⟩,⟨Z1760,(R (R Z5300 u23 23) u87 87),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5824,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,Z6803,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z685 78),Z4559,(R Z7481 u80 80),(R u78 Z685 78)⟩,⟨Z1949,(R Z5416 u90 90),Z1949,Z1949⟩,⟨Z2716,Z6090,Z2716,Z2716⟩,⟨Z3620,(R Z6939 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5063 u23 23) u86 86) u87 87),Z7707,(R Z969 u87 87)⟩,⟨Z2161,(R Z5550 u93 93),Z2161,Z2161⟩,⟨Z2897,(R Z6336 u80 80),Z2897,Z2897⟩,⟨Z3800,Z7062,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7113,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5113 u86 86) u93 93) u126 126),Z7797,(R u68 Z1015 68)⟩,⟨Z2189,(R Z5659 u103 103),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z6418,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4236 u23 23) u87 87),Z7257,(R u65 Z206 65)⟩,⟨(R u96 Z1426 96),(R (R (R Z5231 u23 23) u87 87) u93 93),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2356,(R (R Z5752 u103 103) u126 126),Z2356,Z2356⟩,⟨Z3088,Z6714,Z3088,Z3088⟩⟩,⟨⟨(R Z465 u14 14),(R Z4472 u103 103),(R Z7406 u80 80),(R Z465 u14 14)⟩,⟨(R u4 Z1825 4),(R (R Z5331 u90 90) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z5861,Z2613,Z2613⟩,⟨Z3465,Z6879,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z718 15),Z4597,Z7532,(R u15 Z718 15)⟩,⟨Z2003,(R Z5463 u103 103),Z2003,Z2003⟩,⟨(R u117 Z2743 117),Z6170,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3696,Z6976,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,Z7154,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5160 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2234,Z5682,Z2234,Z2234⟩,⟨(R u121 Z2945 121),Z6478,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4274 u90 90),Z7280,(R u78 Z263 78)⟩,⟨(R u15 Z1569 15),(R (R (R Z5260 u23 23) u87 87) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2414 15),Z5779,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6745,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4509,(R Z7437 u80 80),(R u4 Z548 4)⟩,⟨(R u68 Z1862 68),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R Z5970 u80 80),Z2671,Z2671⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R Z4644 u126 126),Z7586,(R u65 Z845 65)⟩,⟨(R u112 Z2076 112),Z5499,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2761 53),Z6224,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3730,Z7007,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4172 u86 86),Z7186,(R u4 Z149 4)⟩,⟨(R Z1313 u30 30),(R (R Z5192 u86 86) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2271,Z5704,Z2271,Z2271⟩,⟨Z2999,Z6526,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z347 4),Z4336,(R Z7305 u80 80),(R u4 Z347 4)⟩,⟨Z1712,(R (R Z5281 u23 23) u87 87),Z1712,Z1712⟩,⟨(R u112 Z2491 112),Z5802,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u64 Z3266 64),(R Z6781 u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4538 u103 103),(R Z7465 u80 80),(R Z595 u80 80)⟩,⟨Z1929,(R (R Z5395 u90 90) u126 126),Z1929,Z1929⟩,⟨Z2699,(R Z6042 u80 80),Z2699,Z2699⟩,⟨Z3579,Z6924,Z3579,Z3579⟩⟩,⟨⟨Z926,Z4719,Z7675,Z926⟩,⟨(R u121 Z2128 121),(R (R Z5532 u93 93) u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2843 117),Z6286,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3778,(R Z7038 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4209 u23 23) u87 87) u103 103),Z7212,(R u68 Z165 68)⟩,⟨Z1384,(R (R (R Z5211 u23 23) u87 87) u103 103),Z1384,Z1384⟩,⟨Z2302,(R Z5726 u103 103),Z2302,Z2302⟩,⟨(R u121 Z3037 121),Z6642,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4374 u93 93),Z7365,(R u1 Z402 1)⟩,⟨Z1764,(R (R Z5304 u23 23) u87 87),Z1764,Z1764⟩,⟨Z2576,Z5828,Z2576,Z2576⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4568,Z7490,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1963,(R Z5421 u93 93),Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z6106,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3639,(R Z6943 u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5068 u23 23) u86 86) u87 87),Z7714,(R u4 Z978 4)⟩,⟨Z2166,(R Z5558 u93 93),Z2166,Z2166⟩,⟨(R Z2906 u128 128),Z6350,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3806,(R Z7070 u80 80),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R Z7076 u80 80),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5086 u86 86) u90 90) u126 126),Z7724,(R u4 Z987 4)⟩,⟨Z2175,(R Z5565 u93 93),Z2175,Z2175⟩,⟨(R Z2911 u128 128),Z6370,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4217 u23 23) u87 87),Z7232,(R u68 Z170 68)⟩,⟨Z1391,(R (R Z5218 u23 23) u87 87),Z1391,Z1391⟩,⟨Z2321,(R Z5731 u103 103),Z2321,Z2321⟩,⟨Z3052,Z6666,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z424 65),(R Z4397 u93 93),Z7380,(R u65 Z424 65)⟩,⟨Z1777,(R (R Z5309 u23 23) u87 87),Z1777,Z1777⟩,⟨Z2598,Z5834,Z2598,Z2598⟩,⟨Z3376,Z6833,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z707 15),Z4576,Z7505,(R u15 Z707 15)⟩,⟨Z1973,Z5444,Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6122,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3649,Z6952,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,Z7120,(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z5136 u86 86) u126 126),Z7810,(R u53 Z1043 53)⟩,⟨Z2212,Z5666,Z2212,Z2212⟩,⟨(R u121 Z2934 121),Z6430,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4242 u23 23) u87 87),Z7262,(R u65 Z214 65)⟩,⟨(R u96 Z1439 96),(R (R Z5248 u23 23) u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u112 Z2376 112),Z5760,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3099 u128 128),Z6722,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z493,Z4482,(R Z7415 u80 80),Z493⟩,⟨(R u4 Z1834 4),(R (R Z5339 u90 90) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z5867,Z2639,Z2639⟩,⟨Z3472,Z6887,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z723 15),Z4612,Z7540,(R u15 Z723 15)⟩,⟨(R Z2051 u48 48),(R Z5479 u126 126),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2749 117),Z6186,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3713,Z6985,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3891,(R Z7173 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5169 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z5693,Z2240,Z2240⟩,⟨(R u57 Z2950 57),Z6500,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4296 u90 90),Z7290,(R Z304 u23 23)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5267 u23 23) u87 87) u103 103),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u15 Z2419 15),(R Z5784 u126 126),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3211,Z6756,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),(R Z4516 u103 103),(R Z7453 u80 80),(R u4 Z560 4)⟩,⟨(R u53 Z1879 53),(R Z5377 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2679,Z6002,Z2679,Z2679⟩,⟨Z3546,Z6910,Z3546,Z3546⟩⟩,⟨⟨Z882,Z4684,Z7637,Z882⟩,⟨(R u57 Z2095 57),Z5507,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2785 117),Z6242,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3738,Z7018,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4183 u86 86) u126 126),(R Z7194 u80 80),(R u4 Z154 4)⟩,⟨Z1349,(R (R (R Z5198 u23 23) u87 87) u90 90),Z1349,Z1349⟩,⟨Z2278,(R Z5709 u103 103),Z2278,Z2278⟩,⟨(R u57 Z3010 57),Z6592,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4346,Z7334,(R u68 Z366 68)⟩,⟨Z1729,(R (R Z5287 u23 23) u87 87),Z1729,Z1729⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z5809 u126 126),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),(R Z6788 u80 80),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z618,(R (R Z4546 u103 103) u126 126),(R Z7472 u80 80),Z618⟩,⟨Z1939,(R Z5407 u90 90),Z1939,Z1939⟩,⟨Z2706,Z6054,Z2706,Z2706⟩,⟨Z3589,Z6929,Z3589,Z3589⟩⟩,⟨⟨Z945,Z4728,Z7685,Z945⟩,⟨Z2147,(R (R (R Z5540 u93 93) u103 103) u126 126),Z2147,Z2147⟩,⟨(R u64 Z2877 64),(R Z6314 u80 80),(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3786,Z7048,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7086,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z5094 u86 86),Z7771,(R u68 Z1002 68)⟩,⟨Z2182,(R (R Z5582 u93 93) u126 126),Z2182,Z2182⟩,⟨(R u57 Z2919 57),Z6386,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4222 u23 23) u87 87),Z7236,(R u68 Z174 68)⟩,⟨Z1398,(R (R (R Z5223 u23 23) u87 87) u93 93),Z1398,Z1398⟩,⟨Z2344,(R Z5742 u103 103),Z2344,Z2344⟩,⟨Z3068,Z6678,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z431 65),(R Z4412 u93 93),Z7395,(R u65 Z431 65)⟩,⟨(R Z1813 u103 103),(R Z5315 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2602,Z5853,Z2602,Z2602⟩,⟨Z3412,Z6837,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z711 15),(R Z4582 u126 126),Z7513,(R u15 Z711 15)⟩,⟨Z1982,Z5450,Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z6138,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3683,Z6957,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,Z7137,(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R Z5148 u86 86),Z7827,(R Z1098 u30 30)⟩,⟨Z2219,(R Z5670 u126 126),Z2219,Z2219⟩,⟨(R u121 Z2938 121),Z6442,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,(R (R (R Z4247 u23 23) u87 87) u126 126),Z7268,Z228⟩,⟨(R Z1470 u30 30),(R (R Z5253 u23 23) u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u78 Z2383 78),Z5765,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3103 u128 128),Z6727,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z535,Z4496,(R Z7425 u80 80),Z535⟩,⟨(R u68 Z1848 68),(R Z5358 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,(R Z5872 u126 126),Z2660,Z2660⟩,⟨Z3489,Z6894,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),Z4626,Z7553,(R u15 Z731 15)⟩,⟨(R Z2055 u48 48),Z5484,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2754 53),Z6200,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3721,Z6990,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4122 u23 23) u86 86) u87 87),Z7179,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1277 121),(R Z5183 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z5697,Z2245,Z2245⟩,⟨(R u57 Z2954 57),Z6510,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z334,(R Z4311 u90 90),(R Z7298 u80 80),Z334⟩,⟨(R u1 Z1663 1),(R (R Z5272 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2430 112),(R Z5788 u126 126),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3256,Z6760,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z566 4),(R Z4522 u103 103),(R Z7457 u80 80),(R u4 Z566 4)⟩,⟨(R u117 Z1903 117),(R Z5381 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6018,Z2690,Z2690⟩,⟨Z3564,Z6914,Z3564,Z3564⟩⟩,⟨⟨Z894,Z4696,Z7661,Z894⟩,⟨(R u57 Z2102 57),(R Z5523 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2808 53),Z6260,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3745,Z7025,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4194 u23 23) u87 87),(R Z7198 u80 80),(R u4 Z158 4)⟩,⟨Z1364,(R (R (R Z5203 u23 23) u87 87) u90 90),Z1364,Z1364⟩,⟨Z2282,(R Z5716 u103 103),Z2282,Z2282⟩,⟨(R u57 Z3014 57),Z6610,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4356,Z7344,(R u68 Z379 68)⟩,⟨Z1750,(R (R Z5291 u23 23) u87 87),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5815,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4556,(R Z7477 u80 80),(R (R Z651 u79 79) u93 93)⟩,⟨Z1946,(R Z5412 u90 90),Z1946,Z1946⟩,⟨Z2713,Z6074,Z2713,Z2713⟩,⟨Z3595,(R Z6935 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5058 u23 23) u86 86) u87 87),Z7703,(R Z966 u87 87)⟩,⟨Z2157,(R Z5547 u93 93),Z2157,Z2157⟩,⟨Z2891,(R Z6326 u80 80),Z2891,Z2891⟩,⟨Z3795,Z7056,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7096,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z5105 u86 86) u93 93),Z7785,(R u68 Z1010 68)⟩,⟨Z2186,(R (R Z5586 u93 93) u126 126),Z2186,Z2186⟩,⟨(R u57 Z2926 57),Z6406,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4232 u23 23) u87 87),Z7244,(R u1 Z181 1)⟩,⟨(R Z1419 u32 32),(R (R (R Z5227 u23 23) u87 87) u93 93),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2348,(R (R Z5748 u103 103) u126 126),Z2348,Z2348⟩,⟨Z3072,Z6692,Z3072,Z3072⟩⟩,⟨⟨(R Z461 u14 14),(R Z4418 u93 93),(R Z7403 u80 80),(R Z461 u14 14)⟩,⟨(R Z1817 u103 103),(R (R Z5328 u90 90) u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2609,(R Z5858 u126 126),Z2609,Z2609⟩,⟨Z3418,Z6866,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z715 15),Z4588,Z7518,(R u15 Z715 15)⟩,⟨Z1995,(R Z5455 u103 103),Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z6154,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3690,Z6971,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,Z7145,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1204 u23 23) u32 32),(R (R Z5155 u86 86) u126 126),Z7844,(R (R Z1204 u23 23) u32 32)⟩,⟨Z2224,Z5676,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z6470,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z251,(R (R Z4252 u23 23) u87 87),Z7275,Z251⟩,⟨Z1553,(R (R Z5257 u23 23) u87 87),Z1553,Z1553⟩,⟨Z2401,Z5775,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6737,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4504,(R Z7432 u80 80),(R Z544 u79 79)⟩,⟨(R u68 Z1857 68),(R (R Z5363 u90 90) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z5958,Z2666,Z2666⟩,⟨Z3498,Z6901,Z3498,Z3498⟩⟩,⟨⟨Z833,Z4636,Z7576,Z833⟩,⟨(R u112 Z2071 112),Z5494,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2758 53),Z6210,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3726,Z7004,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4150 u86 86),Z7183,(R u4 Z146 4)⟩,⟨(R Z1310 u30 30),(R Z5189 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2267 u48 48),Z5701,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2975 121),Z6520,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4326 u103 103),(R Z7302 u80 80),(R u4 Z341 4)⟩,⟨(R u65 Z1698 65),(R (R Z5276 u23 23) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2481 112),Z5793,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3260 u128 128),Z6775,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4532 u103 103),(R Z7462 u80 80),(R u68 Z586 68)⟩,⟨(R u117 Z1917 117),(R Z5389 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2694,Z6036,Z2694,Z2694⟩,⟨Z3574,Z6920,Z3574,Z3574⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4706,Z7667,(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z2123 121),(R Z5529 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3763,Z7032,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4205 u23 23) u87 87),Z7206,(R u68 Z162 68)⟩,⟨Z1377,(R (R (R Z5207 u23 23) u87 87) u90 90),Z1377,Z1377⟩,⟨Z2292,(R Z5722 u103 103),Z2292,Z2292⟩,⟨(R u121 Z3028 121),Z6630,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4364 u126 126),Z7349,(R u1 Z392 1)⟩,⟨Z1761,(R (R (R Z5301 u23 23) u87 87) u126 126),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5825,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,Z6814,Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4560,(R Z7483 u80 80),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1950,(R (R Z5417 u90 90) u126 126),Z1950,Z1950⟩,⟨Z2717,Z6092,Z2717,Z2717⟩,⟨Z3633,(R Z6940 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z970,(R (R (R Z5064 u23 23) u86 86) u87 87),Z7708,Z970⟩,⟨Z2162,(R Z5551 u93 93),Z2162,Z2162⟩,⟨Z2898,(R Z6338 u80 80),Z2898,Z2898⟩,⟨Z3801,Z7065,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,Z7114,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z5114 u86 86) u93 93),Z7799,(R u68 Z1016 68)⟩,⟨Z2195,(R Z5660 u103 103),Z2195,Z2195⟩,⟨(R u121 Z2930 121),Z6422,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4237 u23 23) u87 87),Z7258,(R u65 Z207 65)⟩,⟨(R u96 Z1427 96),(R (R (R Z5232 u23 23) u87 87) u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2365,Z5753,Z2365,Z2365⟩,⟨Z3092,Z6715,Z3092,Z3092⟩⟩,⟨⟨(R Z466 u14 14),Z4474,(R Z7407 u80 80),(R Z466 u14 14)⟩,⟨(R u4 Z1827 4),(R (R Z5332 u90 90) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2622,(R Z5862 u126 126),Z2622,Z2622⟩,⟨Z3467,Z6881,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z719 15),Z4600,Z7533,(R u15 Z719 15)⟩,⟨Z2030,Z5470,Z2030,Z2030⟩,⟨(R u117 Z2744 117),(R Z6174 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3707,Z6978,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,Z7159,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1228 96),(R Z5161 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2236,Z5683,Z2236,Z2236⟩,⟨Z2946,Z6480,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z269 78),(R Z4275 u90 90),Z7281,(R u78 Z269 78)⟩,⟨(R u15 Z1572 15),(R (R (R Z5263 u23 23) u87 87) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2415,Z5780,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6749 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4510,(R Z7438 u80 80),(R u4 Z551 4)⟩,⟨(R u68 Z1863 68),(R (R Z5372 u90 90) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,Z5974,Z2672,Z2672⟩,⟨Z3527,Z6905,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),Z4648,Z7598,(R u65 Z849 65)⟩,⟨(R Z2079 u103 103),(R Z5501 u126 126),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2762 53),Z6226,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3732,Z7009,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4176 u86 86),(R Z7189 u80 80),(R u4 Z150 4)⟩,⟨Z1341,(R (R (R Z5193 u23 23) u87 87) u90 90),Z1341,Z1341⟩,⟨Z2272,(R Z5705 u126 126),Z2272,Z2272⟩,⟨(R u57 Z3000 57),Z6570,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4337,Z7311,(R u4 Z351 4)⟩,⟨Z1718,(R (R Z5282 u23 23) u87 87),Z1718,Z1718⟩,⟨(R (R u112 Z2501 112) u128 128),Z5804,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨(R u64 Z3269 64),(R Z6782 u80 80),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z599,(R Z4540 u103 103),(R Z7466 u80 80),Z599⟩,⟨Z1933,(R Z5396 u90 90),Z1933,Z1933⟩,⟨Z2700,(R Z6044 u80 80),Z2700,Z2700⟩,⟨Z3582,Z6925,Z3582,Z3582⟩⟩,⟨⟨(R Z938 u23 23),(R Z4721 u126 126),Z7678,(R Z938 u23 23)⟩,⟨Z2131,(R (R Z5533 u93 93) u103 103),Z2131,Z2131⟩,⟨Z2859,(R Z6294 u80 80),Z2859,Z2859⟩,⟨Z3780,Z7040,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4210 u23 23) u87 87) u103 103),Z7213,(R u68 Z166 68)⟩,⟨Z1386,(R (R Z5212 u23 23) u87 87),Z1386,Z1386⟩,⟨Z2316,(R Z5727 u103 103),Z2316,Z2316⟩,⟨(R u121 Z3038 121),Z6646,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4378 u93 93) u103 103),Z7366,(R u65 Z415 65)⟩,⟨Z1765,(R (R (R Z5305 u23 23) u87 87) u126 126),Z1765,Z1765⟩,⟨Z2581,Z5829,Z2581,Z2581⟩,⟨Z3359,Z6825,Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4570,Z7492,(R u94 (R u78 Z697 78) 94)⟩,⟨Z1966,(R Z5422 u93 93),Z1966,Z1966⟩,⟨(R u53 Z2725 53),(R Z6110 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R Z6944 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5069 u23 23) u86 86) u87 87),Z7716,(R u4 Z980 4)⟩,⟨Z2167,(R Z5560 u93 93),Z2167,Z2167⟩,⟨(R Z2907 u128 128),Z6354,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3808,(R Z7071 u80 80),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R Z7077 u80 80),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R Z5087 u86 86) u90 90),Z7727,(R u4 Z989 4)⟩,⟨Z2176,(R Z5574 u93 93),Z2176,Z2176⟩,⟨(R u57 Z2914 57),Z6374,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4218 u23 23) u87 87),Z7233,(R u68 Z171 68)⟩,⟨Z1392,(R (R Z5219 u23 23) u87 87),Z1392,Z1392⟩,⟨Z2334,(R Z5738 u103 103),Z2334,Z2334⟩,⟨Z3061,Z6668,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z427 65),(R Z4398 u93 93),Z7386,(R u65 Z427 65)⟩,⟨Z1782,(R (R (R Z5310 u23 23) u87 87) u126 126),Z1782,Z1782⟩,⟨Z2599,(R Z5835 u126 126),Z2599,Z2599⟩,⟨Z3378,Z6834,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z708 15),Z4578,Z7506,(R u15 Z708 15)⟩,⟨Z1974,Z5445,Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6126,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,Z6953,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,Z7123,(R u65 Z29 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z5137 u86 86),Z7813,(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2214,Z5667,Z2214,Z2214⟩,⟨(R u121 Z2935 121),Z6434,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4244 u23 23) u87 87),Z7263,(R u65 Z218 65)⟩,⟨(R Z1444 u90 90),(R (R Z5249 u23 23) u87 87),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5762,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R Z3100 u128 128),Z6723,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4484,(R Z7416 u80 80),(R u15 Z512 15)⟩,⟨(R u4 Z1836 4),(R (R Z5352 u90 90) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,(R Z5868 u126 126),Z2646,Z2646⟩,⟨Z3473,Z6889,Z3473,Z3473⟩⟩,⟨⟨(R u15 Z724 15),(R Z4616 u126 126),Z7543,(R u15 Z724 15)⟩,⟨(R Z2052 u48 48),Z5480,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2751 117),Z6190,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3716,Z6986,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3892,Z7175,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1244 57),(R (R Z5170 u86 86) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2241,Z5694,Z2241,Z2241⟩,⟨(R u57 Z2951 57),Z6502,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4297 u90 90),(R Z7294 u80 80),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1637 96),(R (R Z5268 u23 23) u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2420 15),Z5785,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3221 64),Z6757,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4517 u103 103),(R Z7454 u80 80),(R u4 Z561 4)⟩,⟨(R u53 Z1885 53),(R Z5378 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,Z6006,Z2680,Z2680⟩,⟨Z3548,Z6911,Z3548,Z3548⟩⟩,⟨⟨Z885,(R Z4688 u126 126),Z7639,Z885⟩,⟨(R u57 Z2097 57),(R Z5508 u126 126),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6246,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3739,Z7019,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4189 u23 23) u87 87) u90 90),(R Z7195 u80 80),(R u4 Z155 4)⟩,⟨Z1358,(R (R (R Z5199 u23 23) u87 87) u90 90),Z1358,Z1358⟩,⟨(R u112 Z2279 112),(R Z5713 u103 103),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3011 57),Z6594,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4350,Z7337,(R u68 Z367 68)⟩,⟨Z1734,(R (R Z5288 u23 23) u87 87),Z1734,Z1734⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z5812 u126 126),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),(R Z6789 u80 80),(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨Z619,(R (R Z4548 u103 103) u126 126),(R Z7474 u80 80),Z619⟩,⟨Z1942,(R Z5408 u90 90),Z1942,Z1942⟩,⟨Z2707,Z6058,Z2707,Z2707⟩,⟨Z3591,(R Z6932 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z952,(R Z4730 u126 126),Z7697,Z952⟩,⟨Z2149,(R (R Z5541 u93 93) u103 103),Z2149,Z2149⟩,⟨Z2878,(R Z6316 u80 80),Z2878,Z2878⟩,⟨Z3787,Z7049,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,Z7087,(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z5097 u86 86),Z7772,(R u68 Z1004 68)⟩,⟨Z2183,(R Z5583 u93 93),Z2183,Z2183⟩,⟨(R u57 Z2920 57),Z6390,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z175,(R (R Z4224 u23 23) u87 87),Z7239,Z175⟩,⟨Z1410,(R (R (R (R Z5224 u23 23) u87 87) u93 93) u103 103),Z1410,Z1410⟩,⟨Z2345,(R Z5744 u103 103),Z2345,Z2345⟩,⟨(R u64 Z3069 64),Z6682,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z436,(R (R Z4414 u93 93) u126 126),(R Z7399 u80 80),Z436⟩,⟨(R Z1814 u103 103),(R Z5317 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2605,Z5854,Z2605,Z2605⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z712 15),(R Z4584 u126 126),Z7514,(R u15 Z712 15)⟩,⟨Z1984,Z5451,Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z6142,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3684,Z6960,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,Z7140,(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5149 u86 86),Z7837,(R Z1101 u30 30)⟩,⟨Z2220,Z5671,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z6450,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z244,(R (R (R Z4248 u23 23) u87 87) u126 126),Z7269,Z244⟩,⟨(R Z1471 u30 30),(R (R Z5254 u23 23) u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2385 112),(R Z5766 u126 126),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3104 u128 128),Z6728,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4498,(R Z7428 u80 80),(R Z540 u79 79)⟩,⟨(R u68 Z1851 68),(R Z5360 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z5923,Z2661,Z2661⟩,⟨Z3491,Z6895,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4628,Z7554,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z2056 u48 48),Z5485,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2755 53),Z6202,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3722,Z7001,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4124 u23 23) u86 86) u87 87),Z7180,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5184 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2250,Z5698,Z2250,Z2250⟩,⟨(R u57 Z2955 57),Z6512,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4314 u93 93),(R Z7299 u80 80),(R u4 Z335 4)⟩,⟨(R u65 Z1689 65),(R (R Z5273 u23 23) u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2433 112),Z5790,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3257,Z6761,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z574 68),(R Z4524 u103 103),(R Z7458 u80 80),(R u68 Z574 68)⟩,⟨(R u117 Z1905 117),(R Z5386 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2691,Z6022,Z2691,Z2691⟩,⟨Z3566,Z6915,Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4700,Z7663,(R (R Z911 u86 86) u90 90)⟩,⟨(R u121 Z2112 121),(R Z5524 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2809 53),Z6262,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3746,Z7028,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4196 u23 23) u87 87),(R Z7199 u80 80),(R u68 Z159 68)⟩,⟨Z1370,(R (R (R Z5204 u23 23) u87 87) u90 90),Z1370,Z1370⟩,⟨Z2284,(R Z5719 u103 103),Z2284,Z2284⟩,⟨(R u57 Z3015 57),Z6614,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4358,Z7346,(R Z384 u80 80)⟩,⟨Z1752,(R (R Z5298 u23 23) u87 87),Z1752,Z1752⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5816 u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,Z6799,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z683 78),Z4557,(R Z7479 u80 80),(R u78 Z683 78)⟩,⟨Z1947,(R (R Z5413 u90 90) u126 126),Z1947,Z1947⟩,⟨Z2714,Z6078,Z2714,Z2714⟩,⟨Z3596,(R Z6937 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z967,(R (R (R (R Z5059 u23 23) u86 86) u87 87) u93 93),Z7705,Z967⟩,⟨Z2159,(R Z5548 u93 93),Z2159,Z2159⟩,⟨Z2892,(R Z6330 u80 80),Z2892,Z2892⟩,⟨Z3797,Z7057,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7098,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z5107 u86 86) u93 93),Z7787,(R u68 Z1012 68)⟩,⟨Z2187,(R Z5653 u103 103),Z2187,Z2187⟩,⟨(R u57 Z2927 57),Z6414,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4233 u23 23) u87 87),Z7245,(R u1 Z186 1)⟩,⟨(R Z1420 u32 32),(R (R (R Z5229 u23 23) u87 87) u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2353,(R Z5749 u103 103),Z2353,Z2353⟩,⟨Z3076,Z6694,Z3076,Z3076⟩⟩,⟨⟨(R Z462 u14 14),(R Z4419 u93 93),(R Z7404 u80 80),(R Z462 u14 14)⟩,⟨Z1818,(R (R (R Z5329 u90 90) u93 93) u103 103),Z1818,Z1818⟩,⟨Z2610,Z5859,Z2610,Z2610⟩,⟨Z3420,Z6872,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z716 15),Z4589,Z7520,(R u15 Z716 15)⟩,⟨Z1998,(R Z5456 u103 103),Z1998,Z1998⟩,⟨(R u117 Z2741 117),Z6158,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3691,Z6973,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,Z7150,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5156 u86 86),Z7846,(R (R Z1207 u23 23) u32 32)⟩,⟨Z2228,(R Z5678 u126 126),Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6472,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4269 u90 90) u103 103),Z7276,(R Z253 u14 14)⟩,⟨(R u15 Z1565 15),(R (R (R Z5258 u23 23) u87 87) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2412,Z5776,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6740,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4506 u126 126),(R Z7435 u80 80),(R Z545 u79 79)⟩,⟨(R u68 Z1859 68),(R (R Z5368 u90 90) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,Z5962,Z2667,Z2667⟩,⟨Z3500,(R Z6902 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z4640,Z7582,(R u65 Z840 65)⟩,⟨Z2072,(R Z5497 u126 126),Z2072,Z2072⟩,⟨(R u53 Z2759 53),Z6214,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3727,Z7005,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4156 u86 86),Z7184,(R u4 Z147 4)⟩,⟨(R Z1311 u30 30),(R (R Z5190 u86 86) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2268 u48 48),Z5702,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z2980 121),Z6522,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4328 u103 103),(R Z7303 u80 80),(R u4 Z345 4)⟩,⟨(R u65 Z1700 65),(R (R Z5277 u23 23) u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2482 112),(R Z5794 u126 126),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R Z3261 u128 128),(R Z6779 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4534 u103 103),(R Z7463 u80 80),(R u68 Z587 68)⟩,⟨(R Z1919 u103 103),(R Z5393 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2697,Z6038,Z2697,Z2697⟩,⟨Z3575,Z6921,Z3575,Z3575⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4715 u126 126),Z7670,(R (R Z916 u86 86) u90 90)⟩,⟨(R u121 Z2125 121),(R (R Z5530 u93 93) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z6280,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3775,Z7034,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4206 u23 23) u87 87),Z7209,(R u68 Z163 68)⟩,⟨Z1378,(R (R (R Z5208 u23 23) u87 87) u93 93),Z1378,Z1378⟩,⟨Z2295,(R (R Z5723 u103 103) u126 126),Z2295,Z2295⟩,⟨(R u121 Z3029 121),Z6634,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4366,Z7350,(R u1 Z395 1)⟩,⟨Z1762,(R (R Z5302 u23 23) u87 87),Z1762,Z1762⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5826 u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,Z6815,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z687 78),Z4565,(R Z7484 u80 80),(R u78 Z687 78)⟩,⟨Z1954,(R Z5419 u93 93),Z1954,Z1954⟩,⟨Z2718,Z6094,Z2718,Z2718⟩,⟨Z3635,(R Z6941 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5065 u23 23) u86 86) u87 87),Z7709,(R u4 Z973 4)⟩,⟨Z2163,(R Z5555 u93 93),Z2163,Z2163⟩,⟨Z2901,(R Z6340 u80 80),Z2901,Z2901⟩,⟨Z3803,(R Z7068 u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,Z7115,(R u65 Z25 65)⟩,⟨Z1018,(R Z5128 u86 86),Z7801,Z1018⟩,⟨Z2198,(R (R Z5661 u103 103) u126 126),Z2198,Z2198⟩,⟨(R u121 Z2931 121),Z6424,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4238 u23 23) u87 87),Z7259,(R u65 Z208 65)⟩,⟨Z1429,(R (R (R (R Z5233 u23 23) u87 87) u93 93) u126 126),Z1429,Z1429⟩,⟨(R (R Z2370 u14 14) u48 48),Z5757,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3093,(R Z6716 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z473 78),Z4475,(R Z7408 u80 80),(R u78 Z473 78)⟩,⟨(R u4 Z1828 4),(R (R Z5336 u90 90) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,(R Z5864 u126 126),Z2623,Z2623⟩,⟨Z3469,Z6884,Z3469,Z3469⟩⟩,⟨⟨(R u15 Z720 15),Z4604,Z7534,(R u15 Z720 15)⟩,⟨Z2031,(R Z5471 u126 126),Z2031,Z2031⟩,⟨(R u117 Z2745 117),Z6178,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3708,Z6979,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3888,Z7161,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5163 u86 86) u126 126),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2237,Z5684,Z2237,Z2237⟩,⟨(R u57 Z2947 57),Z6482,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4281 u90 90),Z7284,(R Z277 u86 86)⟩,⟨(R u96 Z1586 96),(R (R (R Z5264 u23 23) u87 87) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2416 15),(R Z5781 u126 126),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3170 64),Z6750,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4511,(R Z7439 u80 80),(R u4 Z554 4)⟩,⟨(R u68 Z1864 68),(R Z5373 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,Z5982,Z2673,Z2673⟩,⟨Z3530,Z6906,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),Z4676,Z7599,(R u65 Z851 65)⟩,⟨Z2083,Z5502,Z2083,Z2083⟩,⟨(R u53 Z2763 53),(R Z6234 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3733,Z7010,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4180 u86 86),(R Z7190 u80 80),(R u4 Z151 4)⟩,⟨Z1346,(R (R (R (R Z5194 u23 23) u87 87) u90 90) u93 93),Z1346,Z1346⟩,⟨(R u112 Z2273 112),Z5706,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3001 57),Z6576,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4338,Z7313,(R u4 Z352 4)⟩,⟨Z1720,(R (R (R Z5283 u23 23) u87 87) u126 126),Z1720,Z1720⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z5805 u126 126),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨(R u64 Z3275 64),(R Z6784 u80 80),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4541 u103 103),(R Z7468 u80 80),(R u15 Z612 15)⟩,⟨Z1935,(R Z5403 u90 90),Z1935,Z1935⟩,⟨Z2703,Z6046,Z2703,Z2703⟩,⟨Z3583,Z6926,Z3583,Z3583⟩⟩,⟨⟨(R Z940 u23 23),(R Z4723 u126 126),Z7679,(R Z940 u23 23)⟩,⟨Z2136,(R (R Z5534 u93 93) u103 103),Z2136,Z2136⟩,⟨Z2865,(R Z6298 u80 80),Z2865,Z2865⟩,⟨Z3782,Z7042,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4212 u23 23) u87 87) u103 103),Z7227,(R u68 Z167 68)⟩,⟨Z1388,(R (R Z5213 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2318,(R Z5728 u103 103),Z2318,Z2318⟩,⟨(R u121 Z3039 121),Z6654,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4380 u93 93) u103 103),Z7367,(R u65 Z418 65)⟩,⟨Z1770,(R (R Z5306 u23 23) u87 87),Z1770,Z1770⟩,⟨Z2582,(R Z5830 u126 126),Z2582,Z2582⟩,⟨Z3372,Z6826,Z3372,Z3372⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4572,Z7499,(R u94 (R u78 Z698 78) 94)⟩,⟨Z1968,(R Z5423 u93 93),Z1968,Z1968⟩,⟨(R u53 Z2726 53),Z6114,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,Z6947,Z3642,Z3642⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5070 u23 23) u86 86) u87 87),Z7719,(R u4 Z982 4)⟩,⟨Z2171,(R Z5562 u93 93),Z2171,Z2171⟩,⟨Z2908,Z6358,Z2908,Z2908⟩,⟨Z3809,(R Z7073 u80 80),Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31453 ok31453)
