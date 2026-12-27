import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s34196 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 140748628918310) (lf 90117)) (node (lf 127005338443943) (lf 1144046255673950320) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107521091) (lf 124804502618132) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 7674674275065304383502) (lf 1958115) (lf 1958115))) (node (node (lf 1253521) (lf 3424615) (lf 122059749982268) (lf 1253521)) (node (lf 34637904994319) (lf 8855401021365870575662) (lf 34637904994319) (lf 34637904994319)) (node (lf 134154915823812) (lf 1044959919126413348) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445818464107210014896) (lf 7674701299961603538964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14027202705) (lf 1035922481355735084) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 1144050656874578040) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126021967331868826) (lf 124809469542470) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466164312) (lf 999913476552523798) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797005) (lf 138547525812282) (lf 10805797005) (lf 10805797005)) (node (lf 17248493729) (lf 9298276031209849946212) (lf 17248493729) (lf 17248493729)) (node (lf 108203214782563847118798886) (lf 122055186415628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249067233) (lf 891800691847692320) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204359) (lf 3195205) (lf 855780690384879664) (lf 1204359)) (node (lf 7046832169) (lf 98967589699628) (lf 7046832169) (lf 7046832169)) (node (lf 129756332376204) (lf 1022435872735952918) (lf 129756332376204) (lf 129756332376204)) (node (lf 8389500973) (lf 1153025967741452302) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 3375481) (lf 7969930293024530235454) (lf 11476787339)) (node (lf 96218744414351) (lf 117659824472122) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 138000520937520) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 6493974572352735019030) (lf 2023669) (lf 2023669))) (node (node (lf 1243006692703223812) (lf 1008901983103090734) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 855785096216887446) (lf 1144034160575987770) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 139652943790294) (lf 140754334449752) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445854497302812229816) (lf 1153011674895384602) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228079639) (lf 139647037456462) (lf 4228079639) (lf 4228079639)) (node (lf 1459221259681832964) (lf 1022408384273760268) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 57731273498697) (lf 8559955861018387841038) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178761) (lf 999906880153747488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3293521) (lf 972874282710007856) (lf 1220741)) (node (lf 3959808043) (lf 981879282807193644) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192777) (lf 124804905271322) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 140747018567694) (lf 8523735143) (lf 8523735143))) (node (node (lf 11611021453) (lf 3383707) (lf 999913479773749318) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 139650057355342) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348809) (lf 1022431476971077688) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 8560036930209727168534) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 117659824857174) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 1135030259721961550) (lf 1515673) (lf 1515673)) (node (lf 141302345490593) (lf 1152999579327774732) (lf 141302345490593) (lf 141302345490593)) (node (lf 14020088513050675216444) (lf 1153025968546758682) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843361) (lf 1117012563415990362) (lf 1843361) (lf 1843361)) (node (lf 127008023060679) (lf 1022399588314824718) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 7010456380421731205134) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178773) (lf 122056528855072) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335877) (lf 3539291) (lf 1153040264211398712) (lf 335877)) (node (lf 90673421184014633310388236) (lf 98967723917358) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107586579) (lf 124805307924512) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 8560009907512451268628) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957263) (lf 98967590314028) (lf 122060286951512) (lf 5435957263)) (node (lf 3959840787) (lf 1117015864970772576) (lf 3959840787) (lf 3959840787)) (node (lf 15101272265) (lf 17181925436) (lf 15101272265) (lf 15101272265)) (node (lf 8121147479) (lf 82469546590230) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 136351522422791) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 9298185953719744233562) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1153009474932572172) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358887647) (lf 6789194540624220913696) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229436579) (lf 1080989263955099748) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 138003608616974) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 7674584203072756809742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326241) (lf 972867685371576356) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3277113) (lf 7969930279830390702118) (lf 548871)) (node (lf 15503515811) (lf 1144050653250650117) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 140752723279892) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 936826793187835918) (lf 1859787) (lf 1859787))) (node (node (lf 1646745) (lf 3342697) (lf 1044953867785797692) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 9298140893534214635566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154513055892) (lf 1022418281623388198) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445818463007429755056) (lf 1153035863748902932) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812127763) (lf 1116987274648551468) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 123151745400890) (lf 12819308711) (lf 12819308711)) (node (lf 191321466445914) (lf 1022435876628267088) (lf 191321466445914) (lf 191321466445914)) (node (lf 136905775456473) (lf 1153040261929697302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87971266199692) (lf 119855827861582) (lf 87971266199692) (lf 87971266199692)) (node (lf 140750240546976) (lf 9298240003512342544486) (lf 140750240546976) (lf 140750240546976)) (node (lf 135805324288199) (lf 1153035863212032012) (lf 135805324288199) (lf 135805324288199)) (node (lf 17249050865) (lf 122056528592928) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3342661) (lf 972874282441343024) (lf 1335435)) (node (lf 12416524455) (lf 1008905284121002028) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1044959918186889238) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 999907978457432078) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 1153035866567475262) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 126455917625402) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976631447) (lf 1022435874480783408) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 7305631311597431685142) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 1080959577006932014) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974287171734) (lf 1117018059967332410) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332555735073) (lf 17181728860) (lf 53332555735073) (lf 53332555735073)) (node (lf 1024123) (lf 999895884634652698) (lf 1024123) (lf 1024123))) (node (node (lf 1288063580436119574) (lf 1035945570965700694) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1646789) (lf 1022421578413490188) (lf 1646789) (lf 1646789)) (node (lf 62129454243881) (lf 6124994650483552600078) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293449) (lf 891800693324169248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3490135) (lf 140752387964976) (lf 122887)) (node (lf 11611234443) (lf 1135001672419491884) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078722576) (lf 140754333941786) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7449731119) (lf 6789077440436839301140) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3506559) (lf 122059078991942) (lf 5301739535)) (node (lf 11879702697) (lf 1117010367412633686) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769369) (lf 138003608961080) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980582645) (lf 7010555464011580047382) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910037) (lf 123157382692869) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 1080990361923141710) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 7231799293808627335180) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153060609606975724) (lf 6125057710773940551712) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11476967587) (lf 1144034161180262490) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022408384407977998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 6051252710184853962766) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293461) (lf 140752387833888) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3375457) (lf 972881979022753852) (lf 335897)) (node (lf 130304007577765) (lf 1116991675312308270) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 140752723378208) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 1153012774004375572) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288604689) (lf 94567060160556) (lf 127558247841884) (lf 3288604689)) (node (lf 1466531) (lf 1080989266974998628) (lf 1466531) (lf 1466531)) (node (lf 16711884953) (lf 138003609010238) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 7674701301061115166742) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393365) (lf 138550545711111) (lf 12416393365) (lf 12416393365)) (node (lf 1564847) (lf 9372063002007264231514) (lf 1564847) (lf 1564847)) (node (lf 130307766132901) (lf 999889286625263628) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099734106334) (lf 7674638256163890004000) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229502117) (lf 1135032459349426276) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 1022399588717477908) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 7674593210272011567118) (lf 893003) (lf 893003)) (node (lf 3260709) (lf 1153030367264423972) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 140752387883046) (lf 286739)) (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 13624713357) (lf 1022407285433204758) (lf 13624713357) (lf 13624713357)) (node (lf 1663147) (lf 1044913185855340558) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3285391) (lf 17180622908) (lf 1006739467)) (node (lf 105015240155307) (lf 9298185929530488422446) (lf 105015240155307) (lf 105015240155307)) (node (lf 47834326425623) (lf 1022431475763118118) (lf 47834326425623) (lf 47834326425623)) (node (lf 958515) (lf 140752387735572) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 1144008871808172039) (lf 14161191059) (lf 14161191059)) (node (lf 16577405079) (lf 138546787237946) (lf 16577405079) (lf 16577405079)) (node (lf 140202833862875) (lf 1044959922079203408) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905641238745) (lf 140752387751958) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10738630796) (lf 125353386082382) (lf 10738630796) (lf 10738630796)) (node (lf 4765294659) (lf 9372081023002843512934) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1153049057351761932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 17249018081) (lf 7674701306558673305632) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597603) (lf 3342663) (lf 140749300006960) (lf 1597603)) (node (lf 15637749925) (lf 1116991675178090540) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758518798) (lf 1022407285701640218) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2072813) (lf 936826793993306126) (lf 2072813) (lf 2072813))) (node (node (lf 1206988890263601156) (lf 3375485) (lf 122058542121022) (lf 1206988890263601156)) (node (lf 8781505959783715618958) (lf 139650057355322) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 1044959919931719728) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 999887088273063958) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 1135002772535476270) (lf 12147957909) (lf 12147957909)) (node (lf 171531867463720) (lf 1135039055815114810) (lf 171531867463720) (lf 171531867463720)) (node (lf 1585320401323032608) (lf 17181687907) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 2072827) (lf 999900282681229338) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 1135024762768031830) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1022435872064864268) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 7674521152677973508110) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244301) (lf 7969930276531855818784) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3277145) (lf 122058139205688) (lf 1171591)) (node (lf 1417261) (lf 9298140892434703007788) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 1130500274231050272) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 999881590580625428) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 12080701445) (lf 999917878491414608) (lf 783705509597364358)) (node (lf 11879686289) (lf 1026940573888315482) (lf 11879686289) (lf 11879686289)) (node (lf 15101272279) (lf 124807320944700) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 1153018271696814102) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 125356405981191) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 1144046255204073550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214162190496) (lf 1153003977374351372) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 2089087) (lf 7674584212968361459744) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1080987064931844192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022421578547707918) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 7010483402019495477262) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227927) (lf 792723698397610020) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3514795) (lf 140750239547452) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1144009971319914542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1022418281489170468) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347153) (lf 999895884231999508) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805715087) (lf 963864887317676076) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 1080990366486626406) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191374922) (lf 1022425980218163268) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114783975) (lf 8560145016600784257046) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 9060335674) (lf 14564139161) (lf 14564139161)) (node (lf 12819308721) (lf 9371972933313251541088) (lf 12819308721) (lf 12819308721)) (node (lf 134705543946405) (lf 7969786150348663422988) (lf 134705543946405) (lf 134705543946405)) (node (lf 9408965512754617893054) (lf 8560081971703559094304) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 1080990363332509798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 1022408384810631188) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 6789194530728616263694) (lf 811051) (lf 811051)) (node (lf 3227943) (lf 6789194543922755797030) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 7674674293757002055728) (lf 1138821)) (node (lf 3288670245) (lf 8043564137036567134252) (lf 3288670245) (lf 3288670245)) (node (lf 15906414733) (lf 1022421579084578838) (lf 15906414733) (lf 15906414733)) (node (lf 8389533805) (lf 7969849201842958352398) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 3457393) (lf 891817185998585918) (lf 1812062219)) (node (lf 131403519221927) (lf 9298239972726016966702) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110882003) (lf 140752723427366) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 7969687076654419230742) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 95666571788334) (lf 12013756563) (lf 12013756563)) (node (lf 12819161239) (lf 1026940568519524410) (lf 12819161239) (lf 12819161239)) (node (lf 123160269373654) (lf 124809469689944) (lf 123160269373654) (lf 123160269373654)) (node (lf 141303956054201) (lf 7969714100451206758426) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214780943) (lf 136348368306254) (lf 2214780943) (lf 2214780943)) (node (lf 8338874188302428700867) (lf 1022399588180606988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7231790287708884205582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293443) (lf 8560145022098342395936) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3490127) (lf 1153030368069730352) (lf 172037)) (node (lf 8560118009301034123428) (lf 1080958476085575724) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434569) (lf 1022424877887946778) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 972855591012335630) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155211) (lf 3473789) (lf 1153030369411907652) (lf 1155211)) (node (lf 62125695688745) (lf 126455917625422) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 140754334122032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 8560027923010472411158) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1144009971924451374) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 1035947767908483150) (lf 1515701) (lf 1515701)) (node (lf 141302345490649) (lf 5903597691702104670220) (lf 141302345490649) (lf 141302345490649)) (node (lf 68727329366109) (lf 122056125939738) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319065) (lf 1026940570734198874) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 1044959917515800588) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 8559964868217642598414) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162383) (lf 1153035864554209312) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3391835) (lf 1153025970560024632) (lf 139271)) (node (lf 26941055082509) (lf 8855473077860397006892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898621072) (lf 1022424878290599968) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 6493974571253223391252) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 131950455947269) (lf 1044949469739319376) (lf 1187857)) (node (lf 16174686353) (lf 1144034164200161370) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509769) (lf 15234465852) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443547829) (lf 1153022669743390742) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 126455917895782) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 9371927891819419615318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 6125039685380314759180) (lf 1892579) (lf 1892579)) (node (lf 1720444884832075838) (lf 7674593220167616217120) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10773348921001831055364) (lf 1035953267547095140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 1022435872199081998) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803241) (lf 720654011879129102) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 1153018272636338212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187973) (lf 3424613) (lf 1044943972181000252) (lf 1187973)) (node (lf 1433647) (lf 1035923578652573742) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 1022431475628900388) (lf 16443449541) (lf 16443449541)) (node (lf 141303419314353) (lf 972858889278554132) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456909) (lf 1026915281966759980) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 1117024661063794800) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388194831515674) (lf 140752723673156) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2023655) (lf 891795195766030358) (lf 2023655) (lf 2023655))) (node (node (lf 14698111123) (lf 125353386082362) (lf 14698111123) (lf 14698111123)) (node (lf 17248542897) (lf 8855473108646722584676) (lf 17248542897) (lf 17248542897)) (node (lf 9003074083391570215076) (lf 1153022669072302092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358969585) (lf 999900283083882528) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88859811084653856798556166) (lf 1135033558861054054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 1022424877485293588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 792711605917188110) (lf 1941731) (lf 1941731)) (node (lf 3457327) (lf 1153018272770555942) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 855775194840023078) (lf 90119)) (node (lf 15503532199) (lf 1144046255808168048) (lf 15503532199) (lf 15503532199)) (node (lf 1663171) (lf 124809469132820) (lf 1663171) (lf 1663171)) (node (lf 2056431) (lf 999900281875922958) (lf 2056431) (lf 2056431))) (node (node (lf 1384593) (lf 3457383) (lf 140751447654460) (lf 1384593)) (node (lf 25841409253391) (lf 9298122879135705120814) (lf 25841409253391) (lf 25841409253391)) (node (lf 118761350267028) (lf 140752723410980) (lf 118761350267028) (lf 118761350267028)) (node (lf 8892402629997261095088) (lf 999903580813508628) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 1080958477495304236) (lf 1204243) (lf 1204243)) (node (lf 12819308723) (lf 1144052855897833596) (lf 12819308723) (lf 12819308723)) (node (lf 1126021967331803290) (lf 1044959921408114758) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543863466164280) (lf 1153035863883120662) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094669) (lf 139647037456442) (lf 10403094669) (lf 10403094669)) (node (lf 17248428193) (lf 9372063007504822370404) (lf 17248428193) (lf 17248428193)) (node (lf 108203214782563297027211302) (lf 1044912086343712780) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224751857) (lf 936836688792485920) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1335431) (lf 3227973) (lf 882802288551755824) (lf 1335431)) (node (lf 7046897705) (lf 98967589863468) (lf 7046897705) (lf 7046897705)) (node (lf 129755929673868) (lf 124804636835862) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 999906878945787918) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 3408249) (lf 936853182272372798) (lf 13624270987)) (node (lf 105015105904783) (lf 119858847760442) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804250415303) (lf 1022421580829409328) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056437) (lf 6789122477532624715798) (lf 2056437) (lf 2056437))) (node (node (lf 151734014066692) (lf 1026916381612605486) (lf 151734014066692) (lf 151734014066692)) (node (lf 1107989974287270054) (lf 1080987063388209210) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1843297) (lf 15235530844) (lf 1843297) (lf 1843297)) (node (lf 9187586568371679461560) (lf 999890387076431898) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228079631) (lf 981902375571374166) (lf 4228079631) (lf 4228079631)) (node (lf 13490495683) (lf 1022413881831981068) (lf 13490495683) (lf 13490495683)) (node (lf 57731273498665) (lf 1153002877996924942) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 8560172043696106668064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3342673) (lf 999917876343930928) (lf 1351813)) (node (lf 3959775243) (lf 1026915279751987244) (lf 3959775243) (lf 3959775243)) (node (lf 12396644407632502259728) (lf 138003608715290) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 1044957168870948878) (lf 7449927759) (lf 7449927759))) (node (node (lf 1417357) (lf 3408255) (lf 1153035867104346182) (lf 1417357)) (node (lf 11216124826914660876304) (lf 981902378591273046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389599349) (lf 1153012774138593302) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 117659824873558) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 1035953265466703950) (lf 2039993) (lf 2039993)) (node (lf 141302345441489) (lf 6051198665889813790732) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020088513050138345532) (lf 1153035864151556122) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2617548835) (lf 1135026961925505114) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1022401787338113038) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 999883789201260558) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195157) (lf 1044923081460252704) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3195229) (lf 140749837140024) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1008905284255219758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761491) (lf 124809469231136) (lf 1761491) (lf 1761491)) (node (lf 13577312605488242360368) (lf 1153009475469443092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214731789) (lf 98967589584903) (lf 1044953867785830488) (lf 2214731789)) (node (lf 1482931) (lf 1135030263480287328) (lf 1482931) (lf 1482931)) (node (lf 16711950553) (lf 1022425979815510078) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 122055857504278) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 136351522545784) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 9371972930014716657754) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 7231862344203410636812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887615) (lf 792721499374354464) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413531813) (lf 1117018060839911524) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 1044959917650018318) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 738668410388643854) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178789) (lf 140748494700580) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 8560226090190170095654) (lf 155659)) (node (lf 15503581351) (lf 1144050653720461432) (lf 15503581351) (lf 15503581351)) (node (lf 14698504331) (lf 140754333892628) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 972855590743670798) (lf 1859755) (lf 1859755))) (node (node (lf 1646761) (lf 3359083) (lf 140751984590908) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 8486511175887282241582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134154915709076) (lf 124805710315558) (lf 134154915709076) (lf 134154915709076)) (node (lf 974965) (lf 8560262109091584475156) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 1135001673023848492) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 125351037091898) (lf 12819308695) (lf 12819308695)) (node (lf 1567320846489067610) (lf 124808529150032) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 136905775325369) (lf 122055857766422) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10738679956) (lf 123151745400837) (lf 10738679956) (lf 10738679956)) (node (lf 140750240481440) (lf 9372026979807314968678) (lf 140750240481440) (lf 140750240481440)) (node (lf 128108608413863) (lf 999917873928011788) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249050849) (lf 1044923081459990560) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3162439) (lf 96763197751344) (lf 1597579)) (node (lf 15637749927) (lf 1026919682630516780) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 140752723296278) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 8560181040999756775438) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 3506553) (lf 972881979291402302) (lf 1155085)) (node (lf 8781505959783715651750) (lf 131953475846202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 124806381666352) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 7674566193072293806102) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 1080959575597105159) (lf 12147925139) (lf 12147925139)) (node (lf 1107989973884518550) (lf 1135032458745249850) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287299617) (lf 17181925468) (lf 53332287299617) (lf 53332287299617)) (node (lf 1040507) (lf 1153018271965249562) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580436119566) (lf 1035945571099918422) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 15369576645) (lf 1022424876948422668) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 6493929531958414721038) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326217) (lf 999907979665391648) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3178841) (lf 1153049059767681072) (lf 188423)) (node (lf 11745452195) (lf 1144008871808450604) (lf 11745452195) (lf 11745452195)) (node (lf 15101206729) (lf 1022407286104293408) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 675621311992741908) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3539327) (lf 140750776664134) (lf 5301985295)) (node (lf 11879702673) (lf 1135024765922148438) (lf 11879702673) (lf 11879702673)) (node (lf 12691792317210438467608) (lf 1044959920468590648) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712114405) (lf 7969786155846221561878) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797335) (lf 123157382996064) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 1117019159478976590) (lf 16711622825) (lf 16711622825)) (node (lf 1013431976446263456) (lf 7305586270103599759372) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140754468946164) (lf 738678303845810208) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013838499) (lf 1026943869269082208) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575462789254) (lf 1022413881966198798) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 6125039686479826386958) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326229) (lf 1153049058693939232) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3408225) (lf 104459779162172) (lf 598041)) (node (lf 130304007577741) (lf 1135006073821823022) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 140754333990944) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 792714902304587796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436088337) (lf 94566926106668) (lf 17181687900) (lf 5436088337)) (node (lf 1466515) (lf 1117018063994028132) (lf 1466515) (lf 1466515)) (node (lf 136904298930329) (lf 1044959920871243838) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130791) (lf 7969849206241004863510) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877013) (lf 138550545801340) (lf 14563877013) (lf 14563877013)) (node (lf 2089151) (lf 8486529217773582450784) (lf 2089151) (lf 2089151)) (node (lf 134705812644037) (lf 1153011673955860492) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445881521099734106302) (lf 7969786161343779700768) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6641602578041397330052) (lf 1135032459483644004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 1022401787740766228) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 747675609643401230) (lf 892971) (lf 892971)) (node (lf 3309861) (lf 1153040262869221412) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 1153049059096592422) (lf 548883)) (node (lf 3288670247) (lf 1144052852273938439) (lf 3288670247) (lf 3288670247)) (node (lf 15906513093) (lf 1022408384944848918) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023323630321834) (lf 140747018305550) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 3375473) (lf 127558247841852) (lf 1812045835)) (node (lf 97318524510351) (lf 8855473078959908634670) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788998) (lf 1022435873809694758) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974947) (lf 1153049057888632852) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1144008872412823596) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 139646433083450) (lf 12819259559) (lf 12819259559)) (node (lf 140202833862871) (lf 140752723771472) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641107641) (lf 1153049058022850582) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813719) (lf 126452763508814) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 9372081032898448162936) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 5534689832924518449166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 17248952545) (lf 7969849211738563002400) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 855780692398161968) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1135006073687605292) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 1022413882771505178) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484269) (lf 999913476015652878) (lf 16980484269) (lf 16980484269))) (node (node (lf 1206988890464952324) (lf 3391869) (lf 140750239793214) (lf 1206988890464952324)) (node (lf 8781505959233624260750) (lf 119858847760462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 140749300326448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 8560009908611962896406) (lf 2056419) (lf 2056419))) (node (node (lf 1253525) (lf 1135002772669693998) (lf 1253525) (lf 1253525)) (node (lf 1405189058262794264) (lf 1144046255204073530) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1585320401054597152) (lf 17181728990) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089211) (lf 1153022670011826202) (lf 2089211) (lf 2089211))) (node (node (lf 6509830169) (lf 1135024762902249558) (lf 6509830169) (lf 6509830169)) (node (lf 47834058006599) (lf 124803965747212) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 7969669057857863204878) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260685) (lf 936836689597956128) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3293529) (lf 1044936275599523896) (lf 1237127)) (node (lf 33538393350187) (lf 9371927868729675431980) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948497) (lf 1022418281220735008) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 1153003977911222292) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174434898054) (lf 9060335621) (lf 8560262142076933308496) (lf 79174434898054)) (node (lf 16174686381) (lf 1080983769416859738) (lf 16174686381) (lf 16174686381)) (node (lf 14564384969) (lf 124807857881148) (lf 14564384969) (lf 14564384969)) (node (lf 2072821) (lf 828744798835245078) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 125356406268004) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 1135043453861691470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 7231817308207136849932) (lf 827491) (lf 827491)) (node (lf 1720444884832141422) (lf 8560027928508030550048) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351717) (lf 1135030260326170720) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022424877082640398) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 7231844330904412749838) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522841) (lf 7969786163542802956324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1253511) (lf 3539297) (lf 1044942872669356092) (lf 1253511)) (node (lf 1062946280693907596) (lf 981880382318821422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564352197) (lf 124805576097828) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347121) (lf 1153018271562596372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456911) (lf 981879285692973100) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 1117019163505655910) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191374874) (lf 1022431477776384068) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114783959) (lf 1153025968278323222) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161576596) (lf 117656804573242) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308705) (lf 8855473106447699329120) (lf 12819308705) (lf 12819308705)) (node (lf 9003074085041039229124) (lf 999895883695128588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002361) (lf 1153018272367902752) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526040113757855876) (lf 1080990361923141639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564335817) (lf 1022413882368851988) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 792711603769704462) (lf 614443) (lf 614443)) (node (lf 3260711) (lf 792724797909237798) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 999900284157624368) (lf 1204357)) (node (lf 3825541157) (lf 8264925065921484406828) (lf 3825541157) (lf 3825541157)) (node (lf 129756332376260) (lf 1022424877619511318) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584194605) (lf 855762000700489742) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 3482023) (lf 999907981678657598) (lf 9597722763)) (node (lf 105015240155279) (lf 9372026949020989390894) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748119) (lf 140754334040102) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 999883789738131478) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 95666571952174) (lf 14161240211) (lf 14161240211)) (node (lf 16577454247) (lf 1080983764853276730) (lf 16577454247) (lf 16577454247)) (node (lf 1144037465621479638) (lf 138003609223256) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136904835801273) (lf 999887088541499418) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128791) (lf 136348502523982) (lf 4228128791) (lf 4228128791)) (node (lf 1613893) (lf 1022401787203895308) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7674512145478718750734) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 1153025968949411872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3211601) (lf 7969930285327948841008) (lf 303109)) (node (lf 1400875) (lf 1116987273641410604) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1022425977399590938) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 999917874062229518) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 3506557) (lf 1153040265016705092) (lf 11610988683)) (node (lf 62125695688721) (lf 131953475846222) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 124806918275128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 1153011674626949142) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 12080685114) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 1080983764853276750) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179297) (lf 639588116927201292) (lf 123710025179297) (lf 123710025179297)) (node (lf 68726792364093) (lf 140747823611930) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813465) (lf 1035947770123173978) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 140752723214348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 1153003977508569102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211535) (lf 999917875270189088) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3440987) (lf 1153030368606601272) (lf 204807)) (node (lf 33538393350157) (lf 9298194935630231552044) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 1022425977802244128) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7305631310497920057364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973581) (lf 136348502523909) (lf 140751447752784) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 1026943872423198816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136904298930391) (lf 16846143548) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007221) (lf 855766396733718550) (lf 2007221) (lf 2007221))) (node (node (lf 5973155865) (lf 131953476018288) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 9298239994716249522262) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 720652910220017676) (lf 1859779) (lf 1859779)) (node (lf 14093884496544902529086) (lf 7969741125347505913888) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773348923201055662084) (lf 1035953267681312868) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5973286981) (lf 124804099964942) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063176) (lf 999887087736193038) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211553) (lf 828752495416639524) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3457381) (lf 140750776483900) (lf 1253509)) (node (lf 26941189349391) (lf 1080959575597367342) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564237461) (lf 1022435873675477028) (lf 14564237461) (lf 14564237461)) (node (lf 132506789224625) (lf 122055723286548) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940557) (lf 1026915279751708679) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 1135039059573309552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066907) (lf 1022431477910601798) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023639) (lf 999907978994302998) (lf 2023639) (lf 2023639))) (node (node (lf 14698111115) (lf 131950321729594) (lf 14698111115) (lf 14698111115)) (node (lf 17248542881) (lf 9150621013826612281444) (lf 17248542881) (lf 17248542881)) (node (lf 1892455) (lf 855760899175579660) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 8560118000500578123808) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10847144904496058220550) (lf 1135033558995271782) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214723) (lf 1022425976996937748) (lf 5302214723) (lf 5302214723)) (node (lf 2056429) (lf 999895883829346318) (lf 2056429) (lf 2056429)) (node (lf 3211569) (lf 8560118003799113007142) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 1153025969352065062) (lf 155655)) (node (lf 11745419427) (lf 1135043454465704056) (lf 11745419427) (lf 11745419427)) (node (lf 1794251) (lf 138003608666132) (lf 1794251) (lf 1794251)) (node (lf 1958091) (lf 1153022669206519822) (lf 1958091) (lf 1958091))) (node (node (lf 1646737) (lf 3506535) (lf 118753430536252) (lf 1646737)) (node (lf 34637770711055) (lf 8265123225404600696878) (lf 34637770711055) (lf 34637770711055)) (node (lf 134154915823764) (lf 140754334023716) (lf 134154915823764) (lf 134154915823764)) (node (lf 9445818464107209818288) (lf 1153025968144105492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1543675923) (lf 1080958476085460999) (lf 1543675923) (lf 1543675923)) (node (lf 12416606375) (lf 117653516173370) (lf 12416606375) (lf 12416606375)) (node (lf 1126020317460381850) (lf 140752723689542) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543863466033208) (lf 999917874599100438) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805747853) (lf 117656804573262) (lf 10805747853) (lf 10805747853)) (node (lf 104465954111648) (lf 9372081021903331885156) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407277777095) (lf 140746884087820) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249050873) (lf 972865486348320800) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597575) (lf 3260741) (lf 891809487940714544) (lf 1597575)) (node (lf 11342766245) (lf 963869287847215148) (lf 11342766245) (lf 11342766245)) (node (lf 129756332327052) (lf 124809469149206) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980517101) (lf 8560172033800502018062) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3424633) (lf 999913479236878398) (lf 11476885643)) (node (lf 105015105872015) (lf 123157382692922) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441649815) (lf 1022425978875985968) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 720658407778156566) (lf 2007267) (lf 2007267))) (node (node (lf 151734215417860) (lf 1035923580867362862) (lf 151734215417860) (lf 151734215417860)) (node (lf 1107989974287270038) (lf 1135030259721961530) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332555800657) (lf 16846143580) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445854497302006923448) (lf 1153012774407028762) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 4228046863) (lf 1008923973335646294) (lf 4228046863) (lf 4228046863)) (node (lf 1614019) (lf 1022418279878557708) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 5682272792713718054926) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 1153029267484344352) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3424599) (lf 1153040263674527792) (lf 1613957)) (node (lf 11745468587) (lf 1035922479140945964) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540187664) (lf 1044959918455324698) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735119) (lf 140752387686414) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 3441023) (lf 999917877820325958) (lf 1171471)) (node (lf 11879702701) (lf 1008923976355545174) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 124806918537272) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 6789194535126662774806) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 119858848112730) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 1080989262411497550) (lf 12416622761) (lf 12416622761)) (node (lf 123709622460577) (lf 666609714691473420) (lf 123709622460577) (lf 123709622460577)) (node (lf 114852565098911132447113276) (lf 140752387784730) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3422871587) (lf 1144034160575987717) (lf 3422871587) (lf 3422871587)) (node (lf 963880284776317062) (lf 1022405085873045518) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659657) (lf 8559982882616152113166) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227925) (lf 140748226527264) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3342685) (lf 140752388030520) (lf 335889)) (node (lf 97318390292645) (lf 1026919682764734510) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 138003608764448) (lf 1794259) (lf 1794259)) (node (lf 13577312604388730732592) (lf 738671706776043540) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473613) (lf 98967590330412) (lf 140751984623704) (lf 3288473613)) (node (lf 12148170915) (lf 1144037462735044704) (lf 12148170915) (lf 12148170915)) (node (lf 15101272217) (lf 1022431477373730878) (lf 15101272217) (lf 15101272217)) (node (lf 8523800663) (lf 1044917583901851670) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 138550545711109) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 8855473103149164445786) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 7674584201973245181964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358756543) (lf 7010555469509138186272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692598437) (lf 1117018059967332359) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 140752723230734) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 1153011674090078222) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195173) (lf 1153025969217847332) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3326265) (lf 1153035864956862502) (lf 286731)) (node (lf 8486285992611741450374) (lf 1144050653250650119) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027415749) (lf 1022401787874983958) (lf 14027415749) (lf 14027415749)) (node (lf 2056395) (lf 78071500079118) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 3391851) (lf 14898921532) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 9298167915131978907694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1022421580158320678) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 1153040261795479572) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 1135001673158066220) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 131948912164922) (lf 16577454265) (lf 16577454265)) (node (lf 191323345494106) (lf 124809469624400) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956283625) (lf 140747555438614) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10738679948) (lf 123154362794062) (lf 10738679948) (lf 10738679948)) (node (lf 1153025970560958624) (lf 9298276032309361573990) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 131407143297191) (lf 1153040261258608652) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956250849) (lf 140748226265120) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1335443) (lf 3211591) (lf 122057602334768) (lf 1335443)) (node (lf 11879653541) (lf 1035926881885274156) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551622) (lf 140754333909014) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941733) (lf 1153030365788028942) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 999917877283455038) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 136351522422842) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068487) (lf 124809469362224) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023651) (lf 7969714098252183502870) (lf 2023651) (lf 2023651))) (node (node (lf 1220755) (lf 1080959577141149742) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 1144039658134208570) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 127558584352872) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1007707) (lf 828746997858500634) (lf 1007707) (lf 1007707))) (node (node (lf 1288063580436086798) (lf 1080981567373705302) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 15369576645) (lf 1022425976460066828) (lf 15369576645) (lf 15369576645)) (node (lf 66527500754985) (lf 675618013457858574) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178765) (lf 8560181050895361425440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3211609) (lf 855785088431390776) (lf 319495)) (node (lf 11745452171) (lf 9298122878036193493036) (lf 11745452171) (lf 11745452171)) (node (lf 16174948553) (lf 1022408385615937568) (lf 16174948553) (lf 16174948553)) (node (lf 17114734831) (lf 7010438369321756573716) (lf 17114734831) (lf 17114734831))) (node (node (lf 81605370723237347941498886) (lf 94567060045829) (lf 140752388145222) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 1144031965176905814) (lf 16174686383) (lf 16174686383)) (node (lf 12691900403601495359512) (lf 140752723574840) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040053) (lf 999895884366217238) (lf 2040053) (lf 2040053))) (node (node (lf 3825410071) (lf 123157383012448) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 1135033558256894030) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564909216) (lf 999881590043754508) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 140754468946156) (lf 7010501426313609642016) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 1022418280012775438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 6493974567954688507918) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162391) (lf 1153012775078117412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3440993) (lf 122058541875260) (lf 598057)) (node (lf 792728653582860428) (lf 1144013273076580398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 7674638249566820237332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 94567060324396) (lf 140753059430504) (lf 5436219409)) (node (lf 101716973740197) (lf 1135032462503542884) (lf 101716973740197) (lf 101716973740197)) (node (lf 9150593986187843141784) (lf 140750239850558) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130775) (lf 855766398747000854) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 139650057412734) (lf 12416458905) (lf 12416458905)) (node (lf 17114325167) (lf 8855464099248444571744) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 1153012773467504652) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099733975230) (lf 792721501521838112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412490009117514285188) (lf 1144039658604183652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 1022405086275698708) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 999890386271125518) (lf 909387) (lf 909387)) (node (lf 3326245) (lf 140752387866660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 828759092486406192) (lf 548899)) (node (lf 3825541159) (lf 1144052852877934716) (lf 3825541159) (lf 3825541159)) (node (lf 14027366541) (lf 1022413882503069718) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 7305766415188206534670) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3408241) (lf 17181687868) (lf 2885787659)) (node (lf 105015240155303) (lf 9298194936729743179822) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788950) (lf 124805710577702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974931) (lf 5903651740395191353366) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 98967724531758) (lf 12013723795) (lf 12013723795)) (node (lf 12819259543) (lf 1080981565829988410) (lf 12819259543) (lf 12819259543)) (node (lf 140202699612375) (lf 140754334384208) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956185305) (lf 720660606801412122) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214813711) (lf 126452897726542) (lf 2214813711) (lf 2214813711)) (node (lf 13624729795) (lf 1022395190134030348) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 5903624714399380570126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 9482770506747171700960) (lf 855771896305139744) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1153025970023153712) (lf 1089541)) (node (lf 15637815465) (lf 1144013272942362668) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 1022418280818081818) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 8560226076996030562318) (lf 1941677) (lf 1941677))) (node (node (lf 95117487743115) (lf 3416479) (lf 140752388079678) (lf 95117487743115)) (node (lf 1450033) (lf 123157382692942) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 140752723509296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 1153009475603660822) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 1144009971319816197) (lf 12147957909) (lf 12147957909)) (node (lf 1405189058262794264) (lf 1144052852273938490) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12986944727638820388896) (lf 17181925598) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 2056411) (lf 855768595756974106) (lf 2056411) (lf 2056411))) (node (node (lf 6509830161) (lf 1144031962157006934) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 124809469067276) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 675618015605342222) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293453) (lf 999913477223612448) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3342681) (lf 140749836877880) (lf 1368199)) (node (lf 33538124898341) (lf 8486511174787770613804) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353737) (lf 124805307662368) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718383) (lf 7674539170375017906196) (lf 17114718383) (lf 17114718383))) (node (node (lf 95667176464518) (lf 117656804573189) (lf 1153040265822011472) (lf 95667176464518)) (node (lf 132503030833297) (lf 1117012566435889242) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885015) (lf 124808529051708) (lf 16711885015) (lf 16711885015)) (node (lf 16980549813) (lf 7674674279463350894614) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 126455917625349) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 1144052852273938510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 1153006176397639692) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 1153011675298037792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773096719422698307588) (lf 1135030260460388448) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 1022425976594284558) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 7674566188674247294990) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 999895885305741348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1384583) (lf 3375461) (lf 140750642249788) (lf 1384583)) (node (lf 1062944631225090188) (lf 1008901980485697582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352149) (lf 1022424878559035428) (lf 14564352149) (lf 14564352149)) (node (lf 132507057660081) (lf 999900282278576148) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940559) (lf 1008900883457245228) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 1135033562015170662) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388745191309338) (lf 1022435875822960708) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089207) (lf 999906879482658838) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 119855827861562) (lf 1269787) (lf 1269787)) (node (lf 17248542905) (lf 9371981940512506298464) (lf 17248542905) (lf 17248542905)) (node (lf 9003074085041039229092) (lf 1153018271025725452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304359002353) (lf 828750296393383968) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 1080990363466727526) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 1022418280415428628) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 7010555459613533536270) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3309863) (lf 792724800056721446) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 8560118009296671146032) (lf 1597573)) (node (lf 7046766629) (lf 8855220876281263800364) (lf 7046766629) (lf 7046766629)) (node (lf 114362766885004) (lf 1022425977131155478) (lf 114362766885004) (lf 114362766885004)) (node (lf 8389501029) (lf 999903580410855438) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 3424627) (lf 8560181067388035842110) (lf 10403029131)) (node (lf 131403519221903) (lf 9372080992216517935150) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 1022418282294476848) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 8559982887014198624278) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 963865986829303854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 1117012562409111610) (lf 16577454231) (lf 16577454231)) (node (lf 139653010940122) (lf 1044959922616074328) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445854497302812360920) (lf 1153009475872096282) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228128783) (lf 138547391594574) (lf 4228128783) (lf 4228128783)) (node (lf 1459205866317692932) (lf 1022405085738827788) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129454243941) (lf 666610816350584846) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3244369) (lf 936845485690978352) (lf 565253)) (node (lf 3154485291) (lf 1135001672419328044) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412305) (lf 1022431474957811738) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 1153040261392826382) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021453) (lf 3539325) (lf 140752388128836) (lf 11611021453)) (node (lf 62125695672337) (lf 136351522422862) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 1022421581366280248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 12080701498) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 1135026961187029070) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 7010402336126691033100) (lf 141302345490641) (lf 141302345490641)) (node (lf 14020088513050675347548) (lf 7969849208440028119066) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319057) (lf 1080983766396960858) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 140754333827084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 5903651735997144842254) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244303) (lf 8560262115688654241824) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335879) (lf 3473755) (lf 1153035866164822072) (lf 335879)) (node (lf 59927477755949) (lf 9371981911925203976236) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 7674566191972782178324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731791) (lf 783720902222528556) (lf 140752388227152) (lf 2214731791)) (node (lf 1466419) (lf 1035951071677956192) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 127558583386172) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523817079) (lf 936831191234347030) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054252200188107210772) (lf 131953476034672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 173726931304492) (lf 8486511200076538052698) (lf 173726931304492) (lf 173726931304492)) (node (lf 1859747) (lf 7010483400919983849484) (lf 1859747) (lf 1859747)) (node (lf 141304358953183) (lf 8560036935707285307424) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517413499043) (lf 1080989263820882020) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 122055320952846) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063144) (lf 8560009904213916385294) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244321) (lf 8560118002699601379364) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3359079) (lf 972891874627551292) (lf 1384581)) (node (lf 34637904994343) (lf 1135002771931119662) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443449493) (lf 124805576359972) (lf 16443449493) (lf 16443449493)) (node (lf 141303419117745) (lf 1044916484390223892) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879587985) (lf 1026915282100977708) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1144046258828066928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 1022435875957178438) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 1153030366324899862) (lf 2039929) (lf 2039929))) (node (node (lf 119857170497674) (lf 131950455947322) (lf 119857170497674) (lf 119857170497674)) (node (lf 12416589985) (lf 9298194966416557129828) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 936825693676208140) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249067257) (lf 1153022670414479392) (lf 17249067257) (lf 17249067257))) (node (node (lf 10847144907794660253702) (lf 1144040758250029158) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107553867) (lf 1022431474555158548) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1153018271159943182) (lf 1941707) (lf 1941707)) (node (lf 3244337) (lf 1153022670817132582) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286727) (lf 3227961) (lf 1153030367398641702) (lf 286727)) (node (lf 127005338427555) (lf 1135043454599921784) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663115) (lf 1044959918052671508) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 855761998687207438) (lf 1958059) (lf 1958059))) (node (node (lf 1384601) (lf 3309929) (lf 122060286918716) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 8855419035764380090414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098997070428668052) (lf 1022413883576811558) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445818464106941382832) (lf 1153029266679037972) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1812111379) (lf 1080958477629521964) (lf 1812111379) (lf 1812111379)) (node (lf 12416606359) (lf 119852807864378) (lf 12416606359) (lf 12416606359)) (node (lf 68725987057755) (lf 140754334302278) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956299993) (lf 8560262110191096102934) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 87971266199692) (lf 119855693643854) (lf 87971266199692) (lf 87971266199692)) (node (lf 140750240546992) (lf 9150666050922397696102) (lf 140750240546992) (lf 140750240546992)) (node (lf 131407277777063) (lf 1153025967607234572) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686305) (lf 87967104729120) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1204363) (lf 3293509) (lf 936845484885508144) (lf 1204363)) (node (lf 11879653543) (lf 981883686356729900) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 138003608682518) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974509) (lf 1153029266276384782) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 3449251) (lf 8560226103384309628990) (lf 13624369291)) (node (lf 131403384938639) (lf 125356405981242) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 1022431476434206768) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 7010483406417541988374) (lf 2007251) (lf 2007251))) (node (node (lf 10268876947) (lf 1080959575597105157) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675349635222) (lf 1080989262411497530) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332555800609) (lf 127558583386204) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445854496202495295672) (lf 792718200839471130) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288047087359016974) (lf 1026938371845161046) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15369543875) (lf 124803965485068) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243913) (lf 5903633721598635327502) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260681) (lf 7674737335355692335136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3473751) (lf 140749300269104) (lf 1105927)) (node (lf 11611234467) (lf 1116987273641574444) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461298454544) (lf 140752723329050) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735087) (lf 1153049057485979662) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 3473791) (lf 1153040265150922822) (lf 3154255887)) (node (lf 132503030849709) (lf 1080981570393604182) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 124809469427768) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 792716001816215574) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 119858848129114) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1135032458745249870) (lf 12416622745) (lf 12416622745)) (node (lf 141302345441441) (lf 999880490532110348) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153060609606975724) (lf 1153049058291286042) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11208532131) (lf 1144034160575987719) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 1022407284896333838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803303) (lf 1153006176531857422) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 1044957170078908448) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3318163) (lf 936853181466918972) (lf 598033)) (node (lf 97318390243469) (lf 1080962878293278766) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1044959918857977888) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 1153011674492731412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 94566925942828) (lf 140752388292696) (lf 5435957261)) (node (lf 12148170899) (lf 1035953270701211748) (lf 12148170899) (lf 12148170899)) (node (lf 16711885001) (lf 1022435875420307518) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 140747555176470) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 138550545784956) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 9371981937213971415130) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 7969732107153134878732) (lf 130307766132933) (lf 130307766132933)) (node (lf 140203773386943) (lf 7231916398394055458848) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229469349) (lf 1117018060974129252) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399367) (lf 140754333843470) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 747675607495917582) (lf 909421) (lf 909421)) (node (lf 3227941) (lf 1153029267752779812) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 1153040263003439142) (lf 548875)) (node (lf 1384489) (lf 1144052852273938437) (lf 1384489) (lf 1384489)) (node (lf 14027415693) (lf 1022405086409916438) (lf 14027415693) (lf 14027415693)) (node (lf 2056363) (lf 122055320633358) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 3457387) (lf 127550328897596) (lf 1138699)) (node (lf 97318524510375) (lf 8486529190285791756334) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 140747421220884) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 1144008871808172037) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 136347495546938) (lf 12416508055) (lf 12416508055)) (node (lf 123710025195735) (lf 138003609157712) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303956283609) (lf 1044957169407819798) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10335977612) (lf 125353251864654) (lf 10335977612) (lf 10335977612)) (node (lf 140749837828256) (lf 9372063008604333998182) (lf 140749837828256) (lf 140749837828256)) (node (lf 135805189808295) (lf 140752387670028) (lf 135805189808295) (lf 135805189808295)) (node (lf 17249018097) (lf 7231979448788838760480) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1044931877553012784) (lf 1597587)) (node (lf 12416524453) (lf 1080962878159061036) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551566) (lf 1022405086678351898) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906676909) (lf 7969930266636251168782) (lf 15906676909) (lf 15906676909))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1153040264614051902) (lf 1206973497100812292)) (node (lf 8781505959783715651726) (lf 138550545711162) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 138003608895536) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 720658409925640214) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 1116988374160179246) (lf 12147925139) (lf 12147925139)) (node (lf 171527639466008) (lf 1080990361923141690) (lf 171527639466008) (lf 171527639466008)) (node (lf 1585320401323098144) (lf 138004280361064) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1007675) (lf 7674674281662374150170) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580033433614) (lf 1117010364392734806) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1876165) (lf 1022431474018287628) (lf 1876165) (lf 1876165)) (node (lf 66528037642341) (lf 7010438366023221690382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 1153030366995988512) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3227993) (lf 936849882932019256) (lf 581639)) (node (lf 783720904639398026) (lf 8265123224305089069100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16175079633) (lf 1022413883174158368) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 7674521155976508391444) (lf 16175194287) (lf 16175194287))) (node (node (lf 96216999387275) (lf 95666571689989) (lf 1153049061244076102) (lf 96216999387275)) (node (lf 11879686313) (lf 1008926175378800730) (lf 11879686313) (lf 11879686313)) (node (lf 12691900407449987383320) (lf 140754334187576) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712114357) (lf 8560081966206000955414) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893719) (lf 125356406251620) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1135039055815114830) (lf 34638710399003) (lf 34638710399003)) (node (lf 1153045214564843680) (lf 8559964867118130970636) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 139105000128748) (lf 7305649331493499338784) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013887651) (lf 1035951068658057312) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 124804099702798) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 720654009731645454) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211543) (lf 6789194542823244169252) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 1044939574134423612) (lf 79791760605869320014184452)) (node (lf 1062946280693907620) (lf 1080959575597203502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1022413883442593828) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 7969786154746709934100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 963864887183458348) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1144039661758300260) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 140754334236734) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 999903580947726358) (lf 2040055) (lf 2040055))) (node (node (lf 14563942553) (lf 139650057429118) (lf 14563942553) (lf 14563942553)) (node (lf 17114325167) (lf 9298185957018279116896) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 792710504258076684) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099197104318) (lf 999895885037305888) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526037914533249156) (lf 1144039658738401380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1022407285298987028) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1153012773601722382) (lf 909355) (lf 909355)) (node (lf 3162407) (lf 1153049058962374692) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7010591507102250238000) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 810743601981407276) (lf 7046766631) (lf 7046766631)) (node (lf 15906513037) (lf 1022418280549646358) (lf 15906513037) (lf 15906513037)) (node (lf 7584194661) (lf 7674701296663068655630) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033271307) (lf 3441009) (lf 140753058463804) (lf 5033271307)) (node (lf 97318524477583) (lf 9371981913024715604014) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 1044959919260631078) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974899) (lf 7010456384819777716246) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 98967724548142) (lf 14161207443) (lf 14161207443)) (node (lf 12013854871) (lf 1135024762163740730) (lf 12013854871) (lf 12013854871)) (node (lf 1144037465621479638) (lf 124809066020952) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141303956185273) (lf 7010483408616565243930) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128795) (lf 131950455947342) (lf 4228128795) (lf 4228128795)) (node (lf 14161600707) (lf 1022398488668962828) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 7010429358823966933006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162371) (lf 999903581618815008) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3457359) (lf 1153029268558086192) (lf 106501)) (node (lf 15637881001) (lf 1008900880973905964) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412361) (lf 124804905009178) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 3441021) (lf 1153049060707205182) (lf 11610988683)) (node (lf 62125695688749) (lf 125356405981262) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 140749300523056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 999889287296352278) (lf 2056371) (lf 2056371))) (node (node (lf 1482901) (lf 1144009971319816199) (lf 1482901) (lf 1482901)) (node (lf 1405189058262794264) (lf 1080981565829988430) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123710025179345) (lf 140753059471464) (lf 123710025179345) (lf 123710025179345)) (node (lf 2072701) (lf 936833390257602586) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455625232) (lf 1008926172358901850) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687899719) (lf 138003608600588) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 999881590177972238) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326221) (lf 8560226086891635212320) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3359067) (lf 999903583229427768) (lf 1630343)) (node (lf 33538393350181) (lf 9371972904725949218860) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353681) (lf 1022421579755667488) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341934) (lf 999883789603913748) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95667109314694) (lf 119855827861509) (lf 122059750080592) (lf 95667109314694)) (node (lf 16174686377) (lf 1135026964945403994) (lf 16174686377) (lf 16174686377)) (node (lf 14564384921) (lf 124809065988156) (lf 14564384921) (lf 14564384921)) (node (lf 2007269) (lf 999900282412793878) (lf 2007269) (lf 2007269))) (node (node (lf 3825475609) (lf 126455917879398) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 8855419057754612645974) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 6051252709085342334988) (lf 1876195) (lf 1876195)) (node (lf 1720444884832141374) (lf 7305658338692754096160) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88255274378863047984037892) (lf 1144037459715145824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 1022431474152505358) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803273) (lf 7969714093854136991758) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 8560081973902582349860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646727) (lf 3391845) (lf 936857579513495612) (lf 1646727)) (node (lf 1062946280693858444) (lf 1026916379263615022) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14161584277) (lf 1022425978070679588) (lf 14161584277) (lf 14161584277)) (node (lf 141303419314385) (lf 1153022669609173012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805715085) (lf 1008900883591462956) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 1144040761269928038) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 104576584816600607743361050) (lf 124809469526084) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 1153029266813255702) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 123154362794042) (lf 6107389979) (lf 6107389979)) (node (lf 12819243169) (lf 9372081019704308629600) (lf 12819243169) (lf 12819243169)) (node (lf 9003056068993060733092) (lf 999900281741705228) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067261) (lf 7674674284960909033504) (lf 17249067261) (lf 17249067261))) (node (node (lf 10846892702916925472774) (lf 1117019160485757030) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 1022421578950361108) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 7674638246268285353998) (lf 1958125) (lf 1958125)) (node (lf 3457325) (lf 8560081975002093977638) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1153022671488221232) (lf 1138823)) (node (lf 3825606697) (lf 9297942734051098345516) (lf 3825606697) (lf 3825606697)) (node (lf 1062963874826322060) (lf 1022431474689376278) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315693613) (lf 8560145012202737745934) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 3252619) (lf 1153030369009254462) (lf 10403045515)) (node (lf 105015105904807) (lf 12080234554) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804653084887) (lf 124806381404208) (lf 135804653084887) (lf 135804653084887)) (node (lf 111830139851395718072385586) (lf 1153006177068728342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 981880385338818606) (lf 1220629) (lf 1220629)) (node (lf 16577257623) (lf 1135026961187029050) (lf 16577257623) (lf 16577257623)) (node (lf 139653010940118) (lf 140752723837016) (lf 139653010940118) (lf 139653010940118)) (node (lf 9445854497302812360888) (lf 8560027925209495666714) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127759) (lf 138547525812302) (lf 1812127759) (lf 1812127759)) (node (lf 11953940559313576148996) (lf 1022407284762116108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 999880490666328078) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 7674728328156437577760) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3260753) (lf 1153035865627951152) (lf 1155205)) (node (lf 3959791659) (lf 1144008871808286764) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434513) (lf 1022435873004388378) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 122055320895502) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187981) (lf 3359103) (lf 1153049061109858372) (lf 1187981)) (node (lf 11215841098488869093392) (lf 138550545711182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1022425979412856888) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 999890386807996438) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 12080701518) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515689) (lf 1080987063388209230) (lf 1515689) (lf 1515689)) (node (lf 123710025113761) (lf 999877191997177868) (lf 123710025113761) (lf 123710025113761)) (node (lf 14020088513050675347516) (lf 999903581216161818) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 1117012563281772634) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1022398488803180558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 693632411967373326) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293455) (lf 1153040262600785952) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598023) (lf 3490139) (lf 8560262128882793775160) (lf 598023)) (node (lf 33538124849165) (lf 9372080991117006307372) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586627) (lf 1022435873407041568) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 999887088138846228) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 98967589584901) (lf 1153049061915164752) (lf 3288473615)) (node (lf 3959840803) (lf 1080987067951743072) (lf 3959840803) (lf 3959840803)) (node (lf 136903762043033) (lf 17181728828) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 972859988790181910) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 136351522529400) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 999887087601975308) (lf 1876069) (lf 1876069)) (node (lf 141304358953151) (lf 1153012774809681952) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692565667) (lf 1080989262411497479) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 124809469083662) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 1153009475066789902) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277089) (lf 936838887815741476) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3408231) (lf 114355383959612) (lf 1646725)) (node (lf 26941189316623) (lf 1144009971320078382) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443285653) (lf 124809469263908) (lf 16443285653) (lf 16443285653)) (node (lf 9445818464107210014928) (lf 140747420958740) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14027071633) (lf 1035922481221517356) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 1135043457619820664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126021967331868874) (lf 124807858061382) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 66527500640313) (lf 936831192039817238) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797013) (lf 136348502523962) (lf 10805797013) (lf 10805797013)) (node (lf 17248493745) (lf 9371981942711529554020) (lf 17248493745) (lf 17248493745)) (node (lf 108203214782563847118798918) (lf 972854491232043020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249067249) (lf 855771894291857440) (lf 17249067249) (lf 17249067249))) (node (node (lf 11745435815) (lf 1135039056553410672) (lf 11745435815) (lf 11745435815)) (node (lf 5302214667) (lf 1022435872601735188) (lf 5302214667) (lf 5302214667)) (node (lf 1941675) (lf 828740400788733966) (lf 1941675) (lf 1941675)) (node (lf 3260721) (lf 855775192826740774) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p34196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c431a8631232e28c41ad8afe8eab22fc407872b0eaa1a5c1a8485790ae1ddc57f485790ae2b54556872f0c2a17fc2fb91ef0eca14445708abd23ca18d4316862714622bac57c835b0c7a465c45c889b1132198432e82b5056e167453491df15e547be42b91ef15a947c631a8a30a3df11942fe85fb09fd47a689188b0a313197c15a82aa90af2ab48f4877715fe47bc45888c110ae46248f551ef8e5e185439e87430d8e0d6c575862f146147b622e84f0a3d71cbc0bb84f4a3d31e04570850723a5479e45a886aa3cb10ec8f1c62715f1460e2aa9182a3c31b8c3208752a3bf082c15551dd8c121ae428251db877215fa8cec86f233947661d28032a3af03cc06947498c4a1e243a451d5895e0caa8e9c63115fd47462a884d10a41473e1f8808ca39b45ac03751cb8fba201e44f8806a39308c42f151c781963912429c8531017219c405449588ba12528e2c58b0bc1470e313867ea38318ec3a9488f8c9e1a122fac88f0be91da63268768a37f193c155479b8f3622ca3cfc79f11621cfa8dec781160146ee1d7841aa21318d488451b99182215a8cec72d09ea13cc2f6919ca36f1cac3ac51b58c8a1d628d9c0cb1c3921be39488bf11861e7c3cd88b110b246ca3cec79d10dd46ce27a84f30bd21a3c39e51b1865a0ad41c244bb88ce11a401944b589761abc25a51af8e561b8c32087548b0715542c151ad845608942ba51ab8ab21574106488b8f3e222c2fa51a98bea22c4460888a90bf1e7442f51a78e56469439e88b10f3e215c45f90f2a34b0ff4322872b0d161a3c3a9911f09e1468e45a8858a343101c2018032a23f447c42c517f8c6a45fa8cfd1871189467634a8752a337156c2ae8032a32f18c43168aff232e2baa8ccc6e50ea51d36318874ca32f1b1c39f51958cbe464e45988b51129464687c8892a31f18ec8c6c72b0ea9462e8bb88bea3130ff455e5187914e22028c2c23d056e0a1a446c88d0be9460e1dc8582908f220c44d8846a3030b4c137517f818609d213dc5eb0be6198413d842e8ea71cac3a9517d8da61d1a8bdc6070bee44228bcc85722ef230445847f991361fe23adc72b04820d8c146875b22eb1fe444d88c6a2e7035c06a8027010205128b8c6ef22df0d0c391516d866a01bc404916b91221e9a8b4c2eb0d7e045c192516787260f1a14cc0550b0e0a641064301808608940e381ee85ef0bdc3548300a2cb1f0c088c8af0fb5043e088810f0d7d01860328061012602b28b1c6fb028945861718324a1e31be487844998932127c35f4f7b9ef63d841118f709ef7087c1108f7aa2bf01040b4808ca2bb15642c68612a2b7071c0f651598db60bea8aac05722a9455e1ad91069f47089c112826e9f3f3e7c7d183d91f6d3e767ce8fad07a23e8a7cec3d707ba3e728aac395078943be14f81cd049d3e7e1f083dd1f3d3d7687783cb1ea70f941f3841a9e933d247ae82111ea53d2610b821d1e91454e02a82290119454610f832e80030034000821b03a9453e27e8612a29b091431a914b880a184a89ac219001a000412b81d5226a0afa8a4c8af0ff5451e1f38458a28b015c1f5808ca2873f2c32d8fb8a2833f1c3b28fcaa27f0dd41b88f72a27b156439986f10d7d44ee0c282fea2730fd438b86770bc544de1b9837d070240d289ac7fb0fcb22bc3f2513386e60e04802482b915a20aa898c44b0119204640888b50fad44be394880f102a1e7c3ce88b110be13cc27a868f0bd21d12896c65506da1daa895c361019606aa894c7310c561b443a4474b8e621b243a5512786960d34046512587ea0232891c8c1101d44865bc852ca23f1e6c461511d8aae15ca888c6fb0d7d4436232910b8e6a442a87ac137031543ce395864507fa1d4c34a84f097130d2417d4b8782ee0d625bcd0f910d1296687a8b87171629645c48b2f8d921cc43c2874a94b31cac597836521e61e7c458910d11861e6c40891110d221b043638af116f24474883835102ea08fc09b818f0186296288ec13706b629640f48349060144464fa89f122221d0439e835b0c2a187452c8af116f2030c1a486cf0aae07a413a82f9060215e41238249021e446e1d38032a22327d44f8850716ca101488886cd06b62964578863501860d2409b842303220c041d481bd223306e488bc1e3011943ce1b2872b117e43ca888c73f0c2a18743108b7914b2030c1d784050845441e39591110f3e22c488388110f36230c3ab87590d16179c39f510786a61a4488351159186444e45a8810a2231cac40788bf06a6443e34b8756a21b1cac879d0f30eb11d3e398874ea217101428250f5a1ea4402884c0c304e543ee39890faa1eb2e2c36e872b0d8643d42838b650e6a1014232850502ea2cbc1b28757117e230c3cf879b10d222c4408910706b62964578863501861b6c09b8421090a064421a84bf036214ca883c3550bd61cfa87acb8b0dba1cac88388b10f3e22fc87a51078d862e2c37e872b0e7a185430e862116f229642ab8af101861b640f482770aea15e4167910587e2178a881c72b10ae21643cf879b1162230c39e85e70ea543fe0bb824121fe13ca880cb8921fb1cc487e50ff8d3a0d6287ec63121ed43ee318874e911b22d444650f9918222fa87bc6d30e9d43d63a990f38c8a2d22878c5590ca6082c2cc50ef872a0f322eec6f50ee1176e2ed808b0bb9) (ReplayFast.packedGroup 6 0x206c418481990ce221a400c86710311fd643388008fdf219c3fa47eb90ce1faa3e9c8af10c51eae45788208f2f22b43cb47a9915a1fba0aec7d302b901be3d5806e8f471ea403747a18f4601ba3ccc7a100dd005e3cc8016902f205c40e88cb23194a361b2817706a61a7439583550be61a5c2f7918d10b3230c45a885909f146d639591b486a31cbc1a843598e5e0d621a9c72f06a50d5e39783568e7b1ca439e47458e521d123a1c7290e8513d639684f489f31cb427c44f18e5a13c2279c72d09e513de39684f68acb154c2b2526f80ae49ba935c05124d54936399924ca4671ccc91951d780a2475a917c559245d492e313924a8e931cc43a447698e661da28b1c05322c50a661138298a35b155c8d6516780ae459a3a6c7310e994a2e3229198a2b708948ad50ef814a43ba89cc237227144b6399912c841b015410643c980ae0f221e6c05707990f1e02b83c6878b015c1e243cb80ae0f2a3b6c7330ed91dae399876a8edf1ccc3b747718e661dc22eec7330bb907b602181ec8a071cd428145018e6a140227fc73509fd141639a8504a3bf1cd48ef41d18aba07421ccc55b0731035e02880d68b3315642cc414580a6051206ac05101a9034602880d081a7014406945758aae15d22bbc5570aed165e2ac85968b2b15642ca45938ab2164a2c8c5590b2107ae02181ea83e7010c0f941ef808607ba0f8c04303e115e62ab85788e8f1cc43a3527180a249c2933c72924cd494e02192528ae7188c2b952438c52490a8eec73523b946ae02a91aaa513202c19a528784b6095c6b547978f2e005a942c6cd0e3d4a0e06880a12503028c3094f259e4a3d7c0ca8deea4ff391c0ca8f46a4fb130c784527b8792156c1cb86bea4f31afc08e9274a4ef3e34841852b211549d630586090152466a939c6410b0149c607a926aa4df0e541e3526d8d4a1ab438e526b8146034a934c05100aa0ab22e3c5590416171a933c72d0e5e2c7a932c0570969498e2a9855516f9498636684e90e41497e710827f2009497637686cd09aa1c8292dc4d509691c9e23184868e4b1c943508726a4af05940b187209cb71b3423286be9b2b39746ca84291cb5494e03a802303dd426e70e90a50852426a3cfc7290f3d13ae27582cd247f0d0c1b4838690eb43e443a44eb8082010c91f84eb248201142b9925724a6493448a894f127625b430e92558d8e09048f3c36324a922ce8f388b2a4a7490492b9252a4b318142115257807e010c923920f1275494e1af80450ae6494c3108915129e24ec11e86c706d625b492ac6470eab1ca43aa5253807e010c92388e0a4a31b1c30e873f8e521cfa927c5590b8d493637492328fef226c3fb524b807e01142278424a4930cb417b47418e521d022e3c5c70dd648ba143c2b5050d45de3258680906f088c8b647558e7e45dc3aa480f913620da3cfc79f101d491e1698276a48b0104021923ea48700fc02182c7048a09c2920c0410086259c91fc34905ed48f63038684a4770f7c91252398422325a912d22500dd48de366921ea46b01bc91280b2a46719343b55231889e19fa917c64b0b2548b62328488a447193c1668680a43f0d0c377871e8ae7155c2b948819102229c41a45738d9617342b944eb89d600fc022860d8c1a108a90ec4d5096521ee44d887aa41b19042bf47a5913e1e940374447888e47f68fe806ea41721e445388b69a2b058c04644eba41a487468a86030d0a482c39a87330d561a8c16c91f5224e1c8426f84eb243d0a5614a820c8f9b22b43e64d1580a2015c911871b245a48bc68a8d0708522f9a917c6b500a6015c35584b9130a34842478d06a45b014c616522b8a0e469a914c429091e261290ed20d2416114c90e522786b6239290ec6ab0d464874390867b244e449a3d3c7a700dd489e6908cb90d6a1aac307860300a6014402a8057185a2f9c64d82ad1a0e12e413f848f1239452642687c3915e1f0a3d7c7af22920b0a912d2130f45213e427889f24431f740db521d88a61c6c2ec922124464872910d2212447015402986ab0d6e0c9a910c7350e66023426f921f8a2e34d2088c1110f5d4876275845788ae023244ec05300aa0caa34fc8a7113a1a7a90dc89f109d1ee645687b8a4330d0c39048478dce124c423857ea42f183421052159076484e45787aea42305bc07e808ca41f0d6c470520d8d461aac1a1871ea4171aac30186a30bae19fc1f9871ca41303fc04652079892064c61652059396273404647a78f4e048444887c6a407133c8b5c06f22d621428fed1fd0f4948061ef81590a56133c22491ff909e47f644f883c8fcf227c3f351fb93da27bc04651f981ea02328fbc171011947d616c82d7011947ce11f835b06a943de39890f6a3cb0d548f284f889170cac191811302c60512241c4830d4e122a8f8d1dd0a0a184c238846f049247be1238032a3cb205c40e8860a3c71ccc37886510ed545f639a917ca3a71cc48be47598eb22ab2422c8a710891d663ac91d2a3bf119427f483990e220e28cbd0bd0ac23fb2887c101011922fe40e88168eb31d648f84883858a0aba42bc89b11051d66397861506b61d6446088b1232d1d6611f835b0e5e203c45f875916020d9488783508eb31d642fd85f70dea0dac3b54759a3c6215c580863b155a1cac8ef83650eb1477e42b8b01155a1cac30a88bf1182)) (q (ReplayFast.packedGroup 6 0x167c0ec53e189da1b3437586bea7bf11cc23c86bea7bb09440f553db82321afa9ecc10502410bd638485e50bc21bdc22784ec821f08c4016810f05ea4f5e2b681eea7ab15bc2f253d380d6019c03681d50fd61f243da93d18242002c05653cf894a05129e6c7e70f6202ca9e5c311060e1afa9e4c3170d7d4f1e3f587b4a78b1f9c9e1c7b101594f069be8120a77f041c09053bd895e0f129ddc7c302411f8e0fd87a90fc54ee6379876aa76f024406653b5a42602ba9d9c09b01de034a9d8c6bb0d5a0c9a9d7d11506a14eb61398275275708b40f753a98db604dc9d3c2fb05fe08bc0f6532f8a0e4cba9d2c1c303b207ec2af857b0bc1473e02291ce888f0f7c29580eb088d4e8e10981fa9ccb39ac73282591a894e864328702a73f482c2b1539d8d2e0d429cdc0df01ba3da29ccc0eb01c237329cbc3df1a214e5610891fca72733f4649857d1a393db67b690410a5640f29c8c6e3235e467c44c517387ca45ca9c7c6e3235e4afc9c6c86511894e2e0e181d4a713099c0f65387808a00fc20f481186c20904895881106a94e161d88496a70703c406a53818c8e46326e8c19f1ba14dfe3618740a6fb1ecc3e35379a39a4de29bdc6dd0ead4de642884cca6ef082c1955375822605129b9c6950bda13c29b8c23d26554dbe8db87570bce1a2c39e536da6d246729b5c6db0d7d4da6430885f117e23249b053678be60d62452d11311494d96277851ca6c70d9c3ab536186ca46dc3ab85ef0d2e0d629adc36726b54d7e19c935d85c645629adc647236d4d6637a912ca6af0ba4106535586720b8c9a3535386c209044525351868649729a7c24504e54d3612282aea697038c059534982ee0d5a8bfc1bd044e0b6c10681c722fd48663669218a5f31ba497c5347826e45629a2c3fd0c9210ca9a1c55f073d4d063288598a67f1b6488e533d8196391495b8f44a677026c01953158caa4c5299cc6210e794cde3758598a66b0b141c553338d9e0d243905103a2064672998c1e90ae94cbe4378756a65b05dc1ac85f323d54cae065864905114ca60618635048a0b1413953278326065c7755325837a02325c4c6cf17114c8e3088272a6430ff40658649085d4c7e36d813709094c768bc84f4a6370e942405319818604dc0c853178a864c5c78281991c754c5e2a485431f754c561b68770a6271014981531189aa147a987c635018610928fed1fd08894c3630e86c70e794c2e05080d6a61304dc2415307880a477a982c5c324194c0e31a80c308414c0688184f10bd217b439e918b0ea54bfe43588690f3643e439e85e70ea54bf62cd83b10b214bee202862d075e4ab429b841aa5f3138c38e52f7a3161cfa97ac56307361202979c1cb03d54bc607a82aea5df11442a852ed87260f12975c465255a48341d783f709da05ac24452e9a52622ea8ecc13705ca476424452e78c221072972c6510de20fa41fb8590a5c7194437885990b224b8611585e4a5bf118c24052dd83263bca067c24d019e0aba96dcfb91f5e10a46ef52d991761cf296bc11322c54b568d184f0a5a70e74414806e907f20fc45052d18b361c02967cfbf1f5e123c75a52cd83821542965c62d07564472964c32d05f14b1e04f80d0a58b1b342738720a5871e6c45152c1846e177a95fc6c50b3e1c0a95ec2370bc522161fe845d10fe22148d18839109213e4219819f092d4aee3fa87a2a5730d9440b928ca56f027c06b520d8c5a483295acfcb1f7e1bfc7be52b38f461fd41605185a30a43b2958c60509fd4abe1118215113d4ab623283af09014aae09e87cd0f314aa636b911ca54f0ebc23184d10dae12028ddc62d23754a9604f91d6a547027c06952a185960b24046529f880a13fa94ec36d0caa1dba91ac62d24694a6e07a80d4a533203c42e5297832a14c294ac49d09d94a4e3ce852ca523377c0cd8dbaa51f08b40f95283846a177a939c3fd09e1491e16882cf011948d636b920d875e4472900c7a30fea0b0a8f9c3af0dae15e28f8c4c30e0147b61208358906b20d48f2c8450925476e07980d4a30b419437f90e6a2e70e4c1e4513f911a21fa87fc59f0e013d7601b92349cb71cd48f84b878e5e479213dc64904f523061b090fe916b014494148478aaa211a245c89d091522be0759200915b1b9c8ed475b8c8e1d6a453c0571eb922963978b86913f1554939489b8e6a396a44cc555241922463149246852b015414a48898e5e47ca443c72d23d921f631f918490f3014c8b9487786e644fa1aac72f06a9158e2a985628aff15542bf41d78076075a0ecc03b03b1075601d81d4873b00f41ce439f807a0e7a058c037016102b601b80ac815f00dc05740b3806e02ca09ec04b0279033602480cc83f301340fc41fb809a07ea0fbc04d03ed049601c8124874300f41d041db8076076a0fec04d03f9048e01c8122824300e409043bd809e0ef21dfc04f077d0eee02783ba8eaf1cac3ab45818aaa1602438c8b510ed20fe460887c8fab23043ea4825912220923f9c8910fe51fa644887e88f6722443d947ff91221ffa417c891107d208e44f88228fe3227c3f847d1913e1f423e2c89f0f89207644f882e82bb20740ae484990e221223ecc8710fb117d644d85f490cf226c44c4865914e2292431c8a710f1206e40d88649053206c414485590362222421c81b10a920c640d88429043) (ReplayFast.packedGroup 6 0x53662ab855915ce2bac2d28ae8a473536491c8c8097ff05640a88bfea99703bca6549e58c161aec2ab855d0d4a09cc13789e529b953868e686ff10120cda9d5c5570aba4eaaa6fc0ed01be2f5aa6ec2fb03dd5306a608af2a9b733542958cd6a9b3087410b8c6c98eb00f401d8c74a9af53443d054d581c603ac5d754d38f4a1e843d893d18f864f42a68c7c30249533e17894bea99b01340248bc8a997026c06854c9a98e32c41098c96a98f088410b8c86a9570fa4a5554c58bea204c1ab54c384fe2f8aa1bc617286d53062ce8af8a97f155c2ae916aa97b331437f8d1696db2db45b585af16e52db62cf85a516d952ee2b08c58a973013c0258c1ca96f03a490054b598a6149c66254b38d5a1ae42ac855b078e12e2666cd371a3e1bfc66654b1a96214ac2948d16a963342c2938d08a95f155c2ae823103dd52b622e84f285ab0b54342481990321e8aa55c5590ab612741e449e580822792a52c3f328021162a51c06f10520e82a19c5570ab201dc03a85dea793155c2ac89cf139a16744e85331a5760afa93dc301055547163d48798a2d708bc0f74d199a0234642478c2493cb043404e919a92c30fd433d885582021162368c6d10e9d214e0bd81790065203631d86dd231916f636c93308b1f0fac8e2405b8096016c6dd44b1a2d6132a255c33510a6133202fc5f70bfe0aba02dc04f009a38b46f784ab0b1616342c789e500b61c74a19871e80b72f945f3804d1bde013c71684ab0b1e27942c593c90962016c71e831704064f7c88e85770c5e527a02dc4b10abe01346f7830f1c0a013c71684ab0b16391c2bd805b00be017437f85bd10aa203419a44b1a79201346f7830f1c0a013c71684ab0b16391c25889611c7912c60268def27920c046f28be517ce013c71684ab0b1e162c7238317096127960278e2d009a37bc255858b1c8e163c9e48be717ca1aa436b830f060238146f294a31c7a12c69ef84b11c4d12ae9e4804d1bde013c716805317ce2f9418f8317061e38144f284a50956497471e86d724f6528c72349e5809a37bc0278e2d22e6389c4f286cd0dae0c046f2927b0962391a93dc22b294927960278e2d22e638140268def17ce49ec04583e907d64b1471e89e529530c04a4f94a78c5e44724f2ce471c4e37942bb89e4a94b0fac2f054a38d9a258637f8960a79301346f78be517ce013c71686db27920c5c25553c98db601346f7804f1c5a2f9c5f294a3294a058c0b293c91c0a38f42c586ff1c8d528e36d800500b6529409a94a31b464eee9dd884ca94b1b6c0268def17ce2f9418c831f061e45a40a254a380b6017c0b081651bbe38f4a5184cea38b08ac8e249e58dfe15844f24951904a2142258c56112a112ae25584b10d7d4f2604483c9072e0c7c9e454a3809a37bc0278e2d17ce2f942958e371c8a0f9c9de84af07960e5c2c793c8a943458c9e4549f838e07aaa4ec2851fe5526e3638a64a93315e4118911ca92f18b41d38578a92b18d413a544d8d8a5132a49c0f90202107aa48c3890cfa0e12a47c0f1258d523633a866d0c25522e2028502a913117427c548785a61a02a20d4411141521611781f2a6d7118c9b554838dca1174344547da5ee1d4a980c45d28f91a2628393008d0f1a242fb8686a463189c91848ad8aaa22b2a40c1a51b9d51fe0b08144a8fb141c8bcc73d22f249caa3dc6e10a0e130c961c73d25861c0294bc43b07fa18f430c85070e7a22e445888bb101e46e43ce842f252e13d2a3cc5150ee151de45c88670cb948863d29220a8eb16bc3805473918a21943805471841a0c8aa37c50f253d1fee07282bf015a484c3fd546d8e0220fc2bf546b90ca225aa34c5c10c9619faa33c23103e551962e18722a8c70ee494588c728c3203c216545f8e661bd4a2ec2e30d7d516e2cd82b50cbd51661d78572a8af166c91a54558df21afaa1bc63b0dba16bca1b918ca8a70e941cc52c9918e231443d88650aca1c0c0e992c8a8a321c444a53a1a7422312906c3af241a120c24483f7289f118c276544d8b5e158aa25c2e702560beaa24c62d0836108c88e80fb0baa174c046544784ee09cc0ee824900655116232931ea88704dc17b5441a1f21d4aa1fd1910ea550f616e817506b150ee1d78488a87311ac88553318c5e4cc2a1bd1910cb9296652c8b72a86b1764275808c8e13045408b87110e121afaa19c71b0e160c3c2c95431822e045435f542f81c202bc3d8881d08520eeaa16c24b040e50ae32982aaa853505c3cc53cf82ca4f3a212c5f70c0a107a20ec4250bfa1072a13c121284b0cbca11c80b0f9150861e8941f872204849fb839ca83b15f40fc541b8c5e15d2a0cc003015d505e3d481f704f20342251c58909460f22a0ac0e3006e012c08287a6a82717fc3088420a82301b40348065109f213c265540f87220e72a06c04f00963beaa05c6510ee150261ce940790521edaa02c08709d9500e1ee8f5ca803020427653ff81f611629fec3eb07954fee35086af09094fe62fb860508414fde41487caa7eb05bc27653f38cb643b29f8c08b010611629f7c71b0bc54fb61eb87a4a7d71be4329820b0b254fa62fe861104dd1b5636a874e882f103c20b8612865301540af81ff01190c8619486b106414f9e11b83f70e3617929f2c06300ca4f8e37f83328fd7070c03180650fde202c3f581fb0666))) (q (q (ReplayFast.packedGroup 6 0x4894ab944a38226547479342779cd6051c0358151029205540a98f631d8e40a480a81131e4e09dc6b780930946408c2b5902507220e8481383f32b1915ae64f8ca107d212941dd95592aa1128e08a8c9f19420fbc9ef83bb8e16129caa843a1a81255ca13bce6b02923b1c0a9901502aa40a40a88f6300d6051c00a902f004e008407b952107d20fbc1f990252046409c1c88277105a54a41878ff284ef10a4abe40159cd6008413b801502a205547b183bb2051005613b8e6b0042006c00a902907ee0eec7b183a1011a03bcabb43a182e2040c80a831f284d005625182771cd60c7c08181210f821f1c3d488250ad6408c1ed940f07420e74812855f002a0fac2c785e11fe615ec0fd456b820604843e588432b260c7c01084152056409ca9583df0a4a036407584cb239e3d8c24681611d8e123c976902489471bf4ac181031cd604843e4880b063e0cdc80a427784ee128c3869030894739acac98d6f04ee1c448148155285e040c18f802f0ad61f3425187a707aa552aa17c31f02060f3c1fa95850f4d1f362468d6f020639ac13b87112052055409087c10f9a15acaa0813f027a3b1a2b5c10302aa04843e39593063e0364a9594f9204e408c2b584530bc91c46ac9831f0206008400d83f70e2211e4811942f1d8e0524ac0808d2aa203643d383d1204a1274816558182920c7c0b7958b1ec640941e89414a85f0fdcac9831f0206008400d8165011a0364a1787a707a240942529550a85f044c793809300360fdc0108165011a01ac0a881531ec64054ac680f12b02409c6f9848d094a40941c8942e84ef39ac64f8ca104ee05240aa81531d8e40a480a87092b2a50c213bcd6f04ee0364251c0db1be6009c06942779ade39acac98103063e1e9c1e781210f8e1ecc013802f193e3284057800f012602447938df30226046c08c8ec70d7e09dc81484a3204a0f4c813858981ea034a13bc103063e1e9c1e78121007200bc13b90250b120f1aac9c04b2b263b1aac3d2890f910eee1fb958684ef0f541dd426d84da17fc13b5595894e5602ac9c02f009e01348128ff302860fac2c583c8ab2303ac0a8831f0206009cac7c7a7009255f2ac6c16f01fe5502ac5c3eb2a7300bca9c902cab0b039c81343bb891e012c18f80270f821f1c41591cd07760364064957caacb1be42f047cf8f9e1f0c9ecc14927b10c7eab29015044640bc10d8fd1042a3fcc18f8ec7193e3284ac2810d021e3c9c18d81a1204156260cf8df2ab0f05bca905585aaca56141739158ab0b008400d802d004e12ecab29015044640bc10d8fd1041e07bc9eb856f09115156016820d05d651522c3c587041a193c2f153bba7761332ab2c31f1d8e55947b1819b20620dd481055838e2e40c2abfc0272afd56060b883f72aa355442765563804e066c0d295631ec555ee81383e7078955e60f594a703dd1b3e1f583c4863f083c64f8ca1063e405418783111fe6085c108902f2af23f4218fc6cf193e328410a821b04463fcc7e8902f063e55eaa8ac6db2a2955eea8a9430aab31c4ca1846cf82161b3c08a91588d9f556481786cf041e327c650830f0df23fccabc82111fa155660898f2704464054aac941faaca3d8a367c6cf205e085c1118ff3061e4052367c10b1cd601b4034820f0206327c650957b28621b64367941f0bc155feaba957d81a637caabdc10b1cd6044c7938115041e008400d86a105f6058cabd808d2ab206f47b1557b80da01a4081941f87d60fc4812941f204555e608b802d28620bcc9eb55779be655d60cc81951d8e044c793556f8dfe55baab9c0e7015d55c604980aeaadf559480a556d846e0232ab5c4650a0955a606a836d0a3d559e810837b206155961c09030aac737ccab0c0f101a517362e686230d01557e1ec9545aa8a553aaaed3b31be5556ea188144aab3064c0cb8ec706164082aabc17122a5555618a831d0d7d49363bc924caaa70fa41e25551a05a14e4818554f8fb606da186c10b02890c0e18683030d7d55361189144aa970f148125545a4261eacaa255498dea1db2aa3c3f30a8a13b2aa2c39d001e02baaa1c04f27d9550600d80210119006600c801f01190bce17982ed0d7d4f4690993d0aa7f054c8a89423a8460492a9ec01300165024057553ba862544aa9cc49d078954de027839125a554d617681eeaa6705449df553189425492a97c039036e1f6c3ee87c3000b1e940028120a93f0894a4f552d810e022c0a284ed0dde50c23d3c0390f4d54ae01c815507be1e9aa94c3910afa0ef2a93c09101590b5631482d4aa4b05949ba552388c612f2a90c03f01ee0232416c39d0f5620b2a8fc6c30e7d0a4e149829d0c2554760839420a78f02c49e3938aaa37021c044858b0bc554661f5858b24dd545e1f893d4aa2b15b4180551382ca12840a255118f46543e405832eaa1b01341eb857d0f46542e3f781faaa13041c8a4c1550242452426555078952045c0a2550584360cbaa81c1c106d6147a0ecc21103860762243c46309aa1b34243550188b253fe3138422a5db0f94976512582024492a7ec29729f7083401480d0a9f300f41ed91cca9ef3e8c14a8324a9eb027c8cd54ed8c1653b2a79c05300aa4ec2a78c0dd17ad53be3c28746a9db09d49d58272a9d7196c62e54e98afa2962a73c63329cb1a943a754e381ce02caa6ec1530241) (ReplayFast.packedGroup 6 0x58c0a2545b8ca60aaca2d8592ab97193c16386290d0209bc2cd81d32b910746125820503a1572630e86c70ac9140eae188530a02140c23895c7881600caae2c20903a1570e237840909fd570620280c30c6a108aadfc1dd03a144c62289130ab7b4e8440654c58e5e5312addc2370bc9462632993eb0416166c8c455b98c9e0914163862905560c041374b8782ee46dc3ab85ef0bda1a545c355b7a1e21b3c9f555b58c8e032c992918ca8df11aca3753ad8c6a4eb297bd2f72319115e22a8456a74b08449d2552f82a254ba255c15b095550d62eb9434a8931b2ca24550f8436543a385d4ab0e154eee0aa93baaa6f0f44a9b53c784224f1aa86c2172a1927962fc89e4a84f054ca13520d8dae483217ac3ef05e9111e0ac8446a62f14f498b48c18e5e23024a8c3d512a14f8e0ad93e2ab130f8cac44589842e1622a2ad1ab28a939ae36e8e6aa82b052ca0a54638c8a518a194c04106514bae36b92eaab671e2c3a655a98de656a2acbc2352b2d560e0219582ab030f8cac055b182a60492ab7c3f72add48260299208aa730ce4a9c5529846654a22c3c22b0b0d53f607994fcab5f0544090541d842e5072ac6c21b03a94fbe11b93eea5f31e1489452bf8dbe4afa90cc6ef24311dee3bd92f8aa8f08c4ac653d784624f5aa9ac16f2a8d545e1179534861b057c18654ed8462545a9c5c2112715513630b944ca8d317e4a7648ad8c8622b2a00c62328d14ef61f393bca76f036c9db5389845a4e229cdc0e127354e660769398a55f1b8c95753058d964c12956c6d72559227e371889e91331b8c44c4295844e0a523c3c7872801016e024805aa8171bc4a05516787ca459a8adc04322b555760cc8e02a3df0b9caae4e5b8186155c2028e5b0846184c0bc817b074e47ba3b4c6e90ed156b63c491d2ab571be42cc55a98ca2502c2578598a3ab43c410591d4a3ef08cc8fb55a78ca61652ad2c22d03d5568e1fa867b046a17924a8c14f0722123c1cf8951099915de36b8576ab430f9c1e5559f88ee11fc35f559d8dee165aacdc04b029e1e9299fc1eb267e07b20ebc2170ac2070c0eb55998d9615d2acbc66f04d20b6aacac06d00ca02cca03839eab27003c0665591849a0a9c940558f81ea4a8aac6c56f03dd562e083815502415626111958582b61e92ac1d15b293e1b64965558182b61bfc2674009807a208c3d28009073955fe07992c6aafb1964161557b822206daabbd2e30bb555d63ff87deaadf19dc38a85e4a24b08d48925567814e02943095563820208d433d82daaabb0b940195559875e519aaa8c6270c2548260b09208aa971bcc91947698ef21da245ac0f3116954e617182f8aa570f9c1e35529845e09b2a00c62523a50ac6042940085530ac430382a8a85f18fc144541f8b864faa368c62b0da15026354874ea7cb0914162805f04e54f86281850508d6147a9edce3b091e38a28b0c16122c2051423884fea64b408c0d551f381e24a8a8b0c1612a0e4dd4282502588d6145427f50238fb2232280ac33922c13f4635483249d8f0e0c3414e6b8d8651f2650ce3b21a210a48624c9f8772167c42343bba2c6541c35f431f895e051213bc77f246500561dd82771d8e042c7358015063e040c19f942720291c4e9099570877709dc763810b1cd60054043808b193e32840aa8153205240541dd94310e265544250902c9e4f046c9ed44a38122128a6b7c0db1add1f362ed870d8c5a47ca13bc2771ec6558cab34589850a1f32251c0db015d09de00a80832afd006e0e181f6802b0054086810b1e4e3b1c00d81931ec504fe1f4808c803700540b3801b2a820434793810b1d8e03c4ac4401b802a042c7638085021a3c9c013819f2af90056386858902c204fc00a902f094640a41f182771cd60c7c081802100361e9c090804f009200243e390251be62094078808d07ca0e748114589827e005481784a320520f8c13b8e6b063e3d8c2c490270a5654ba2c4c70d0226061c735813f002a40bc251902907c609dc18f8103004e03ecac7413f81b21c34010801b027e02340b08f6301ba038c992413f802a40bc251902907c609dc7358103027e409c0758f632056149409087cb108655bc267413f87da408c7358277094640a400a902f027e40941c88103005a04841f187c70f922094405839f0abe15847e881ef27ca0ce480a413f81b21c3401393e1027e55041f3902701a616229f0c0d9002a40bc251902907c639ac01793e11ec65644abd53e18e1a03640b093e12a811c3600a902f094640a41f182771cd60c7c081802f1d8e012c3d3870d091a123c81283c527c30f9c81380e701c24c96aae8d6e8e1b04843e5884307c64eec26586ff036a507c80a458981c237ca251c4a3204a0fa4a9c44a389463d8c3869027004e55d42c48df28e1b09dc00a902f1cd60c7c2518f6301d60f5c027870c9fe71d9428e47cd8afa07f2388c70f0e0e50c2251c2771cd6008400d816f09464094992810307de5084811470d82061e9a251c4a31d8e05bc010801b005e327c65083e9011a03c46f9819f1e4e046c08c902d0e170fa40b7849d0a764f841e444a382de008400d802f193e328408b8115094640941f484a5011a0f240df93e08947044c7938015205e05bc13b8e6b00720c7c010801b0946408c1f79521011a35bc06c80932a86163e3d880ae8ad7)) (q (ReplayFast.packedGroup 6 0x1732b86c50726195c2e347873cae130fbc022805101e647dab83c405270d5c16983855725d6126495657038db60bfab80c45d24e5482eae4920b26195be631396f8adff04143d34b8786ca2e1ab4fc5572d3d59c635d9670ac830f74b20561b8c5a586a8a5c73522954f8e11193e2a5d74bac97dc6d725f55bf637296cca70f492c9c3567f86d259faae2c2e92b894fbe1fb93ee8ef71b343bd55178396545aa14c04d28514b2636292c8a3b31aa48ec528d858a4a3287bc6270d0118ce31990f6adf705443d356538de2594ab7cc44f0d095bde2cd96e8adeb144494f56f38b4a167c57456f1889e4b32b77d1a3110d446616991090c0e44628bdd6030e6a45eab76c8672dd151ae30b85af28ea51acb7456eb90d614b2b74c63d08761972b05c63d0876582a9b3d11323464d9ab73c6d7294d5b9621d8660adc718ec32e514d8e6a1564329914cadc30ebcae056df8186063aa1bc80d118a2194a1b852528e95b5e36d8481090a0ea4b6b56dd87ae48822e4c7930b914d9e9b384f8aa8f071caa352fba5f64c1ab6dc72f0c8e09042fa54758d8a51d2af5c3ef091148c6313844f07ee0fbcaf59230adb313842a856d7826a0232946c24504dd2e1e9469115170d5b56122864f058e0aaab69c8bf1196205442f845d231a17b427c45c9889e1722b68c5a511595b3e3228abaad9b19148c64a7d8c8e29f2b65c44f0aa15b2637b86530b255b1e13282690c2529f63228a7cad8b07041c745c98c4e223a2c8c64b0b290f062e486f70c960f042c856c38a7a4c4a9b8c2b726e15b0605c840708415af631691a12d7a00cab5fc5a511315af61d3841aa68b032c9a24261847a0adc13056bba56e3902b5cc64b0dee17042c856b5880a4f8288cc62705a64464b5a569b8c965a6ab55c7770e99446631482d30d02574c1fa80c308a65aac4489119071d51462d79450a2f745ec72d56b78b5e1592b5ac68105a6030c88495c11122091caa353878c4e4e1aaf2d5e50b315ac62fb96b09107195444156b38c321cf2b58d3f908460fb422c56af8466457ab56c08105b55aae1a3834523ea02342298684ad53011401f8422a69b09149a6545b8496516ab53d3b32b1e1082b4dc6232d355a9606f9200ad471b748e056a18c764662b4fc5590bb634da447c2cd111d5a761718339064556b631295aca8f351e43029024ad371704340438d868206e41c6563587fa58d2b4cc6f50a321db2b4bc2cd055147968f288c4ad2b181c13956938c8e39aab48c62322395a3e1028322ad1b19143108e6aab8f0e9c1cc55c3ab86571c27f568b840a475ab44cb092d0f19143a956858b3e227ab41c62904e54d36162827327664d32445c5551115479e1ad823f0c42479a9c0c363270158fe043833f2c7d2dae2d78b6aad03091432a82c5055e0aac9d981ff040a09cc136862f03dd59fe12282c5285559f630b85f4acf7041ca13567983160644b3bc09d02f953f611394fcaceb4ecc0c35673844e0b6ab38c6a50aae456c17c566f8dea0dac13b561785d2585aae5c2452b9559b684590970dfe4152b35c6f30d7d59a6021804105fd599e32a94798de651e2b32c17726d213ca917c6f9245d598e2299152acc3030c0c6565f880a4092b2ecfbf1c7a066478456238dea1daa238c40508df442c8ee846f08e2588c309538780fe011401f80792a024e1ab2dce1b1dda06647ca503b8a5240eab2cc1b10311595e0f582e906555956b03842286770b8c098833b05f5594e3288590aca301140218578ac9f1bcc259564d8dfe3e2ab25c405084159262aa864307fa17d2236c14308da0472b23c5c127d559163e2883cac8704e40fa832aa8b7081ca2d441f8c5a107ab20c561073d58fe0a28324ac7b0f843d2563b8dd61642145c04d00920a2ab1cc62d2b3158de3f881faac6b19242fa563380aa015c2cc511b8c72446ab18c08b0419485690a8442ac5f071c106562d8c72169436f8580ac5710d498156298b4a1b7c3815627a6ee0f1ab12c63d0cbd005e3f7801683a30ba40e85623849a092c01956218186504c884561f8aaa190c2fa561d88d61afa445c6431115586e0189619874e5762b0bc2eb0065585637c8596ac2713dc2f98354ac23082c19155d5a7d65754878560f86120abab06c089010e1792b05c6170b5e1972a28d44d28a21972adfc2e52b7d582632886f10b2517c6397885b10c21a7c45f85f106b122161dc8885115956fe12395beac0f17f43088274ac0b4ecc0c65603808600fc1365601a816176aaffc17d021a0642afec65506de1772afdc02f02f957e6793817cabef02fc20e514b8c4e452aafac0cb1c0557ce77181991c1d55767bc955d1dad57c60618190a237169432f46d98db2446a5c6c5af171957be20884190c2557b62fb95eb8c0a106aaf4c63f0cbd446e316911d223615d2af3c06f1062110aaf2c057078600caaf1c229041957862ce8b90abbf05940a2542b841650aa9bbc6f926ed2dfe2d28b7eabbb029c04e8420a3af0aac8eb82b2abb700ac069483f8dbe18e42d28581107e1c0a8d6c41d084201148d045838c860ee44428582a20b46b42ba91050af1446e0f0911aabb315e4a4c81eaa5ab466422e92d51185575e4458892abab08dc1f585e4aba70b4cae8c6290d09573e7f2825f1b0d159643d88670aca095c32f55cd841656dc1958323005e) (q (ReplayFast.packedGroup 6 0x211487c849325160ee431547758b2e4be431245cd8c4a165c3c385cd0e9718b44bb807100ee141c4ba840528b20ebc22c841a8b9b12fc3c389770c4a165c2e688bb0f3a14b436ac43b28b225f22e6c73d2672186447485cd12f918962cb878712ee01cc0288077097e25fc27686252252260436192350b361b5438088a3114222ac8d190f90f3a1dcc4c1851512ea0ff428384f51c82065429746d58dba1b7c315c9832c662aa2312c97f0b2e18943618981127a18ac36a462580e61e1c03b84ed093e25fc2cb84bf246a166c31289830c9b1b74a3987728c4b01d403b96330eca09dc2f145978f0e01c402b805500ea01dc25f89790b2e116431289810c9a1dd4ab78783130616444bf8aa90d8a1b743b9859f28e51936312874d130118964bc86c700ae015425f8625130619343a5897f0dba1dcc46288650e02166c2cf959d155119363c3851e8c4b25e4038878700ee165c22c843500ae0144b198aa90c4a1ba43bc84d512e60ee471680cb2e662462312d63315521b1c3c3897700e601dc25f897f09da1b7c2cf85150e0225d445585072525165e4bc878712ee01cc03b84bf0c4a2604363859712fe13b432688b71162219487c8773130658cc55488718dbe43fa3b9c6452e1d19364bc86c7004601d4986850712ea1454989898303da1b74b4388c5127a219409b92490e09165e4bc86251302165c02a924f15521d2c3bc878712ee1934313859b0ee621fc45684d512e51dce30e86c710e21e6c2b1930d0736141c20d840512e91d2e3c393108b2f25e431289810c3a1ca42a9878712ee015c02a805112fa18f421d874b13061dcc55486eb0b2e16642cd87150ca65ba471b90c3201a246444a842b050622323b9c61d23c21674b7688c68e971e1c4bb897d087625e403a80772c662aa42ef859d0efa437a312c7870c4a260c25f897712f21d34b198aa90eea1dcc4be91c312fd18964bc8787097e1d44312851d0f0a25fc9c6978312f918963a889790f0e1474312874b12fd189625f938d12fa18948be4787897e14e44b88c9f12ea1444287898312e6138c4bf91d3130244a43c3927ea3a71914372805700aa1b0c3a988c510ca1c042cd92fb12f24e34a36897d0b222aa264fc9710a721344271897f00ae015403a8077097e25cc22e8847130244a43c391d312f217942fb8c9f0b2a2aa2423c45d2f1a260cb198aa90772190c64f884728ae25e2b19c6510de258cabc6c6c30dc2117402b80550c8a4664462884510ca124c38083b90b362aa42c8923524ff25f49c689789f6749fc7e54fa983323ea42148fb2af1710a46da554d80865532bc4c78f243d5e1e029805709794d8e37d82e90d7d44561b29363222a47b2200c40109f156d61b395b491371bbc44d5785891e3c4209fc057027d5aa630885ff2d515b4e1b5940aab27058c9ba482182ae48821dec06f0f4a20843de959307794d9e1ad823f06c6191c3aa518d832a387257cd35515f10d6622e96d326ce0d6446185ef23195e0e312878922f9227e8d7919f113d5e06372918caeff1a4439f51838dce460a0d6c139035959f62a9967caefb02e421151a98aa618748d492508f3f1e7c1ab577b91621cf2ba4c2412e915de62ac85570bc14ebe05e826c8eab1d54bbc8691275d5de68c6868b0ea95dde8f1820caeeb186439f57738d220d5abb8c5990b260e54367576f846207b2bb6ce071efe066476d576b9dce06647095769874e108a8c1c64323055d9e1158320aecb0274019561d8e6a587240bc36905564a840a0834106411a5634e869506c6205c8f64ae1a6aa2b82bb1c6db0086010417e501586d64052bb0cdd7034a3ab264fc643193d51ae7028ed903323df23f1c1c30fc64e2a409c72f1025470e36f946a8c9b19348e1534982ee4d2434e84f2acab18d4b2a575f88ba05dc27c51e986b622248f49250902705dc1fe974710262174baed3530d3a13e23ebc17707fa44ac3eb91a3222613e434e91eca8db1b841dc864328d95d6e4589250a3e31b848f8575985a61a1ababc1b3036a5442a43c405083518a63149486aeab184420d5753a06e15847ec48998b3e2262a36c59f28d95d462cf9390ae9f086cae4574dae9a150c2a28fc8ae9b43742a38fb4ae971e4cb65547586e21a1a8e5c157036e472c197538d8dba5a8c9c6947483fb47140fe539d86ca4e728c5d18b236d5d261b08354a73b46dc3ab85ef2739590eb218496a63b05d498e5747848258d22f8c5f109f15d163c98686ae87231c9ad57418fd22022b9fc36522ad5cf60c18420ae7718ec8db542f847a0adca1757398b3a22b2442c6e7110923068dc912311815cde327914aae6b1e04896573386da09dab08c6a90d425842337c66f0c252d0e21d8b42ae631b7c30c85a525855cbe1f98854a7431b749d096a2ae5b18f431f8a7eae5707041c24b818b4a16745c0481989c61b3439045bf903216fab94c19d1c815a0e1f483c8abf30e94ae0536585a64422997c2d32d054b66ab395f8a33b141c9b290ea90df21bc8ce932f236e217c34585e725b15c9e0138144ae4b044cb91c09f02f95c860998482ae3f1dfc28e56c3ad864c1ab8ec3a909052aa69aa8aa8ae3710a47815719891a1482b8bd3b31c255c5636b83af083a5264898571386d65522ab6c3f52ad95c4672281991e215c3e36e87528b9b1e3c16991090c0e) (ReplayFast.packedGroup 6 0x332c658821f03a61ab42ab920b0bae456c191837b18ce03a48e5852721fe34722ebc60b0bf2279216ac60b0aae17e45c28b2d06b6279452b40b58d5a1a9416a8723295e02d4352833a816b136435686a505aa1c8439186790aae1574bb785d7295e010ca7986bb05f604ac05a42d596c613643529789008653cc35686010aae17e42ae86a50bae1764bb7871505aa1a14046925711512d8e02194f309b21a945b38b6301fe05bc36a978896cf1ab435287230cee1c825b1c4d90d4a5e243c7867b071d2a5e1f986bb0d4a0bec0b581e28587087c07482c28a6b1364352859b2f1214d20f1c0430c1617e413981e301f60232504ccff0a5233ea4f6c5590ab612941e44535941214d45c88b7f09b2166c2fc86010d0253cc26c87930aae27b493f855716e22d8c28e85071a4528262ab8535170627b45c8859b09b21ab435d82d7059a28248d58a971999283611682d303d914d65c8853509b21aec2ab85590aba1a9416b82d303da0be464f4a0991520594a7986ad0c021aec2fc82d7059a47d48d583f306460de433f453597222dfc2cd84d90c0217e43408793171e1ae43528535008a01042444535897e166c2fc84d90c021a0c21a94f316ce167c2d185a1141228345708b69261a331465588bb0f3a53dc29a4b67886a15645ba8b6725d24c325c7c4d90b3617e430086810f261a0ca799117008a10545c7859f297a2d9e2ac927f16cd2e3e2ac8b8f1412283457085a30b42345c5b4c50724fe2da268bccc51766345c655815b01ca45b288bc6b90d4a120205ad19b0bf2156ca2380b5222d3e8e2ab93b11f460c02894c04507da114c8934b918aae15645c88339193d2e462cd84d90d4a5e225bfc4d90d4a166c2ab8b850ab22e442cf9789172522a635686bb0ab2157419282952761218ea5d8c4a8e8f06140bf927489b3155c2ac86a521e6218c26c859b16fe487c3c295e1170913663a386ad0d76155c2ac86a509b2176c45491c3046a4a0c1fb872106f20c8c8949670a3871d1c508d4f30d765d8c30585570bf2157435282f928965dbc8cd89e5816e09ca454c5590aae176c43185f90d4a53bc58144d98e8e53cc43186ad0d7615642ae86a525f2284458182fb05f222a40f189e5058a470c168820d02be02341918379061a487c5c9945909b233324f2c8630c162cd45088cdd0e8e53cc35686bb0bf215642ae8cb104e62794622834f19d60da41068a9d064e325c085809b233522a635287470d760be443190f30d5a155c2ae8a5f2ce207b4191822d06d232c415b8a9c8e8f218c87985570bf215643528343067252fc2ed8b7f19022c0ca738a3519ba1d1c12b837f1961218e879886306860ce45bf85590aae176ca5f832d0c32182c2fc8aef15ee2c0436386392d3e58a41bf88a919ba09bcb5b8a3490c753cc431917126a225b4a728ccb180e054cab78c8104360cbca1388050206041c909919b188a027404f8bb909462f8aab7c60b0aae1574ab754e5a1e6218c8b894e4aadf4eac88481f0a9cb155c2ac94e4a9ef055c074916ca6a353dc35685590aae176c352872129861ae440c93512a4a442c28d8d32a9ef15642ab85db10c61ae435292f58e2a12128b8c6bb0d4a0bea54bc3790645218e431855726aa2bba431c04129e643cc30c86ad0d76155c2fc8559025a466c8b8859b0bb64bd438a886329ee0c8c1b48a970cba10d4b6054f7a52604cc35c86a50456473c24052f5a98615642ab85db26a20c3240cc791103145c602094f3025a466c39b92f5199645c4a2c85230382319c0ab808f01722ee407194f5aaf602ba8b8c04129e604b48cd86a522e211eca75c6090bf25df25b3cb750a0e2d9a97ac04129e604b48cd86090bf24bd423d977ca4ff15742ad927e952f18fc31c8a96a9cb2bbc2ce8af69f470ce4356860b0d7617e42ac855d064a4ec41b496711f460832a61c6ad0d760c949d8836925a151663ca969ea5eb43cc352859b22e22dfa431c89710c61ae435286c725e94c46077808ca5f317e4a7252d5990632d412c8bbaa5a308ac8d552938aae156404280830bbd2dfe2ac8b7ea4ff214c8ee4b7f96fe16bc2ce8b8e96ff155c2ac8b7f1705496e32d8cb4a3871ab430586bb0bf215642ae91c2a49f1ab435d829b052e0c8a924c22d03d947e663394eb189d474e18c82aea38753dc9d851a787da10828d2c00b2b5d45f6a2580b7233544a616291aaa223044ca7a50ffaa2634b2879d35515f9325ea618c96a1cb0fcc22c50d587ea5de264fcb0115de167c57b49778bfe181c34048e98a261db2455c3f323f121fe7e290e50a56436a436c03104120f1a423c5290a4e43523c3c4d50e391dd6b0b91108dab175c2ec808c88b71b5422d95b312ed1b5622d897709a225c44c084bf12e61b544ba8775108e25fa3c1d0d71c7e10a4864477588b6138c4bb47698d865cc23a5d0dd219a10a4722445b88b643f44c0445b88b625d436ac597260d18ae379846b2f0d116e4b885070a46165c02b8053097e0ff422d852d087625f431289830c8a4b548d391a512e618744bc96b91552478437188c510ca496c91a92d112fd189603980770ed213b42e6c6f308c65e1a22dc3fd00ae014c4358869234643e4939888721e6116c4b989830de612f22cbc9710b2e1e1c4bb84bf0c4a1dd44c085cd0d1e1a2c26a86d512e61d2c296886d10d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1410a8c57195211ecad88bf298af0f54ac247218aae0fc435685590d4a176c960928319463274ad88bf308f60dec3904a5f8aae156462e83ed082a2e7401b809101b602bc3d887ad0f72033413c8a5f25a2313413f8c4f186f19ec9414a5f8f8a012463383d70b12317c23d8bed27b2303c52f8c5302a6088c3d24a5f861e3134142830b18ad16261eb87f100921ae435284bf2b12121462994cf18960874acd8c0f06160c3c62b85891899142e2858c610a16297a3a2c35b0e89297e21a8a970c121aec2ab855d0d4a4be40c28cd926064e9c668450b8c120ec421a83d3079a1aec2ab855d0a16297c54b818125f230dc98193a919a32a7c55f835b14452ace096874694bf30bc52f8435152f18242fc842094bf01142fc855d0ab61a945fc8c0f0e9e297c4cf8853034a318c62b8c690d5a1ae43b2851d0a4214e425c4a5f97f2303c0c18bed086a03842ae855b18d22a5c4298a5f0a0e4f64b228442952f155c2ac807700ea015454b89950e921c542f04a5f98aa2fe46078989160e0d6c0d28a411566297c62b450b8c1210d435c81750a0a142c66885072606155c35d855d27522aca668c6b90c1205d428285f90d4a33443a78b3c99a305dc97c8b109933128428c450b8d7218240ba8505086a0f4c07080450bf215742ad86a5088620ec3e981a319321d3c2858cd112e22c24b6081c1006604b40c54cd182ee0d6c9818a408a17142c0bb8b1099333154668837b19bd322e2ac916698b31904a3e4c399a1a10a46804c1b82c24dd25fcc05302263e8a5e9c7150bb52eae35c86a509092a5e62e8c5f00a6015c99d8c0f2452316a1e6ccf7193230e454b8bd3079a3d4c29d953118b2066460d4a9799e2306c0288c8b17f22a5c5d54cf199162fe41e690ff19ed2eae61c91c3032631621e6c3cd1ea633dc29e8cf8879b33d48e18c591ea6148c6458bf90ab2156c679854b07be03ac64c8c3921aa060c5e98bab09461edc41884430852445c67883cd183532668e18c59193205d40c691c383823d4e6458bf91ea6042c90f91c32676495a7a9d21f23861ab430486b90bf212e47a994b2a6771ab435c92e980a6015c25c51c3a43e33dc2508c1b19162fe48e186090bf2474a92bc04129d6466a91fcb6d15c1487e6458bf9061a306c90f91dd02fe470a90fc51919ed482e4dd89cf0a0e27ea8e9c1850845470e88b8c58a327014499d518182d645f61f984ec968b2da45a2511799162fe40c98199187243545e94b6d8aae15645b64b778216466a3f9c14d16ee0cd43f98808a1ff042ca894a5f86ea297a86ac051152d3e8e2ae855b007e5d9268bc227052e46aa66ec09301ca02b266bc7db0f8656c2666c29b258d32669d9819517a5322e08f8c758d721a942444c73846e1c6c86a43cd895e0f32606c04d042e1e825c9c00d01592e4635d86a505f64eaa5c1c17f02162e0a5c7c6090bf2106a5c2c2350cf2177a5c1c05324e92dfe12f938a96ef08540fb4b758c02182c8e992d096e303740748bca8e8f01043a344f58c0217e427a8b7125a21a025b8cb710bf2488c447822b21a92dc6166878f247d2da62cf859d15f12a7654e8193032a2f025b3c6010c16014402a82b296c709643fd4b2d8cbe464cbba4a9d981e067c5e24a97808215742ad809f021a00ca52fc6bb2ec61a948be4a57941a33ea3a4c74918b5284650883e307c23422508d3971a39283e1eb83d51a392836688857d19211d26626857d18cd14d669b8c990afa341226cc86318cd02d626c80b50d4a1d22223c5570aba492205ac0b50a6a08dc26c86590c02155c2fc855906860ce42f090d513ca52fc04283eb07ee31d45088a0d141e31cc66a8cd719a6013c52b888f0d0a4b441be8c8b18aa0844223842901aa2f3a52bc79307023154a6d8ae4941b02d419c8b028a6b02d429a84d919ba2834a5f8a1114272c0c507ca0f1469284630585f92301283e1ad8ab0941b0ce405a49e58aae156411b83f10bc1175e5ce8c4f04b2312a264c27303d90b566068bc3033230ba137c22b041902d626c82d5099209bc05a86bb0d4a0be458144c98d5a1aec27a8377064509be16a80b529e614d426c86ad0d721aec2ab85590d4a06e40de84c9064627943c782f904de2ac41ad8cdd0456175c2f0426f8bf2182c13786a50d760be451a44c985aa02d430586bb0bf21a941bd82f904de28d435286bb05f213224f2c6010aae17e42ac86850d020fd407f822b286a17822ecc21b043e31ba27ac5590aba0b5c166820c85ab02d426c86bb0d4a0be416a82d309ea28d22ebd1cf07ee120227ac6bb0d5a136416a82cd05ae46ac19183790d4a02d435d82f916061326558835b19bd0b5630586a5016a1aec17c94f30aae17e4137838506be28d45818aef156247a40bb8ad912da49fa05ac53509b2196435686010d76155c2fc855d016a4eac0f781f1060252bc10782510646332c3408cb106f6319c16181570ffa201c19740b589b2155c2ae8a0d0169078e1fe84f4816b1aec35282fb016a010ca79853509b21964300860b0bf2284466586810d0632c466e87931f46087c0af810b23360b542eb8a0f14262ddc5c985d904a209cc0f18a9701360f3c68e8be309925a922ecc5350d5a1aec2ab915b14be0c8c12d836917722a7404d8c968baf010ca7986bb0d4a0bec2fc84d90c021a047d1810b2336) (ReplayFast.packedGroup 6 0x2e7435c86a518be12141f1815b0dfe4354617910d012602c43d8921b2b021334291848d0a32318a285c0b50a1631a2428c7b310a1297e23d8b9d008a297c3e387b30fd202cc05880e5001a313cac6970918a5297e5f6805127b2303c888818894af08dc8af4a45882a0fb43908953173a313c072847b18e62fb462981530166290e3d887c50249254e2ab855d04a25dbc2eb412398ba319c1f080ed089220f43e2812291cb496c69b489d8ab25304a6c43bd8c121ae42fc86a507791fbe896851c877b0ef424247bf8d5a034c06a808f04f25ccc28e8bb518fe2d8c656461f8ab2014402a8bd517c62f6c5e4857d2415142e0e08be501e21ab495180d5225a477428e8d32877b061421040b5879a0ef405a850a8a8b185ca2840b5879a02d43a386b90d4a151424245898426096c13f87fa8a8b15648b38c39008a18242fc842103021ae435d853b0c12141464c811d0bf2155c2ae855b2d824c0c01993a90a3a1ab435d889d06da290a05ac3cd0b121ae435284850f7e0fb407f854508b210543f780ff0d721a94242854508b21ab45228277016a23945b386bb0aae17e4352874f08b60beca34861e91cb18042fc8c7307020df4340461f922e23944b589530c3e0d6c92a4a458c02182c35d86a506e60ddc17d92691487032c48b47ef8d721a94242816f008a023435686010d7617e48fa833f29860c941bd86808f7f0fb407f854508b205bc20a804500a648240c79531067e47d46568c032a7e331a2c4c3cd082a03140228b83079a11ec2ac91670b12346435c86ad0972031455981371285162623d855922ce1ae435684b90c1214fc0bf85050a31142e2ac916718b610a462e8c63082a2e7425187b10f8a1ae4352850b17da12140c493d92a62303a285d21b082a2e7406d803707da155c2ae847b026e317c1ea850b181e123cacd814f041e13340f786fd18965de410e8c668a1704dc3f88b9d01b600dc06285570aba51a40f885891896319c3908b75189e313410c827f00350ef61e68559077a142c8b38c5a8a170f3428583ed082a322c5d680db0122128c3d687b9019a1ec43e280c50d721a943f78c1d00a62acc5fd84850f7e338c1b98a0dab6232fa3f7c4a30f621f140cf93d9187605fc5fd467b80ae1ab435c86bb0d661a9493a812d090a27b493c450b879a15648b383cd0a1618242ab86bb0aba1a949818a972ede4be489d8cd119a5142e3a3850b0c121ae42ab85591916340c5fd8a970302030c97c850519a61eec33d8b4d15520d6c52247bb968e290c1ad8b0a8cf700e41f080e1009216742d191fd0292055460e8cfd1a0214ec64c450b8ab213d68b38cfa877b0f342858a5f09ea19ec1de8747830a2a5a1dec4f50cf60ec430080c50c1615643a38ce5077a1eec52b8c9105660a1453c47bb861e069460f43bd99ca2ff401c8d1107ae180406280490c16155c660822302a61eec65382af29be0a041de92b30b3a29da3ddcd11008a1ab435d85570ab21a945c882fd15722adc49f8a0d0b3e089c55e872307de48423a3c37b1a2519ee35c86a507da19ec25187b10f5a1f143dc93b70f761d1c24287bf0fde2e9c1bb837b19692e9e5fb95b119791efe07f85450d5a0d7c1b380b504ee11623a3c7bb0cf6128c3d687b9276e1ab4300874706be0d9c0d180b50ed605fc1c18c328e8f1eec3a387bf0fdf0df41b98ca28f7f32741bb8cbc8e8f11ec507867b0aae0fb425187ad0f724edc13c92130f62036c01b8049008a15743a39209235604dc0f792390f42315c0a68c208e8f01240628075041e1e8462b814d1842042c3a347bb8cf6128c3d687b9276e09e43d887c52426036c01b8049018a15642ae828104fe1eec64b820d0452083c6658c572b62347423d8c068f770ad41f68415008a182c35d85570bf215642ae86a507ae08843d087bb0f7a054c87d827327521efc60995e3182d1efe904833f19a232ea3ddc415008a1efc3f7805324ea042c3dd47ef882a01143f7847b025a49d402a8c93029e304a3dfc7bf02fe1fbe2ac855d17e22fa41068229029a2fd23dfc17f0f772fc418c8bf68cf70fb420a8049008a2ee41eb867b1746037c11087bb0f7e48243f7817f172d1fbe19f953f17491efe20a8b9902fe2e5c3dec1492dfd1eee1f68415008a2e6c3dd819f17311eee5cd80990442037c1eb80ff00920314029920902c249d4081810b172e1e9c0a98ba522a608bc5d08b9f04fe070c066941d0fde1efa33dc41507062eea27ac3f109ea036c06f8baf082a1c845d144f58aae0fc430585f90aba13d43d887bd09462ebc20a8721174619ec0668273174e5dbc89a8b9e8cf709e413f92d1174113d63e284f50016024404c8baf082a2e6c0bf8123172d13d6643867b009203343df87bb0fea484c0578baf082a2e8c61b86770cb20b0427a8213174130de3e2855707e215642ef92c1041e08c45d28b9f007656c462b8b9708f62ec25d7cbaf0c121aec2ab855d0d4a4c0c97c81852ede30da643c55707e2182435d855d0d4a1c8454b930325f206149c48c3785fe334466a467b84f24b4433d8c9104fe0a14653837719c919ee13c92d107e21054390867b006e2e8413f8ba28e43155c2ac8c368cf719ec13c92d10f8a01246438281191a0dcc644821f18ae324c23d95b117e119ee3e2804904fe0a14390867b194633641b98c9c99b3)) (q (ReplayFast.packedGroup 6 0x2f645ed8bc7172a2f045ea83e302b2149c10e80e30a17123c2584129816a0f34a588a1113e6277c52283bd14ee04a45ec8bc712a61efa094c0b5079a01142fc855d0ab604a40ac8bff0296308408580532d8200ca094ca77016a06c42858551079a27cc4ef8a45077a04a4508861f14f20874110837f18dd29e61e689f313be29e402480b52962488253cc03b04ea1d1c0c18c3094ef02d4522812917c606640ce8c29061633aa285c0b5148a0ef41e689f313be2844a58850b14ee2f8c68e8c81196201240ac803b0432488253bc6010bf2142c34183cd016a52c49e481228f7f056401d87be8a1704a405a94b10c0217e41bf850a94bf013c0268c8e948b18242fc93b30841142e9368ae10cfe2db469b4129879a27cc4ef81290a1527ce03a812293bf18242ab855d260607b2285c0b5077a227450894b1079a142c5f18bcd178e088c01d922112a7011c091450b816a142c44ec15902ae330a285cbab016a0ef450886090bf2187cb9e850a8f7f08749104747807600dc5cf461f832a02d22a4c20f235648e2285c049188a30d42a48c31044600ec8b643bd81d653c213ac03900762fba094c3cd00a2048e02286b90bf21a9424296c1025a466a05ac3cd0a16048c09480b507020144078861f0e8e059c0c282750bf21a9435686090aae1574391895303e20e0c8d3837b038217e4352874f030a059c022805124fe03c43568601077a023444e820f0ee21efc3ca4275808a182430585f904e609d411691a70119254e35c931e913b5c7c22c47479756187e078847b0c3e034a33dcc2907ae307230fc09b013e063a2a4cc3f188a1bfc61a41f98ab2536444e8b690b5e2bc205ac1290246142c05a83cd03f21ae435285490a8e12122a4c1f917c615245ed860b0aae17e42ae86a507060e048b88bcf0e9e2f2c88481f1178e095c51985d7944e141c5144549808a15642ae855b23ba214c02a805717922f542be838122e225620fcc0450bf21a943a3817f23ba06141f685490e9e2acc33d861e8253048c285812903f21d1c5598677286507e61e680b50a1604a45d583f103f22f2c1388bcd08f654fc5df41298a160f341f881f902461804304860b0bf2014407885d712a605bc21091cf013608ac09480d092a7048c1de85d7824603c428583cd07e215240b4c67708b104a61bd82aa8247142c05a83cd0d721a945e28123025209c40b48a45090909c638b89e483f3155c2ac8b8482d30f3428580b5178a04a409183f10d721a940b492f52ef105a66298bed02a6156c02880450c1217e42ae82311896108404d803302060484a8787c88253156c0918051008a18242fc855d08f6317c0b48c5d08420f7c077809b0066042c094812f181e473ca57814f041e08ac11a8c4b189a313c01d81c301da50a20b4c557024611ec62f83f10ab2105433b916722721c845ce85df18b6314c6278953041e013c1ea815b14f1048e028812307da03d40b481f92d5e11ec62f855922ce05a468b874918ce1ab43528c530e461bfc09b8af283f3048c0b4867d07da03d435c86a5090a150c22c4169882a277c62586b90d4a175c0b48a5f090905a620a8b9d189e03944ef85d718ce15648b383ed01ea312c10e804508f6435453b8c2f18a6024c0b480af22a61ec462687490fe2070c0fc82792535048e63389df1896087401d8051008a31741f0812308f6317c1388c4f23f203b44f9959b181e042c8cd85f92d8127ce076847b18be20f46308525089109c60918c5d00a201142ae855b04e2039c5ce809b0066042c1bf88a884e3277c6258d17189a070c079812308f6317c86a8c6718ba0f8410e803b00a201142ae855b04e22e7404d80330216303c0a7942884e331340268c2f18ce31741f08c4b043a00ec0498271276a1e82138c47b18be056c1bf8c528247319c62e83e117da048c5ce80e704e227cc0a9815518a65c2462f49f393be312c68b8c4d03860134633821d00761e8490989f32ae230ba4f9cd17189a03cc04f942884e331740918b9d01ce2fb463383e113be312c10e8051008a180430585f923f21a0c2eb8271120a06248888c0f02923d72091cbed00a201142ae855b013600cc08189f3028e054c0a4815518a6303c62f83ef2e121c6462791f90246148c27684a118c527ce028855b0aba011404d803318ba319c4ef8c4b043a27cc0768c4f1896345c62681c30206026c0778bed282e1f0409049f398ce277c625821d18ba0f844f980510ab61574022809b0066040c3d38bec93e71ae4352804f0096316c60783e513da12124efcc6700a2011430086090aae17e42ac855d0ab62a5c62e83e11572314c1118b4717da2e4401c8153189e47e4341842101da03bc04d803302062d8c62f8b0b0dfa1e9c4f98b6913bd2c2e1f78c5d189e03b48fc8c6707c201142ac8b0b09aa13a48b9808d18b6089402787490b7d2d8e6298c670d5a1a9425f86ff0e462c2a5a3cab918a6319c54b86ad0aae1574352847b21aa317c39186ff16164e240c64b0b8c0217e48fc868315f12ae66338a970aae157411781ed0c124c0a55bc051008a18242fc83ef02e24c442104a9780a2011435c83ed01ea2a5c11794bf011a05c4b6b4a97882a2e7454b8251088e313c12d8c54952f314c111855922ce316c1eb804f082a2e7453b847b17da2e440a98c4f14f303947ae4a77882a) (q (ReplayFast.packedGroup 6 0xef664583cc85ff17e4304827508422274ac783cd019e0fbc2fc847b0c1209d42108721113a345cb848b91247215648b38a5f102e148c08083bd016a05441e680cf07de17e4304827508421c8469b8bbb188e341407182fe913b22bc44e8a4494f3038ca998a77a6fa55c2522c3cd019e11ec13a9659016922be29185f9079a033c3048275084204041f783bd1a65227640b83cd019e0fbc2fc860904ea10843908101016a0114a559531113a2e545f18bd517820f5ca0a8223042e2f34aab8bc8913b205c05a80dd02a200e41e680cf07de17e4304827508421c842ac855d033206745cc867b1852306425182952426303460948178a4617e41e680cf08f6182413a842102020fbc60483bd8cfa116217fc3d70bb109d607c855d0aae4e241e68415019e0fbc23d80b5008a1aec35282ff102e09d4b8491f7077a014c02b889d115e291460e8bc1085224fa522c0b502a227ce41093d8915f22bc05a489d80ae01540238053016a0ef4504889d115f2f5c0cc8c1e913b02d429483d318fa308c64a82110f7909d605a881702a20f34067847b0aba155c9c48275024a1f1c3e4880b113a22bc4f9852918fa3314691821b295633fc0278a0f87a647324f9c0b5102e05442ae855727120f3409287c910161054660950518f1277e1eb91cc915f0f3420a88af0169254e14d94ca913b0f3440b80b502a204943e4880b082a2274457c06501d60cbc660489d902e02d4428c151106f0494410c7c32a9d205e1e680cf08f615742ab938904ea03e420a83ef016a01146008bfd0a5203ac40b805302ca27b48fb808d17f62fd4107804f07a6208240bc3cd019e11ec5f488a9016a0f34067847b2e1206645df47b58aae1574a6493892471132630585570bf215742648c6e8e8f03cc66647138e261e8230fca5f061e52e22ecc1070f4d0ca622992928453180430585590aba08a410691530612040497842c380a62dda091c3df088647fc26540cf816a0f3402286b90aae156435280cf07e2121498f8133295e0b0c20a8183017e27cc09197790bbe45140298051008e015437e865913be0ef41948d0918f633f45ec8c9307a600ec2149394865322bc61e8193183d0b0e06786b9079a4c7c352848507e202d430485f908421c8419482c3195232ac0ac8527079a0fc42fc85570c1210842ac85d9258220dc227894c8bb30f341f885f90ab618242108721016a284409680450aba53cc019808f29e90b0e19480b5019e0f341f885f90ab61824210872114221ae498f94af0d4a12140968133008a15742ec861f00a600cc04780af0f621ed490988070fea1f6c41b889d295e0b0c3a388170cee0964641483787e2155c2ac92c12252279240bd57d0e8f155c2ac85db0dfa06c40db833529690b0e2ab855918f6096440b8cc305860cd432c86fd0bb5187e1e68045019e0fc435c86a5090a04cc98f94af0bf2182421085d9065202d43908a110e8e1564a5989df22e6187c6108c7b04b202cc3da87f5102e330c16182bf0cb206640c9827925262f649638c3e902f156489c8d1e8bb31c842ab8559041e176410c82130bbe31c4b318c6c8c3f52e440b825918fa304463b85270c3d205ea5c8f5d01660f549098cff0fb6149c0db4329816a033c2fc860908421ae498f8bb11766149c194461f87aa142a194c3cd07e21c845d194af173e08643a383288a9306dcaba82be865302d40ac83cd07e21c84508855922ce2eb4027812987aa4882067c0b5079a011435c86a502520fb420a84850266187c02980cf0652036407480e3011a2e545d18233249e4a6a194c3cd008a04a420a86b90d4a1214096861f0ab615740298033011e02d42ac832900d2056444e8bb1299e0c3c8b380af18f6324c9c987b1038658da194c3cd008a04a420a86b90d4a1214099812d0c3e033c2ad855d00a600cc04780b50a920ca486a8be317b22f6c5ca830d07c6149c057848d10a2132a194c3cd008a014c1f686b90d4a121420a86ad0c02182c35d927501ea023494d8329064608cc155454980a60f341f6812d082a0114300860b06160c642a49275061a205c94d4549a1aa2f8c5ec8b95179a53341f180370dfe20da067c3cd02520fb435c86a5090a04b42ad855d008a187c02980330aae04cc98f8415016a1564a3481f1061a1234067854922ce283a2a4c74701ba01244a984a30f621e940ac889d0616067467340cf80a6180410792390a92023418c8101019d254e3a38bb917622ecc5cf81590a4e291230fc3cd02521ae43528485025a04cc98f8557082a182c2ae861f12a64eb40f84953816a03742ac83cd07da52cc8b98a0f13be52e420a874712a62ee45d88bb317322eb45cf8527091e291610e84b092a70f3420a8747016a03742ad83ed008a18042ae84a30f621e9410792390a920154019808d0202033c0cc85d90612305a30fc559079a04a41f694b322e61ae43528485025a04cc98f8415016a155c2ae895321aa187ca3481f092a702d41e6841507da1ae435284850ab252cc8b98a0f148a01142ab89530c3e494c93a4953816a038c01b8559079a0fb4a5991732972156c20a80450aba014407a8033011a023c1078952948b2e545cc90d50f7d284607480e31745254e4ef8952941f283c67e83e31a05277e0ac814b1841254e3d09213015e2e643dfc1931735187e3a394b917c6) (ReplayFast.packedGroup 6 0x155c9c48bc7007e03640298165011a089c5e4857d00ca209cb20406583860194a85427180aa07e68fb88a8819f15642ad952a816b0fd4390406994224ecc5b84005879a02d40fc80051422105413a4005816a0014034815103f2033c13882ff14860ef217fc20f0442087426440cf800a01a406780b505fe29e45da94ab17590bfe05a80050bf218242108a4503320f3406783ef05fe34044f68c2485ff52ac60e9531187509c605a80cf000a0bfc2fc8609084201a40a88039009e0ec43d083d704e229e41de87b10f8a4f642238329188a34b4a98867a888f34cc6159531188d0ef605a80cf00d217e4304842104e229e40fc85570aba128c9a58251113a0ca4bb792d48653155c2ac832884e3155c2ac8bbb06522ee2002c0050a4602d4034815103f20f3406783ef082a09c40b289ed17f228241de804f05fe54cc40287c708a214a46538d0d1a26128422384ed19821bf410f833688a30f340678069016a10541388bf9077a54cc3e3800507de27b4504804f02ca014c0a88039008a342c1e98195239a2f6c107931084e30f3420a8005016a01a40a8803903f2033c22887c709ea342c6558c230096348c69494ab14120f4c8e68221043e349c1388cc489eb0f3420a84510f92202c3e38005016a01a40a881f9019e14a46538c1f1a1a344c02594ab1412111c8a88cc0888f02d4034815100720f341388d11088e277a228c00500d202d4228852927b2307a228c06927b2308a17fc3cd00d202d43e19533000a0bf49ec82ff082a0ef45fc8c1f0a52308a1dec005016a30f42948c4085ff033c5cd8b992a622ed2002c0b5079a001420a81f9142201a40a882ff2a9d0ca633b8bd285ff02d4034815129a10bf690987c3234a02ba002c1f90c1217e4210827505fa00141948d1119620bfc10f8cca865300140fc83bd0652088c1108c9c877b0f342ac83e107ae13d2194c27500d254bc05a40058bf20bf413a860908420ca4223800505ff0ef402783d305fd111e0fc80cf079a180430585590aba083ca648ab72c1e083217fc0b500d205442ec87bd188a2fe4614400586520bfc1e9804f019e05c42fc81f905fa09d41e68609084202d4034815107de011405f91530f6a17643de800518662fe460a42ff86520bfc06781710c0217e40fc82fd0d0609d41e68609084202d4034815107de01142ac83bd017e454c91f94c7000a13448b98ca4877b033c68194ab1a59001601c83e10cb6112441e87c500090ca617f80cf02e218042fc81f905fa1a0c1e6860908420fbc0228559194e344411080bf22a63244026832907ae33ec8b984d1247d0ca605a82750bf21824210806902a217643de8c3d17f2307a17fc0cf0e32344c2ac83cd019e13548b985f90e32138c0b8860103f20bf4341860908420fbc02288e516e602fc8a9853485fb033c1e682fd0e36279217ec275079a033c1f785570ab20bfc2ed85df09aa083c8b982fd016a01a40a881b72a5e1f6c1e987c306510bf60348cc119ae0bf217fc275016a01a40a8803903f20f3406783ef0c02155c2fc85590d0a1c542f0820f0456459c52f82ff0f8a1e9419483d32b623302194ca0d00d10bfe3ee82fd84ea02d40348151036d09d60fc80b501d603a4653418981d206da034c3cd0ab2459c1e680cf08f602d40fc8bf301d22fec0c48bfd07a630042948275089220c43f088410fea17e43048421036e01a40a582c117d209e45fc8beb032a532c5df427583f20f34067847b17e6155c2ac86590cb630245e98c06831302d40fc83cd019e11ec5f980e90aae157420a8b970312301c6398bf502ae09d40db87db242602cc12882592ede2fba13ac3cd019e11ec19483ef0a4605a46044189879a033c23d8415172e00dc05a804f03f22fcc07483ef008a1804305855904420f5c13a8bf502e208a40c48bf101ea11442be82ad177e128c13f87b1151606cc3d2427583f20f34067847b17e6088420a8b97006e02d407481572a861ec42519571177e563c5f5418987ae07e41e680cf08f62fcc1108415172e02d402780e9036201140b88275177e0144455822f17de09647ae8189029644445f44275879a033c23d83ef02e201148a98bf10afa2e5c0fc8bf30c02182c2ac80c5094609fc15687b1124a1fc4046941d045e070c5f741f9879a033c23d83ef008a18242fc82750842040439081f9180e0ef45fd82fd0446085c5fa955717e10bf605a81f9079a033c23d82fd17ea055c13a8b9701c600dc1f785f90c1210843908c0705fe013cb6e42fd816a09d41e680cf08f607e45cb80e3006e0fbc2fc860908421c846038101008a5c248fb8bbf00a6011c02b84a317d22fec3d8814b27d907e617f83cd019e0fbc2fc847b0c1209d42108721016a1aec2ac86a5088e038c06e8bb9172a459c68b9709175a2e845c882fd0afa2b7422784e303f1111e22388170169111e1e682750ab222bc2238a9722ce2eb254bc8af088e02d42fc860904ea108453c84a3148b033c1e68559148a459cac78c3a948b2f54a558bde915f0f3406783ef0bf2182413a84210e4202d45dc8a7909462276622958f17c5111e02780b502a200e41eb94d70bf20f34067860904ea108408083ef008a088c10e8217088e2e94aab8ba0888f0f3406783ef0bf2182413a84210e4202d4251934b04a2111c91c8d17178d205e0a882ff2af5)))) (q (q (ReplayFast.packedGroup 6 0x479c4bd40458e6e1e3c022448793ba1b2c2ef4451a24643e49ce407b8a6e1072022c62709d5010646388672dc500d631d865e803b210401a9241003900d600e86cd008a01042b2922d003a00d436685350c32011400e8041090e00d403d92450dde0d0c40c84510e86252c28389448acb00d400e80450082121c922861d00f64944228c451241e239a03dc07b117222c443390f923c215942b9863b2d425cec477835f048a46222b9c01d0b8e59fc481456580f623fc4d492432d4227c201ac01d008a0104243807b0aca00d48f089a92516264a01ac045003a010424385650c421b34922807b0086231c461885710ce1e6c4a089570dca190401a894f0aee15cc2bc859b12b617dc2ff85810cbe07d415a8369055500d6310801d248a1b1c01a45658c420074922807b0b8e507c9f5859b1142231c461879b12b6253c31d86c70aca4942450c95b2d42250229ac01d0086011429a85730af218bc481486d80961ef2420cb2f00391c8631d861928f914d642088f8854f010401f8534806b1cfc1ad893a803b1c84020803f0086011403e807f003a1c3443689e2803b1c844508041007e00d400e8043008a01f403f870d0906107492582a7086a150c29b85e513ba0f146c7974d21da3a4485e90cd02a2038c2dd953691431c84020803f0086011403e807f0abe21b6241841d2496150c29b85e5232e43b2393c04b25551c8603d875100f200fc021804500fe1c3450688a10f2a0b3432792430c4e1c84393859b0d0622bc4e589e910da26e42029500915f166c92180430e1a01ec2cf88af0bb223944c988ff0c8a39ac482c35b155123962cd93ea915f4fac4fc48a19142166c3f38627244521b603d898f245618644364721941a2814021870d13c618745708079007e011403f899924561c844df48a180f62834021870d00fa01fc3f3864f24861c9c57089e3140a266430e922b137e2394bbc8d368e4f1c9c4ec86db12951c9e021870d141a011439385d90d861b7402088a10e0212fc24148a18d86228c450879b21f21cf428389d92d521a948a58773130d1c9e36e8041008a274c4f4899d0d8a1dcc46288650e0247c44b384bf13621b6c39347e780fe01e433dc03f008a19ea03dc7e7115e27944f68a011416010c386807d00fe17945048041007e011403d8483083a150c29b90ec80f701ec020804500fe2412506c07b008200fc022807f0da61d342418489083a118c2a184ec941301ec03c8043008a01f403f859b0b5e15dc8fd49e58fce27944f6c6db12d9279645789d980f60104022807f09061224925944e920b120ca27848891f7010c02286d70c4615e2472d6a9229522be3f3924512d922a612d8fd4913b130c370870490db1764420d24313b920f630c87428fcf1f9c0228079007e01fcb9a97330cf5205e8f585f326911fd60cf8eb08fdb1af424447e7808201143f0c6a10d5e12223dfcf171ba23a9a390c4052a02107233dc4590839177e31696508bb3187431088f88b1b1b0ca3d45358382064227ac05f111d136637d86db05c65872228c2c52c050a9e020804509a2120a150c6db05c659a2135c4a3085248520ebc0e504b2075c3f687e710521ec4b20800f0159000e0268049281a3afc6db82a100060a9c6a684510c4e18b48ad805d1d6e3c3c2648ecd04b2241447d826b0ac23c042098ef4899303ccb3944518c6a0a82153c0030092532c6db405d84560fac2c585de80073b8c0268ebf009236dc14b8ecd00060a840268ebf04a2095c75b862d22b5000e0248db7009a3afc14b8ecd04f2000c02e87fb27663532150c0491b6e013475f940d184e3094228808509920a8415386132a324fac93744c9809236dc2288083010a013475f940d184e1324024930b1b6d1326436820d22ba028e05180d688a301246db804d1d7e50346138451099109ae135865b1d991326068802b00520284051915d2c620f1a228c0491b6e013475f8c27184a5644069426b809a3afc0248db7184a309ca0684510cb2013475f80491b6e0a5c11380f305b609ac6a680491b6e0944001805900ba4f140268ebf281a001c6138c2508a2094413481d51d6d114614b94fd0b1a22d2223c27f057d0f3632d83e125650ef6113837706410ca623a847d0d7d0476175811c852b0dac47442718dfe12aa067c005073618242fc841b00ca09c417f81850652060c14a855d0aae4e24002839b030a02d426c85591a2e09d4067874902562b9a194c27105fe01940c28c4f01be2f14096827485ff00141cd8c74852b2a746174275807e15742ad919284e300141cd80698c1217e4211406581c6037403294d5172a01a45cc958f0f7d01a6071806500d2535405a8bb901ba2e5468b8ba1019e2eb42be827500a244441384275800a155c2ac804313b215845cf427181c601945cd806501c601a406e8b9529aa09c40cb8ba884e30a6c94d406580ca07e6002839b171d01962ae806901ba15649d98065052a2f440fc8bf9032e2f0a0fccbd103362f02032c0dd276601940678bd5000a01a405a8be30aba155c9c48bc70ac22f242be81f906fe2f920fccbd917c61ab42ab85590d4a1c8c5e686ff16f5019606e93b3019e2f540028069016a2f8c2ae855727122f1c2b0803f01b215641f9806504e22f242be89db03f101961f9800501ba4ecc0678bd5072201a405a8be30aba) (ReplayFast.packedGroup 6 0x84400d445f8de623a2200c45f080126a637a9014933b18ecb9647bd86da1ef2236c2eb08d90cee36d833a93331b6ca9c49838db6512a4bdc6db28bd256e231895a8007012c001462b8a2a18aa4bcc6db27ad25b636d92c892cf0db4b40495f8c5a45ea48ac6052d61244e37c95cc91fb0d9c8d948eb8e5a58d2441c6dd2b7921d637c91d4903700f4a9b47bd848a220a3aac0eb141d1b467e490b5033a391205dc01d075e11a425d91a10176108a2cbcf0d1c8206647e2450dad4621d4a26443d88c6135433d4437886e26643684437886e1b44202843d237627ba21ec43d086e43f450a86d100aa0144202931327c2244c0ba898323d20d7c1b09697127110f621b89d721fa2684368805100a6280c3ca843b1c6e3c0c064819f080a3d0c8dd899d12cd10de2cb897b12be1b4402b8055004601d4286843d087610dc20290fd27c223f440d88eb0eaa14944b684291f5e3d5c98981ed1e9e0844368840527c2015c023805113321ef43ca8d950c4e24524b6c17500a2375c22d8365264a46d23aac0510ea923ae2cb897b0a1a1b444af843b21fa10149f088fd103610dc21e8529036606640cd91b511861e6c47586272c9601540288deb008e008c03a931303da378c01d8211239a1f1c0c193d91b3923ae4ff930d13c1206e40d852911d523f60ba81812626592c31389ff13c225f44b6890691d7015c02880531b4e10a4754481b80ae0144029978b1df11d563aa8dd88a1b257c4bd850d10361b4420293e1262605d487e80c900a64c1c4cc851f133a189cb25841b03020e6c4d888eb13d623f48ab897891d7001439a89a911d625aa4d8c19d034a3aaa4d4c61d0d8e015c02a91b5118e21ec2b1859b0b2226a48f4845b288a24f24d4c9090b3e24024cec05700aa011c029807500ee17943ca90df21863c0c80683d7042e1ef240dc6d1080a4f8487e80531036592c31389670f2a2666232929f12b6147a4b3cf031d1206640bf8fb89037015c02880530306060472781991b2914364bd89670b2e257c36880511c6638dc28f846b21fa442c4ad87950c4e592c0c18d9b02ea01440298db100aa37a4277802300ea4c4c0c093d903da37543e387cb1bc2149c0cd87e9103638bc9c5850d03b247a422d4993820a263e0a49420888f084c95d8446930f1a8435384b892cf0144029896692f7257c368899112f643f44cf497ba21a05d4989897111da25b61b291e892cf3bfc718875580ae3ea402b805100a6259c21490cb0eaa3be24b3c05700a2014c77f90db0eab06941bd875492bf1b4420291ba8b2f1b4498385970a3d256e02b805309aa1bb425c494b82b2055c382459788d6015c029859712531bec25c49158306592a2cbc07300ea01c403b84052376481425f84d50b2e2b849c689d08b2f1014886930700e601c403a80770c4e592c20d83af08f24814061817511ee165c87d836523d227523c2c48f19411b4628e891512521b444c687851276252c02b80530332253e77d84291e01252e010801f00a2014c6db819302fa370a4a2c19d033636da3c2c05700aa01441c1837b21360aa41b389208da31b4402a8053128a01440298989133e141c71f8f0b033206947e0837b21611b463c487851296253c368899b0dba265c03a807713221794a1b85af21d1255e02a805100a60da4190837f0551253e1b289709297015402989459216251449d837b07020c824a2c05100a614a44a0ce3303323c0249dc05700a23ed46ed84291f5524c62928fb4925314744eb89c91342242c28390fd1429245628e805700a224543a590eb1312141c3a6899e922b147402b80510e962632485c05700a21e0a481c23f06b65dcc39f48ff862a1afa47dc1632a0e4f2a475c2e311d523e62e5917691eb096c66e48f3803a449a050d27101aa034c22c80a10c9e5542477c01d2ad923ae37d936a8e2700dc38948e782a60cba472c21904fa006a1cfc39107a20e7a470c3d9007a03ac0ab87a0915f1e943d884a291431bbc391488188c61bb490e48418df614742594819810a020c2f147e78afe2204216478786424d5c1924755a132386c21490a28cf71b34242463384be4f1a2efc3ed09051766140827f200516066fc8deb04fa386a2b2c6ed0d9a1e1a17cc6db05f114d61ed839c89ef205445f885f117a13dc2f4874285f709b413981c903dd0a9e00e80531a290a8600e81370db60beca2586bd23b10076150801c80ff391c03ed0b7050a404a03cc0cb06c2387a022c5f724b1007600e807900fe0a9c33d4043833a0694750401d803a59bc4b6403f8dea0dac3b5401d808a18cc29a8565054200744ad82b711c100762b280450542160403c801d00fa0b6c01f804312be23843c285739fb215cc6ba4581808a1bf4506457384be40c2022c0450b01159602285810ae6159401f87890bb2177c12c8d848bbf15942b987890bb2010c7f145d9807e010c9434573ab5a15ca2c0c2a112cd15ce29a80450aca0d9c11e8647236e231c3fc932b1339159602295ad007e010c448890a8a6b007402290fd1261011615380450cb21f9a275c6dd0e09011602285350aca23ac47d924b2e0e17642754565807e010cb0393868a6b0a844ad44eb91e648ac47a404585420112243c35b0ea901160228487003a24548f3893a890f1b0c4af4045808a1b1c24388fb129d0116022801d1252)) (q (ReplayFast.packedGroup 6 0x39540d08e8098430f8ca704c1f8cb21162388c711028930760cd8d9698330e141c7836d0f2930560a994250249304e730886d1d652f663178a1d8d964472398d223059a017a355c1931885180e1f484a502ca13b2041c08318ca343c2948d2481a3056c40d40838106343c68d85251a49020e69a8bd91a1e148c1c1873127ea1c54697816f0c1e180c2fd8caf0d06196c1bd8ce91826287404180d103fe0aaa068c73315360d945374083810633a435b86ab04f20a045f080d1004e58fa609c60f0c06116c93483611259287666d8ce9195e183c30185fb2a4202345db827301e2096c5f082af05022872398c7330c0617ec39884e707ee3b1c3ca4bd999b62f6460a85fb0e6a044caee817c97b31ccc39885231a6a2f641c1838118261e5437e8caf1992310c602821f11d2054cac34c138d6e2f6469a85230d56304c1c18c1907020dec30185fb0d06307407b8bbb064530765db8caf1992310c6028ce904b6054c1a74bd99a6a305468781b10a462f641c18c1318320e0435b86ab06461ccc30185fb0d461cc460e86830f2a13544504c1d837a2eea60cc7330d56180c2fd86a30e6230643418795070213743914c198d6a1aac1fb83eb0965305669a837b07021adc355832498271ad4355816102de12da606c7330e6a146a603c3d907220e825eccc0d17b2301c631831d062a0ca2608c10b02be12340a24c0d980e31925eccc0717b23f02603cc0706f6439c29290ea980f0c54085815f22c606141bd8c071a660ca2603c4350bf6485a601c04d0092372a600cc01180608841098ffa980730047f882172039300610a8223043e3fda5ffcffd0426407a27ec61309fa4b625fed3f7073d20060b2813e86bb088cb1e434fa77e0d3c3e4880106b92fee7c98e1903323baa5fcc6f709712fde74b8f17033237025facbf50346065c0d08da697eb1efc0ca81931b5d23fe24d88fe8feb2fcc3fa81931b6d2fce78d87f51bb5075e6e68dc91bba372c0eb8dd297e3054c3d34bef9bfa10a481c4bed8436087c7ec45738ae627e694389f897d70e94019423d8c4208f439483fd0c922fac2fa885d117249cc347933897d71a64346917897d30374704435186b608fc310977f06a12f960b680ff11dd2f7e12285570c5e184a243c23f090d2f6e1fe863d13b12f662928fba97af18849b348ab80a222aa5eac1c903d52f4e35486bd09012f4604f80a5055d2f3e01c94d2979b03c4aed83c482d30fd40b44bcb838e0a6402a856f22b6282cb634bc9a86251fa3fac1950fe92f1e04396ac978b37547ac827f1ed12f0e079808c8e1313a43848144978318ecb674bbf80a601541904bbb80aa08ac0464bb1839607c2500ca01176122a6454825704be35ca454c8a91ad12ee612f856114552ed6042808b05b52ece7958f430cb63d1a5d8cfdf04b235f25d7c2591afd2eb601e803b006e358a5d5d49f03e60b241554ba99d3606646e14ba786ce298239cc36114d913c62f4868f0e7213c25d2c365220d28ae9aa8a2a90df0d940bb886e88171024205803285cb0b940f64ba3843e4882459c53111661d0a5d0c6bf09020e6c00247fda8c221723f8ca2706b62a8a15fc0b7031d07deaf58484801b09f407182130ff60afc00687fd0fe207da5cfc10529b92d3601b80e523992cde2ab86cb0d7d29662e38757236e217c9b946c984465d3a318c62f2b310f3611083cc8b8f23243ab88c90b8e46da2e1c6eb0b861b2c38f45c78dca23249bd973b169a171c57c8523235e1d4452c86450dd615645a78b370e621b24318846328121afa5a6c8c91176141c9b745c7919246d45d095ad119246bc5a685c7173d2e86ad688c926f62e848db864516a52e86464937b1176141c5d043538d3a0d4a5d0d1b50eae46dc34585e70e7a2d4a5cfca7d236d0a563c08294973b0f7c5cdc15b2a21172e112962e8407080c2e5922e9733013400b801a972f0adcaf44b958186581c98146d5837a06e436a42618c3609825c8cfef1fd215f47e64b8583be02ec2404b83915a467c9454b7781f20b6a5bac4652de92dce3c884e324312dc638d838e92ab4d544aa4261806e00ec13048e5807601348e288e496db0394109922519b920d69c587e90f8e4f62114c6e70772190c1fe845d106a10b200ec01d04510b0e00e82c29157007445546d5803a1b5209fc01d027d1dd600e877496d30074b8a4b67803a5b5a5b1c01d22312d1e00e95e496170074b5e4ab9803a585a55bc01d2b8511be00e846e88e3007423846d9803a1b62559c01d2261140e00e850288af007422b4a97803a47ba545c01d23ed29e600e8e5a90a700744294a5f803a4492522c01d2891290e00e91d8942300749504a0f803a491a506c01d23e9282e00e91a08977007425d4a09803a466a502c01d22a5280e00e914480670074019408d803a0232285c14f0a15280612d82571ac927e66c282591fc527c6399966a8bdf17ac2f7918b0e7927be8c5977493db1954328820c93d34d64bbb49e5803a0fcc88749e3a52206940ce8eb48eab013c3aa49038c42240a17ec0e305f927760278c568fe708543f949d98e5246a21acc6e506b11f5e1b087d693af1b14a3649d38dae5c124e5c72d2e8d0a5637982948e8b18843a249bf8c0a5dc24dcc55d26c51a5632386948fc708443f148858c862212474c10729b9132614b84c88037) (q (ReplayFast.packedGroup 6 0x52fc36b82a30cc62504231830513e10a8e36b94a71806595a0dfc77d0f0208ac3f6817118ea1964637837f0eba0a4439980bf01721c349f38bf700aa28141e78305037e11f423a812d198906fe3b282a327662e2460e81bf186216c40828cde971337745c48eb28547594c64b93b32ca616cc3b282a317d230740df81b30cb6329a151c2a3182630925fbc6590fda1e0411582910eca31bc65d837f0ec21d7415594cb17ee060c3df4c7587d24a525fbc41906552fd60cd8e1e971306947cc4b7b855e46aa4a0c17127de198c24e85988b6330c44a045a78b6216e42d38b7a928336e4715898f1c491fb611587650fda1d74148818308320c9241bd4cb0f7d1fb69d987ec8ed3141c3b447ed84561d943dfcbf70f7d08ae3c082910cb231ec0c187e104560dd463795ed0ee108ae1488c7b03061f843c0865904560e143b880f90bee1814872841a88331aa43f6422b852231ec0c187e1262a02743998763197a1224352822b082e030c9838c93049d08ae32c87812d561df41bc8b89106e31ec0c18291197a122436b80c3013a4c1c0be81030cb21e04b55877d06f22e249cc955d128231d4621865b043e31fc1fb85e504562fd420c84410a521e9c61c8e3e928355749cc818326aa397c7c48f6f191e334410f8439195120de4a08fb4883320dc20c8c391b3131fe61e8da118fe20da65ec46908ca59e263dccbd06ea31ea65eccbd06d60e1265ec37918f74ecc63d4cbb8bfe5d52655c6f50f0d31ee5fb8bf298df0fcc9ff4c03a93e5b9c1804bf5809632ea4d8cdb113623ba2239c0eb07c2488220cc03d01d6331a14fc04b19790a46399839b08f611cc1f78479000a030c05f80b90822106414f87650eba1d8435f95ef039e093c1488171140a0dfc15496a703150a4606180b907360014399829f0ec257bc23c84730eba1afc0e7824f0eca10642088385051e0a425f4c0e918dd0a7e1f784730efa0a7c0b8836b18f61e04276429f8f020a7a3f5c0eb17d10a7e23d829f18ea4c1c1d280b9082a0ebc23c83ef08e61df432c87eb09da021c2f2836b28164ecc60e9679020604843e187db17ea06dc63f8199033a3bba5fac0eb01ba06d464b8e348fd70e6c00287ea853f02e4399839b000a11e4239829f0eba1afc3b095ef0eca14e41d2841907de1df45fa84ed28f24b649d987be97eb073c23d8073006604640c547bf8f7e2fd46de81a51d290a7e3c083a501720e6c002847908e60a7c3f5c6f313e25e1c55c429f874a02e405f80c3075e11e41f7847308f61df49aa865909da021c039814702e217940f9829f070a57f416d42a398ae31ba14fc3791ef60e6c00287330ec61d7caf786bf039e093c14f803305461fac6018103198632ac9cc87a699c7064c0cd8f3e8a9303a42a44c7b8de6502c63d4c7582a231d266fcdb10cb636e263dd1670979310e63d8ecc9827304c7d38eab1cba310c7db4c138cb6304a62bc0ed18ad33666a481931aa6563c65a4009801233640074cdd8442086410f8ccd1fb9003e01e87a50f6202bc00792d299b31ec4a0c4c259cb23d9c7508c251ee1335e6668cca9827304c1e98fac99ab559c0194cd3976207c42ae86be999b083ca548c009997086c1118fd6998f0f649104cc594121afa661ce590cb63982660c21f18b932fe1b783208ac300ec2b083dd29450a46399861305220c823f5d2ed082a3e9c7558e5d1eee3edc7a88f5907ae4f6443687eb0f9132f6027804d1d7932ee02680491b5132d60cd81991a7a1d9469f4cb180aa089c0464cab886a3e7c1f083d325da3eb260cccab1e552e2660c94ca8d632e243589332995b37f4795819f1da132ae7b981931da106fe0df8dab18f6066c3b28df493c7278c7108f9b03323bca654c86d194601246d34ca790da328c0248db0994b039c06d8e36994700e4a6b4c9d8446308264cce9903363cf264bcb6b15c132560148c93805a05f2648cf451c8a068c85a4c7181d631c21d0c3d90741323e0a9815102923a8a00cc01902f916ce2dd85b30b522dea646cd892a4e38da5e1c0511785322e3e387b309452fde5fa8bf7033a066c6d24c89837a1162643cc8721be0f5c8614c8787c20f4c8674c83837a07048724c7d98fa3752640cf1d1bbe067c75a4c7f9c6614a471f4c7d93623e4263dc1991bf531e671b81991e0531d60ab814b1c911b4618586d098e71ccc0a28c4d0dea45a2638c0dd1c6d30ae6158e6298df4e6c9cc8df696d716945b54c35986a40ec8204c358a56149c81e4c1d986a30746c94665868a4d1a0dfc04303323b220ddc1bb037e0232331c3f709d9179e33285e70cc531b6294903e965b18643618b2c98c737f47b981991da1318630c861b121922ce28388b298bf4944363939e989f3d0c6278fb898bb054ca11833698b7093494082ac9847308c7274c5781be375262ac5e32c6602321f2c05707ca0232627c1931e05313639981450ebe50c2625c25b0165311e62385290a56438a623d0d90a4e434a61dc05518753116082813c98870f5c4364397a5da0f141cb84888a17012c2854c2f81d230ba620cf130332391a61fc3e3218d30f60cc8f0e98772a5c01981c72e0530e60cc8e50986f06646a64c35833206747264c33833636e2618c199033a3bc2617c0df1bbd30ae72981991b45277e02789de824b05440929165031130961ee886c9847) (ReplayFast.packedGroup 6 0x194439988210bca32a4316870d17aa184a1e2c3f70e6600bc79386d7078a335a61ec00d187a14ec653953106d6278a61eccdd0cb231bc65a800d10420ac466e8ca72a62196464b80c3030230f46634c97996a00346539531192e0fbc5e189e299bb32d432c8cdd0a6e529266eccb503222f0c1f7841c99b331047e54cd787ee55da669ced1033640d2663cb8d1882318c32d8c78998b0a9495b4cc381ba038c6a04cb586d632d438d800d194e54c45fad1e32ece2fd265ac00d246d31e663c8fb8994f329c29d8cb52c0a003418685d899770c343df47cd87ee178c11887cc996b329c29d818a9953101428c4c819902412a653d10d0a312a768c085b085ab2a7416a4c97abda1f843b54c938c6a09ca647c14b02ae3b62645cf131da2196c7814c819ff215f481c4c738cb642da5ccc1c3173131361a1836b17e930f61b682da98470a6c8ed4c1d971a2ecc0c98c4f1832196c7894c1397b63c7475a81a11f35300e6ba8d910cb636225fad35919552f6e5ed8f4103363a7a5edc19725b92ee65dc8e72978714ec9fa4bb99d26196c7444bad832a38823f9c27f0fe5239611892f28bb332042ec8dc703323a7a2ecc195032636ea2c0c5d90b0223948194b8da2863dca5c0c19b033a36b25beceaf034a37625bdc03924412d0e61e8e4295cf3844214907893db1c344f691ba94cb03b40a9881a93db527c4df42e585ca45624a0ca0b17d623fa172c2e505ed23961428ff490e7304c66e8fcf043a4072410c08b28091da611a8bc28bb317642c04603aa7a508223cc5fd26450e662fb969484730fa41e5420d847e531203cc1c903e100360068381001a01e40c2847b0a8e19640de8c7a81530aa415780550c22092c12688fe80f30e6426a800d0a8e05bc32c837b00f248342f2960080f300342a3839909a605bc05484d5037a0deca3c96ab07061bcc2318733041a08e403c8479031e4ecc32c81bd08b20c846118055011a083c301470b847e0d6c5ed44798cb211640b784bf26aa060423c832100aa02341078821140228cc5168a29144e1da45184479a41a107423c8cd280f30e64006816f0a8e02a426a84d306f6083411c8079031e1bcc05c832100aa0c9455c83a5083101e60de837b2d560e0c0c092a30cb2116403c42398472594a03cd47917d21bcc1e395230ec201e4a0982ae80f34d54906887311ca1c2c668843b00f11c2e7088d831cfa414c64595b08033550400c420d801a151c054839906f60832301cc151daa38040cf8f2e841b0834b6f42918dae506a106c65909a606f422c818125464f9420e846308f20a4410643998efa0e622d9cedd1c12069483344a7a3e64ecc0c74399801a151c1bd93f507de54d4054839908df061420e4399a7ea0fbc20c87e106490a8e32d908e8523594c1488239893a502a106ccab0642089c112826c82bb11d414840a98efa00340b78547015212842d99513022a541c399802f0e16594c3ae87650646009c016876105624fd40458383041a034c0ae41bf8cb25bcc2d78ae682bb1284a988053055e017c308846f0a3102a6399800d0a8e1df4301837b037e06f4253931501aa1dc430386050c0202a4a05805302de134c046865908b20e0c0ae82a30f9902a6231805308fa11ec0bf8185073202a43ba415d837e129c3b886050bee134c0b78659047211e40ae4079992e2ad45318079154908e63b886010c0a118c3999355286212244f894a104724c0c1d78bb0904339b460a9018837f4fd4a3f808b0dea1774016811513da0c8a006c00d104206fc0068733060e1bd418585dd0c0a1804194818b0226564c812967891ff00cc25d839891cb325c2d785a5168521ce570843b157906fe00681bf10431284a98860b861a062a2d9c7150cc5169eabc86d703dd0a8e38a8042837f0dac0df800d0cb21e0415184d3094e1dc42fb860502b90a8e00682a3025a577a151c781037e1f843b886050bee003432c82a309a60572182ca0f07090a8ea92818a837f00340df839b000a11e423d81650e6631cc2539479286259e214fc8212a6508ae5c08b8d16f9075e0eb82b7145616bc51841d794ca16bc53441bf8736001423c81650e661d7c47f8c4c82bb108c9ff841a801b4d5432c877d037e003460186f50f020dac0ae876104560a8a0aec22f06d60dfc11585dd281617dc30393ef04e64aa40f9404387ee4722006c1bf0efa1ccc25f8659183a14e43b2875d0ec2300c196817118ea0dfc4a0843507e613b4386846304564f9c971845927e22eb403880d901ea064408f847d025a26e41828a0b053e0cac1cc8ab9011e010c0ae800d03322fd2006cecf1dca353c75c8ef11d82097c006415d8b66325c2d381b30f4a1ec40578cd9196a206c6a54043853e3e747a481d7171209b45d68c9711ca14cc02181a510e6057430541d783ae34e2472cf7f1e9a35745dc8f8e8c171e943d880af1aae35644728d5c860b0c1435f860b16f531fe0cd81991c2d17961fb85e52aee021c63a4c258a2a05f260ec1bf045630746124c7ba1ca1072612c0450bb930761ba8c038f02300a609ccdd19ad300e32c836b12825cbc1c24bf7807200ec01b8d4297d300acafd4941837e1fb60c885b188f61072148d609062644f2115c47b032106fe3be93550cb20a443c0822b0eca1d743b087ed037e0a8e151951706020caa151c171045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c6c0194b099abe30dc69f46659c3a3bbc0cc8f96814b147c0528f890cca3ce45d7818a814b199458480a521ea2f125d7c30d03263b8a584d6610ccb2c2498f81370d7a120c0c893470cca0ea405f8db496130294687851f1b2e2b945e28f8916121b3465e810d061a5c8caf94b09978a2b845d783651611343e6cb8c95018618d40c8810d0266282c5f591ad1b560f124b6c5af12d92df66948b7d2cb515e6317857883bb0ce40ee9442994f0e143398388986b0e141c583430f292ebe5708baf15c92f165718aa506b628a25d7c6dd1a5906a681181a8949b020422c40a5a1fa0292524c267194d22a611195428ce3359c7f08baf2051029633880a50c1512ae2558e388ce302940c693b30ce121fe78d81a11d6119c60528db31751175e61a8bc50a5214946eb827f1eb512ae718852b1bb102966cb8db3014a12ac1868dae895724c4ac78d0e814b36e40c8830d1b7206446d989311a96353c6b88d97014a21fc6c585d704b619c433e837f12c221543ca83cf07ce1bf46d285271ef23ac47d58fc7091e088c25545d782ea04dc2eb8a128ce3410c2938f6e814b36cc6dc8d971ae2352c0c88d1b1a9e0de4498810d02ea32540be8a0b014a04dc3388a1327e207ac45485d78bae294451e8a4d149211741fe936909f136e66d98db89a37346c2938c649b7336844984daf822659e26c5cd5f0a4e362a6b8cd9701864ca40c88daf1b66353c1bc957f061a21fc6b88d489b5f030c0c8810d1b5e44226dac347011936ce6cb85169b631abc2404beb8c6a11e488484230492091c5f54cbd997a12126d7c24902f936ae1f68422986b30d47b68dab1ed12f165e28c350a4e402413f8e2e9b5714947b5467b88ca19ea020c0412e75366e1b28aaa9537082c1904a6f94de2a6a6cacd9b1b2a14942938f909b531b6ca2e4c47988e3edc7e185251f7935c669485271b4d359e6b38d7104be3f4a6b3c25b04ae359a6d3c19b033a36ca6d2cfbb03363c1264ec15b1939368620a8d9d8306120a68bc6211a2d366e6ca90a10a523e4a6ccc341067e02326cbc51f260d2e9e1b28ba69b2b42ac851852b1f29364e1e995109ae71b74a2087029ac71b1438149319262358a6a6cd4d1ae5352e6a5908c90ff3e5c85685272161096612c8f4a908f211c43f4d4f9a9e43aa6c8c24b2e6d35fe889879b06a135ce8428f870a5641fa6b1cd631f8135a6229844d011907260e4822d267d35366a685270a5241f26b2c2470065358e86b852b21c1357623285018a3e14026acd0af0a4e3e6a423c8471f7e14947dc4d578d9a4c6a498cd5712623eea6abc5270a5243426a9c3fd10b25b326a7cfc90a4e439a6a6cf850a4a3e0a6a5cf890a4e421a6a4cddb034a3ac2338c6690ce1350e29490b098ef17f430286848ac300142b0881b18ed29be1b28a6e9a7b18b4aec4d39884219a43094d37800a0e6c0618068814303d405046718ce2184a66acc9517d2044c66a4d2f8c4e5b045214b09964a28dcb468b089a5b1d5c46191130f362a945718351145134a6694819b0332386a694ceed033a36d2693cdbb04fe3b0a692c20f0f0d348e07480e31ae5347e1fb83f30d0d1ba61f786e89a3b00141ee83d11a05346600c8ba889e31d0c27887409a2f18745154a6f86ce29ba54dcb3306c22a6a149d26b05250a7614e91da9a2b065c85a4d13a1d643742948fc89a2318648ca883c9a1f3f0478581991c7d343632c88549a17497c13e82811bdd34266848d0b0342068c6dd4d0b9b8e069474f4d099c423bcc0cf8f4098030e441e883be97e719649f84ba98fea2ea45f9421d843a088c60083011f9d28fe15b8a3e9a0b1b5c2ed4d01ae223f2267fcab9064927be31d89ee84d70f4c1354cfdabe63e223fac1750fe91cb6396964898bf187462f486f8a0e21ba5cbc61b172d33ee30c96e891cf086c4734cf987a2503a1dec33f0779160e373858293a71cd44e94c4582923112665c21f1995315e0748c56968f100cae346318baa18c2223c04d088d29e63178a7894871af452147e78c861f9a389c0e30e2509ae073826a879b03b41e644718e6a11c237bc6f7168d33de554859d165531ce7af8ec3033237ba619cc7321512e265c48c31186533d6403833499e73d840a98e588c1b17ec3064cf18d865dd2666cc6b185a06645f34873999a21ca53bc0e714ed33ae86e93f32091122602b803309760e4c2444ce98dae50ea673d18f19cb464401a4cdf82ae052c76b4cdd8bee17fc1554291a93e4bcc19141e583ca0a4266bc0eb01ba38ca663c0e901ba37ea65ad02d2126196c8404ca981ba038c69d4ca7845a0b92205c40b2ad518c60f28630992f50fc3304c6f8c2e186c51542e585ca07ca621cfc91e8a064c7884c418306176203dc00d00f65c4a2bcc1df0af130f607080ed1bf92d0e5a18fc697870394073903e96e3086c10a8fcc8f9b310c7b743c585a20b3c00c415d82a2055c73b407b994e0f140c183c502ba11ec03d8a9c8dd30fcc20e415d878a11ec65384e3001a10740bf84e70cb221545b88659194e0f1423d841d09c6139c42a958f0dd20034022876b1952108c399847d00d211d435f81370c6a4fc4979862d02fe54c40ae8573145628b42ce8c4122811796bb58f8c878b33749d98659194e32d461e83f71786337417f87cd0de20f1406193550bca1444b3c45e58f9a) (ReplayFast.packedGroup 6 0x1c26002870891f7001447d4be3800a5b1a050c005014127c600289f08653001419444d9800a136244dc00511351dd6002877497630014b0e4bab800a4b625ccc0052acd2e3e002914a970b0014ac84b6d800a567a45ac00511692da6002953a95170014a964a79800a3c9a181c00506050eee00283ba94870014a464a09800a50c24bdc0052941239e002897a821f00140874873800a4f7a431c00522d1126600284988c27001430946bf800a1afa3dac3b926891d2610994b68e330e441df468b8d165aca35dc6c31b491ae6002838b06060e3a359d74111cd1ab600284d9157d1a9617183268d0330ecadf461f8d72397a149d1db000a03cc1494609a7d62aa2300c5d91846304a2fcc6dd0e0515862b08cbd1e36068c6ed4561997a3e5a2aec3651609156e1af8c988ab318d45c245578e6a29e2285c6a91761121e0558d8a8667119c6ab40cf829a033a17fc03716d901e603c8baa85ab0f5428542c38c5a2da2153c2e7148509d63be8c4c83f3188424340cf842a0cca034c03b1731007610d967a800b0074002839b0c1217e48e982fe803b0074002839b0aae15642ae827500ea015402b8c1700d21d2463389db10c634dc0f6406984ea014c067801d182e015c02a804700ea07e4002839b0aae17e42ac855d054e314c0348d370f6a4cfc0d98560854f007413a8c1700a60144614819917c509d6002839b29d6282409682fe83f307e435985430a6e34ca119c07100ee1162068c0e501a102d608083f3151500763048005073617e4211801d030a0bfa00ec6b3046602d400e81f9020219f487242338f2202d600e86ad0d4a08cc38f80b503f108ce2fc86b30e3200741198171000a0e6c3049493171e0fcc45581f1854e0dc44f140658a6e340200ec6bb003a01948ac82f9000a0e6c2ab855d1a6e53ac09581ed00ea2822032c5570aba07c4002839b05fe1acc00e86a500ca1c5443994eb0586303c06780050ab2156c26a881b2d06340ca5c856083e334dc0f84065871e00763598171000a0e6c034801d03061354096827505a90076359871b0bf21c643008681000a0e6c5c7806907e64ffc359871b02e200141cd8b8f07e60074a6487190ab2156c29184db2d06187c68e8c6900ca302216ac14505a931663738c5880cb001401e806502a24882730c3e32b35314e57089cd0b3e273a60bc07700ea5de2607cc1718a605346074c178296055c60b4e5da15214ac857466f8cce19ba72dc14d02ae3ad272ccd691c55394e0ab8e529cab12ec2424d9f8e6a453a5ffcd9f17fd326664c819d032e371a051c0a30c25394e0a6815b1d590cae19583249c3f03fc8a34c319c3e30c47cc45d7a122422c29290828b03175c2c04e4f849a50aa726c1611c710a8e151902a9a5b34b48574e4b9c0e3b6c0cf8f3482e7135c0b94e49843e08647ed4e438df60c9a71fd3b90a310a8e151907e9c730514016811528e137665ef949e84fb09f46ec4e31842e277a538ccc31b16358251fca3f14e10a2632382889a17342c81a8ff9050a37f2715c5ff247938961ea83db2171374637684d51ba1386e2c5826e905b0e441e8882d077d38662e792349a7b118c25c427d84fa34f270bcfff204209fc70347878df61e1a700c15b02a639e26fcc0df01da38226fbc153029a392a6fac02b078d206607a914685e70bcc2c588189bd73dac37f8f709bcf41a482686ff20dd37366e6865b1bb9137626f84dd011936b602580491b5909666ad82591ec534f61408de697632ec40e58d3c951f16942d78a8e9bd30f7c258444781be111a6f1c59b115a2bca6f0c46509093766a4e8df29117055472542fb8c6a0bea397c23f0e5e222a2c6d1f10b1a228c2f496ee9ba748d45154bd98d96174c5ec83ef0e450f2601883c89ba31b343914db9877222e46dc88b69b97138c2a54b858d9a138c38683af170937263618b009b7b1b0c3804db5a1e236d49bb457f8c321b0c2d286df2eea2cb445c88b710ae219c432962d0afe1974b14870104260ed421f815b0961082610489be817718d405d4db990ae21146dc49cb93962ad21a9c3532c2536ce3168db29b73590c8c14db3875e36ca6dac139270936ce36b95d88657578c1954da787721f9a6d2c6e50c3a51f267fd2510e7e18845154ccb8dd61b2ca324c758bfa106a61cc16b18e9291632782c72ba119fe1d78a448bfb17f4302867e843b332c10e8fdd04324072619cc33206921fe43f8c391f2d27a65df8cfe844f1bd41b583870646089c4f44589812216226cfc215043e3fe26c5ccc301b6377a5f8c21f01be2fc2179c3eb2a362eea10ec22104390b9617282f303e535c679b906703423b726a2c039006e3512117c22f03d529360448a4c986f30dc78c8f9303423ab26b3c5570dae3c9a5efcbdf048a49ea6a5c23105c91746072821f1a95173e2e885cf0119345668a8fc88133024c04c8d409a97096c3d788f48d0717f4302868290ff30e443f4d3f9c3a3cfc0cf8eee9a5b42a429290b29a530fc45dd4d1b87aa0f8c84e41cd839a0a3c1274d0f9b4e5d82671c27d04264cc220bc01f0046030c1278416997b32f40cb918c997b3cfc0ce8dc2987330e46718e9a99333c746ef81a31f3530e60cb81931ddd30de9938c98974342d40cd8f108d7330e46cf40a5814a1ace35d86a50d721acc3568ba0814b43f40524baf8976)) (q (ReplayFast.packedGroup 6 0x6e4a138e73007a3dcc00780cd195a3b4479581a1206a0dcc80f8b9f0f8e1ecc0788051041e2ffc5f6822300c20234152904b04a253ec2e28d4a819b00f47b980cd007a3dcc0b1803d1ee647cc6fe817f1ce600f47b9800f1da2052416a4311862a0ca2183c58527f905161f58e1b0b160f22066c00f1da2042408283111e55003e066903f01fe003c7398161028a06048f98d751bfa036c18383cf07e60fb41f39045206e40e40aa8602860f014c0468d99041e305480f4145819a40fc0078e73028a05540a99045203e0fcc1a74145801e39cc7958107019a40fc0b08053060e407c5f2904b069e0fcc0a2434f819a40fc07f80531b31051682283e31ce6022c1f683e7206e40e409087c10f8e20ac412839f0abe5d4c0a2848d2776167c38c4145828a00b419c81ee860f3cac066903f060e1f24405834f07e60fd482293e320950d3e066903f01fe05840298097197202341d0834f094241221d0c3a1001e120a1d0c0cd207e003c20a818e869f4fd43668a8a860f003c4748e72819b0d3c0078e73036221dc80f80cd1e5623a43e4880b060d0d3e00780cd02c239cc818935f070e0c3c7959035037a0e8423680531b320f3c7fc804d086a00e465c90490346544c18f88fb1bfa41140aa87ad1fb208449df834f0f8e15cc35f91cc8f5b1eb401480d28f5b25e48b5857107f10e867959035028a009c0d180d31bf903360c08d75001e39cc8f98dfd09461ec440380cd203e0c1e0a98306819b47cc6fe8161030235d425187ad0f7202440738113061e033489b4307865a0e1c608832e819b3fe414280cd20920c7c5f7409b84da0e6423c8bde801f0c1c0078315070d003e183901f1972042c0b083a122c6061419483191aea41147fc8bff009a0da40de800f01aa37f2007c15b01b620b481f800f16f64122007c15b1972003c04d482d81b600dc91d84a287430e1c183c10b02c232e40bf8f2b060e412418f9039030a35d4049830d091a0c3c8b18053037a2db481b8391105a0e8464088ef207d277e1fa8bba8d7f4ecc61e44438446277a04bc1c1012d0c460bf8e7285ab4f042514163830235d204bc03d1ee502565e180ae807b06c401e8c1918c61afc76890492b1e40fc0b1809f1d2a012c6698311196e32cc16a904718da488466281b71d2e35d43ed87df242620bc9a580af0886112430d8097012a589431e95d69d2f085c1848ff8998b00f40d893b318c50b560d8803d18321afc16a81b1007a3064631958f18da411a35fc039006e39cc0c18d7485ab00f476890490362318c60c809f1d2a0c44ac7903f02c6012c6699221198a2ffa0b1c3df07a60f648229039206e03d624e92ec807b00f4824409b96da40da01ec6bf208a06c401e8f2b013614ac81f958f1bfa067481a830b071d026e35f904501ea12342579039007a3cac04d8e7300720b541ea804f0622058c91042d581c603746ba93b31bf9058e35f80f5091a5044822409b809e0c440c18d75208e00dc071852728220b5201ec6bf208a03d4257903907aa013c254848d062232e40ca81971bfa40d41858c1102c639cc626847f208e40dc293803d0962038c74a809b1ae9058e82283d502c6411a608c31917fd1c4e1f680a082c7149ca8440f583620c34389903f01ea563cb3a40f58d7e4114389903f16f60c3407a814502c6407c73980390622016c6fe80dd033a40d418c8bff2a212dee1ed83d5206e40e41c993bc8e2703d40a280810e2640d40cb819d1e564a8c6fe47138d7e41141ef852b01ea05140b1830d06220c647fc8bff009a03ac5bd8e7281eb044c79581951bfa06c40858e730206009c35f904501a6035c07a903f0a560f7c389848d22911c4e9ac85510a3d1afe18886bf1822412481a95312a261284795802f004e0c640ca8ff917fe37f402693b301a6554c6ba80f5207240fc1e987129d2b03640694c118d7e0c2c81a46bf832e3caca989048862332e40ac815702960544822901f1da239cc1868311060e11f424d86be85ab0f5416a84b118223b426dbc1c12db2283a652ce271c6e0f64a074c8d994a538c64647258e4a4614570494f929e36da744c3a9083915161cd85449d03283c5f5478d8f1a138cb784e7780a617623b5c6550ed539b65cc817c82e704cc0b94e2b89ca13845064ddb84ce061a6d4c35b142d36967098f8d032a3cea6cfc17707fa5d72594c5a50b3a2ca26c8d261258a28326c5c3b50b564e423f8c7f115ad0a1e1c4838f06be0a1a6b2c05324c910fe217880f2e8510e621f84392405355e186935e9a730ebc96f4b4788c61b5c67483af0c5a48d4a4c813325be0fdc046849d017e2d1c3068423080e1dd24b6c6dd12da203240bc507102d028e98580a290931bb436684630d7d14be2d28884892b217c3ce8849295a14bc0c984949a6f188439f4d338dca466422e91e49a3b315caf34a61a6aa298268ac35b26aa29aa681d10d02f257e4209c2491ac91036209840d0c25335636192c2855b38ac15646ab984e1aac6324cbd9a2a3d12633cc6718853266354832298d3118cb274c67a58e340262dc6e71b4d00160028d9e8cdf001433740a3800a028a20bc005082d0b9600282e4989b0014aaa4c3b800a3642614c0051b51305e0028cd49827001469c4c0f800a556a27ec00509f91c4600287109813001462d4bc9800a2f225e5c0051795) (q (ReplayFast.packedGroup 6 0x2e1a1d0caad06a2258c5eb8a310382030caf88133025a2fac740844b1b6d0d46556835106c743f457f435186a22b541d0835b14620d8c1e48815117e217c45e817723d617a4b8584f286c70d4456a850706c62b821e4c35115aa05dc1e4936d16010f261d0835b14620d4456a87590efe2be430c83c914d24d4c46086912ef50f2632a836d26990e861a88ad507422e1c580848706a22b545708507107a22c48dc9123102d0e861a88ad50f022e1c580435187420f24570835115fe522c0ba91bd155a0d948ab96c314610e861e48ae106a22bfc3ac85110a7a2c04b2584650741121e3bf8af887934c1c1a88aff12c6148c55683c915f21e5488681752cbe2b2430c87590eba1d943b08abd000a08ec9758d0315d628c4363835b1a6e47a43cf88b706c21a7416e8697108a29a46da8db915e50f26202835115fe1cd43ac89630efe2c041b28465221a0e840ba8c1322ae0f221a8c78915f22ab43ac87770f162c043a786a706a20d9487c973a88db1394b904363957a0ff455680c303821e049948b0114d206341b18175236a1a5442c4351957a22c439a87510eb2258c2028aad06ca46d446191130da62bfc3ca83a106a2304c1e4cd0314610e86061910b14622ab40ba973e873b3e8471181991de90c4618e831085ff055c0748ba285fb31f463f89b085eb55ac178c17f09050bbe10f82230cbd0bb637d92e90ee9084672e8f9a83e33e6c5d68f4082131bec8c4820b21e2194ca2d824d07861bdc55c814326ed02ce1778b6c81331a846d8409787aa4522030ce1300c2377c04c8181012e381402983731a1102660308ddf00ae38b402a8def00a636ec011807500b6350401b80b302fe371c04c810903e2389c1e8839104220e7440f88230f2e1ec40e180b127ba3792108cd4100c2377c059817f1b8e026404b8e0500aa37bc17886331bc907c60298dbb00c2377c059817f1b8e350404b8e0500ae38b402a8def00b60e8423d8e3d029e0df4007825b05fd02ce6a08da30422014c6dd80551bde368c0f88de500c2377c04b8e05004601d49ec87c70f660bd40f682510166039417642f59b46014c6dd93d90f8e01546f781f11bca025c702814900c2377c02b8e2d00b615bc723821707ae2d34176c37d001d08461768e2683e3097c41a41eb8abe2ff4090406180ae38b40298dbb004601d40a5806103e237940f5925304a2157c1088d4119860bd471383912b2a015c7168e2707a209440298dbb0296016c7ae42f580ae38b402a8def00b615bc723821707ae3d72108c06103e2379403a8023018607aa0f8c0531b76052c02b8e2d00aa37bc01d821105ea389c17e81f11b464f643e384150eaa38da0f8c0531b76060c0f842fd85ea389c02a8def042200ec0298dbb0296015c716805b1a82330c12f88351b460e8423d8e411c7a123c29384b085eb01546f7821100a636ec0a580571c5a016c1e882f51a82330c12f8f5c85eb0bb41e48da285db014c6dd8057132638b2030c0571c5a014c6dd82fd1b4601846618c71082a264c713406180a636ec17e8da327b21f1c41287b30f8600e40a581b1012e381402b8e2d00aa37bc011805b1c62391c2368de505da0bd43d08213001e121c7138391268601546f78213001e025c70280571c5a008c03a81ed271209446a08c8d00c2568c38d8e3c890f15bc9c4819085eb015c716807300ea2f9c1e883d307aa389c71b8e3d0ade0bd4439446d80a636ec17e8da327b21f1c3f480390296015c71680551bde016c1088b7f0eaa47346a08e3707a2105471342fd812e381402a8def05e2379417e83c91a82097c9e68b7e8793014c0d88c4085fb06c466181831ced025e0298dbb012e0bf40668da287430f441ea8e2708f638f217ec137012e01540298def042a36ec0a6832d00ae38b44a183210df6118c25c847b1c4e0f4417e8d41001203942438377001d0bf60298185188107c60c98dc6819f1bf419a409780a636ec02b8e2d1c8a123c71e848d00e6025c0f88e2700a636ec02b8e2d1c8a123c71e848d00aa37bc10a807300ee016c71b80cf09da14ec6528ddf0f5623820f8c0531b76015c7168e45091e38f4246807303e2025e29b809722f907c60298dbb00ae38b4722848f1c7a123402a8def042a01cc03b805b1c6e0f4c06784ed08f614ec6d18ddf020a31c4b7d40cf80ae38b41e9805300aa0cb41908dbb1bde08540a6805b0dfa1bbc067832710120b8c46891cd0eaa30f41bb8dde812f014c19680550dde0c9c354871f00ae38b40298dbb091e38f4039848d1c8a14dc8be86fd00aa37bc04b8e05029a08540f88e2707a20e441ce9289104d07c6039917d0dfa01546f780531b7611ec6d193d90f92202c0674163900a0cba066c7cf1889025e246848f1c7a1c6c8be4061841e01841098e05001e0fd408081f080c30f5410a805b090e377c0a8803705fa1e8201ec2150e4d003e04b803d1ee6003c76880cd1e5632b40d080f1206a4124935834f00c21ec43e88162869f4a6c1b68095a7c21472030c0cd1e5600f47b98061030a35d4049809482c703347958097007a3dcc0078cad01e23b440d0903506e6407c0a69049021204f4246956880c300f47b9800f019a32b47688f2b034240d41b9901f021239cc0308d7529960a945ff942680c339cc01e8f73001e03347688f2b034240d41b9901f0212) (ReplayFast.packedGroup 6 0xcb40e99443127d10e63a8878d086d0ed62928d0e827704ec21c877d0b9904ee24883b50276144c39b86fd0f2a1d742a385190b0a274400685a88b0b151c28c848d00e601c403a80770dfa1cdc3ca8c552c66189425f800d13ea1a5491a86df0a0e16144f046258a321bf439b87950eba16a623192e88a8f1014ab589570a8d160648289008a8f01cc37e80770e6e1e5428a84ed26261d943b0801f0046093c002862d00ea01c416d807300ee1bf43ca8c552c66014c4d48cab0702253402a80510b02311c547892c8a83015402896968a270ed42d44491876a04ec2a085470b52275437e807300e20154028807500ee27fc3ca96330eca31544fd85130b4a38d480590a7050a12422d4c77f086d15062a08547876a1ddc21b4541940e1df421c45138876267a21cc437076b0ed49aa878b12d50ede72186fb0d7a4ba21dac13b0a2618942a383b50f2210e430c91e1118a2194463886710ae150429c8523008e014402985a90d865b44b5f96290b4a446c46983b71ca64abc68e96e28b5312343c891e1118e215c4cd89c12e724bac4f34439a3c2231442288c710ae19043718523008e117434b83fd17060ee4b6894630b5234cc24b88db029e10e21dac13b0a2618943c885470a8214e431580750a2615ec09d86250f2201dc2a386590bc618648f088c510ca231c43388570dc6150429c8523008e0144029867b0d865afcb1485a52236394c38096e3056a315c1da83d50a1e261446a8429174637321dac04700a2235c4c483b5174610a46ee462b8a4617348f08619118a2194463886710ae1904371804700a2014c36196290b4a446c7358e53255e1c04b7182b518ae048cb108de90e5a094c4664547827618943a8862b09de5c6409d853900ae014c3c98547135918ae29c87930c5519ee4e0850f135d18ae4de944512b918963c0869e8a8f118c49445138d2e1e4c3c8813b0a8e18ac29c85130cf6015c02989fd0c4a26d233dc5130cf613bc290805700a6261c23192df17f20e6c4fb850d254e276a33dc05700a619ec287846317f226ea33dd3551285144eb198513135518ae29c805700a626b44fa862588c62fe22a3c13b0a7212343c0854712ba511429045478a8e17369aa83628a8f04ec3c0971926aa18f43c5896b12de18647359313244e24f2248c957126504ee09d8781092112d64d685a5135d124609d8491096a25c402980510a8e0dac332454786c257f448d44b586f60e045df44918276124425a963300ae01442a38e291c6610ec3bf8695077227d22a3c05100ae014c4a78199034a24ec1bd909a896b58cc02b8051136e273c31589a5077238a406595fd1241124609d90fd00ae01442e6849119420034312805700a619ec4d64491a1fa04ec2e6854700a2015c02984bf096a12444d945cd8a8e014402b8053129e12342e6843b00f61e1486045cd8a8e58cc02b80511216141c4fd89ff0772189486085251941151e2e68547134919ee37995228a8f58cc4e7805100ae014c4a783fd077238a40cf948910ba215c456859b0a8e48d44e64547ac66273c456855f2e72314c3bc89d08923141c3c1413b886e43f409d85470d2e124433d852300ae011c0288053136a23544a781c11276152c6e58cd7029612fc4d786c30dba1dcc46288650e0a1c04111859b246a269c2da9220892304ec34b805700a2014c4a784910d3f4d544b7454780a2015c0298697142a253c21b867b136612461fe805700a2014c945845d1186468c27c87f5033e151c9ed413ba1fa04ec98389c2838b0ee44fd413b827635942688436827710dc34b872900ae01540288053260e272446b89a325161b94462894f027607042a5893b097e138c66b819913822f746f68e290d861934248950d038a1a7a35fc36523691a96316964a8d2f4d5449f4695935a18ac4de433d867a1a9233dc4d11ac9197e02b80550c9656aa32bc63d2dc9192623587350dda2cda319c62d1439180e36e9473101917265948aa8892b125445d458b8d8a4d5457645858c3a167c66a4557814a05fc33d443f8c8a032c21f448781ae23f21e4ccbb03150e86065864926561d24146436386c60d4623883a115aa0d441e485112e250f2623883a115aa51bc55e8aad16020d94238835115925bf446387f910ae0f242e4844f14d2090499582b52df21a1c3258de287930e8456a8b01157a2b242028aad06ca5bf446388670c8a2be430c81f914620f24243859b2c565b8a1e4cb01157a191455681f914622be456496fd118e215c23883a115aa258c579973915d60f2432b8556890f2c0455e8645155a0d940fc8a3115921b941d08ad5229a29a4065875b2b8207d4976961488e3121c534847115f22ab42c28b010c760d940fc9329146116161a89358890f11c41d08ad512c6121c51884f3a62657041f680c327e221544af82fa890f0e8456a827915c211c457c8aad06a209441ad8bd7056e2c04007965f221a0dac5da807b02ea2af442a83611cba2042238c3a115aa59bc5808aad0eb2258c1b2848714d2193c9948a3122ae05d42384487955a0e8456a966f16020d444b18bd716c628c21d0c3a116020d44243935914d1121e55683a116020d441b0836b2cde2af46768af90c32204a1d0caad074221bc57043c9955a4ca42e48a3115f218ec0fc43a1874229a4556835103820da499a8a3106b6)))) (q (q (ReplayFast.packedGroup 6 0x1d446cb813b004200944d786dd21fa26cc36189a50ea2008c21a89a30a0e4bfc881853102ea06c428b8444804b04ec01281fd136e1d440108073004645f421a807100ee11644c6851707fa10aca3183b7139d00960fe802521fa281c09d86e5004201cc19e89c10d121b1c4f38351026e48320fec02102761d446cb4025827600843a88d97098604ec3728023086a0094296842710d621a42f686470c76468c87c88870eae247c4de835f0a81009601284c3004201cc011917d00e201dc22c802102761d4401180570a2e439c86283b704e90096261813b004201cc011917d0ea210d428390fd03fa267c28b822921ce0edc4fd402180ae014c01086fb2a45008609d87510042070428e82ed097e009421b8021038206c409d8023086a50e40ba845b058e14cc4358869222643e49b042c7931a0d9432286bf03f2232447b87d9058e44ac49042ed8042015c029898705da50e40bf8de085db04ec3a8802103821472012c4910042070409d875108e2147400f80250e6a11ac17644718042070487e89d5086e06c409d8023086a11c2248c021038243f44ea8437036204ec011843500ae014c4c38471897e11c403f893288e314cc5bc935a886f00840e081fc8043008c03880770042116401095ad02761d4428e843709b225aa21bc95b004210dc09d8175092225fc1b2915712124c642384491886e0084011813b0ea214740ba805500a61b743618491097e116c1b2937b118a2194382832d29220da472184d905ba445448b449188d61cd402b801f004a014c4c382ec804310dc010801f0a1e05f221bc02300a2014c24884370bb1124609d875128721472222c05100a62ea221bc5430a7a3592215c05700a6439cbc290cc884f44843a9441780ae015499b42c7848a0b1c3279268838b07144cf43c580ae014c78590c9091e438209dc13b0d3d0ede02b80550cee1642156d0fd0f2904ee09d82ad0efe07f2156c781027704ec34f8023089e07040388021003e01440298075055a0dac1db82db253a14440be87be876f0704061818d00e601dcb89851107890ab61569307038201c403a807300a2014c03b8d18855b070428882ac867b270422e89ae855b1ccc011807300e201d403b838b0ece0db400c841703190a0e3778282846705fcab5413b846604ea142c36b2a9509d64dd83b9131108ce011807100ee59bc22c41fd8466008a01ec14d007904ee011807100ee11644d0805100c2032c49c807f86d2150203ed355075e4c3c6d9402380fa10dc09d805100a607044f183690276014c011807d00a20704680805518e607f4030807100ea246c13f800f05b64c4c8e8407d804604ec03f899700a20184b19899500aa014c03a807726b209d41b5891b0bc6266c2d2807c80ff04ec011807f00ae0144030836b067901feb19805700a201d403b9359076e1bf42f1807f125a24942d28061219e437c214891a80ff01d4b198077076e1bf42f18051084e01fc03082850559109e1b0897c876f4d64b19805300ea0edc13a892e876f0d844bf963300a601d413a407fac6601fc2d2899480ff0d7c02a805100fd008e09d8023076e109c21584398dea48ca215c9a106ce150448d4427876e008c32c813b00ae014402980611de642a484f83d30856109c742442b804604ec8548057213e0f4c028806101c2014c77983b70cb24f643e3882f0889109e07084451076484c0cf84a31e82060c6c343b7804604ec02b805100a6018419e81a52e363bf219ed0a90852427a141c05500a60cf2011c02302760dac14142ad80a2018402b8055200e10a48064283934201440308055019607f449c83770c9e0ab20fec05100ae4b6c030805318f206642148efc804756b421c813b00a201841af807500ee12448da88c71186215c1db85130a8e008c4f5865f0bc218944fd40238f3621ec09d835f00ea01dc01181fd0cbe17820fec79b0c8a1cac028806100ae0154643859112aa276c2a992510c3a1b240fe90c3201a10ac4468283124a572c2c041fd80a2018402b8055008e014c0708429084e3bf4803888d029a0a0c0fe40238d86215c395813b00a2018402b805500ea01dc2bd85e10c4a161431590c3084e19ec0118cfe8cf704ec0288061148a032c491402380ae015401180751a2e07b4515961f04aa2e42315c4290afa40322c2c585272118962cf88990b0b10a486f45478c4e151a289c35f236a230c3cd88c510ca231c43d864500a2018402b80550a26161450389e724a218944fb85910c96166cae983712b92242412b800e8c4b01d403b857b0bc251d22c2c6dd0c4a1b0c2c28d728c4b015c02a89eb1ac64afc2cd859113f50ede09d805100c2188c1db888f019624ca1dbc623027650040288061076e223c0658924876f188c21c813b00a201841db888f019624ba2a3c43902761894447892e876f0edc2a38625827616a602880cb00c116162cd94748a8f0d7c31186450276223c46e81f912310ede1af91b5118a219409d83b70b365d62289d05d0852416a1dbc13b148a1b0c371805100c21c0c5c18dbd065a12fc065805500a60edc48e449180a201841af899b133e4dec46388c510f62194248899128022654289889f0a8e23b4522891b04fe0b4c00745478c820d7c0fc89708a27166c2fe91ba89231b7402b80550922166c2cf85911329124636187032b92) (ReplayFast.packedGroup 6 0x39fc0c2847f1b0a41d40728093072202bc29ad4070a691c6660390748e2314142eb929b0ed6147236cc1c10b5b3e3436c87110b5a422a388d5310e2243fcb3a4711aa62369236cc6d9061a3e342db87111cfd1bde82a821b0ded1c464288f8c8def1bdc7f147058f62208c67c46d98942422c257907b1f1a16dc2d6908b07aa3e340ac848d109d16de07180dd2e2e36122d6c5272121168e1ef86d9099b4ef4841439f829e123c83a909707ae00dc0258705206213341cf8951103e20a44158c010af615f42d690010e2201ba266c04b212e41d4247814f0e0a40c425f83d7006e168c415884b099a59b42db879901c60df47c645a38e0a40c41eb8037180215ec2be859f0b4640049bc8711a9fa036c709470587ae00dc07282210f421e649bc87ab10560e7c2cf8c00883f018420f46f7a0aa338410a821f0446400481886f7212d1c0e67080e701b6420c380c0a11c2510a621491f31c251bdeaa38983179515a613485692edd1b661ea83db20f60e4c83a4573809a0df41b9800f0ae6338c83846d594ee4efa369c10b279d1b2629f80a08adf08d403b40b387e2510c05982310ade1bbcab2469f9d06395c0d08e508d271b3447d925c897b118c25b84bd09a60f1a345c8b9118e1a2c8e0459d8b3a369a346cd511a8206646b045f186c20ff40bb88130d321a34349869b0be1113e2279744804b009471785291bad1a5e9aa8a9e8d2b167c2d28b2686a31b0c9aa835089e3141c278468984ea521cb2583ab0cff02fc029467b856a0cf232fc6a11fa106fe0df83628c5709b49f481810a091896aff818c8bdb196427945e1a14a350c7cb45cf86725a7419086fb061916a61b281f88b2b599434e8365265916461f883eb083a43c405c85db03c20bb2228c4512eb516366918f6f01ca357a2c2c165078916060b287108aff28244bd41bb8f2606ecb6545598a0e1b0c2c6455782b24de200cc0190aad13ce00c84f282130064084454780322d1a2a1c0191b21150600c8e2a8a7b006474044138032104a05ac0190169144e00c8e588a0700645f244dd80323952262c0191c3112ee00c84dc896b00642ac4491803219fa243c0190b9d11c600c8bae814b0064052445b803235a222cc0191b31115e00c8bea888b006460b4437803234ba205c019081510ae00c88fe884f00644a0430580320c120ddc0190375105e00c86d48177006405d43c580322792150c01905410ede00c8a56876700643ba42c380320b0a1ccc01916cd0d6600c8b62867b00644af42ed80322c2a163c01915710a9e00c8ab68507006436c427580322aca114c0190a0507f600c8456838b006454b413b80325482046c01910a501fe00c8a5e80ef00648e7407580320a9a039c019142101c600c8a0e80cb006450640618032282a02bc0190975015600c915e80670064019405380320232028c01911e5009629385251ba9008e856852b21490086a3b951e803f18f42bf4019804a007c011801900fe27fa00cc023003e00640e0813b00aa014402980570a820aa43df897d058a05d41b28907111222fc465802080af0da400f4021827600843728756804704ec01086e5004610d40308047056a015a030c01f004a4ca46304057803e015402883690551011e31d8c96803f009409d801f126629f4012807113fe01dc0118021133e04ec1b396fd118e203c3fc843500ae015403a898104824dc499080cb265624344e18431056a030cae081c504da0e642ca841727a9007e00c8023089e04ec01086e500320704011801f00a2014c03088d9125a265c032853d0f224a2c57c88c50d86219424393170fea032c1ba8379098a37ec70195b50276008437280190a46011c028894b198e2e8a032c061132e16a449640618276008437280190382008c21a805100a618ec30c91c1118e219c330865d044201cc03080df03fa246c4678065004200640e0852300ae011c02992cf045248841d98c3e8453052c0ac8f0883fb014403080210032008c02b805500a6349c13f9011200e14dc247900e80e704ec30c863b004610d401086e52382231c433865d0cc200643c880731336246c2d282b703fa2652039c0190f22008c29e813b0c3218ec21a80210dca470446388670cba166c330885700e60adc0fe822913ee24042d789db0b7a2562114c02100ae01441dc918304fe38a20fec0190f22008c09d86190c7610d401086e52382231c433865d0b36198415a805700aa165430381fd221224220fec13b0c3218ec011843500421b948e088c710ce19742cd8661056a16bc8848dd280e700643c880230276186431d843500421b948e088c710ce19742cd892f0b5e48d44914021804a00640e080210276008c21a805700aa007c0288053136601cc29e87930f224c5c4d689af0c761864b518985118e219c32e859b0dfe12d4aae89ab06ea569c243891c80e70084039891d0b522612039c02112e6008401289b302760d9403889ad0c7607e499488f080e3008c2278018804b56cc00cc28300a2014c01081fd02761d4428d827506ca01d4039807700e2006469f8ba906e60ddc1148025165e1bf402a886f02ee26cc6e183591e463a6c7948f3105be1fca141c1fd26aa251a13ac22903fa0094597802102761d4428d828312ea260422d8274850700844b942758a0e0f12114c02505062532012c0210276)) (q (ReplayFast.packedGroup 6 0xdac2ee40f5818609b45ca965507da01c2078c0c30a79039e04584d30731033614b91da80b3016407b804f80b2013c77380cd1c26036c0cf82271b0903368f993b301ce063a02cc059009e179402c8e13009e3b9c0738e7f020a0524090819f0f8e3cec3d984a30535016602c852301ea422c67080cd079e0f7c0509082819b016407a80cd20f60454841927701e203d4845804f1dce123c0738e7f2ac24e0c9d9808f1b0a1c6409d8145041e1bdc0b68052828b00e4acd858e827709e40278ee701ce39fc08281490072012c1f89097079a40c41be86f70e4d045607a908b009e3b9c2918ce1276602846c283ed07ea0e7a066c0590a46338406683e70141033602c80f50bad016602c804f1dce039c0668e7e80b303d4845804f1dce039c73f81050292012c246848f20f604843e3805929f207aa02cc04f1dce039c73f8105029204843e5884301ea422c247907b091a338403684cf0dfa01647c6811520aa59b410f821507d640c48009155028a0bcc147866e822b083c08a909704420b9208ac16d009e3b9c0738e7f020a05241f58bcd02760a7202cc1b1009e3b9c2f2819303363cec8388059256d03d609181551f1a16dc291804f1dce039c73f81490072012c2f2819303363cec8388747001e0a9491081551f1a013c77381931e760454841909507a60f6483d80f520e90a96109821f20020c2482a429b830236120aac1c10247013c77380e71cfe04140a4812302aa0a6ca478181053b384c16a8d8485370554091804f053905560278ee71e7605540c98f8c82ab3cec091804f1dce067c9c18e128247013c77380e71cfe05540918f3b033e0684709907106ee0dcc152905517fe3052091c12302ab0554841804f0bca013c77380e71cfe3e340758279020a052402581210f8e1f0c0cd87ff0fb641c40db829b054a003c80082132df61104160429da56e17920aac3f302aa3cec0278ee719c20bfa0aac115024706046c2804f1dce039c73f91f31c26128c3d887c527b10456ac7815481cf0454181811501ce420c07f804f1dce05d40cf81a1212a384c838853f24d60d3a073c115009e3b9c2148f3b01ce03c40cf8e1281cf039c21a8115030a16c2073d08b07be013c773814f08523cec21a811502ce012c2eb81231b0a00dc07395710f621edc90d87a51062083c22480530996133c24785bb20f60fac84b405998460a9402c800e80df04540bf90951e7601bc83a844721160f6c0278ee7029e123408a84770a46132c091884d1b0a484c14e4477809e3b9c79d844700de045423b907b095a067c70980f124d64e0c17a87ee88ef013c22383b1130e01bc96f444780de41d408a84d109a6425424e907b02fe061479d8d8501261c0c38280ae80df11ec0379094885305fc08a430382fe3cea037c04f1dce0454670817f1e7601bc29185d707da0bfe0cf870080df04540bf8f3b0246361401b804f1dce422c0a7848d0096067c0d08e1320e20bfc037853f053a420c9c18c230f62039c152800f00b21e92037c11505fe03c49358037009e3b9c0a7804b09960ddc1b98843069e2f0c37b806e85ff33841e783df0d92420a14ec0930a7e55cc841422783023cea091c185022b048c6c29091022a422c0c68f8d0a4e00dc0278ee70296012c670819b0bca41c4ac787472106003c1ef82ff20aa089c83a847f08ee0c0a113c0e32a89045684881151f1a013c67082270a52420c1f980a10bc9089e6c2847b20ea11d423e818d006e013c7738f8d009633840cd85e520e2563c3a39083001e0f6417f830320a9045684a804f1dce3e340a585230b6e048c6c2811508f614dc83a955f210504567c6804f1dce15440aa958f022907ae976907482ab013c2f24123809e3b9c7c68183022b064c79d40f78b6e3e3202cc2132001013e84a85ad02aa013c29d84a12a2600b408a82270a3d013e09185ad02c2541c02780591b0a036c07380e51c26420c8189271053a14fc1bb85051c7e147202cc04f01ee016483d40f78b5a05849d9831f1c2600bc07084cc80b3016483a85ad02aa415409181851e7639fc845815b2a3901662d6815520aa048c02781851e7639fc083908b00b240c4ac587cb1086058420a90830bae0384ac08e13212e0fc43b440599cfe01640338bf1094e384a027d08b0b5a10a46c2818502463cec73f810702aa41540ad80f720f6013c1ea87a7043e086c37b90311fc641d40f58a4881ef048c79d81070b5a03dc0aa905502b605849d985a300b61e9c10782231406425a214c15520aa422c0ad81231e7616b40b0842920f612bc18f830d005e39fc9de86d5210510a60918f3b012600dc0aa9055211610a44ee858e8853048c79d809302aa41542d68161043e088c37b9031212e1c6403f90828247055482a85ad02c2306ca98817f091a12bc8458e011cfe41ec01c804f07aa06046c291f31c26036c09180ff1736083c111805307ea425a091d08b2106175c214812282ab16b41b990710db2384c0aa81a31e750b961be903082ab1b6470985ad19c223ec0b09507183654c40bf8181095e0c3c8458e7f20f640040aa83d51b0a036c6a286a119c20df419f8573001e111c109825100120b942b890748db316b436c947f004e558236cc5ad0db20df400784a1211612bc83d83d506e612348f98f3b01e249ac67088fb0d420584a8387112a12) (q (ReplayFast.packedGroup 6 0x5aca13dc5072d6622e4433880f0c3210ec8bc827b0d3223aa181c6d7060515ce025814d2a2114165c38ace893319542204395872a00ca205c1650ae501d621e80750db60d8a03ac735087a118c20293070a0a102c0bd807506c5102e24c8de083bb0dac39983430dde486494281dd17e90bae44d82eb05d2102a1c3c70d246a0e1cb7088e4869b0d2c1a682748b2710ec02042c7858e226a1dac17b058d0bf617e8d95076a2df2181c70d2c360c0a2c8c59b0b3e18222c7c36f2bf915de1f895768ae71bbc60743bd877a3dd22b7c59b0b4a15ba2b8c59b0b4a4fac516456f8c1229822adc13304e9155e20292fb0711150ead08550894f0ce4253453f84ce2dda29ec3610772032c70a453baebe447cbc04531818606340c7801d025a0a5a296cba11f9113de3a087430d1e1a442f584f706ad142e1fa80ff00a513d637d8bb089d322142cd92350d2909f613e8e16899f58141e444cd94f62a4c1fe83b90ffa5222010c6190041103e0b580708393099c116840f16ee290c33a84150391002e00593c28957196497044a786d2041a248c2a90e62277c27a41ed838e08942e5969b03d912261ad805886df1bc4399836f21e2082c9f595d5197e04ecb068863063d11f696f80a488ef0d1c1a2805283e3156c0f84475a6aa25221edc1991bc900261ed800888af18641fe863d19f610ec32b9701085e10b429685310442037c1eb85568893118c4f844478cb22932220c24d18122e14157443785d25a3a214d3b30551106e1c080588137091413985fb01350f4e7868fc50b2e066c3a390b2879b189c1f783f718e90ef6b268f84854f0ef41d682a72cde147a153c2d9054e0eb418682cd003a319a153c3ad061a56b41de82d3003a1dfc28f82a7026e2f1467e42a785ae05ac1e282d9059a01941fb83bd075a1dfc339851f0cd60de41bf830d009e11d423e82d302c2007404182a7064251547368ba8854f1784186948b23be043430882a7026e4a3cae28b430536327a1dec16b00ca1e4c91843ad89ae134c032402380463e5a1cfd06b1dc2069470643998f2a01621c4d235075e18b48dd842307ea4ffa012c02509550e1e19589d28607527c181438388c61b5c1d7870d0a1627c21bec17726fe0dde89788b12372205a1a7ca591186444c2e3885f0b290cae202849109d24ab2184c30d26ea061a181c5990d9e164a17fc343020d0b9e3c783430dde05841c7841725090b9617280df1add0b966f980e51a750b561b5924c85830414a1340b381664d7214ec62d0d110a5e061845685230b9c21b404f8dae013a0b6c08b02d905161128144851f1b1443842718806514a113c53f1c3d07ae175802d02260caa083c107070d077626a87088353139c274805282c31bbc3c783430a85041e00e838881fb189c20d401d87060074b37803f038203f408381851229041e0838383003a5c4c37a81b90e6603f41be837702aa12140fb8b69077a014a083c38306ee0df400e93592cde00fc30391e322fe04ea049c489084d00761be801d06ee197c1de80fd0372014c0aa810706ee0e0c00e816101fa024a0b0c38306ee0df400e828f0641041e0bf81f681270354684404f875a121cb48401d82c203f41be837703ba00744c1899926ba51fc11685cf00a6013c16d83c10b95013e0b080fd06fa00744cc822d00a60ddc9ae85cf03ba560c1bb801d06fa4d742e782cd133207748ad816101fa08b4029898300fe174c2c8401d83ba024c0d481c102c20e0c027822706fa0ddc509801d174e0d9416482cd00e6366c083802d0216569414b81170286442c28d410782c2458ca3f829103a203f415a815509a64974083856f140612048788d04820f4fac0b68aa918de47845948ce4803b058482c90b5003a042c18690ff063e1234857810700fe34b2083d0b71a36088c138401d9e824164742801d020e509ca4f8215200907760b0807106fa07ac4c1899903ba099c16041eb858a024c0d48383044e0ddc172829d05360ddc1c18cef02c20df416a90b5061a12843498d2d06c601fc0f5429d85fe0a747a08177221a2b6217fcb350a0e443459042e5a1660b9414e409383820e0c027822726aa024c5e242e5853642ca049c1c10352024c058d35515c9024e0b08071058a09441c1837d06ee0b540c2830d091a0f3c14d84d320b23d046c390af0126056c265884d242602c216ac2c506fa0ddc1c1818f04ce0a6c00e41a982c20df41bb81a900e2058496b811303020b541608247038e525216ac32305d20b0631a80611b564c0a152c29b053b1ce455841a982c205fc9af818123e64b5c1c1804f044e0df41bb8a13035204ec19186bd05d256941528ba7053a3a148028fe51b0e573c0e193d2854b07dc03941a98706013c11380fd038205840bf935f178a284c0c091f302ea04e41be837703620ad4658949f079e0a74166820b0352573c6cd83650c362aa43718047087633420d4ca13145a28848f0836503510a765fb805b174e3a1482c8fe52b9e38840a9821b142e031ca88429b86ca0d9c530401d9d0a41647f2801d1e810a5e7a28e9120ca00747f6428f852e3422113c3830e9907ae82c90af0dfe42da0b6c6d7075a55e42bb41558d4e1ad435e86af08c62f2419241458b960c040e383ad0b8a169a09dc6a1193104867718f39034241b208ac3af237618b4a4c827481ef) (ReplayFast.packedGroup 6 0x324a156c6590559083e0ab815b1f75080695b859e83433b8c836819b1f1105be8b3820107c9052668b873c828b278ca9881f0823b3df47df8c9d1f9503f659085070d41033e0e081490a3e07040b780fd27ea03fc0de8053041e1b3437e80cf003a0ac4205811d1cf641447718df72b0e4f6208ec1c1019e03f49fa816f037a014c10786fd028a007407f81a11cea39c4728811d066a201490982bf1a8e060434f41a1838203f49fa816f037a014c10786fd028a007407f8c5d20ae3b5c80d93d90f8e1ecc15f8d770302068479842bf81ca312a158ccaf180a330466440fd829205140e080ff09ce03f4156810681fb0fbc1f983f7003a1a0c07e4149856205140e080ff02924fd2158c2b103021ba2158c0ff028a033c1f792e501161f8415886551c9a32aa158c1c1028a033c1f7910d0fc214643b841498efa041a0a2c36b02921bf41bd81c1003a003c0a280cf0a3e3304748414586f6070407f814482930dac0a481c127ea0fa41f7816f22fa0dec067801d0a3e003c10f8e9121ba42f453290cc829307041bd80ff06d6051628f90648247147c114411d829a052473a40ff838204741f980ff08b104761b9816f0ae60e0400e86870af2033c007811d08560d2c15893f5104204fc1e78339024642a485b8c331d0a427c076822110da3bcc187961529d244ca091c12327ea0fbc067801d0d0e29bc15f84a708ca18ac3f084190a02051424544a78a3633aa1a5c34b0cfd10ae1a1857907024fd41f795ed007d04761c0935902de00741c08579019e15cc1b9812306860ac49fa8821027e0fbc253811d0a7a0afe34386890a3e33aa08ec01d01365b9c0c080b708520c04187820527d20afc08e842a8d13366c39c467f837a06a22cac181299634222c1c29b0e7115e60de84d308b115ce11b81bd0eb1150e0fe85508a7b147c85a401980321402295c1b9037a014a288d6db118e4e02278c67f058513b619c972a89d3494451543b7811a442a19dc43d0d9a134496f871707e24bbc1db41f7826e1b6c23281f7288a0b8c19d84d9113613b2266c50723461e6cb859272850b1464142851c892f38f42958e3688e7252c2394493842a472a22fc6cf14c62a945728bd7145111763a6805881a75c9c06940c18182014a21cc6d7075e15e405d8480886708542b943b989122982137c63b0b5108e61b5814e83d7468c3cd84f0829f1e049ac87810872053c2ca878123c6117c0f586af16ae2a1c5b283b90196588c11c93830a2108e613782390a8509be7168faf10f24adc5ed41eb829e16543578b3a829f1e048f1859509de053c5a48a7b161a0d840bb85f71e82031464a8433216e09bc685801d03d6278a219c59b246a1dec5a2414f8f02117c8f185950a7a0ff42748a611526249c540892b02ee190c44286e708ba13341dc85832ebe0f8410b885d10b6218442f880f108a22fc45d84330926125c48180c501c2053c09c933113c6007400744e98f02117c8f18595019617dc5548b15110a166c274877b15f117de1b081771c424adc7a0453d8d261a5434891010d120ff43da92992ebd14462fb88a716362d5c5438b3b0a7a2d920f5c7812a92144437a91e308be07ac3c0845f0c1516563c0845f00f6478c2ca86af0dea07040f889e303d707ac18696788d5f1e04288876d0ede1abc95847839f8a5ca485947798d8e2a9a3bbc4d911ce147a3bac06108451ae636b86b883cb06e40de804f090e079402940bd817a4cba3b5c59b22dd1ade3b98b0c8897070406195f1026604b4078844b1d1104ae316935f0676266409581e103ce09d4334d6c105d90b56a2b85ac82cf0dec02c4143805e009c0a189e8819f06f40e08167030a033c16a81070dd2014216ac167030a11ec3c78c7a819f033c0c28a9d030a11ec16a8c7a82cf061454e40cf82fe0614186837306f600740b39503291619a42768d1f019e0e62334c30d0dfa1ba4029820f0cd2033e067800e8cd3360479c9051205a3b8c0729571029a33d43d840cf8a36000c8328f451e22363c10f814d01ca096c47a8f5d0f620f3c40380cf09d901b60368c5d098e2142220c64f0c461102148c627026e4d1c15086b7052202e43348b99031d1da63c985508ecf11ec05243c582d60f123acc3f702e2014a3aac1a503463a72340c029005a1a02315c01d0c550e6687e83988b1743f42c54753a1fa1fc23a8d0fd1a291ab687e86ac8e9f43f461a474da1fa2f123a4d0fd19ed08ae87e822a8e8743f43dd4741a1fa334239cd0fd14251cde87e92628e6343f4933472da1fa259238fd0fd12d11c6e87e8b6e8e3343f45444711a1fa2a52384d0fd14d51c1687e8a828e0743f45884701a1fa2afa37bd0fd16a51bc687e8b168dc343f455746d9a1fa2c7a36ad0fd15f51b3e87e8ae28d9343f459246b5a1fa2d02353d0fd15191a8687e8b348d2b43f45ad4693a1fa2d3a348d0fd15311a3e87e8b548d1343f45984675a1fa2cf2339d0fd160519be87e8aca8caf43f456b4609a1fa28ca303d0fd15e917ee87e8a1e8bcb43f452845e1a1fa28f22eed0fd14b5175e87e8b608b6f43f454845b1a1fa2bb22d6d0fd1655168e2d18edf029239e22d1c14f1115167eb028560857f0afc02b4581894216022ccc09101b61ebc05645978a9a0f142a74547a60e151c9754595a5364e0c2a844958a0e1b0c37084c3092a))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc207403b8096088c1ae8e611f720f147df401186f2007475a8001000e099c6a880e3185a09a4128815d1cb60a4c6dd8091015a1ec44038011038e3b0c10a832e80230de40ae801d0002001c1348c2d05a20b1463382930bb2099c6a882511d6a038c6dd8091015a396c90987db036e148c132836b0022001428e4011803a0de40ae8e5b1d6a000400382671aa2038c1288269185a0a4c6dd8091015a1ec4403832f0446085478982991d85001e1b491db02ba0de4008803b1d860854026801d1d6a001c6a880e3006e396c6dd805d115d018e37f85be80bb00441b4800106f20dc40318f032ac63c4c02e83e31e1101760318f03045a0f1402e935d17a9018e61683e107b23c4c77b80b32ab10176616822d0202558c16d8f130cda10341ee8ef6807700048ad837906e20da42e585c3293e00749af831b00223ad40038d5101c600dc0ae8e5b0076088c19791cb1012148c2218efd019a016c6808c9d18723c2201dd15b1e26018c2e084c880230da4000815d06f20074008803b044601742e5915b0636064c0318747099217047a34063a93e1b6c0e38cd91a0217646668569053243bc27e405d82ba00ec10a8379003a31cc1bc815d007608541b482232026326c000822d01e60b6cacb8667116900ee1bc815d000200441b4822d0332017401d82da80bb007406c80f30202472c63c85291c8100ee008804b06d2001c00e837902ba396c160803b14e2472c0cc868d185600dc15395111c7a0d2c1f1956319b100ee16c80d480230da4003801d06f2057472d91db003a0de46b0803718d600040ae837114e2004401d8223042a3f2c7af81c7293e456c18d80b326ba043c20f403b803a0de46b0803714e200447dc8ddf0122012c0ae82c11cc600ec1ef83d91f7e11ec7d2403b806e15aa008c04b000208b40ae837906e20074080956305b63f2c11182c11cc60a9c7df92b507c645b2003c369299600041f2800702ba0de4008803b00ba558c00d84150d465a4202ec01d18e250042e583d318f231cc2948492807700742ec401baac60722008c371251e492401482a0800f00741bc8eb506d2532c620800107ca05741bc8371003a398c5248105284e088c10a8fcb1ebe17042e5400182ba0de400e80071eaa0004731821b1829000600e800706f20574008806700d600046b08c6b0306254c2ec8315063a0c341948fc91f7e2db42578e2480033d5410d80590002058a008c3712886057400e8379000e3d5410d8059007600441b5837106d21ce400d825f1ac2254c02d8ddf00ba018ca8880c70e1236a4530406398d6018c0a98e5b023a0c44731405d81f2007411a956316ee3ee407095111736051c7df83cd00a5006e1b48f5504360d7c3048a171442090402e8f5f00364e2c3f1859b0fca1b8c8d78805118a0cbc198886502b636f202ec64703ea0a1c3fc974280373f2c7aa821b1ebe0fbc9c587e30fca15f44028faf065e0cc472d86d32569001e0ae81d504360de402c815700220dac00e836913320cbc39c88050f86017403380eb01c60374003801b0bb21a346dd818327b230aa00dc7472536313a003c15704360cbc40187a906be0ad418c800704aa036c0e1801b03f60a248ba91e080bb05740ab821b06f2016419788050fca200c3d4880900760d7c00e91cb0002017418c83db00b647341e781db059e3c940e181d903f6157c2bd85a11f6608d4941816127490b3e089809d02fa101416795312a4a126c27f42cf8a460dac1bc801d014a211c0a0806527fd076e6a08d8f1ada06540e181d91aaa07eca9885a127220f546c6405d82ba0de40ed874712a601720edc01d0bb21a340c18c15185500063f2921304be000405641d586f2076c1bc801d03aa057418c8315063a2dc41678de507b71d1c4a9818c859f32140ab81951fda3c84a988feb182a399c0c18d6b16da00247f341d581ba07544a98de483b73aec0cc81931bca1d1c79041d59eaa038c6b540118022254c0088747003a063202ecd5103263552008c1d502ba017416882cf06f2007400883db00b6055c01d821b065e202c0998053079e1e8c6208cc2802307540ae805d04a200420eac31902ba01740ab825106f22dc40ea83e9182a399a0eac15f01e9001e0ab803b065e20143f281d52716001ca8880dd01c6036e6f789531ad90176128815d06f200746358f550436017418a8319063a3d7c1f7832927163efc3f2815b02c501760ae8379003a3ad40a68f55043600ec128832f182a201473187e503b64e2c2af8f5f0c021d1c1bc801d1bbe016c02e80db0306358202ec2d302ba0de41b8801d2a220f3c038816b1f7e04741ea805d1f5d00461bc801d02ae0f6c10d832f100a1f940ea8011284e30aa1edc3db1d750fa619788050f861f941f443ef9eaa3d7c73186b327150fa60ea938b00225374734415d86e20de41f48d79003a3df41f7906512a638140ca8f332a620de41b89061003a3df40ae83ef07d235e43a3809d0226381406e90630a4e06dc3ed87d302fa13bc28443e986e20de400e8f7d01560fa41f7906507e63df4a988187199e0c441f9d0610a4e418a1f7ced91efa51ac0c987471e650fa61bc8371003a3df4071815d036e1f6c909837106f20074055818d0e8e128c702415d999e05640ae8c8f062241821f2c22d0a7d0d2e24b8dde861f05fc21e42b18826) (ReplayFast.packedGroup 6 0xac01886a92bb217fc8eb40099f12383c0ce906c800f1b742e64005859a0b5c000800900160f040038787000e007400483ad0016004c002846306fe1bec25b8d3d07d60f9c14285fd2ad5001e00e8009075a002c0098005000200dc00382d3059a00441bf80590e9a07c42c1929b0421004e22a87688023000408387930cf20074a48800b000a002401b83ad059a0634a658561095e0fe420880948017001400e80650016057c0c5400b80ca0b5c16c800b00aa001400082cd003a20dc0c3400b801200740b94005859a0b64963800705a6008c002837f08ba00141bf8001001200dc1d6800705a60b3400e803a800b002c0118001001200dc1d6800705a60b3400e9491002605ec01c8001020e19e4335801d194e524416982cd02c22b843a683bd002212b4002824f039a073c19140118022067470740138002041c335801d194e008c0048037000e0b4c01e851d0e9a004c67e403d8002008c00480370a3a000400e949100120eb4498402380120eb400e974a801700040048037075a002c33e96f1000200740048037001619f41d6800705a60b346d08191004600ee02c8739174e35643c140378efe552a005c037001500e66ca85831a9900de00e82d3000e00241d680370cf21da4231813300ca0fe423f83a310820ed427a40378ed2211c011c74d00dd002e00483ad001634f400483ad09060ea40a08064801700241d693fa8013000400380092cde150416982cd003a006c005957f0a3e33f42c186648017007400480012cde15046ae800a8037549430540138e9a158466d84448023008c3a6906c8017145c2cf400985ae000400e8009026659bc05287930a85002624193fb075209dc0dd80a4800f001c1bf8290800f0b64000810708ee001c05a83ed2611001e16c8001020e11dc1e6800105b2041c23b81372e3900066118001000e0c64116815d06f20dc400e805b0016006c004858502ca0c5418891590022044ca989525279e1d2c00984d300e1004e1bc874100b100460038001045a16141bc805900225694009802d2a261d2c3a04011800200746ed400982ba00741bc8011000e0c6402d800b00363f24003831d062a057400e800106320de47af821500123c74b3d8e63061a057c08584a90776063461482670dae4a3a004c007062a057400e831906f23d7c10a836b006e044c7df815b014a30540a08e630776060c23f8a711ac200247d24037800e0c740ae801d00020c641bc8f5f042a08b42a88101182a398c186815f0952143c029807f185232541f685a6802300741bc815d000e000418c805b0016006c1b8815701ba00dc01c811f0076004464e82151e4a404480981132cf213ec0c88c4d0ada292201dc15d000e0c641bc900f042a305201bc00b01ba05740ab801d06f2001c18c805b003600ec01b8e8d21ce0c340af810b062a12bc1dd90c708fe206c85d403b803a0de40ae80070632002c11182151e4a39a48089013061a057c257807f0306401c8068d6d108e09aa01bc00b01ba0de402d803702ba055c000837906e24d7401d81b70a4e3a3a01dc7dd0fbe201ca7c833527c63a1c37e8e932ab20b4ca764037801606540ae8157003a0de400380010632016c00d822d06e2057c01b8f450306363c6a78597105a1c9403f90dc806f001c18e83150216057c000822d003a541c1dd8c290dae11fc94781ef04ce00a4ae0862480371cd46358c9b02ae03740ca8215189234d4089817d2a6202746908bbd002200dc605830d095e34ac6838527025100460368ca280170da400e83790002377c5f3800b0076057400383191bde08540ab805b045a004418885850026368c71b8e2d0072364a008c01d1bbe2f9c01d821502ae016c1168e3d182a368c0af801b1a8200dc01e81012ac60b6c02980111c8e19641e78e2d0afa018a01ece3d1bbe016c71b834b07be488200dc01d1bbe2f9c01d805b045a03e400d8053004a15441e78475244100ee538801b18e1004e25293cf1aae00b4ad2400b82ba0de400e8ddf02ae016c0038001045a0944168826714e2350418c8def042a002c71688011c7a00446d1806d179d004618684af1c89002e0ae83790002001c18c8def042a099c6a0801d14e20b4c1288ddf02ae002c6d193d1100a016c5e7833707ae0f4437e8e4729da389a005c3790002099c6a08037003a29c4128815d1bbe055c5f3805b000e0c440af83191c7a37bc1ea8215007a4884723807f0695001e000822d02ba0de400e8e5b000e094416282d104ce09a413280110096004c0cc803b0526002c53885d90d1a336401b8223009a071c2e5831306360b04615810d00ba38b41eb916d0dfe0ca471e405da2ba029c1ca404d844600dc0258e5b18e60b04615803d1c5a01346108e3c809b05ac09f403d806e22a4a8687b1172500ee5f38747240d002e008801303320de400e800705a20b14633800104ca09a4133825102ba396c1498a710bb21a3401d8c73042a0b04615804d00ce38f47168215006e012c1ea848f007a1e94005403b838e0c6ca8a829909f9004e1bc801d000e0b441628011000209a4133825102ba396c1168c6b1ac20a4c01b8a711bbe024405687b1103a1f143e88b9f1cc600ec7e5804d1f7e017409e801300ce3ebc1ea89dd077e08542bd85cb1ebd019e099954c80bb31ac24692cf07d60c1c8aa8be2809b)) (q (ReplayFast.packedGroup 6 0x3ce123859f01e616042508c0c81e7167c3df91db01e61df428f82c90975091e12384d52a49091e00692a509aa147c332410f8186043c0c882e7025a01340008296821f030c00e8c930a62091c124810e85cf112c36680c3032204cc09680f109ce0ea423e422f8896119488581790599010e061863500861c341d7812d03be1dd2107c6390b4a00820abcc9526aa08ba0a9d76d17020b9a0a6c157029a083c0a98c651d620c4472f42eba0da3b8c0d28e0e85cf520475242db87ea02820cfced31e5a067c6ff42d9aa0e15fa082c76500b1025e082848f0a4a025a16bc13104e90b4e3c8925d0aca070419d41e5800a07941c242cf8786023203ac13700ea365a166d3132b820fb414b8d0d00090b0e37782eb09aa4b7c04683931a7903ee66e8429269d01be32c80fa807b196403740118cb200f2002c00500210a9e220801083cb079400842918522004205ec0bd00210a8632c8576853f19642c742998cb2155a0f6c1ed00210a4e2488010851319641cc42878cb20dba142c2e70021013e027801080ff01fc0084277a37e0042113c659044d09c6289801084d3131400842678cb22062132c6591911098e32c82f284bf121c00842558c520042127cc3b002108f663b8010846b53fc008422d88b60042111c6590e9d086e32c8c82842b196487242118cb24412101c659178d07f620b801083f7080c00841f991f200420f8d22f0021078e4bb801083c30f0400841dda1ee00420edd36500210766adc801083ab5b2c00841d386b200420e7c65912290736447801083935b5400841c7acde00420e1d647002106ee32c95ba83532e3c008419383fa00420c4d5d30021061e32c94ec82d7196495e41658cb24b8a0b1c89100210586911801082bf19648a3415d8cb2178a0a8c78f0021052e33b8010828f193c00841438c96004209fc627002104f63118010826b114c008412f8cb2176a094c7930021047e2268010823b1a1400841158d0e0042088c6c306c503a62918551171a1394268800f01d204445dc8151023a054408a4111801e2e341868c8b029630740c1805918060afc0888188823b322c9ba829f1765045607489f2821f1b340bf843d019e1372085c43b14e504066ce841c81f7159c2bb40f9a0d63b841cf819b23e63e1a075cb891861039e80b8ec5034a37c2071c43b085d02d61b580b481b705fc3b340d986ca14ea066c50706f903061b2834e81770214073403b849600ea05ac14f2d3102ce36b8d38815b1ccc24c40ab8d86162a053c6fb028502561958546809f0224027407f800a113a035c2370eb101562338270807700a4b4540138c821aea008c095014e08e400880130076141c035403b802205dc01d801309ee22c48dc912303c60d4c40b835f029e2cfa01dc0950472004c01d801126aa015456f850700fe5c3499488b11182299a04ac09521e500ee04a8b330026004401d850704722c8a01dc01300764ca49aa8054807729840088013161a0ff411e803b14724c3498e8530812b0254053d355155502660ba8530812b4d540088013170e21bc02a844b15bd02463c8806280cf18b40f08668807700ec593401180220244a3784d92cbe019c26c8aab2cbe136457e801306ca2f040fc9329145d00460088091a6aa2b4a03fc03b15d10046008801316e62be403f93550122230c3cd80950896015204ac0130d86112c009803b19fd024657c937b06ca1ada03fd35516ea2bf2037c36921e24fac00595d52c222a6c1f5830d072d01b619c806280230044035d35515bd00469aa801106d6013457c8013158e2aec2618aab221a00ec279817515d228bc4eb91e915e20d842c78a6680230044033c01315fa299c3238aab0b5213cc517401180262bf46ae8aab02ea00441b29157145d002eb3f95b721e2082c48986530015019626d92cd069a018e1c78001020d016e02e92b700b6340202ecc4300b70c2c832404d8efa0bfa01ecc891906177a01dc03d0076010e38681df017633a201dc03d009a00ec386923504620ebc02d87e10906138c272804304ea27b202dd2350e1a08c401e83af00b6120c1fb8043035202fc20e8c890321016e01d804d007a016c302838880b70ebc3f08302807b48d402d803d07ee10e201ec70d00b6077c91a8231075e1b5c01e80bb090205ac06082c2807b00f402dc03b00b6013438692350462527c02e80630bc61be44df838880c7017491a804d075e004c1fb83f5083a061402a8d4d15bd01763869235009a004c02d8af90d8600ec2cd81d300c6022427083f50b8a0b0c05581850aa2015451786211a6e22e445887f710ae43e4131823f162a1e0402e40638e1a48d411883af0bc6018c04c816b09e1018e38692350462156c4f6405b80b612d401ec12d0e1a077c01e405d802601745a88c5916910176456928b1715016e0268aab06564c14026803b246a166c0098729145e188411f8ac715a62bc455d85550c8622b41fe913e80ab2aac1ad8a2e809b1c340f0923504620ebc316804d19d2120c23483f700c246ec21180fb00a61394526404d8e1a078436b812f026a018408a8388807b01841c4403b88c61b5c316870d246a0ebc69c823107ee135c02980bf084618342038403076500e69d98625013e063201bd627097100461b482c50022026a011c77d03b9004e9aa86d4802306043a7400ba5da) (q (ReplayFast.packedGroup 6 0x8c1b184c300760c340128daf01b50096186852300f601540c5819106d64dd49d98447004a36540ce8fb0807701ec01d874d0f0207040a7855106da4a6cb2e403b8076008c1b1403b86d6020c03d803b24fa42bc0d2819b1c7a3efc9ac9382807702d401d8381010601ec39986f50cbe0c940aa849510c61214174875300c208ca01dc0b5010601ec17f8c370146125401d8752816b01ec01f8c3705fe148c08180a3abfa080201fc03f01461b8201fc1bd03820dac05a9359007e10148b08595039d028e04181c10e9a1df41b184c306f60e0400e807b0dea1824051840522c20c9419086bd293e442c0c086708147028c3a9410380761462041c0830cdd00eeac7803a81b70dac267409f84721d32041ca2506b62a8200ac18102fe05f41728d450206005472487a71cca4cc201cd0691dbe0694705401b9c96067c37f87551c21000e03d80e9028a000c29c851a80070514067801b013e0dd4000814d0006332466d8caf18ca309c355821f03322f849d992b72b1e2edc13c808304b61522001c0cf028a027c1ba80e900f6006c0a68001097e00e400182ad262e1fb4291955d0f9a2ea40c1861f024a087c1608eb08007033caae87cd043e2ea43c887070e1e1c5453c8b432cee33f43e68ba900061634584819104b6036ca01839c813f006c07480cf10fe091c04f93b30c49006e067801a828b0514067829f02d654941858cbc82d70acc14f8171028a033c6808c430a5a00040dd816a85670d0c14f41bbab1e153a0b5c0e900f6198c8be84a6828b03a403d852081d301ec6cb8735019e4c1c29c853709c60acc0b8935508ca13840a2807302d603a20a2c4e10a6e14e4067814501d21ae40dd41458002476c0a2416b807a05aa159d3070a720a7e067806280bb017465e42878dc22e1c32b4249a3321bc2121c7030de21b24554843b0dce167416a8c5a84335214a33872283934434199817b058d02f60bb850706ee13da027c34106d209140e480bd009e2812106c6530625002e1b4800a802f1a6c16f82e10a224e8c1fd83ff002d02460e0809084071c741ba8722839b04fc210416d97e6142a018c0310d01025e0a583f5095502268f08aa906ca1afc9bd8b4a80df04fc0e64055acbe119498381c7086a1014989910b00aa06049fc8421083a0074044843b25da47cc0bf8c1b00f600fc3ae83810eca1df402f806f2ca6349404b852501f2039e9aa8740812f025c32d80e71d960b047374097a0be3c1c1608e8a8113071c21a931300aa442c0c0841d25da1a94202842102fe306c03d80890efa1ac422e408980de2b84b29935516d61d3483c8e7d2112423c04b8ee480ab10d498981c700f60154423805926aa1d3202ad10b02f605e421a9313260e071c3ae87650406564c9ba8089009a05b421b83b705da0a1c1e5805484074c1c3b2910b086a4c4c0e3807b26aa00ec17e874d02a500ee3b2876102f605e40e3807b256e4ecc01d841d032211fc238416d82da564c002838482db564c9ba82030709042e1a1838481d70d94b668d5311861a7445240e38432166206bc13300ed01f609480052d8901e60858a8480d319440bb863d07fa1cc463785f100f208fc03484f910ba59f4189871a80f30a7c2fd40698d3a1a640bb820d053e1d42022c0a3052a1bcc18c817726aa1734398804500fa1954896836d001a259c05982790c7a0ff41158737025e01e46378f1f00d25ba43674069912e22548c391a3111a100427c8243047e11842ee80692c5901f602280a3052a0c640bb935507fa1734399824900fa032c384407d88c605dc03e802901ae371c7f98dc106c21c444dc85a50dae04bc6e2407d8c7a0ff40758833085e038c21a86a70a6201f463785f081d7468c8898d9f0e110116051831902ee0ff42e68be9192a03ac18d82b3008a12748b38033025a120a075cc9517d2028c18c817726aa0ff42e6831b05660db424e84af22ce0f1c04283eb254605b411582f101d50ace64a8be90b9a0c641fe817701460c6c379863d0e621ccc1738655225a0db40068d3d2e4a11143de85ff0c2a017c15982b503ea0c5c22486d704561cdcb128897112a461c446962d047e1772173c6f30e6601140198103025a359c0898119045604bc69e800d10e6433c7498f13131e42fa022c29505ce4adc399809d17321d841b58045028a03fe07f810685cf18f41fe86150be21a9c388843b0b4a197444986350e5e17ea022c36b052a18f401f831d01960b9c21d80b30b6e1514022431d8bee1a9c388843b0b4a38dc7238bf302bb0fd40ae431b8de64c541248be9097a044c0be809d063631a400697128637459ca95842501ed092623182950de63d1400684b3076209246e180d501ae02146fa424981960b9c388843b0b4a1b7c3f340a3863a1464b69831902ee0c7428c85cd0e660c8c12495fd06360d842f880cb1e7e18546e187630145092618e85192bfa173418c8177063a1464191807b0e660c6c95b83610be21f5c0658615036238ec70e87630ebe09245d584450dfe1b5c0978b4286474a7499e831a863b1e0405a431b8e0a14bc3884319a6aa1c02189c43b0c7a203c433842d25fa5ba2183c6190a0e133421d96ea86071b142d842ff9a1e2fea123c2470cc90bce2f985ef0a5210fa173c6a701961ad2124d5f506ea39120a6c14d19be3de2123c9451a91) (ReplayFast.packedGroup 6 0x147a01cd355154900960178025050a00a431d86ef068600e49aa8adb154a2b3c2d48a2917b200fc01d84df00e20cf201dd355005e2b6c01c8acf004a00a4142863b154a16a451483650d9618641a188a11996166c56e86e3007500fe9aa8029005e0094142863b154a16a4514836515b61b2c01c8acf0c320d0c0748ac511421b942cd803b8cf6339a01cd35515b62a949aa802900722e1a014c00901610096004935515ca00249aa802904a2117c9aa802904a21d3401d8ae10dba00bc361803f0e42009201fc02f0052188457086c326aa09443a6873f116243e436e968900524d54128874d0a0900a601d93550052010c004845e805300ec0049355005628dc3a68289004a070c5278a550c8200a2015c00906d21b5c9aa862f058a026c94680b703be015c01582ad0446061407f848480570da4015403ba6aa2b6a01cc0430e99006623280e9003100de1a481e90b7a18c417b85d30262014c03893ae805f4d54367402b809e0792014c28515c21b743a692b8804b1b5c39a813d000a0da415380250c220914125956b2c320232012c009028e119439a861304ee102410283b3011a3572011c645156900563cd8d7f09d1002600481c6801b04fc08e4009804601641b587810efa003400a802300120094570802f006e00a40ce819520d23cd40ac81b70fb61f74909921b0056419c6d084a31af500ae02a83df0a3212342654029805e00a400a802302a61e0401280091efe068c78a811300563e0c02a851902fa12bc04e8f8104d6356a015c029002a008c0a9802f1efe068c78a81130efa1e040128ae100121d8400684471b4200ac9ba83851ec60a5c28a8c250502055c5e88259143500de07080dd01be3e0c0158f62805f00a400a802302a600940068e071b9e382c0cb81591b7e044c01787eb1b4232a2017cdcf036e1f6c90987d31c1a1424277967902fa060c04780af1a7500ae1bf8961077900960068015004635343be8009004600540068781005200ac28a85cd02a612bc5f980b3004a56a404b9652804b057401785af0b4a00942e4402f9f1638440ce906e8057054c1e48d4d088e4dd2004c029002a008c0044029805200ac07792a2805700a43c0800d256e4a8cac78085010200acb928be92e46046c08c802f0de600da017c781002a008c28c81a08057005401180552cce419c7c1830903363b72014c0152c090036006803a802b008c01781050029009611580bd16bd0056011802f03720704014801500f6146402a80251c12419c2d981a326ea3cda012c1bd0382307c1f6801b880a0bd200ac04d005e06e40e087330a2a006ca8388e7002a0094367803f0cad00560268015005e006c25781b92a0e239c25085cd091a00a401d80230382083c01580392ca62b7201cccf11172219c20d81bd0382166c0b480210bce382483e904f20ee18f46fc8049043e056c1ea898b096100ae01785150b9a008c67888b910ce083c30c875d036222cc059802b2682594c0b28097054211bcb8e402b813e2ce200dc015005e00a401d875d004606f40e085b3042a089c69e4015809a00bc28a85cd005200ec3ae8023083600749aa800d005636b401c8d3d07be011413c87bd0552017c131949f015a006c0bf85a30029011601d804d001a00bc3ae802b1a7a17342468029004602cc01c83df1b5a4d5420d801d008a09f41318301003608740c0817f01f20b946a285a30a4a12c2022d35503820e7c2928a62805701349aa802f0a2a1734014801d0382008c257802b00d256a413e8a6100f201140668a6280d300ec0069355086a00a4017875d0046013420d801d0372070439982d90dae01a46f39653037e40bc8448e1115ce0a8c140852514e901a621a82a108de120a015c02f095e00ec01487610046106c00e81bd0372017c05682af04960aa40ff80a700a602a41d18032805300bc01d875d0ec2008c026841b003a06f40dc81c103621ccc9c1926b2ac209e412680ad004e023c15580290a2a1734015806902721284473831f05b2376410581ff00a6028c21a86d7025e0ea41fc40a3a766028c813904f1afa087c50087fa81474ecc06282db0e2618b410e80a30456414c8179073211241e40688d82814733c410788b911622aa443387d5034e05dc59c8b5d013f582c5af4069805600a40de802f254600ec3ae81b90382008c0348d7117e622ac13384b880d300a400e802f00761d849c19561049a0aac9d981bd0eba06e421a800d1a7a05bc20e402b88c600a6ab08029005606f4017803b0eba008c20d81b90382034c28c83b70d7a0c9201dc02300b100be0118167037a07040178185039e03da017c0230836502c026801d03720704399802f0dea57f407b803b181e51fc71c813b005a022c5f98587196900ee0118059281600346349167090500be01182eb23e60482011d355004600bc5ba85ec805f008c39980258896030c31a8025003a0b440e7853117321892012c0c300860bec5f996208047009401182950e99008e012803b004600ba030c23f048217ea017c02f004a00fe27785230de60c643708045070601a2017c025005e00eeb2f8752805f186401286f3005e0d8c3be8741252e0c1c26686c1097e2254b7b871c805f1b0c94b8740804b020c04f802306c6130c01d803f004a51fc017802d022e12541db8752807f00fc012c083013e)))) (q (q (ReplayFast.packedGroup 6 0x15bc1b48035236217e2013c351008500860218351005a004402380270002012c0218047004e0ad400583670042231c461879b2eea1fe401e93710e81011e0058043008e0084461879b2eea010c530802d26aa36a2023c36514c1009e023802d004d014e31d82ef0b76220a023c00b00860d9c01085cd0dba231443288c710ce1fe43fb863b0c3200440e0852304c20adc43e942f172e0a2c3308217018e166c2dc84731eca314443b8f612a2237ac2198cf306223a82013c04300160d9c01088c30f365dd42e688c710ce1fe40088055004e4d5401eca2104824cac3a040278b5e28ac2cd803d0086002c1b38021118e219c30c801103821b6c029804725960d1c1a2802708ee0a7405f862480ab0d9c30c80352dc6220c30182bb0572056c1ef805505c625b4033405591c6237ca88403d8b3648d40eb4021ae76002e2e693550016166c2d7801fa46a0142005c0110086002c043801f0382008431686d7254e0ebca4c80a3000611b413a854a80430344066802101a62cb2010c08b00e1007e36180d12eea22e443d946f019a000c14c910d00a216bca268021073610d4080400b808600440e083690b9a1b0c005967f058a03ec1c281f5065a0ce441f807a801700441b4804b00f2004402185cd06d2012c08880d12eea22e4433800b003e010c08897751172215c01e80a900a20204b9c807a803f03441b486190a461234a37808b00d202c402a863d003e042402b408b81360144385808080170044953801106d2012c316800b0126022c04740938006070419f8341053a09d4051854a811f197c190949f0421022e1b4804b011610dc6d9408b861a000c9fd404ba6be012c4cc4043808602169aa80848097173c095915a8087010c2e64049809601240d740438086021e225801080874d54021860880cf04ac515405da6aa1b82021c0110c36010c1af836506ce15bcb5188c710ce00d415a84ed00860d94370405393061b6c0e0862d008e166cb71843500ce5b0417c94970389011e31686db050615d405c96c103ce0b5c0c84043808e4d54021880d118e215c384866f0e0200f4b688606808f4d5400886dd28de195c370823f02ee03ac18c4043901a231c3fc9371063100460748043008e027c02981bd003a099410d815f001e0fb487390cd217a0e44008841b06e601746c793b30302324202ec535057d0046074826507da42f400e800f088e05b48768221037a057c866821b21ce41940ad80111b1e039440d4011830a0042029c0e900c6011c04f804301d20cb402e958f0da23402023c0430e6a03740bc817b00a64c1c01d808717e610d49aa8299045e36840f98c6f26aa03a4077806306c6034419680ab0dba4e8402385af13f228aa043c215093a127c05f842703220ba4194405381ba010c132821b02fe5c72021c013008610ec043808b01ba4c4c0c080ef0d4a107402987430736143404780a506b601a2045c0870086027c074801d19d603bc04580c30c6a09cc136818725cd022e009843b01cd021e0098043087603a4689809f2626039c0774053948e1bdc1ad8b0e808703a4009804301ba021c0298d12810f4c4c07481b9037a00748f98181001e03bc71b86a5083a36242c4825b201a28ac69490df0b5e1732029c03b0026211c2508c7927661fb2021c09f21b900b6061802d0116021ca9480f5044a03c4061812d0322063c08c81131c860c9c06793fa805b030c021802d0126014c0c8810d0319014e31a80c3037a007402984790756108a049c1b9012500b6021802d01864d5417d81ef003a03d4049c1270321010e22593550186024c00e8191031a010c166813301ea32540f740938c6a030c9aa847905625da417d40318db604dc202956b02f600c40bc8092801300248ce40ef80120a2203ac00900e903a600482ac81c3002407e40df80120a9206ec0092d69036e0048dc881a7002451f40d180121ce2066c0091339031600493e0816f00244e340b580122712058c009121d02be0048936815b002449a40a980122b32053c00914fd02960048b128147002429040a18012146a04fc0090a3902760048a6c8137002456c409780122d62047c0090d1d0216004867281030024560407b80122bda03cc009156101c60048a3480d30024525405f8012294a02bc00914b90156004891080a30024577404f828e00141b4838d00de077409a811f0526277c050860f04ed00e601c800502a2051c03781dd026a047c0fe805100c500e69aa80390c32004c027836510de4ca45138a230032164c36686ed09aa1daa027c0392652288201cc619002618ec2d4869724564d54551802f804a0062014c00906d2088a012c4d50391004e00980388047002400180a4802700bc014802326aa4ca40098acf004a1d34514823f156a0ff432289d8809b02fc23b4023804a18749aa802315c21b7400980250aa62b3c53193811396231a011c00926aa043c22f4013801208bc026828526aa1d340128ae1000a008c57286cf158a117c009836915ba50b4091404d801208bc01c935515ca1b3c1378a28808b0da40ec401980120062011c023087a009426a873510922f4c37686cd22de0fc4202956b02fe166c1cd8133288a0d0c17482c3062a0c143a68c5f0d9d008e004803909b208bc572874d004a2b8436286dd06ca1b3c30e802325ed00fe983803b8012) (ReplayFast.packedGroup 6 0x45408f813508b1006e00080130042002400686c3000a0e2c02c835f26f6231443285f909d622742cd84bf160a078c23181db263e1d0200ac59b0bf100369aa80010012018c1968059000a0e2c068932900b6074c04f40098002013c000800904a206f40dc8005001e003402c813f03ba005408e825f030205fc2818d4b250d00560008005001e002402c8257001a06e409f81dd01ba047404f850b04623fb2006c02100120ee400081430c6e1814002800b0042003c004862104a206f40dc800d01960a0413f8015236e16a44638aa9161e215cb49968504d21d0a00ac489014900360de80d50012391404f800d1a820604062400d80020014007825b00b1002600081bd001600340a3814301aa00b40048015013e00ec235801b0046032c6a0802500b21ddc06840258002001400781bd01aa06c4044829b119238843ec8373035601642e88e0480471ddc511401b83ee285a00ac001000a003c7228d8f0b32038c1098fed03da4042004c001001a00b40de814701aa004c010860503020314004809f1432471c520400d800206e400682550312142c11880c302c5003600081bd037200140108013001a10d409f822d03ba07e411b82310b36097c5158d170036002402f803f09b2005200dc0210d8e06c400580130112231c46188c910f61e6c3ce856324a25c34299839b097e510c00d8752801b0004006402180020a149aa80230cae00040028085027e00841af829b0716041c037850302c10086011809f26aa00940008005010a1cac0078059004234c4463802d0e06178432283fd04a609742fa4025810a05dc85a802d06c61c0436e80eb06d20182011c03f09b2000401f800b000a0214009872d0e3e1b84380836506c6003c37d83870b62008c303814303f6078429581a904e205041a081728047362c3b988c90fb223144329751271e0a3c1d8815b043e5444bab80c9097e06b469e4021810a4dec8da86f6803b1be4114820923bd00660008044802306cc1d0400b850a000600580010109002e00c800126aa007400880270026002c13d808080231b1c028400b801600d4000802d00224d5400e949b015e02b400580190dfa141c0a488b9116222ec407886723721e7422b80a6803b4d54016800100e24d540088001013a0adc31f9355005a0004068801900162dcc009850728ae344200cc00b00321e440009355013600bc0054019805a0164000935501a100560688058802300b4000935501a2002c008801500b21e440114015807a0044005802100520b2c164804080230044016800126aa034420d81bd0372002c3668dd109aa118c2cd8481073601dc62f85d500a10046016800126aa03440e080130836007400580cf003202848169051210e0044070908c8023087c0ad81c1002600b4000800b0dfa02f404b805f016e02d426082bd22d9000601680010062004431d9355002a16a4513401580220004001d355154500060018033002a00041af800b0dda00c430c973b118e219c01286cd09aa080c2cd96e3086a58849aa80030022002c90c875306f63532012c02500150056021803900164d5436684d508c612140598481026604b41d480f10062004414d87532e7627bc46180150ef1010625d86cd08c6121496f80d71ba100e6018800300720102021c031000600e629180390015010601886190006148c31d800b05365cec46388670086010415a8661004210d408380f31b29010e235800b061e442a020c10b001500c60188011006f4d5432b40318062010a019c523007d00c601980210016011c01880410b363742018c0470062002c376800300665cec46191130a4600442f585e90c2e186c01b8053009617b43658a2a80a7179433a9329087e1c6201bc61b0c2e17ac00586ed0db6012c2f280370bad012ea1c943d1761011e001801108761ab433a4031800600ccb9d88c70ff2148c00886d9008e298438193710bc200c42f64047808e186c99485e0808f002c00886d9008e192400180330e06164c2cd94392c7218cc1d381cb0119011e00180332e76231c43385ad0c2e011c3a496e90e05011e00886d90016000c01986530e06164c2cd96c92c7650e410382ce80670d9400886d900661bc426c86e08067000c246800b00220d9401986d88087000c00580338a460062010c3430015000e005801303821e44010946f000615441a680130122002a013cb7300150046008802706310086021801280230084023801308760ff421f8a612652011c009843b07fa10fc0108a61002213bc04f800b0dda4d5436684d508c62204199843d090202cc099812d0752459c10c836903a201cc7278032804300440238013087613bc04f83fd0c76002c1b285c7107210b41d8888080230ff431d802d00222e1c06c93550105004601383fd008e004c21d843f005a29840108010808f13bc021c0430015009e277800b0c32009c9158013008707043c8806500161e440e080030146153201ec2d3001500d65b98012804f002c1a18697001621bc04880128043004c00587030bc20ff430d82430dd60832008c63b118e0924283868a8017008499493550016173436e8027004218ec02186192d46231c462886710ca00442d4836500a6237c47185710cba00d42fc8dbd01da2e72008c0270086004400580210b9a5a8c4628865118e219c30c82790382)) (q (ReplayFast.packedGroup 5 0xe000800902a2006400180250046006c00680110e82003c45890f901020a6c9bd400f8002003400481510222003c67f401180020034004815102220054001846b0026009c36e829b0ee6231c46188c92216003c3fc879b0fb205d467f8149009200a48ab8da911be090400895b4805300040098773118a2194463880f0ff2191414d86dd14c2032cada82f30a4e14a41468dbd086207d42cd857d03e22aa2013c001001a00240a88111000611ac068910b001e05d467f88b1224601e4ba4809c8037006c00686e08037006c04286dd000600341b2937b118e230c46487f922261f640118701004a004c0068015000611ac24680610e1202141b280cb26561d6c109910b02ea47b4ada81af0e5a0b840da81b30e4d0096000846b2216101494f824f02f605e41db8427074a12746ce8234804708bc0014015800613640048015010a006c00984c7004a008c451879b00061b0c117800f01a233fa012c0250006005426c807a804b00040018143035208ec235910b02ea4a7c00a808500361b0c004822f001e13640688d170e7e22c4891807906aa0d5c1af80df05ba21d2011c6df0b5636f200dc0010012054400cc00309b20d8a00ac001002600240a8800309b20d8c2638015005a443404a817500322a7c3a08ba480331b0c36e96870c9a230c2da91130f3628ac4818aa6802b000400180130012054426c8363098e1ab41c383030b6216d43264003802e0054001801b00321b741b2875711861e6c9aa86570d861d14010c02d144d000e001801b8032005400980c100ba006400b86c3002a0024009802101824d5400d8773153d008600c80150026030400b805d0132002a00dc8c30f36003c0a44019a6aa004c00c802d0a0e005c00a86dd0dc20a1c3048177047e03ac3a04019805a00dc00a800926aa003c551875308a22b4200ac01526aa026a00ac01526aa01e200ac0850026141c00480bd26aa034400a809d118222c4b86800f00a1005e000800902a2173200ac00126aa00240a8802b003100360008009001a0e04148400f800202cc91a83af09ae052cafb825e801b00042318009026e0a4405d804d0321002e36e86c30a0e440a004c001000a00241c5800100420024006801b001601b436e86c3000a003c1af937b118a230c46488652346444c6bf87d9002a238c46f8a2306d2285c6cf80cb144e1d6c06e821302ea4adcb5d9107222a44ac617873b002e252c6c59200802b0004002806303b60cb400a81e280170024005806306720d8a00dc00d0036002c587802100260d8c0168a3b0c4248ac03a8b1c803700240318001004200343618005065a006c3228d730b36) (q (ReplayFast.packedGroup 3 0x403e400380024d540048151000e021406d80170006004c0548081007e026c2ac93010b36187400f4007a6aa001c00586e10e021914006865707fa0362006c003007d002e003800326aa19ba003c00100264d5400481510222002ca4180170006001c46288c310ca47c42cd9235007e003c0068d7f004100360019355007e0032007c01706ca0a6c2c88b18800f0004001803b0012054400380170ee61d5c0448365003a2c1a005c001000600240a88007002e002c46187730aba1d5a005c0130006005c9aa803f001e002c0f581750a62020a007d35500062b0a006c001001205441b186c30006004c55094831545) (ReplayFast.packedGroup 1 0x4001807f0006000409481c1000e00140b881d4800b000c00080050252001c11b8193047a07042a8806b000202fc0e640078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34196 : (runProg 6 (evenMask 217) (s34196,get4 s34196 0) p34196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h93 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34196 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R (R Z7596 u64 64) u94 94),(R u1 Z4 1)⟩,⟨Z950,Z4718,Z950,Z950⟩,⟨(R u53 Z1888 53),(R Z6154 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z6986,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3787,(R (R Z7756 u47 47) u94 94),(R u68 Z168 68)⟩,⟨Z1137,Z5281,Z1137,Z1137⟩,⟨(R (R u106 Z2183 106) u110 110),Z6394,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2907,Z7139,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z379 68),Z4172,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),(R Z5416 u26 26),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2344 u110 110),(R Z6642 u47 47),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3073 u64 64),(R Z7280 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4416 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1651 96),Z5860,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2635,(R (R Z6845 u47 47) u94 94),Z2635,Z2635⟩,⟨(R u96 Z3300 96),(R Z7446 u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7643 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5074 u26 26) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6214,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2762 53),(R Z7008 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3858,Z7782,(R u65 Z213 65)⟩,⟨Z1167,(R (R Z5331 u26 26) u93 93),Z1167,Z1167⟩,⟨Z2222,(R Z6456 u94 94),Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z7190,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4228,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1388 91),(R Z5565 u93 93),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6688 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3101,(R Z7319 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z717 15),(R Z4552 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5978,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2669,Z6899,Z2669,Z2669⟩,⟨Z3351,(R Z7465 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3694,(R Z7678 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5140 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2047,(R Z6278 u110 110),Z2047,Z2047⟩,⟨(R u53 Z2817 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u102 Z270 102),Z3881,(R Z7820 u47 47),(R u102 Z270 102)⟩,⟨(R Z1207 u32 32),(R (R Z5372 u26 26) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2247,Z6510,Z2247,Z2247⟩,⟨Z2946,Z7225,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z529 91),(R Z4278 u26 26),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5736 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2490,(R Z6730 u64 64),Z2490,Z2490⟩,⟨(R Z3181 u64 64),(R Z7369 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4640,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1799,Z6034,Z1799,Z1799⟩,⟨Z2693,Z6923,Z2693,Z2693⟩,⟨Z3412,(R (R Z7483 u47 47) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3741,(R Z7726 u64 64),(R u4 Z150 4)⟩,⟨Z1099,(R (R Z5194 u26 26) u93 93),Z1099,Z1099⟩,⟨(R u57 Z2102 57),(R Z6334 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),Z7080,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4126 u26 26),(R (R Z7843 u47 47) u110 110),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),(R Z5400 u26 26),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2279 106),(R (R Z6568 u64 64) u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3002 57),(R (R Z7253 u94 94) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4303 u26 26),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1567 15),Z5826,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2576,(R Z6792 u64 64),Z2576,Z2576⟩,⟨Z3245,Z7423,Z3245,Z3245⟩⟩,⟨⟨Z899,Z4680,Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z6092 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z6953,Z2716,Z2716⟩,⟨Z3475,(R Z7526 u94 94),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,Z7618,(R u1 Z11 1)⟩,⟨(R u91 Z958 91),Z4725,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1914 117),(R Z6166 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R Z6995 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3800,(R Z7761 u94 94),(R u68 Z172 68)⟩,⟨Z1153,Z5290,Z1153,Z1153⟩,⟨(R (R u106 Z2187 106) u110 110),Z6406,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2911,(R Z7162 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z398 1),Z4180,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),(R (R Z5535 u93 93) u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6654,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3086,(R Z7286 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4524 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5864,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2647,(R Z6873 u64 64),Z2647,Z2647⟩,⟨(R u96 Z3305 96),(R (R Z7450 u47 47) u94 94),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7647 u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5081 u26 26),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,Z6226,Z1984,Z1984⟩,⟨(R u117 Z2783 117),(R Z7019 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,Z3862,(R Z7786 u64 64),Z225⟩,⟨Z1176,(R (R Z5335 u26 26) u93 93),Z1176,Z1176⟩,⟨Z2228,Z6474,Z2228,Z2228⟩,⟨(R u121 Z2934 121),Z7195,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4238,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1392 91),(R Z5574 u93 93),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2469,(R (R Z6698 u64 64) u110 110),Z2469,Z2469⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7340 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4602,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5994,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2673,Z6904,Z2673,Z2673⟩,⟨Z3357,(R Z7470 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,(R (R Z7686 u47 47) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5146 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2056 u38 38),(R Z6292 u64 64),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2822 53),Z7042,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3885,(R (R Z7827 u47 47) u110 110),(R u15 Z290 15)⟩,⟨(R u96 Z1213 96),(R Z5387 u26 26),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2261,(R Z6524 u47 47),Z2261,Z2261⟩,⟨(R u121 Z2973 121),Z7229,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4285 u26 26),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1433 96),(R Z5743 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2500,Z6756,Z2500,Z2500⟩,⟨(R Z3206 u94 94),Z7398,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u65 Z843 65),Z4648,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨Z2698,Z6932,Z2698,Z2698⟩,⟨Z3418,(R (R Z7487 u47 47) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3758,(R Z7736 u94 94),(R u4 Z155 4)⟩,⟨Z1115,(R Z5205 u26 26),Z1115,Z1115⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6346 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2893,(R Z7106 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z351 4),(R Z4136 u93 93),(R (R Z7849 u47 47) u110 110),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5404 u26 26),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2284 106),(R Z6592 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),Z7259,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4307 u26 26),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5836,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2599,(R Z6803 u47 47),Z2599,Z2599⟩,⟨Z3258,Z7428,Z3258,Z3258⟩⟩,⟨⟨Z908,Z4686,Z908,Z908⟩,⟨(R u68 Z1853 68),Z6102,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6965,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3493,(R Z7551 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R (R Z7631 u47 47) u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1957 102),Z6178,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2751 117),(R Z6999 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3823,(R (R (R Z7765 u64 64) u94 94) u110 110),(R u1 Z176 1)⟩,⟨Z1157,Z5301,Z1157,Z1157⟩,⟨Z2204,Z6426,Z2204,Z2204⟩,⟨(R u57 Z2918 57),(R (R Z7171 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4187,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1377 91),(R (R Z5540 u93 93) u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2430,Z6666,Z2430,Z2430⟩,⟨Z3092,(R (R Z7291 u47 47) u64 64),Z3092,Z3092⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4532 u103 103),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z6883 u64 64),Z2660,Z2660⟩,⟨(R u96 Z3309 96),Z7455,(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R (R Z7651 u64 64) u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5085 u26 26),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2002 u47 47),Z6238,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7023 u110 110),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3873,(R (R Z7791 u47 47) u110 110),(R (R Z253 u14 14) u38 38)⟩,⟨Z1180,(R (R Z5339 u26 26) u93 93),Z1180,Z1180⟩,⟨Z2235,Z6486,Z2235,Z2235⟩,⟨(R u121 Z2938 121),(R Z7199 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4246,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),(R Z5582 u93 93),(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6705 u47 47) u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7350 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,Z4614,Z758,Z758⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨Z2678,Z6911,Z2678,Z2678⟩,⟨Z3375,Z7474,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R (R Z7694 u47 47) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5170,Z1076,Z1076⟩,⟨(R u102 Z2071 102),Z6304,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2843 117),(R Z7050 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3910 u26 26),(R Z7834 u47 47),(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),(R Z5391 u26 26),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2269 106),(R Z6534 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2977 121),(R Z7237 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4291 u26 26),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,(R Z5749 u103 103),Z1469,Z1469⟩,⟨(R Z2506 u110 110),(R Z6763 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3211,Z7405,Z3211,Z3211⟩⟩,⟨⟨Z859,Z4660,Z859,Z859⟩,⟨(R u4 Z1822 4),Z6066,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2705,Z6937,Z2705,Z2705⟩,⟨Z3425,(R Z7502 u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R (R Z7740 u64 64) u94 94),(R u68 Z160 68)⟩,⟨Z1125,(R Z5234 u93 93),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2899,(R Z7115 u47 47),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z365 68),Z4156,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R Z5408 u26 26),Z1328,Z1328⟩,⟨(R Z2316 u47 47),Z6602,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z3036 121),Z7263,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4380 u93 93) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1637 96),Z5842,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2606,Z6824,Z2606,Z2606⟩,⟨Z3263,Z7432,Z3263,Z3263⟩⟩,⟨⟨Z915,Z4694,Z915,Z915⟩,⟨(R u68 Z1860 68),Z6118,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6971,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3501,Z7567,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,Z7637,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z5065,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1969 102),Z6198,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2755 53),Z7004,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R Z7778 u110 110),(R u1 Z186 1)⟩,⟨Z1162,Z5308,Z1162,Z1162⟩,⟨Z2216,(R Z6446 u64 64),Z2216,Z2216⟩,⟨(R u57 Z2926 57),Z7183,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4200 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),(R Z5560 u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6678 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3097,Z7302,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z710 15),(R Z4542 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨Z2665,Z6893,Z2665,Z2665⟩,⟨Z3325,Z7459,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3686,(R Z7672 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1018,(R Z5111 u93 93),Z1018,Z1018⟩,⟨Z2036,Z6262,Z2036,Z2036⟩,⟨(R u53 Z2807 53),(R Z7027 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3877,(R Z7802 u64 64),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1189,(R (R Z5368 u26 26) u103 103),Z1189,Z1189⟩,⟨Z2239,(R Z6492 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z7213,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4252,Z493,Z493⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5727 u103 103),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2486,Z6716,Z2486,Z2486⟩,⟨Z3175,(R (R Z7359 u47 47) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4626,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨Z2683,Z6915,Z2683,Z2683⟩,⟨Z3382,(R Z7478 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R Z7704 u64 64),(R u4 Z144 4)⟩,⟨Z1088,Z5183,Z1088,Z1088⟩,⟨(R Z2081 u103 103),Z6318,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2859,Z7070,Z2859,Z2859⟩⟩,⟨⟨Z334,Z3958,(R Z7838 u110 110),Z334⟩,⟨(R u96 Z1228 96),(R Z5396 u26 26),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2273,(R (R Z6554 u94 94) u110 110),Z2273,Z2273⟩,⟨(R u121 Z2981 121),(R Z7247 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4296 u26 26),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,Z5795,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6780,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7417,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4674,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1831 4),Z6082,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2710,(R Z6942 u110 110),Z2710,Z2710⟩,⟨Z3465,(R Z7511 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R Z7752 u94 94),(R u68 Z164 68)⟩,⟨Z1129,(R Z5263 u103 103),Z1129,Z1129⟩,⟨(R u106 Z2176 106),Z6378,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2903,(R Z7132 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z372 68),Z4166,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),(R Z5412 u26 26),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2321 u47 47),(R Z6626 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7274 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4400 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1641 96),Z5853,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2611,(R Z6838 u64 64),Z2611,Z2611⟩,⟨Z3295,(R Z7441 u47 47),Z3295,Z3295⟩⟩,⟨⟨Z940,Z4702,Z940,Z940⟩,⟨Z1865,Z6138,Z1865,Z1865⟩,⟨(R u117 Z2738 117),(R Z6978 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3540,(R Z7577 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R Z7601 u110 110),(R u1 Z8 1)⟩,⟨(R u91 Z952 91),Z4720,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6158 u47 47),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2743 117),(R Z6989 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3789,(R (R Z7758 u64 64) u94 94),(R u68 Z169 68)⟩,⟨Z1141,Z5283,Z1141,Z1141⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6398 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2908,(R Z7142 u47 47),Z2908,Z2908⟩⟩,⟨⟨Z387,Z4174,Z387,Z387⟩,⟨(R u91 Z1368 91),(R Z5417 u26 26),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2345 u110 110),Z6646,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3074 u64 64),(R Z7282 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4420 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1652 96),Z5861,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2639,(R Z6846 u94 94),Z2639,Z2639⟩,⟨Z3301,(R Z7447 u94 94),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7644 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z5077 u26 26) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6218 u110 110),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2780 117),(R Z7013 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3859,(R Z7783 u110 110),(R u65 Z214 65)⟩,⟨Z1169,(R (R Z5332 u26 26) u93 93),Z1169,Z1169⟩,⟨Z2223,Z6458,Z2223,Z2223⟩,⟨(R u121 Z2931 121),Z7191,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4232,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1389 91),(R Z5568 u93 93),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2454,(R (R Z6690 u47 47) u110 110),Z2454,Z2454⟩,⟨Z3102,(R Z7329 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z719 15),Z4592,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u106 Z1740 106),Z5982,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2670,(R Z6900 u64 64),Z2670,Z2670⟩,⟨Z3352,Z7466,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,(R Z7679 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5142 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2052 u38 38),(R Z6284 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2818 53),(R Z7034 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3882,(R Z7822 u64 64),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1208 u32 32),(R Z5382 u26 26),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨(R u57 Z2947 57),(R Z7226 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4280 u26 26),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5738 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2497,Z6734,Z2497,Z2497⟩,⟨(R Z3182 u64 64),(R Z7387 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z6038,Z1805,Z1805⟩,⟨Z2694,(R Z6929 u47 47),Z2694,Z2694⟩,⟨Z3413,(R Z7484 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3743,(R (R Z7729 u64 64) u110 110),(R u4 Z152 4)⟩,⟨Z1101,(R Z5201 u26 26),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6338 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2884 u64 64),(R Z7081 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4127 u26 26),(R Z7844 u110 110),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5401 u26 26),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2280 106),Z6574,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3010 57),(R (R Z7254 u47 47) u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4304 u26 26),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z5827,Z1568,Z1568⟩,⟨Z2581,Z6798,Z2581,Z2581⟩,⟨Z3246,(R Z7424 u94 94),Z3246,Z3246⟩⟩,⟨⟨Z901,Z4682,Z901,Z901⟩,⟨(R u4 Z1838 4),Z6094,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,(R Z6955 u110 110),Z2717,Z2717⟩,⟨Z3488,(R (R Z7530 u64 64) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,Z7621,(R u1 Z12 1)⟩,⟨(R u91 Z961 91),Z4726,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1917 117),(R Z6168 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R Z6996 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3801,(R (R Z7762 u64 64) u94 94),(R u68 Z173 68)⟩,⟨Z1154,Z5293,Z1154,Z1154⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6410 u94 94),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2914 57),Z7165,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4182,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R (R Z5536 u93 93) u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2372 u14 14) u38 38),(R Z6658 u110 110),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨Z3088,(R (R Z7287 u47 47) u110 110),Z3088,Z3088⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4525 u103 103),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5865,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2649,(R Z6875 u47 47),Z2649,Z2649⟩,⟨(R u96 Z3306 96),(R Z7451 u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R (R Z7648 u94 94) u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5082 u26 26),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,(R Z6230 u64 64),Z1990,Z1990⟩,⟨(R u117 Z2784 117),Z7020,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,Z3863,(R Z7787 u110 110),Z228⟩,⟨Z1177,(R (R Z5336 u26 26) u93 93),Z1177,Z1177⟩,⟨Z2230,(R Z6478 u110 110),Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z7196,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4239,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1393 91),(R Z5575 u93 93),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2472,(R (R Z6700 u64 64) u110 110),Z2472,Z2472⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4604,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u102 Z1750 102),Z5998,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2674,Z6905,Z2674,Z2674⟩,⟨Z3359,(R Z7471 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7687 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5147 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z2067 102),Z6294,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2833 117),(R Z7043 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3886,(R (R Z7829 u64 64) u110 110),(R u15 Z301 15)⟩,⟨(R u96 Z1216 96),(R Z5388 u26 26),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2264 u42 42),Z6526,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2974 121),Z7233,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4286 u26 26),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),(R Z5744 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2502 u110 110),Z6757,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7401 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u103 103),Z6054,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2699,Z6933,Z2699,Z2699⟩,⟨Z3420,(R Z7488 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3759,(R (R Z7737 u94 94) u110 110),(R u4 Z156 4)⟩,⟨Z1118,(R Z5206 u26 26),Z1118,Z1118⟩,⟨(R u121 Z2121 121),(R Z6348 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2894,(R Z7108 u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z352 4),(R Z4146 u103 103),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5405 u26 26),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2287,Z6594,Z2287,Z2287⟩,⟨(R u121 Z3027 121),Z7260,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4308 u26 26),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5838,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2600,(R Z6805 u64 64),Z2600,Z2600⟩,⟨Z3259,Z7429,Z3259,Z3259⟩⟩,⟨⟨Z911,Z4688,Z911,Z911⟩,⟨(R u68 Z1854 68),Z6106,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R Z6967 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3495,(R Z7560 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7632 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4731,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1962 102),Z6182,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2752 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3826,(R (R Z7766 u47 47) u94 94),(R u1 Z180 1)⟩,⟨Z1158,Z5303,Z1158,Z1158⟩,⟨(R Z2210 u47 47),Z6430,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2920 57),(R Z7172 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4188,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),(R (R Z5541 u93 93) u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2433,(R Z6670 u64 64),Z2433,Z2433⟩,⟨Z3094,(R Z7292 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z706 15),(R Z4534 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z5872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,⟨(R u96 Z3310 96),Z7456,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7656 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5086 u26 26),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2003 u47 47),Z6246,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2788 117),(R Z7024 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3874,(R (R Z7793 u64 64) u110 110),(R (R Z254 u14 14) u38 38)⟩,⟨Z1181,(R (R Z5365 u26 26) u103 103),Z1181,Z1181⟩,⟨Z2236,(R Z6489 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2939 121),Z7200,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4248,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5583 u93 93),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6706 u47 47) u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4616,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1770,(R Z6014 u110 110),Z1770,Z1770⟩,⟨Z2679,Z6912,Z2679,Z2679⟩,⟨Z3376,(R Z7475 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3730,(R Z7695 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1078,Z5171,Z1078,Z1078⟩,⟨(R u102 Z2072 102),Z6306,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2845 117),(R Z7052 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z3930 u103 103),Z7835,(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z5393 u26 26),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2270 106),(R Z6542 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7238 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4292 u26 26),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R Z5750 u103 103),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6771,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7409,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4666,Z864,Z864⟩,⟨(R u4 Z1825 4),Z6070,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,Z6938,Z2706,Z2706⟩,⟨Z3439,Z7507,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3764,(R Z7746 u94 94),(R u68 Z161 68)⟩,⟨(R Z1126 u94 94),(R Z5260 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2164 106),(R Z6362 u94 94),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2900,(R Z7117 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z366 68),Z4158,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R Z5409 u26 26),Z1329,Z1329⟩,⟨(R Z2318 u47 47),Z6606,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7264 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z595,(R Z4388 u93 93),Z595,Z595⟩,⟨(R u96 Z1638 96),Z5843,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2607,(R Z6826 u47 47),Z2607,Z2607⟩,⟨Z3291,(R Z7433 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z916,Z4695,Z916,Z916⟩,⟨(R u68 Z1862 68),Z6122,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z6972 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3503,(R Z7568 u94 94),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7640 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5066,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6202,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2757 53),(R Z7005 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R Z7779 u47 47),(R u65 Z202 65)⟩,⟨Z1163,Z5309,Z1163,Z1163⟩,⟨Z2219,(R Z6448 u64 64),Z2219,Z2219⟩,⟨(R u57 Z2927 57),(R Z7185 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4212 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1385 91),(R Z5562 u93 93),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2450 u79 79),(R Z6680 u47 47),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3098,(R Z7304 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z711 15),(R Z4544 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨Z2666,Z6895,Z2666,Z2666⟩,⟨Z3331,(R Z7460 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,Z7673,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5112 u93 93),Z1023,Z1023⟩,⟨Z2038,Z6266,Z2038,Z2038⟩,⟨(R u53 Z2808 53),(R Z7028 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3878,(R Z7811 u64 64),(R u102 Z264 102)⟩,⟨Z1192,(R (R Z5369 u26 26) u103 103),Z1192,Z1192⟩,⟨Z2240,(R Z6494 u94 94),Z2240,Z2240⟩,⟨(R u121 Z2943 121),(R Z7214 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4258 u26 26) u93 93),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1423 91),(R Z5728 u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2487,(R Z6721 u94 94),Z2487,Z2487⟩,⟨Z3178,(R (R Z7361 u64 64) u94 94),Z3178,Z3178⟩⟩,⟨⟨(R u78 Z797 78),Z4632,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1787,(R Z6026 u64 64),Z1787,Z1787⟩,⟨Z2684,(R Z6916 u64 64),Z2684,Z2684⟩,⟨Z3384,(R Z7480 u47 47),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,(R Z7717 u64 64),(R u4 Z145 4)⟩,⟨Z1090,Z5185,Z1090,Z1090⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨Z2878,Z7075,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z335 4),Z3962,(R (R Z7839 u64 64) u110 110),(R u4 Z335 4)⟩,⟨Z1231,(R Z5397 u26 26),Z1231,Z1231⟩,⟨Z2274,(R (R Z6560 u47 47) u94 94),Z2274,Z2274⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7248 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4298 u26 26),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,Z5812,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6783 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3237 u47 47),Z7418,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z890 u26 26),Z4676,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1833 4),(R Z6086 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2713,(R Z6943 u47 47),Z2713,Z2713⟩,⟨Z3470,(R Z7512 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R (R Z7753 u64 64) u94 94),(R u68 Z165 68)⟩,⟨Z1132,(R Z5264 u103 103),Z1132,Z1132⟩,⟨(R u106 Z2177 106),Z6382,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2904,(R (R Z7134 u47 47) u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z373 68),Z4167,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),(R Z5413 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2334,Z6630,Z2334,Z2334⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7275 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4406 u93 93),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1642 96),Z5854,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2613,(R Z6839 u94 94),Z2613,Z2613⟩,⟨Z3296,Z7442,Z3296,Z3296⟩⟩,⟨⟨(R Z941 u27 27),Z4704,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1883 53),Z6142,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2739 117),(R Z6979 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3546,Z7586,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R Z7604 u64 64),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),Z4722,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6160 u47 47),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2744 117),(R Z6991 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3791,(R (R Z7759 u94 94) u110 110),(R u68 Z170 68)⟩,⟨Z1146,Z5285,Z1146,Z1146⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6400 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2909,(R Z7144 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z389 1),Z4175,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1369 91),(R (R Z5533 u93 93) u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2346 u110 110),(R Z6650 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7284 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4520 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5862,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2645,(R (R Z6847 u64 64) u94 94),Z2645,Z2645⟩,⟨(R u96 Z3303 96),(R Z7448 u94 94),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7645 u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z5079 u26 26),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6222 u47 47),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2781 117),Z7014,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3860,(R Z7784 u47 47),(R u65 Z218 65)⟩,⟨Z1172,(R (R Z5333 u26 26) u93 93),Z1172,Z1172⟩,⟨Z2224,Z6466,Z2224,Z2224⟩,⟨(R u121 Z2932 121),(R Z7192 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4236,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1390 91),(R Z5570 u93 93),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,(R (R Z6692 u47 47) u110 110),Z2465,Z2465⟩,⟨Z3103,(R Z7331 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u15 Z722 15),Z4596,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5986,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2671,Z6901,Z2671,Z2671⟩,⟨Z3353,(R Z7467 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R Z7681 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5143 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2053 u38 38),Z6286,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2820 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,Z3883,(R Z7824 u47 47),Z281⟩,⟨(R u96 Z1210 96),(R Z5383 u26 26),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2250,(R Z6518 u110 110),Z2250,Z2250⟩,⟨(R u57 Z2948 57),Z7227,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4282 u26 26),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1431 96),(R Z5739 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2498,(R Z6738 u94 94),Z2498,Z2498⟩,⟨Z3183,(R (R Z7396 u47 47) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z825 1),Z4645,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u103 103),Z6042,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2695,Z6930,Z2695,Z2695⟩,⟨Z3415,(R (R Z7485 u64 64) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3749,(R (R Z7731 u47 47) u64 64),(R u4 Z153 4)⟩,⟨Z1103,(R Z5202 u26 26),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6340 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2885 u64 64),(R Z7085 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4128 u26 26),(R (R Z7845 u64 64) u110 110),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5402 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2281 106),Z6578,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3011 57),(R Z7255 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4305 u26 26),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1569 15),Z5828,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2582,Z6800,Z2582,Z2582⟩,⟨Z3247,Z7425,Z3247,Z3247⟩⟩,⟨⟨Z903,Z4683,Z903,Z903⟩,⟨(R u68 Z1848 68),(R Z6098 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2718,(R Z6958 u64 64),Z2718,Z2718⟩,⟨Z3489,(R Z7538 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3587,(R Z7622 u64 64),(R u1 Z13 1)⟩,⟨Z966,Z4727,Z966,Z966⟩,⟨(R u102 Z1951 102),Z6170,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2749 117),(R (R Z6997 u94 94) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3803,(R (R (R Z7763 u47 47) u94 94) u110 110),(R u68 Z174 68)⟩,⟨Z1155,Z5296,Z1155,Z1155⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R u57 Z2916 57),(R Z7166 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4184,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R (R Z5538 u93 93) u103 103),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2373 u14 14) u38 38) u42 42),(R Z6662 u47 47),(R (R (R Z2373 u14 14) u38 38) u42 42),(R (R (R Z2373 u14 14) u38 38) u42 42)⟩,⟨Z3089,(R (R Z7289 u64 64) u110 110),Z3089,Z3089⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4528 u103 103),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1657 96),Z5866,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2658,(R Z6877 u64 64),Z2658,Z2658⟩,⟨Z3307,(R (R Z7452 u64 64) u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R (R Z7649 u47 47) u94 94),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5083 u26 26),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1998 u47 47),(R Z6232 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7021 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3866,(R Z7788 u47 47),(R Z249 u14 14)⟩,⟨Z1178,(R (R Z5337 u26 26) u93 93),Z1178,Z1178⟩,⟨Z2232,(R Z6482 u47 47),Z2232,Z2232⟩,⟨(R u121 Z2936 121),Z7197,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4240,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1394,(R Z5576 u93 93),Z1394,Z1394⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6702 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7343 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4608,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u106 Z1752 106),Z6002,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2675,(R Z6907 u94 94),Z2675,Z2675⟩,⟨Z3372,Z7472,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R Z7688 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z5163,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z2068 102),Z6298,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2834 117),Z7044,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z304,Z3902,(R (R Z7831 u47 47) u64 64),Z304⟩,⟨(R u96 Z1217 96),(R Z5389 u26 26),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2266 u42 42),(R Z6530 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7235 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4288 u26 26),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R Z5745 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2503 u110 110),(R Z6761 u47 47),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7402,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z849 65),Z4652,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u103 103),Z6058,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2703,Z6934,Z2703,Z2703⟩,⟨Z3422,(R Z7500 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3760,(R (R Z7738 u47 47) u94 94),(R u4 Z157 4)⟩,⟨(R Z1123 u94 94),(R Z5207 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,Z7112,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z353 4),(R Z4148 u103 103),(R (R Z7852 u47 47) u64 64),(R u4 Z353 4)⟩,⟨Z1316,(R Z5406 u26 26),Z1316,Z1316⟩,⟨Z2293,(R Z6597 u64 64),Z2293,Z2293⟩,⟨(R u121 Z3028 121),(R Z7261 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4310 u26 26),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1588 96),Z5839,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2601,(R Z6817 u64 64),Z2601,Z2601⟩,⟨Z3260,(R Z7430 u110 110),Z3260,Z3260⟩⟩,⟨⟨Z913,Z4690,Z913,Z913⟩,⟨(R u68 Z1857 68),Z6110,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6968 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3496,(R (R Z7565 u47 47) u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7633 u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z4732,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1963 102),Z6186,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2753,Z7002,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z181 1),Z3827,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u1 Z181 1)⟩,⟨Z1160,Z5305,Z1160,Z1160⟩,⟨(R Z2212 u47 47),(R Z6434 u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2921 57),Z7173,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4190 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),(R Z5555 u93 93),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,(R Z6672 u64 64),Z2439,Z2439⟩,⟨Z3095,(R Z7297 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z707 15),(R Z4536 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,Z6886,Z2662,Z2662⟩,⟨Z3311,(R Z7457 u110 110),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R Z7659 u64 64),Z35⟩,⟨(R u68 Z1015 68),(R Z5087 u26 26),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z6250,Z2030,Z2030⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7025,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z257,Z3875,(R (R Z7795 u47 47) u64 64),Z257⟩,⟨Z1182,(R (R Z5366 u26 26) u103 103),Z1182,Z1182⟩,⟨Z2237,(R Z6490 u64 64),Z2237,Z2237⟩,⟨(R u121 Z2940 121),(R Z7201 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4249,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5586 u93 93),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2480 u64 64),(R (R Z6708 u47 47) u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7353 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4620,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1771,(R Z6018 u47 47),Z1771,Z1771⟩,⟨Z2680,(R Z6913 u110 110),Z2680,Z2680⟩,⟨Z3378,(R Z7476 u47 47),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R (R Z7696 u64 64) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,Z5173,Z1081,Z1081⟩,⟨Z2073,(R Z6310 u94 94),Z2073,Z2073⟩,⟨(R u117 Z2847 117),Z7062,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3938,(R Z7836 u64 64),(R (R Z332 u79 79) u103 103)⟩,⟨Z1224,(R Z5394 u26 26),Z1224,Z1224⟩,⟨(R u106 Z2271 106),(R Z6546 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2979 121),Z7242,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4293 u26 26),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R Z5752 u103 103),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3233 u64 64),(R Z7410 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4668,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1827 4),Z6074,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,Z6940,Z2707,Z2707⟩,⟨Z3460,(R Z7509 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,(R (R Z7747 u64 64) u94 94),(R u68 Z162 68)⟩,⟨(R Z1127 u94 94),(R Z5261 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2166 106),Z6370,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2901,(R Z7125 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z367 68),Z4162,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,(R Z5410 u26 26),Z1334,Z1334⟩,⟨(R Z2319 u47 47),Z6610,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7269 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z599,(R Z4392 u93 93),Z599,Z599⟩,⟨(R u96 Z1639 96),Z5846,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2608,(R Z6828 u64 64),Z2608,Z2608⟩,⟨Z3292,(R Z7434 u94 94),Z3292,Z3292⟩⟩,⟨⟨Z917,Z4696,Z917,Z917⟩,⟨(R u68 Z1863 68),Z6126,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6973,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3505,(R Z7574 u110 110),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7641,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z5069,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6206,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2758 53),(R Z7006 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,Z7780,(R u65 Z206 65)⟩,⟨Z1165,Z5312,Z1165,Z1165⟩,⟨Z2220,Z6450,Z2220,Z2220⟩,⟨(R u57 Z2928 57),Z7186,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,Z4220,Z436,Z436⟩,⟨(R u91 Z1386 91),(R Z5563 u93 93),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6682,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3099,(R Z7306 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z713 15),(R Z4546 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5970,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2667,(R Z6897 u110 110),Z2667,Z2667⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R Z7674 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5113 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2039,Z6270,Z2039,Z2039⟩,⟨(R u53 Z2809 53),(R Z7030 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3879,(R (R Z7816 u47 47) u64 64),(R u78 Z268 78)⟩,⟨Z1198,(R (R Z5370 u26 26) u103 103),Z1198,Z1198⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u121 Z2944 121),Z7220,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4260 u26 26) u93 93),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1424 91),(R Z5730 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2488,Z6722,Z2488,Z2488⟩,⟨(R Z3179 u64 64),Z7365,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4636,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1788,(R Z6028 u64 64),Z1788,Z1788⟩,⟨Z2690,Z6917,Z2690,Z2690⟩,⟨Z3385,Z7481,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3738,(R Z7722 u64 64),(R u4 Z146 4)⟩,⟨Z1091,Z5186,Z1091,Z1091⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),Z7076,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4124,(R (R Z7841 u47 47) u64 64),(R u4 Z339 4)⟩,⟨Z1235,(R Z5398 u26 26),Z1235,Z1235⟩,⟨Z2276,(R Z6562 u94 94),Z2276,Z2276⟩,⟨(R u57 Z3000 57),(R Z7251 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z569,(R Z4300 u26 26),Z569,Z569⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z5818,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3243,Z7421,Z3243,Z3243⟩⟩,⟨⟨Z895,Z4678,Z895,Z895⟩,⟨(R u4 Z1834 4),(R Z6089 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2714,Z6944,Z2714,Z2714⟩,⟨Z3471,Z7520,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3784,(R Z7754 u94 94),(R u68 Z166 68)⟩,⟨Z1134,(R Z5266 u103 103),Z1134,Z1134⟩,⟨(R u106 Z2178 106),(R Z6386 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2905,(R Z7135 u94 94),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z377 68),Z4168,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,(R Z5414 u26 26),Z1338,Z1338⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,⟨Z3052,(R Z7277 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4408 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 Z1649 96),Z5855,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,(R Z6842 u94 94),Z2623,Z2623⟩,⟨(R u96 Z3297 96),(R Z7443 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R Z942 u27 27),Z4708,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1885 53),Z6146,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z6981 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3547,(R Z7587 u64 64),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3583,(R Z7617 u64 64),(R u1 Z10 1)⟩,⟨Z956,Z4724,Z956,Z956⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6162,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2745 117),(R Z6992 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3799,(R (R Z7760 u47 47) u94 94),(R u68 Z171 68)⟩,⟨Z1151,Z5288,Z1151,Z1151⟩,⟨(R u106 Z2186 106),Z6402,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2910,(R Z7151 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z392 1),Z4176,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),(R (R Z5534 u93 93) u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2351,(R Z6652 u64 64),Z2351,Z2351⟩,⟨Z3084,Z7285,Z3084,Z3084⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4522 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5863,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2646,(R Z6855 u64 64),Z2646,Z2646⟩,⟨Z3304,(R (R Z7449 u94 94) u110 110),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7646 u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5080 u26 26),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1981,(R Z6224 u47 47),Z1981,Z1981⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7015 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3861,Z7785,(R u65 Z219 65)⟩,⟨Z1174,(R (R Z5334 u26 26) u93 93),Z1174,Z1174⟩,⟨Z2225,Z6470,Z2225,Z2225⟩,⟨(R u121 Z2933 121),Z7193,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4237,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1391 91),(R Z5573 u93 93),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2467,(R Z6694 u110 110),Z2467,Z2467⟩,⟨Z3104,(R Z7333 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4600,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u102 Z1744 102),(R Z5990 u94 94),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2672,Z6902,Z2672,Z2672⟩,⟨Z3355,Z7468,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R (R Z7684 u64 64) u110 110),Z88⟩,⟨(R u117 Z1056 117),(R Z5145 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2055,(R Z6290 u64 64),Z2055,Z2055⟩,⟨(R u53 Z2821 53),(R Z7036 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3884,(R Z7826 u64 64),(R u15 Z289 15)⟩,⟨Z1212,(R Z5386 u26 26),Z1212,Z1212⟩,⟨Z2259,(R Z6522 u47 47),Z2259,Z2259⟩,⟨(R u57 Z2951 57),(R Z7228 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,(R Z4284 u26 26),Z546,Z546⟩,⟨(R u96 Z1432 96),(R Z5741 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2499,(R Z6745 u47 47),Z2499,Z2499⟩,⟨(R Z3205 u110 110),(R Z7397 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4647,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u103 103),Z6046,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2697,(R Z6931 u64 64),Z2697,Z2697⟩,⟨Z3417,(R Z7486 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R Z7735 u94 94),(R u4 Z154 4)⟩,⟨Z1114,(R Z5204 u26 26),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6342,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2892,(R Z7094 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z347 4),(R Z4134 u93 93),(R (R Z7847 u47 47) u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z5403 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2282 106),Z6582,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),(R (R Z7256 u64 64) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4306 u26 26),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1573 15),Z5831,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2598,Z6801,Z2598,Z2598⟩,⟨Z3257,Z7426,Z3257,Z3257⟩⟩,⟨⟨Z905,Z4684,Z905,Z905⟩,⟨(R u68 Z1851 68),(R Z6100 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z6961 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3491,(R Z7545 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R Z7626 u64 64),(R u1 Z14 1)⟩,⟨Z970,Z4729,Z970,Z970⟩,⟨(R u102 Z1954 102),Z6174,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2750 117),(R (R Z6998 u47 47) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z3806,(R (R Z7764 u94 94) u110 110),Z175⟩,⟨Z1156,Z5298,Z1156,Z1156⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R (R Z7169 u64 64) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4185,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5539 u93 93) u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2428,(R Z6664 u47 47),Z2428,Z2428⟩,⟨Z3090,(R Z7290 u47 47),Z3090,Z3090⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4530 u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5867,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2659,(R (R Z6882 u47 47) u64 64),Z2659,Z2659⟩,⟨(R u96 Z3308 96),Z7453,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7650 u94 94),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5084 u26 26),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2001 u47 47),Z6234,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2786 117),Z7022,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3868,(R Z7790 u64 64),(R (R Z250 u14 14) u38 38)⟩,⟨Z1179,(R (R Z5338 u26 26) u93 93),Z1179,Z1179⟩,⟨Z2233,(R Z6484 u47 47),Z2233,Z2233⟩,⟨(R u121 Z2937 121),(R Z7198 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4244,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R Z5577 u93 93),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6704 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7347,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4612,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6006,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2677,Z6908,Z2677,Z2677⟩,⟨Z3373,(R Z7473 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R Z7691 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1070 u93 93),Z5165,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z2070 102),Z6302,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2836 117),Z7047,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z310,Z3906,(R Z7832 u64 64),Z310⟩,⟨(R u96 Z1219 96),(R Z5390 u26 26),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2268 u42 42),(R Z6532 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2976 121),Z7236,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4290 u26 26),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z5748 u103 103),Z1450,Z1450⟩,⟨(R Z2504 u110 110),Z6762,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7404,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z854 65),Z4656,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z6062 u94 94),Z1818,Z1818⟩,⟨Z2704,(R Z6936 u94 94),Z2704,Z2704⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R Z7739 u94 94),(R u4 Z158 4)⟩,⟨(R Z1124 u94 94),(R Z5231 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z6354,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2898,Z7113,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z361 68),Z4154,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R Z5407 u26 26),Z1322,Z1322⟩,⟨Z2295,(R Z6600 u64 64),Z2295,Z2295⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7262 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4312 u26 26),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1597 91),Z5841,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2602,(R Z6819 u94 94),Z2602,Z2602⟩,⟨Z3261,(R Z7431 u47 47),Z3261,Z3261⟩⟩,⟨⟨Z914,Z4692,Z914,Z914⟩,⟨(R u68 Z1859 68),Z6114,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6970 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3498,(R Z7566 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7634,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5057 u26 26),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1966 102),Z6190,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2754 53),Z7003,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3828,(R (R Z7768 u64 64) u94 94),(R u1 Z182 1)⟩,⟨Z1161,Z5306,Z1161,Z1161⟩,⟨(R Z2215 u47 47),Z6442,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2922 57),Z7179,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4192 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1381 91),(R Z5557 u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2448 u103 103),(R Z6674 u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3096,Z7298,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z708 15),(R Z4540 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6892,Z2663,Z2663⟩,⟨Z3317,(R Z7458 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,(R Z7666 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5108 u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2035,(R Z6254 u94 94),Z2035,Z2035⟩,⟨Z2806,(R Z7026 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z262 78),Z3876,(R Z7796 u64 64),(R u78 Z262 78)⟩,⟨Z1186,(R (R Z5367 u26 26) u103 103),Z1186,Z1186⟩,⟨Z2238,(R Z6491 u64 64),Z2238,Z2238⟩,⟨(R u121 Z2941 121),(R Z7212 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4251,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5721 u103 103),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2485,(R Z6710 u64 64),Z2485,Z2485⟩,⟨Z3158,(R Z7356 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4624,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1773,(R Z6020 u47 47),Z1773,Z1773⟩,⟨Z2681,(R Z6914 u47 47),Z2681,Z2681⟩,⟨Z3380,Z7477,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z7702 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z5182,Z1087,Z1087⟩,⟨Z2076,Z6314,Z2076,Z2076⟩,⟨(R Z2857 u103 103),(R Z7065 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3942,(R (R Z7837 u47 47) u110 110),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1226 96),(R Z5395 u26 26),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2272 106),(R Z6550 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7245 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4294 u26 26),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,Z5792,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6779,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7416,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z887,Z4672,Z887,Z887⟩,⟨(R u4 Z1828 4),Z6078,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2709,Z6941,Z2709,Z2709⟩,⟨Z3462,Z7510,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,(R Z7748 u94 94),(R u68 Z163 68)⟩,⟨(R Z1128 u94 94),(R Z5262 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2171 106),Z6374,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2902,(R Z7127 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z371 68),Z4164,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),(R Z5411 u26 26),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2320,(R Z6618 u47 47),Z2320,Z2320⟩,⟨(R u121 Z3039 121),(R Z7271 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4396 u93 93),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1640 96),Z5852,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2610,(R Z6836 u47 47),Z2610,Z2610⟩,⟨(R u96 Z3294 96),Z7438,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z938 u27 27),Z4700,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),Z6134,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6976,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3531,Z7576,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7642 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5071,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1973 102),Z6210,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2760 53),Z7007,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R Z7781 u64 64),(R u65 Z212 65)⟩,⟨Z1166,(R (R (R Z5329 u26 26) u93 93) u103 103),Z1166,Z1166⟩,⟨Z2221,(R Z6454 u94 94),Z2221,Z2221⟩,⟨(R u57 Z2929 57),(R Z7187 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,Z4224,Z440,Z440⟩,⟨(R u91 Z1387 91),(R Z5564 u93 93),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6686 u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3100,Z7318,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z716 15),(R Z4548 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1736 u42 42),Z5974,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,(R Z6898 u47 47),Z2668,Z2668⟩,⟨Z3341,Z7462,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,(R Z7677 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5114 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2040,Z6274,Z2040,Z2040⟩,⟨(R u53 Z2810 53),(R (R Z7031 u47 47) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3880,(R Z7817 u64 64),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1203 u32 32),(R (R Z5371 u26 26) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨(R u121 Z2945 121),(R Z7224 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,(R (R Z4272 u26 26) u103 103),Z523,Z523⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5734 u103 103),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2489,(R Z6728 u47 47),Z2489,Z2489⟩,⟨(R Z3180 u64 64),(R Z7367 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4638,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨Z2691,(R Z6922 u94 94),Z2691,Z2691⟩,⟨Z3388,(R Z7482 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3739,Z7725,(R u4 Z147 4)⟩,⟨Z1093,Z5192,Z1093,Z1093⟩,⟨(R u57 Z2100 57),Z6330,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R Z7079 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4125 u26 26),(R Z7842 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R Z5399 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2278,(R (R Z6566 u64 64) u94 94),Z2278,Z2278⟩,⟨(R u57 Z3001 57),(R Z7252 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4302 u26 26),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,⟨Z2560,(R Z6790 u47 47),Z2560,Z2560⟩,⟨Z3244,(R Z7422 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z897,Z4679,Z897,Z897⟩,⟨(R u4 Z1836 4),(R Z6090 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,(R Z6945 u64 64),Z2715,Z2715⟩,⟨Z3472,(R Z7525 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3786,(R (R Z7755 u94 94) u110 110),(R u68 Z167 68)⟩,⟨Z1135,(R Z5267 u103 103),Z1135,Z1135⟩,⟨(R u106 Z2182 106),(R Z6390 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2906,(R (R Z7136 u64 64) u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z378 68),Z4170,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),(R Z5415 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2342 u110 110),(R Z6638 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3072,(R Z7279 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z679 78),(R Z4412 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1650 96),Z5856,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2634,(R Z6843 u94 94),Z2634,Z2634⟩,⟨(R u96 Z3299 96),(R Z7444 u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u91 Z948 91),Z4716,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1887 53),Z6150,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2741 117),(R Z6982 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3548,(R Z7588 u94 94),Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34196 ok34196)
