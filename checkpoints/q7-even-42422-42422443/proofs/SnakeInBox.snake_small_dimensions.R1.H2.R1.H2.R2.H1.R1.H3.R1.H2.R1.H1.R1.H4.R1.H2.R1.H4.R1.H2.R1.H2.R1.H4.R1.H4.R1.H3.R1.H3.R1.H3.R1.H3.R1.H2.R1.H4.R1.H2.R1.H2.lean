import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s25127 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 963870384741597238) (lf 286725) (lf 286725)) (node (lf 1044936279962468516) (lf 8412634134196832010298) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 101553310987325458780586000) (lf 6789068428839538032652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 7674701303260138422298) (lf 8121131109) (lf 8121131109))) (node (node (lf 5167489035) (lf 136348502523988) (lf 5167489035) (lf 5167489035)) (node (lf 34638441930775) (lf 9298167932724164952142) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 882782498953134092) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104597409980) (lf 972881979022753840) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 963870385950048390) (lf 8486340038001930223660) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 1022405085873045518) (lf 8523341879) (lf 8523341879)) (node (lf 6510321745) (lf 6789077440436839301140) (lf 6510321745) (lf 6510321745)) (lf 3522871)) (node (node (lf 6375563287) (lf 123151745450036) (lf 6375563287) (lf 6375563287)) (node (lf 14027399365) (lf 1022424878559035428) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 1044916484390486036) (lf 16712016073) (lf 16712016073)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1008908580038639674) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 8412724206189379584058) (lf 33538393350157) (lf 33538393350157)) (node (lf 5704933443) (lf 7231799293808627335180) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 855771894291759136) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731791) (lf 1035951068658057312) (lf 2214731791) (lf 2214731791)) (node (lf 9076653868811560468630) (lf 1135033558256894036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 8191020979543525720078) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 211114689265784) (lf 7969885253729721565240) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 10805780629) (lf 1116987273641623596) (lf 10805780629) (lf 10805780629)) (node (lf 12752224416) (lf 1022431474555158548) (lf 12752224416) (lf 12752224416)) (node (lf 827491) (lf 6789122476433113088020) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 15100813457) (lf 1117019159478976564) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 124808529051696) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 720658409925640214) (lf 1663147) (lf 1663147)) (lf 3244417))) (node (node (node (lf 1630343) (lf 1008918475777507404) (lf 1630343) (lf 1630343)) (node (lf 1062952877763625100) (lf 1008918473160163404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 7305631306099873546252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 7969930276531855818784) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1135033558995271782) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 9371972933313251541088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 7305604285601620901902) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326231) (lf 882809986743828542) (lf 3326231) (lf 3326231))) (node (node (lf 1812111373) (lf 9371981911925203976236) (lf 1812111373) (lf 1812111373)) (node (lf 918844288368394372) (lf 82470016614422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 7674584206371291693076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145)) (node (node (lf 774711505958748292) (lf 9298077847537477845046) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886822541) (lf 1044959920871243838) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 7969849206241004863510) (lf 16980484301) (lf 16980484301)) (lf 1035922481221517356))) (node (node (node (lf 1384601) (lf 1117005966212005966) (lf 1384601) (lf 1384601)) (node (lf 3959873587) (lf 9150611993433217990732) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 999876089398820876) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521933496) (lf 7010609514903689986084) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5704458261) (lf 1135001672419278892) (lf 5704458261) (lf 5704458261)) (node (lf 4094124077) (lf 1022401787203895308) (lf 4094124077) (lf 4094124077)) (node (lf 15101321423) (lf 8191183109130111352846) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 8191327260602071187536) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020239933460) (lf 1135009369000722484) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 8486466157489704943750) (lf 1022407286104293408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 7969840197942238478356) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)) (node (node (lf 8486322021408760414342) (lf 9150593966940080570422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122609573945547) (lf 124809066020952) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 7969714100451206758426) (lf 811059) (lf 811059)) (lf 123151745187847)))) (node (node (node (node (lf 1335429) (lf 1026920779524898870) (lf 1335429) (lf 1335429)) (node (lf 1417387) (lf 9371864826031473524794) (lf 1417387) (lf 1417387)) (node (lf 15101206735) (lf 7305577262904345001996) (lf 15101206735) (lf 15101206735)) (node (lf 8389566549) (lf 882790195534528538) (lf 8389566549) (lf 8389566549))) (node (node (lf 774698310208405636) (lf 139647037456468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 1008923970718318676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 936825694481678348) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523604031) (lf 7010609525898806263864) (lf 8523604031) (lf 8523604031))) (node (node (lf 3825410071) (lf 8265060173910305767468) (lf 3825410071) (lf 3825410071)) (node (lf 1564855) (lf 1022431474152505358) (lf 1564855) (lf 1564855)) (node (lf 6510288929) (lf 8191029990041315360788) (lf 6510288929) (lf 6510288929)) (lf 3359035)) (node (node (lf 4228046863) (lf 139646433132596) (lf 4228046863) (lf 4228046863)) (node (lf 15638077641) (lf 1044959919126413348) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 6936669408524805292054) (lf 893027) (lf 893027)) (lf 3416479))) (node (node (node (lf 565253) (lf 1116994971095728186) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 9371954898024021098554) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 693631311650439180) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8191183119025716002848) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 1135030260460388448) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 8412724221582542372950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967005339) (lf 6789077437138304417806) (lf 14967005339) (lf 14967005339)) (node (lf 3449251) (lf 972878680756518968) (lf 3449251) (lf 3449251))) (node (node (lf 14563942553) (lf 8412679162496524402732) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 1044959918052671508) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 7305631310497920057364) (lf 1859779) (lf 1859779)) (lf 3440975)) (node (node (lf 11208532131) (lf 1144050653250650164) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1022420481854636088) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 747680007689912342) (lf 7315693645) (lf 7315693645)) (lf 819749699107340332))) (node (node (node (lf 1106053) (lf 1117004866700378188) (lf 1106053) (lf 1106053)) (node (lf 12752076966) (lf 1135019264605585484) (lf 12752076966) (lf 12752076966)) (node (lf 52232775721031) (lf 8191075021639542636556) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 999887084515459104) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403094675) (lf 1135043454599921784) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9372063005305799114848) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 6125039686479826386958) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 972881979291402302) (lf 3490077) (lf 3490077))) (node (node (lf 6241345549) (lf 918834384642424884) (lf 6241345549) (lf 6241345549)) (node (lf 1026932878649892996) (lf 1022405086678351898) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 828743699055116308) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 1026915284316102788) (lf 9371873831031705026614) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1062963875027697804) (lf 124807723843652) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 7969885235038023893014) (lf 7449927759) (lf 7449927759)) (lf 1135001673158066220))) (node (node (node (lf 1006739467) (lf 1144027563976278094) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 9372062994310682837068) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 7674674273965792755724) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121530463204868280) (lf 855774095328395300) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 83572884127876) (lf 819749695819005996) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570810925) (lf 1022418279878557708) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 8191201123528620867598) (lf 140202833862863) (lf 140202833862863)) (lf 3260721)) (node (node (lf 2214813719) (lf 963882476215304244) (lf 2214813719) (lf 2214813719)) (node (lf 5973286983) (lf 1022424878290599968) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 7969849205141493235732) (lf 15638257893) (lf 15638257893)) (lf 3482023)) (node (node (lf 3288670245) (lf 9150611981338590085174) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945487) (lf 5460875833932270125068) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 6789140494130157486106) (lf 2007267) (lf 2007267)) (lf 136348502523956)))) (node (node (node (node (lf 1335431) (lf 1135007170581987382) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 1008908577555513402) (lf 1400995) (lf 1400995)) (node (lf 15101206733) (lf 8191020978444014092300) (lf 15101206733) (lf 15101206733)) (node (lf 7852433461) (lf 972862188082102298) (lf 7852433461) (lf 7852433461))) (node (node (lf 918828891648401540) (lf 1117010364258517078) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015777091735) (lf 1135024762163740756) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 1044912086343974924) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114775742) (lf 7969849224932702535736) (lf 17114775742) (lf 17114775742))) (node (node (lf 5972893717) (lf 9371864818334892130348) (lf 5972893717) (lf 5972893717)) (node (lf 140200551866551) (lf 1022405086275698708) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025113761) (lf 6789095454835348815892) (lf 123710025113761) (lf 123710025113761)) (lf 3506491)) (node (node (lf 10551960966120767406094) (lf 1144031961552699444) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 13893214411) (lf 1022425978204897318) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 8191048005539336503318) (lf 811051) (lf 811051)) (lf 3539325))) (node (node (node (lf 1613957) (lf 1144016568860000314) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 9371981919621785370682) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369477) (lf 693631314603229196) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114800375) (lf 8191201133424225517600) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 1035953267681312868) (lf 5436219409) (lf 5436219409)) (node (lf 12416639129) (lf 9371954913417183887446) (lf 12416639129) (lf 12416639129)) (node (lf 14899822746) (lf 7969669057857863204878) (lf 14899822746) (lf 14899822746)) (node (lf 3260681) (lf 7969876248729490063420) (lf 3260681) (lf 3260681))) (node (node (lf 483355) (lf 8412724198492798189612) (lf 483355) (lf 483355)) (node (lf 14161600707) (lf 1022408384944848918) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 8191075026037589147668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 8412553067204515938358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 1044959920468590648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 7969822184643240591382) (lf 7315497005) (lf 7315497005)) (lf 918828890909671468))) (node (node (node (lf 1646727) (lf 1144026464464650316) (lf 1646727) (lf 1646727)) (node (lf 104465014505614) (lf 9150548943038434689100) (lf 104465014505614) (lf 104465014505614)) (node (lf 52232641372183) (lf 7231862344203410636812) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643491687329514818043960) (lf 855774093315014692) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 1144052852743716988) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221082) (lf 9298276031209849946212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701903) (lf 7010483402019495477262) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490079) (lf 8191291225207982391364) (lf 3490079) (lf 3490079))) (node (node (lf 6241394709) (lf 1135007169977434164) (lf 6241394709) (lf 6241394709)) (node (lf 127007486189767) (lf 1022418280818081818) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 81370034864148) (lf 135805324288167) (lf 135805324288167)) (lf 3506533)) (node (node (lf 11342766243) (lf 1135007169977679926) (lf 11342766243) (lf 11342766243)) (node (lf 52232238784583) (lf 1022435875957178438) (lf 52232238784583) (lf 52232238784583)) (node (lf 1933544) (lf 8191327228716233981974) (lf 1933544) (lf 1933544)) (lf 100064484048948))) (node (node (node (lf 13624254603) (lf 123151745449989) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1026933971449708622) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 7674692288364302270476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 972867685640241188) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 8486322023603420708908) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 1022424876948422668) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621446862) (lf 882783598464761870) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3391797)) (node (node (lf 2214780943) (lf 1135019264605519924) (lf 2214780943) (lf 2214780943)) (node (lf 7047028805) (lf 124805307924512) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 8191237155624174780436) (lf 15638257865) (lf 15638257865)) (lf 3473779)) (node (node (lf 7046832169) (lf 9371981917422762115126) (lf 7046832169) (lf 7046832169)) (node (lf 999913480378728646) (lf 6789041407241773760524) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2023635) (lf 828746997589999642) (lf 2023635) (lf 2023635)) (lf 139646432870407)))) (node (node (node (node (lf 1597579) (lf 918836587491065914) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 8265105217603160948794) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 6051207673089068548108) (lf 15101206673) (lf 15101206673)) (node (lf 138555110105316) (lf 7010501426313609642016) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892706443) (lf 1144031962022789206) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 1135030259721961556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 6051198666989325418510) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523849849) (lf 7305793459875714990136) (lf 8523849849) (lf 8523849849))) (node (node (lf 10268893333) (lf 9298086849239174463532) (lf 10268893333) (lf 10268893333)) (node (lf 12819341473) (lf 1022420479438716948) (lf 12819341473) (lf 12819341473)) (node (lf 123709958062240) (lf 693635712649740308) (lf 123709958062240) (lf 123709958062240)) (lf 3195205)) (node (node (lf 270361) (lf 1144037459110920244) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 124806918242352) (lf 1663171) (lf 1663171)) (node (lf 1941707) (lf 6936696430122569564182) (lf 1941707) (lf 1941707)) (lf 3441023))) (node (node (node (lf 581639) (lf 112159112200268) (lf 581639) (lf 581639)) (node (lf 1062952877763674276) (lf 927853679062138956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 6789122472035066576908) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 7674728328156437577760) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715085) (lf 1144039658604183652) (lf 10805715085) (lf 10805715085)) (node (lf 1116994424628641944) (lf 9372062999808240975958) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321749) (lf 693632411162066958) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 8191291220809935880252) (lf 3162391) (lf 3162391))) (node (node (lf 2214813717) (lf 8486529189186280128556) (lf 2214813717) (lf 2214813717)) (node (lf 46734412161093) (lf 1022424877619511318) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 6936714443421567451156) (lf 130307766132933) (lf 130307766132933)) (lf 3473751)) (node (node (lf 88253503491431971867082756) (lf 918834385179476022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114897932) (lf 1044959920737026108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941677) (lf 7674692293861860409366) (lf 1941677) (lf 1941677)) (lf 1008900883457245228))) (node (node (node (lf 1646725) (lf 963883578881130574) (lf 1646725) (lf 1646725)) (node (lf 1369121227708629008) (lf 9150593979034708475980) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038389123694614) (lf 828739301008605196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238713) (lf 6936804524210208047140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 94563637559340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9372081032898448162936) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 8191075022739054264334) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 972886377337913414) (lf 3162407) (lf 3162407))) (node (node (lf 4093812749) (lf 1008908577555300404) (lf 4093812749) (lf 4093812749)) (node (lf 7896134315035445444742) (lf 1022431474957811738) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108013067185963174) (lf 7231952420594004721684) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424615)) (node (node (lf 15503532199) (lf 9150548930943806783542) (lf 15503532199) (lf 15503532199)) (node (lf 52232104501263) (lf 124808529150032) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 6789122479731647971354) (lf 958547) (lf 958547)) (lf 113258623778868))) (node (node (node (lf 11476885643) (lf 125353251864660) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 9298122896727891165262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 7969849200743446724620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980541676) (lf 101161244229680) (lf 16980541676) (lf 16980541676))) (node (node (lf 819738705199775878) (lf 7527109346167288709164) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 124803965747212) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 8191327224318187470862) (lf 6510338129) (lf 6510338129)) (lf 3522869)) (node (node (lf 6375612431) (lf 1008919572671742004) (lf 6375612431) (lf 6375612431)) (node (lf 13490512069) (lf 124805575999524) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 936830092528189460) (lf 16712016101) (lf 16712016101)) (lf 3408249)) (node (node (lf 15637749927) (lf 7600977394952135344186) (lf 15637749927) (lf 15637749927)) (node (lf 999912930287337614) (lf 5682263784414951669772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1728691) (lf 828747000005984282) (lf 1728691) (lf 1728691)) (lf 918834388467810358))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532012037) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8486421110491804434490) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 6936642381429482881036) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121131093) (lf 7969849208440028119066) (lf 8121131093) (lf 8121131093))) (node (node (lf 5167521805) (lf 138547391594580) (lf 5167521805) (lf 5167521805)) (node (lf 31339772698647) (lf 9371954909019137376334) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 8191237151226128269324) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 104459779162160) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 9297996777246626889772) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 124804099604494) (lf 12819325111) (lf 12819325111)) (node (lf 6510321697) (lf 6936651393026784149524) (lf 6510321697) (lf 6510321697)) (lf 3227961)) (node (node (lf 4228079631) (lf 125351037141044) (lf 4228079631) (lf 4228079631)) (node (lf 14564270277) (lf 1022425978070679588) (lf 14564270277) (lf 14564270277)) (node (lf 16712016041) (lf 5903651740395191353366) (lf 16712016041) (lf 16712016041)) (lf 3219847))) (node (node (node (lf 106501) (lf 1008908580172857402) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 8486511182484352008250) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933395) (lf 7969669056758351577100) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 87967104630816) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473615) (lf 1117015861816655968) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 1135043453861691476) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 5682272792713718054926) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 211114555015264) (lf 8191246182614638837816) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 12416393365) (lf 1135001672419541036) (lf 12416393365) (lf 12416393365)) (node (lf 12752191648) (lf 972858890016981012) (lf 12752191648) (lf 12752191648)) (node (lf 843875) (lf 6936696429023057936404) (lf 843875) (lf 843875)) (lf 3440973)) (node (node (lf 123156108083344) (lf 1135033558256894004) (lf 123156108083344) (lf 123156108083344)) (node (lf 42336231399437) (lf 124809065988144) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 8191075027137100775446) (lf 129757540335786) (lf 129757540335786)) (lf 3277185))) (node (node (node (lf 204817) (lf 1026932874152804428) (lf 204817) (lf 204817)) (node (lf 12819194023) (lf 1026932871938080844) (lf 12819194023) (lf 12819194023)) (node (lf 102762974726246480931749908) (lf 7674566187574735667212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 936836689597956128) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1144040758115811430) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 9298194964217533874272) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 7969687072256372719630) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 7969885257028256448574) (lf 3375389) (lf 3375389))) (node (node (lf 4093861909) (lf 9298276000423524368428) (lf 4093861909) (lf 4093861909)) (node (lf 8412634141899923931268) (lf 124804636835862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 738671708923527188) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293529)) (node (node (lf 8412490009117514285188) (lf 9371864823832450269238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062963875027697860) (lf 1022425980218163268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484269) (lf 855766398747000854) (lf 16980484269) (lf 16980484269)) (lf 1116987274514333740))) (node (node (node (lf 1646745) (lf 1117005966346223694) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 9371972922318135263308) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 6936804511016068513804) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 846766896073637924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704687637) (lf 1144008871808237612) (lf 5704687637) (lf 5704687637)) (node (lf 68723570860077) (lf 1022405085738827788) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603743) (lf 7010609502809062080526) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 999913472794525776) (lf 3522861) (lf 3522861))) (node (node (lf 10478164998020239933452) (lf 1144016568389681204) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1646665) (lf 1022408385615937568) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 846758099980615700) (lf 57731273498697) (lf 57731273498697)) (lf 3457387)) (node (node (lf 1384489) (lf 9298167919530025418806) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1044959922616074328) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 720660608948895770) (lf 679987) (lf 679987)) (lf 125353251864628)))) (node (node (node (node (lf 1597573) (lf 1035927978779656246) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 8265069188806141919290) (lf 11611234467) (lf 11611234467)) (node (lf 14027448465) (lf 7674512144379207122956) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 891797394789285914) (lf 8389566517) (lf 8389566517))) (node (node (lf 918813498284261508) (lf 1008923973201428566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 1026938369496236116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 8191291194421656813580) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 115457101795695841518534718) (lf 7231970454783723536440) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972893719) (lf 8412634126500250615852) (lf 5972893719) (lf 5972893719)) (node (lf 17114325175) (lf 124804099964942) (lf 17114325175) (lf 17114325175)) (node (lf 6510223393) (lf 5903651739295679725588) (lf 6510223393) (lf 6510223393)) (lf 3391803)) (node (node (lf 6375530511) (lf 1008923970718318644) (lf 6375530511) (lf 6375530511)) (node (lf 15638143177) (lf 1022418281623388198) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 7010456384819777716246) (lf 893003) (lf 893003)) (lf 3441021))) (node (node (node (lf 1155205) (lf 1116994971229945914) (lf 1155205) (lf 1155205)) (node (lf 103915460059301) (lf 8486529196882861523002) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 6789095450437302304780) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 7010609512704666730528) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1144037459580928096) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289750265880) (lf 8486511197877514797142) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14966939803) (lf 6936651389728249266190) (lf 14966939803) (lf 14966939803)) (node (lf 3383707) (lf 8191327247407931654200) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 9150548925446248644652) (lf 14564139161) (lf 14564139161)) (node (lf 13624713411) (lf 1022401787874983958) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 7674566191972782178324) (lf 1859747) (lf 1859747)) (lf 3457359)) (node (node (lf 11476967587) (lf 1144052852273938484) (lf 11476967587) (lf 11476967587)) (node (lf 59929625501773) (lf 1022421581366280248) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315693613) (lf 846759197344661526) (lf 7315693613) (lf 7315693613)) (lf 819749699241558060))) (node (node (node (lf 1187975) (lf 1117004866834595916) (lf 1187975) (lf 1187975)) (node (lf 11409866894) (lf 1144026463994544204) (lf 11409866894) (lf 11409866894)) (node (lf 52232775720983) (lf 8560009903114404757516) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032761) (lf 1044923081460252704) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013707411) (lf 1144050653720461432) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 9372081019704308629600) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 720654008926339086) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 8191327250706466537534) (lf 3522845) (lf 3522845))) (node (node (lf 6241624091) (lf 100061195714612) (lf 6241624091) (lf 6241624091)) (node (lf 1630279) (lf 1022407285701640218) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 846758097833033748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845)) (node (node (lf 1368103) (lf 1008906378532257846) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1022439174357893188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735119) (lf 891795195766030358) (lf 8523735119) (lf 8523735119)) (lf 1144008872278605868))) (node (node (node (lf 9597722763) (lf 1144027564110495822) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 9372081008709192351820) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 828739303424589836) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 8191210142822503530532) (lf 1024123) (lf 1024123))) (node (node (lf 10000416900) (lf 7896026213243641315372) (lf 10000416900) (lf 10000416900)) (node (lf 8389107765) (lf 846753702403866636) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 7969849201842958352398) (lf 14967038159) (lf 14967038159)) (lf 3309873)) (node (node (lf 2214813711) (lf 1008918473160097844) (lf 2214813711) (lf 2214813711)) (node (lf 7047028807) (lf 1022425977802244128) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 855765299235373076) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 3825541157) (lf 9298185933928534933558) (lf 3825541157) (lf 3825541157)) (node (lf 122609439695047) (lf 5682236762817187397644) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007251) (lf 7010501423015074758682) (lf 2007251) (lf 2007251)) (lf 138547391594548)))) (node (node (node (node (lf 1597575) (lf 1135007170716205110) (lf 1597575) (lf 1597575)) (node (lf 1532075) (lf 1035930175722389562) (lf 1532075) (lf 1532075)) (node (lf 123709085556881) (lf 8559955859918876213260) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980582645) (lf 999883785980575770) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 1117010364392734806) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1026943867054456916) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 5534689832924518449166) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204243140798) (lf 855785090444673080) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3825475609) (lf 927836086876094508) (lf 3825475609) (lf 3825475609)) (node (lf 17114325179) (lf 1022407285298987028) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 6936669407425293664276) (lf 123709622460577) (lf 123709622460577)) (lf 3522875)) (node (node (lf 10551960982613844508694) (lf 1026943867054456884) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1679563) (lf 1022435873809694758) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 6125039690877872898070) (lf 614443) (lf 614443)) (lf 3359103))) (node (node (node (lf 122887) (lf 1144016568994218042) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 9298276008120105762874) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 8191048000041778364428) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 7969849211738563002400) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1117018060839911524) (lf 9731956877) (lf 9731956877)) (node (lf 16711622839) (lf 9150611998930776129622) (lf 16711622839) (lf 16711622839)) (node (lf 14094516378) (lf 675618015605342222) (lf 14094516378) (lf 14094516378)) (node (lf 3293449) (lf 7969885255928744820796) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 9150593961442522431532) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 124804636475414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 8560009907512451268628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133)) (node (node (lf 1351717) (lf 8486340043499488362550) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 1022421581634715708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941733) (lf 8191183113528157863958) (lf 1941733) (lf 1941733)) (lf 94566926155820))) (node (node (node (lf 1187973) (lf 1144026464598868044) (lf 1187973) (lf 1187973)) (node (lf 1369121227708629008) (lf 9298122895628379537484) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038939215151174) (lf 738667310877016076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456473) (lf 936838887815643172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161207443) (lf 1144052852877934716) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844155546) (lf 9372063007504822370404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510338127) (lf 7305631307199385174030) (lf 6510338127) (lf 6510338127)) (node (lf 3522847) (lf 972885277826285636) (lf 3522847) (lf 3522847))) (node (node (lf 4093911053) (lf 1144014369366392884) (lf 4093911053) (lf 4093911053)) (node (lf 127008023060679) (lf 1022420479841370138) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 999880487445331988) (lf 128108608413863) (lf 128108608413863)) (lf 3539301)) (node (node (lf 100616656707747) (lf 1144014369366638646) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535523106831) (lf 124807858061382) (lf 44535523106831) (lf 44535523106831)) (node (lf 1933520) (lf 999881586957320214) (lf 1933520) (lf 1933520)) (lf 102263507337268))) (node (node (node (lf 10403045515) (lf 123154228576340) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 1135020364117213262) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 846753701934104588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389369917) (lf 7969885243834116915238) (lf 8389369917) (lf 8389369917))) (node (node (lf 84023517546404981246148614) (lf 9150404810258172526636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100906021037) (lf 1022425976460066828) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 7969885230639977381902) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 4228128791) (lf 1144026463994478644) (lf 4228128791) (lf 4228128791)) (node (lf 5973352521) (lf 1022439171941974048) (lf 5973352521) (lf 5973352521)) (node (lf 15638257833) (lf 891794096254402580) (lf 15638257833) (lf 15638257833)) (lf 3506547)) (node (node (lf 7046897705) (lf 9298276005921082507318) (lf 7046897705) (lf 7046897705)) (node (lf 936862535504150670) (lf 6936615359831718608908) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023603) (lf 846761396367917082) (lf 2023603) (lf 2023603)) (lf 139647037456436)))) (node (node (node (node (lf 1335443) (lf 927843786745823290) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8486466146488078221370) (lf 1417261) (lf 1417261)) (node (lf 8265082710607389065360) (lf 6789077436038792790028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 738678305993293856) (lf 2023543) (lf 2023543))) (node (node (lf 927820697673220230) (lf 1144031962157006934) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653869361651925142) (lf 1144037459110920276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930329) (lf 6936642382528994508814) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523849825) (lf 7674728341350577111096) (lf 8523849825) (lf 8523849825))) (node (node (lf 10805780631) (lf 963864884029325356) (lf 10805780631) (lf 10805780631)) (node (lf 12819308705) (lf 1022421578950361108) (lf 12819308705) (lf 12819308705)) (node (lf 123709957996704) (lf 8191048004439824875540) (lf 123709957996704) (lf 123709957996704)) (lf 3260741)) (node (node (lf 270353) (lf 1117018059967332404) (lf 270353) (lf 270353)) (node (lf 1663115) (lf 124807186710576) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 7010483406417541988374) (lf 1941675) (lf 1941675)) (lf 3473791))) (node (node (node (lf 1171591) (lf 112159246417996) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 7896134317226884448332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132995510293) (lf 6936696424625011425292) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783959) (lf 7969876233336327274528) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 1144039658738401380) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 9372081014206750490710) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 6789095451536813932558) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227927) (lf 8191327249606954909756) (lf 3227927) (lf 3227927))) (node (node (lf 2214813709) (lf 9150611975841031946284) (lf 2214813709) (lf 2214813709)) (node (lf 55530505183301) (lf 1022425977131155478) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 7010501419716539875348) (lf 130307766132901) (lf 130307766132901)) (lf 3490135)) (node (node (lf 88255274378863047984037892) (lf 7896125297933001785398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082829) (lf 1022424880303865918) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 7969840199041750106134) (lf 16980484325) (lf 16980484325)) (lf 1008900883591462956))) (node (node (node (lf 1253521) (lf 963883579015348302) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 9298167931624653324364) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 846753699786522636) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905641107641) (lf 7010591500505180471332) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1220629) (lf 1008900880973856812) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 1022395190134030348) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523604055) (lf 8560009904213916385294) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 8191327255104513048646) (lf 3260711) (lf 3260711))) (node (node (lf 6241296397) (lf 1026922976333217844) (lf 6241296397) (lf 6241296397)) (node (lf 8486430125394151096454) (lf 124804905271322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1044962122311188646) (lf 7969822183543728963604) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457383)) (node (node (lf 127005875314855) (lf 9371909859828724056118) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465414) (lf 1022439175163199568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 6936696432321592819738) (lf 974947) (lf 974947)) (lf 8926167092))) (node (node (node (lf 13624369291) (lf 125353386082388) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 9371909873022863589454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 855760901188861964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104597409980) (lf 855787287454646320) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 963853893275631750) (lf 837764094328520748) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341815) (lf 1022439170599796748) (lf 4228341815) (lf 4228341815)) (node (lf 6510338081) (lf 999877188910809102) (lf 6510338081) (lf 6510338081)) (lf 3359031)) (node (node (lf 6375858209) (lf 1117005965339246644) (lf 6375858209) (lf 6375858209)) (node (lf 14027399367) (lf 1022418281489170468) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 972858889547218964) (lf 15638241481) (lf 15638241481)) (lf 3424633)) (node (node (lf 12416524453) (lf 918836584202731578) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 7674692296060883664922) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 927841587722567734))))) (node (node (node (node (node (lf 1138821) (lf 1008906378532012039) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 9150503897146556252218) (lf 3959791659) (lf 3959791659)) (node (lf 14027448525) (lf 7010429357724455305228) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 855768597770256410) (lf 8121131061) (lf 8121131061))) (node (node (lf 5167751181) (lf 138547525812308) (lf 5167751181) (lf 5167751181)) (node (lf 34638307680295) (lf 9298185947122674466894) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 891789698207891468) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523735135) (lf 107758314094640) (lf 8523735135) (lf 8523735135))) (node (node (lf 1677910037) (lf 918828887621337132) (lf 1677910037) (lf 1677910037)) (node (lf 1564859) (lf 1022420479036063758) (lf 1564859) (lf 1564859)) (node (lf 6510288977) (lf 7010438369321756573716) (lf 6510288977) (lf 6510288977)) (lf 3277113)) (node (node (lf 6375563279) (lf 136347495596084) (lf 6375563279) (lf 6375563279)) (node (lf 15638012101) (lf 1022435873675477028) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 693636809208578070) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375485))) (node (node (node (lf 172037) (lf 1026922978548154426) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 9150593969139103825978) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761491) (lf 675616916093714444) (lf 1761491) (lf 1761491)) (node (lf 8523800679) (lf 7969822190140798730272) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957263) (lf 1117015861950873696) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136309) (lf 1144050653250650196) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 5903633721598635327502) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162371) (lf 7969930289725995352120) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 1144008871808499756) (lf 14563877013) (lf 14563877013)) (node (lf 12617973920) (lf 1022435872601735188) (lf 12617973920) (lf 12617973920)) (node (lf 1876195) (lf 7010483405318030360596) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 1335331) (lf 1144040757645852724) (lf 1335331) (lf 1335331)) (node (lf 51132458688525) (lf 15234465840) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 8560009908611962896406) (lf 1941613) (lf 1941613)) (lf 3342721))) (node (node (node (lf 598033) (lf 1035940073407561804) (lf 598033) (lf 598033)) (node (lf 12819193999) (lf 1035940071327039564) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400518164) (lf 7969714092754625363980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 972865486616985632) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1144040758250029158) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 9371981940512506298464) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369941) (lf 693632414114856974) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 7969930293024530235454) (lf 3440925) (lf 3440925))) (node (node (lf 6241345557) (lf 9372062976718496792620) (lf 6241345557) (lf 6241345557)) (node (lf 1026930679425286276) (lf 999881587292880918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 8191093040436098662420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 8265069186607118663734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 936861435992506508) (lf 1022431477776384068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 8191210135125922136086) (lf 15906480301) (lf 15906480301)) (lf 1116987274648551468))) (node (node (node (lf 1646761) (lf 1135020364721520718) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 9298194953222417596492) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 7010591487311040937996) (lf 135804250415303) (lf 135804250415303)) (node (lf 9187586568371679461560) (lf 8191201135623248773156) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 83418980840614172431630340) (lf 7527091331768779194412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107771) (lf 1022408384273760268) (lf 8389107771) (lf 8389107771)) (node (lf 123710025162959) (lf 7674692289463813898254) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 999917870841036888) (lf 3178801) (lf 3178801))) (node (node (lf 10478164998019837231116) (lf 927853678659469364) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4899528773) (lf 124805307564064) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 8191201126827155750932) (lf 66527500738633) (lf 66527500738633)) (lf 3539307)) (node (node (lf 3288670247) (lf 9371954895824997842998) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945543) (lf 124809468690524) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 8191075029336124031002) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126452763508788)))) (node (node (node (node (lf 1138823) (lf 1116992772072472630) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 8486430117691059191866) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556937) (lf 7969660049559096819724) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 7969930273233320935450) (lf 7852564565) (lf 7852564565))) (node (node (lf 7527046280383705464964) (lf 1026938371845161046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730988573316399126) (lf 1035945568885194836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297449857048) (lf 972854491500707852) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 140204310257855) (lf 846777891189915704) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214797333) (lf 9150503889449974857772) (lf 2214797333) (lf 2214797333)) (node (lf 2089151) (lf 1022399588717477908) (lf 2089151) (lf 2089151)) (node (lf 123710025179345) (lf 6051225691885624573972) (lf 123710025179345) (lf 123710025179345)) (lf 3440955)) (node (node (lf 6375858199) (lf 1117010363385823284) (lf 6375858199) (lf 6375858199)) (node (lf 1663051) (lf 1022420480646676518) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7305604289999667413014) (lf 892971) (lf 892971)) (lf 3473789))) (node (node (node (lf 1220741) (lf 1135009369605242938) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 9150620990736868098106) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 6936669403027247153164) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 7674692299359418548256) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1144037459715145824) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289616048152) (lf 9150593984532266614870) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14899888330) (lf 7010438366023221690382) (lf 14899888330) (lf 14899888330)) (node (lf 3178761) (lf 855787289467928636) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576596) (lf 9298122878036193493036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161584323) (lf 1022405086409916438) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 12013838499) (lf 7527109351664846848054) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140365) (lf 1022424879901212728) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 7010591492808599076886) (lf 8389501005) (lf 8389501005)) (lf 837764097616855084))) (node (node (node (lf 1253511) (lf 1135019265209892940) (lf 1253511) (lf 1253511)) (node (lf 12752076942) (lf 8265105227498765598796) (lf 12752076942) (lf 12752076942)) (node (lf 48934106488855) (lf 6936714439023520940044) (lf 48934106488855) (lf 48934106488855)) (node (lf 8120901689) (lf 828752495148138532) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161191059) (lf 1144050653250650119) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 9298194966416557129828) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 6789122473134578204686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359007) (lf 8560262132181328658494) (lf 3359007) (lf 3359007))) (node (node (lf 2214764557) (lf 1008906378532012084) (lf 2214764557) (lf 2214764557)) (node (lf 56630687948871) (lf 1022408385213284378) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 855765297221992468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 10846928731713944436742) (lf 1026920777310175286) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062963875027648652) (lf 1044959921273897028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906709713) (lf 8191246163922941165590) (lf 15906709713) (lf 15906709713)) (lf 1144008871808172039))) (node (node (node (lf 10403029131) (lf 117656670355540) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 963883575726997582) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122609976533143) (lf 7010609501709550452748) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 7969930278730879074340) (lf 1040507) (lf 1040507))) (node (node (lf 10201768068) (lf 8264961094718503436332) (lf 10201768068) (lf 10201768068)) (node (lf 8389107757) (lf 1022420478901846028) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 855762000700489742) (lf 17114587351) (lf 17114587351)) (lf 3326257)) (node (node (lf 4228128795) (lf 1026932871938015284) (lf 4228128795) (lf 4228128795)) (node (lf 5436416069) (lf 1022431475360464928) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 8191210134026410508308) (lf 128108608659625) (lf 128108608659625)) (lf 3391859)) (node (node (lf 7046766629) (lf 9371972910223507357750) (lf 7046766629) (lf 7046766629)) (node (lf 122609439694991) (lf 5903597691702104670220) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007219) (lf 738675007458410522) (lf 2007219) (lf 2007219)) (lf 139646432870405)))) (node (node (node (node (lf 1204363) (lf 1144014369836744758) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 1135009369000935482) (lf 1400971) (lf 1400971)) (node (lf 14027432081) (lf 5682272791614206427148) (lf 14027432081) (lf 14027432081)) (node (lf 16712114405) (lf 1044919782925369370) (lf 16712114405) (lf 16712114405))) (node (node (lf 9961593089371192508422) (lf 1135024762768031830) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135802102669463) (lf 1035951066443415636) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 5682263785514463297550) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114579134) (lf 8191210153817619808312) (lf 17114579134) (lf 17114579134))) (node (node (lf 5972959257) (lf 8265069181109560524844) (lf 5972959257) (lf 5972959257)) (node (lf 17114325175) (lf 124804502257684) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062288) (lf 7010456383720266088468) (lf 123709958062288) (lf 123709958062288)) (lf 3350935)) (node (node (lf 10551960982613844508686) (lf 1117015860944044084) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1695947) (lf 124805710577702) (lf 1695947) (lf 1695947)) (node (lf 109412288176133264657432618) (lf 720658406972850198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707))) (node (node (node (lf 188423) (lf 927853682350473292) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 9372062984415078187066) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133264076869) (lf 6051252709085342334988) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130775) (lf 855771896305139744) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715087) (lf 1135032459349426276) (lf 10805715087) (lf 10805715087)) (node (lf 16711622825) (lf 9298185951520720978006) (lf 16711622825) (lf 16711622825)) (node (lf 122059885199514) (lf 8191029986742780477454) (lf 122059885199514) (lf 122059885199514)) (node (lf 3162383) (lf 8191246184813662093372) (lf 3162383) (lf 3162383))) (node (node (lf 12550627467) (lf 9298167914032467279916) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1022418280549646358) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 738671705970737172) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408215)) (node (node (lf 55528894275619) (lf 9297996782744185028662) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114947084) (lf 1022425979681292348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2072813) (lf 7010609507207108591638) (lf 2072813) (lf 2072813)) (lf 94563637493767))) (node (node (node (lf 1253509) (lf 113258623828046) (lf 1253509) (lf 1253509)) (node (lf 167129056116776) (lf 9371909871923351961676) (lf 167129056116776) (lf 167129056116776)) (node (lf 103367511432038939215151126) (lf 8191093036038052151308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 90166127886372) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 837764092583641132) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 9372081021903331885156) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8523620447) (lf 7969714093854136991758) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 999906875724759108) (lf 3195173) (lf 3195173))) (node (node (lf 6241394701) (lf 918836583665713204) (lf 6241394701) (lf 6241394701)) (node (lf 127008023044291) (lf 1022421579353014298) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 6936804515414115024916) (lf 135805189808295) (lf 135805189808295)) (lf 3359079)) (node (node (lf 127004935774371) (lf 8265105215404137693238) (lf 127004935774371) (lf 127004935774371)) (node (lf 52232238784527) (lf 1044959921408114758) (lf 52232238784527) (lf 52232238784527)) (node (lf 1900752) (lf 6125039693076896153626) (lf 1900752) (lf 1900752)) (lf 102263641554996))) (node (node (node (lf 11476787339) (lf 123151745449991) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 8265105228598277226574) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 8191201122429109239820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 846777889042399280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782161559) (lf 9297978762848117375020) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 1022431474018287628) (lf 16980091053) (lf 16980091053)) (node (lf 6510338141) (lf 891790797719519246) (lf 6510338141) (lf 6510338141)) (lf 3473717)) (node (node (lf 6375612439) (lf 113255335444532) (lf 6375612439) (lf 6375612439)) (node (lf 7047094345) (lf 1044959918857977888) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 8191246162823429537812) (lf 136904835915977) (lf 136904835915977)) (lf 3539315)) (node (node (lf 11342766245) (lf 9372062982216054931510) (lf 11342766245) (lf 11342766245)) (node (lf 999913480378728590) (lf 639588119074684940) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1859795) (lf 84668569747482) (lf 1859795) (lf 1859795)) (lf 837769595174993974)))) (node (node (node (node (lf 1597587) (lf 102263507550266) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 9150548933142830039098) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 6936651388628737638412) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 747685505248051232) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 1026943869269082208) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1135032458745249876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570696) (lf 7010429358823966933006) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817057) (lf 7969876246530466807864) (lf 8523817057) (lf 8523817057))) (node (node (lf 12416393367) (lf 1008900880974118956) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 1022424877485293588) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976446263456) (lf 6051252713483388846100) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591)) (node (node (lf 794657) (lf 1135032458745249844) (lf 794657) (lf 794657)) (node (lf 1679437) (lf 124807723647024) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 7305631311597431685142) (lf 1859787) (lf 1859787)) (lf 3539327))) (node (node (node (lf 1237127) (lf 963882479503720524) (lf 1237127) (lf 1237127)) (node (lf 1062952877763674252) (lf 9298086866831360507980) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 7010483400919983849484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 882793494069411872) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071633) (lf 1117019160351539302) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665770) (lf 9150612004428334268512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 6936669404126758780942) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 999902477678247996) (lf 3277079) (lf 3277079))) (node (node (lf 4093911067) (lf 9298185928430976794668) (lf 4093911067) (lf 4093911067)) (node (lf 55531042086981) (lf 1022431474689376278) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644037) (lf 7231862348601457147924) (lf 134705812644037) (lf 134705812644037)) (lf 3539287)) (node (node (lf 125905424130211) (lf 8265060179407863906358) (lf 125905424130211) (lf 125905424130211)) (node (lf 112713566560397) (lf 972881979761164350) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 846759199492243478) (lf 15906676941) (lf 15906676941)) (lf 1026915281966759980))) (node (node (node (lf 1384593) (lf 1008919575154917454) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 9371954907919625748556) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 855760899175481356) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 7231952429390097743908) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3556941843) (lf 1026915279751774252) (lf 3556941843) (lf 3556941843)) (node (lf 4094124085) (lf 1022398488668962828) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 846754799298150414) (lf 8523604047) (lf 8523604047)) (node (lf 3309863) (lf 999907975236386886) (lf 3309863) (lf 3309863))) (node (node (lf 6241624085) (lf 1035930175722176564) (lf 6241624085) (lf 6241624085)) (node (lf 8486466154191170060422) (lf 1022439171539320858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108012517094375590) (lf 828743701471100948) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506535)) (node (node (lf 12282290339) (lf 8412724203990356328502) (lf 12282290339) (lf 12282290339)) (node (lf 100949364644900102929465358) (lf 1044959922079203408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 7010483408616565243930) (lf 974899) (lf 974899)) (lf 123151745187845))) (node (node (node (lf 7453250302387237781643) (lf 126452897726548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 8412724217184495861838) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8191210129628363997196) (lf 1777753) (lf 1777753)) (node (lf 16980541628) (lf 103360267518000) (lf 16980541628) (lf 16980541628))) (node (node (lf 7896026202252887867526) (lf 8264979109117012951084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216705591) (lf 1044959917515800588) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321753) (lf 5903633724897170210836) (lf 6510321753) (lf 6510321753)) (lf 3408183)) (node (node (lf 1812127759) (lf 1135020364117164084) (lf 1812127759) (lf 1812127759)) (node (lf 14564270279) (lf 1022420480512458788) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 8191327227616722354196) (lf 15638241449) (lf 15638241449)) (lf 3449251)) (node (node (lf 15637749925) (lf 7896125300132025040954) (lf 15637749925) (lf 15637749925)) (node (lf 44535523156041) (lf 6051198665889813790732) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 846761398515499034) (lf 2007157) (lf 2007157)) (lf 100064484294710))))) (node (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 9298077849736501100602) (lf 3959775267) (lf 3959775267)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (node (lf 8389566565) (lf 8191210137324945391642) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552868493) (lf 139646903238740) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 9372081009808703979598) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 7969930265536739541004) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523735103) (lf 118753430536240) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214797335) (lf 7896125292435443646508) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 1022424877082640398) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 675621314140225556) (lf 53332287299617) (lf 53332287299617)) (lf 3309881)) (node (node (lf 6375858203) (lf 138546787287092) (lf 6375858203) (lf 6375858203)) (node (lf 14564335817) (lf 124805576359972) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 6789095455934860443670) (lf 909421) (lf 909421)) (lf 3391869))) (node (node (node (lf 303109) (lf 1035930177802911802) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 9298167921729048674362) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 5903651734897633214476) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 828750298540867616) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 1135030260326170720) (lf 2214731789) (lf 2214731789)) (node (lf 66524279119897) (lf 1144052852273938516) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 675618012652552206) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3416479) (lf 936849883737489464) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 8265105209906579554348) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 124804502618132) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 7231844334202947633172) (lf 1892579) (lf 1892579)) (lf 3490125)) (node (node (lf 2617548835) (lf 1135043453861691444) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140421) (lf 124809468690480) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 8191093041535610290198) (lf 8389501029) (lf 8389501029)) (lf 94566925893676))) (node (node (node (lf 79791760605869320014184452) (lf 1035940073541779532) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819161231) (lf 1117004865827668044) (lf 12819161231) (lf 12819161231)) (node (lf 1761367) (lf 720652912367501324) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 8191327234213792120864) (lf 8121147449) (lf 8121147449))) (node (node (lf 10134659219) (lf 1135043454465704056) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559963) (lf 9298276029010826690656) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369933) (lf 8191048001141289992206) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 8191291221909447508030) (lf 3473693) (lf 3473693))) (node (node (lf 4093861901) (lf 9372080991117006307372) (lf 4093861901) (lf 4093861901)) (node (lf 1026932878448541828) (lf 1044959918186889238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 747678908178284564) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 8412643139197063512118) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 1022435875822960708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 7674728322658879438870) (lf 8523735143) (lf 8523735143)) (lf 1135001673023848492))) (node (node (node (lf 7379454317793767374980) (lf 1135020364855738446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 9298276018015710412876) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 7231952416195958210572) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531562716496056) (lf 7969849213937586257956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 83572884127876) (lf 7600878308063751618604) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094074925) (lf 124803965386764) (lf 4094074925) (lf 4094074925)) (node (lf 140202833862871) (lf 846754801445732366) (lf 140202833862871) (lf 140202833862871)) (lf 3244337)) (node (node (lf 10478164998020239884300) (lf 112155823800372) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 5436416071) (lf 1022420480244023328) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 7674701299961603538964) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 3825541159) (lf 8486529194683838267446) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 127558583386204) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 8560009910810986151962) (lf 2023669) (lf 2023669)) (lf 136348368306228)))) (node (node (node (node (lf 1204359) (lf 1116992772206690358) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 963872580610719802) (lf 11611234443) (lf 11611234443)) (node (lf 14027432137) (lf 666609716838957068) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 936833391063072794) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828891447050372) (lf 1035945571099918422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 1117010363385823316) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 999876089399181324) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114775774) (lf 8191201146618365050936) (lf 17114775774) (lf 17114775774))) (node (node (lf 3825410069) (lf 9298077842039919706156) (lf 3825410069) (lf 3825410069)) (node (lf 12819325111) (lf 1022401787740766228) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 693635709696950292) (lf 123710025179297) (lf 123710025179297)) (lf 3473723)) (node (node (lf 6375858191) (lf 1135024762163740724) (lf 6375858191) (lf 6375858191)) (node (lf 5302231115) (lf 1022424878693253158) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 693636812161368086) (lf 909355) (lf 909355)) (lf 3506557))) (node (node (node (lf 1351813) (lf 1135009369739460666) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 9298194943326812946490) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076883) (lf 7969687071156861091852) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 846764697050382368) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1035953267547095140) (lf 5436088337) (lf 5436088337)) (node (lf 12416639145) (lf 9298167937122211463254) (lf 12416639145) (lf 12416639145)) (node (lf 14899888282) (lf 7305586271203111387150) (lf 14899888282) (lf 14899888282)) (node (lf 3227913) (lf 8191210156016643063868) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 9371909854331165917228) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1022407285433204758) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 720657310414012436) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)) (node (node (lf 12013854883) (lf 8264979114614571089974) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 1022435875017654328) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 7305739397988488773654) (lf 8389500973) (lf 8389500973)) (lf 837764097751072812))) (node (node (node (lf 1384583) (lf 1135019265344110668) (lf 1384583) (lf 1384583)) (node (lf 12752044174) (lf 8412679180088710447180) (lf 12752044174) (lf 12752044174)) (node (lf 52232641470535) (lf 7010501415318493364236) (lf 52232641470535) (lf 52232641470535)) (node (lf 66527500640313) (lf 846766893926055972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111059) (lf 1144050653854679160) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221098) (lf 9371981942711529554020) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510338135) (lf 6936696425724523053070) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 999903577189875774) (lf 3408159) (lf 3408159))) (node (node (lf 4093911061) (lf 1116992771199516724) (lf 4093911061) (lf 4093911061)) (node (lf 98530627489893313900199942) (lf 124804904910874) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 936830091722620948) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381)) (node (node (lf 10847144912192706764806) (lf 1035927976699134006) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695823) (lf 1022431477910601798) (lf 1695823) (lf 1695823)) (node (lf 15839592656) (lf 8191291199919214952470) (lf 15839592656) (lf 15839592656)) (lf 1144008872412823596))) (node (node (node (lf 11476770955) (lf 117656804573268) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1008919572671791182) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 7231970430594467725324) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 936838888621211684) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 8412535047308448284716) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1022421578413490188) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 8191210130727875624974) (lf 17114587343) (lf 17114587343)) (lf 3375413)) (node (node (lf 6375612443) (lf 1117004865827602484) (lf 6375612443) (lf 6375612443)) (node (lf 5973286981) (lf 1022435873407041568) (lf 5973286981) (lf 5973286981)) (node (lf 16712016103) (lf 882786896999645204) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 3825606697) (lf 9298194941127789690934) (lf 3825606697) (lf 3825606697)) (node (lf 122609439662223) (lf 639588116121894924) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023651) (lf 747682206713167898) (lf 2023651) (lf 2023651)) (lf 139646903238708)))) (node (node (node (node (lf 1335435) (lf 1144014369970962486) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1144016568389894202) (lf 12550758563) (lf 12550758563)) (node (lf 15101206729) (lf 5903633720499123699724) (lf 15101206729) (lf 15101206729)) (node (lf 16980549861) (lf 6936714450018637217824) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 1135024762902249558) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 1117015860944044116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043033) (lf 5903624714399380570126) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204243140798) (lf 8560145035292481929272) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5973155865) (lf 8412643133699505373228) (lf 5973155865) (lf 5973155865)) (node (lf 12819341497) (lf 1022418280415428628) (lf 12819341497) (lf 12819341497)) (node (lf 1013431976446263456) (lf 7231817312605183361044) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567)) (node (node (lf 1318945) (lf 1135030259721961524) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 1044959919260631078) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 6789122477532624715798) (lf 1941731) (lf 1941731)) (lf 3408255))) (node (node (node (lf 319495) (lf 927853682484691020) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 9372080998813587701818) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133264076821) (lf 720652909414711308) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 8191210140623480274976) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940559) (lf 1135032459483644004) (lf 14026940559) (lf 14026940559)) (node (lf 16711622809) (lf 9298276023513268551766) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 5903651735997144842254) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227925) (lf 7969930291925018607676) (lf 3227925) (lf 3227925))) (node (node (lf 102264984453258) (lf 9371954890327439704108) (lf 102264984453258) (lf 102264984453258)) (node (lf 55530505150531) (lf 1022420479572934678) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 6789140490831622602772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 55528894341157) (lf 9371783759039157452854) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939107644646129676) (lf 124807186972732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 7305757412386998288406) (lf 1941709) (lf 1941709)) (lf 963864887183458348))) (node (node (node (lf 1384581) (lf 113258758045774) (lf 1384581) (lf 1384581)) (node (lf 167129056083984) (lf 8412724216084984234060) (lf 167129056083984) (lf 167129056083984)) (node (lf 103367511432038939215052822) (lf 747674510131773452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 999889283538354212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14161240211) (lf 918828887084269612) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 9372081023002843512934) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418639) (lf 720654011879129102) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260709) (lf 936857580318883910) (lf 3260709) (lf 3260709))) (node (node (lf 6241624097) (lf 102260219002932) (lf 6241624097) (lf 6241624097)) (node (lf 127008023109831) (lf 1022424877887946778) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108013067185963206) (lf 7010591491709087449108) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3408231)) (node (node (lf 12282306727) (lf 8412679167994082541622) (lf 12282306727) (lf 12282306727)) (node (lf 52232104534087) (lf 1022435876628267088) (lf 52232104534087) (lf 52232104534087)) (node (lf 958563) (lf 720660605996105754) (lf 958563) (lf 958563)) (lf 112159112134708))) (node (node (node (lf 13624270987) (lf 123154362794068) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 9150548944137946316878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 7674701295563557027852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664527037) (lf 936849882931986480) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118209782145171) (lf 9371765739143089799212) (lf 118209782145171) (lf 118209782145171)) (node (lf 138551150198956) (lf 76972458475532) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338137) (lf 936826793993306126) (lf 6510338137) (lf 6510338137)) (lf 3506485)) (node (node (lf 4228128783) (lf 963883575726948404) (lf 4228128783) (lf 4228128783)) (node (lf 7047159881) (lf 1022408385884373028) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 7969930269934786052116) (lf 136904835915945) (lf 136904835915945)) (lf 3252619)) (node (node (lf 12416524455) (lf 9372080996614564446262) (lf 12416524455) (lf 12416524455)) (node (lf 999913480378695822) (lf 5534689831825006821388) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1859763) (lf 7010591495007622332442) (lf 1859763) (lf 1859763)) (lf 837769595309211702)))) (node (node (node (node (lf 1597603) (lf 963872583764852794) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 9371909862027747311674) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 7010438364923710062604) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 846764694902800416) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973581) (lf 1026943869403299936) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 1144039658134208596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905540248) (lf 666610816350584846) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389599329) (lf 882806688208945208) (lf 8389599329) (lf 8389599329))) (node (node (lf 14563877015) (lf 1026915279752036396) (lf 14563877015) (lf 14563877015)) (node (lf 12752224440) (lf 1022425976996937748) (lf 12752224440) (lf 12752224440)) (node (lf 123709555343520) (lf 720657307461222420) (lf 123709555343520) (lf 123709555343520)) (lf 3227975)) (node (node (lf 15100813465) (lf 1144039658134208564) (lf 15100813465) (lf 15100813465)) (node (lf 44535388921925) (lf 124807857881136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 7969714098252183502870) (lf 1859755) (lf 1859755)) (lf 3211649))) (node (node (node (lf 1368199) (lf 1008918473160097799) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 963882476215369804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 7231844329804901122060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781975) (lf 891800693324169248) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233932) (lf 1135033558861054054) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 94905178124558541550665754) (lf 9298185957018279116896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 7010456380421731205134) (lf 8389402717) (lf 8389402717)) (node (lf 3293463) (lf 7969876249829001691198) (lf 3293463) (lf 3293463))) (node (node (lf 6241394715) (lf 9371972904725949218860) (lf 6241394715) (lf 6241394715)) (node (lf 97926090784102505085681668) (lf 972859989528608790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 7305649324896429572116) (lf 128108474179749) (lf 128108474179749)) (lf 3227993)) (node (node (lf 125905692565667) (lf 8412634131997808754742) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323533) (lf 1022435875420307518) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 8191201127926667378710) (lf 15906676909) (lf 15906676909)) (lf 1026915282100977708))) (node (node (node (lf 1646737) (lf 1026933973664432206) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 8486529206778466173004) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 76971988353036) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121531563521933528) (lf 828752497564123172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3556974613) (lf 1116987273641361452) (lf 3556974613) (lf 3556974613)) (node (lf 68723570860085) (lf 1022399588180606988) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321431) (lf 7010591488410552565774) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 972891874896052304) (lf 3440941) (lf 3440941))) (node (node (lf 6241624077) (lf 1116994970222805044) (lf 6241624077) (lf 6241624077)) (node (lf 8486466157489772093574) (lf 1044959918455324698) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 7010609506107596963860) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 15503646887) (lf 8486511180285328752694) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 118753900331096) (lf 114912858300615) (lf 114912858300615)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091)) (lf 123154228576308))) (node (node (node (lf 1155085) (lf 136348368306260) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 9150593980134220103758) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 7969876222341210996748) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980476092) (lf 999902477677985840) (lf 16980476092) (lf 16980476092))) (node (node (lf 963870386017198214) (lf 8412553061706957799468) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341883) (lf 1022399588314824718) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 6051207677487115059220) (lf 53332555800609) (lf 53332555800609)) (lf 3424567)) (node (node (lf 4228079639) (lf 117653516222516) (lf 4228079639) (lf 4228079639)) (node (lf 15638012103) (lf 1022421580024102948) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 999880487445692436) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 15637881001) (lf 8265060181606887161914) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 666609713886167052) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389599349) (lf 8191201130125690634266) (lf 8389599349) (lf 8389599349)) (lf 100064618512438))))))
set_option maxRecDepth 524288 in
private def p25127 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100e2018fe9008d40063a6877d0f151ae63c086b88edb1e243b685e49fff0b7c47e4ffd918a1a6c4504ffb84ae0aac38186e69ff3126c7fbc41900cd3fd601d803f04953fce7b482488dff1df437f4ff18c1e3fbe3be876f0bc91bc63c486f08e7f1ddc39f46b58f021ad2229c62b08a63de42a54fed85c60b7c3d34feb817a019a397c72f0881227e44e889f00cd1bf638586fc8d63011c35887409fd31abc3bb872c9fcf22e445d80669fcb02dc0334fe3840a0b8c1604fe185420a64067811d01f53f760f481b89fa30e5434b85f10959083e7e984b30b4610b4215820f041600827e2c6390d213efe3178fd09d5f3efc34847378efa1cda25dcfc512be1aac4d48eaf0b361fa43f384ed131a3f744d385b70b720c1c4b788df0d2212ec2f9863d05ae253c7d1813501e2023c7efc08518493f767e2895f0d5626a47edc3071f113f167e285b5134d3f6638b87129f8f18e479b4fc59f8e3f1225dc4bb09c626527ebc7690eb53f562718fcd861a1a527e3cfc70f2a1e14171866f0b4a16dc2d9896f1336181c26386749f8f0b8c3848fc71e2626a27bac66f05fa3dd27e3c2051f86253c7cbc63d1f2d3f0e337826105f60af27d0c3570aad3e3679187849ef7148c7bd46ab9f1a3ef44d382130d36265418285b90b6e09344b786ab098e3abc039896f11be1fa43f3813309c2137c047809b010a31ec02d80b501f6311c37dc17318491aae7de89a71f1a16cc4cd860704260c1412481cb0b6e25bc34d89950cda3abc7d08fc905ae253c12d8629098e3f1c3c286ab06021bec3c9828d0d1603c42e58fc29f1b084c7e68f8d0bee3ee27c6cfcd04261fa43f3830505ae09342d1826904d601dc7c64fd38b3a17d42594fd181e20a327e7c34d0a953f361098eaf0fd21f9c255813502663e2c2d14fcb8b6a19ea790c4bd0b6202147904d15827e054468a4fc984c60c0c16b4fc78cda169433a82ed1f8b16e446f4fc392f613944c64f91870a019a779c21905aa3bcc134826b1f213bbe35880468433168410b82191ddd1c0e3bb87028e871d0c383c7450e0d3f062a985849f7f17cc1674fbd85e23c427dac7630b293c4633f867d0b3617b47884eaf860a3aba7d8c5b91f4b0e542d14eaf9f6a04cc09a8fa10fd21f9c7d889a71d5e0b2c1778f851d9e3ef41c98fa509593ef646f87e712de023c7d74fa58fd21f9c2f8842b0d2600844d48301129e07741244eaf8fce1fa47da8fb1134e3e847d28eaf0ce63b3a7d8c2f11f623eec2d082ce9f7719f47dbc5eb09593ed67da8219073612d42fc8fb89f6b1f9c3f48fb51f6e3ee618282d69f6f168410b8eec9f6b17e4134826b1f1a12d27d9c4371d953ec62fc82691f1e12b23c3c4af0bf20b5a353c6a70f0d3ebe0428c8e9f2b084c7ca4fad8426168a7d5c05f00c6068a7d4c5b50b9d3e9617c8fa49f4f03c46e24fa584260b3c2f98263129e0c0434b89a89f47033c08044a188fe115224ec49d00c612827d0c479135213247cfc3070d2911e623c84db131a13247b8447989ba0e544bd447388f217c4239454f8a46153a7cec63b0d1d3e6e63e81591d5d3e6618986909f2f0c54348475f8d561d7c2ca4f95860a0b4a7c9c5691ed13e461cd8f8c9f1f01ec0998f8d873200827c5c5290a560082392c7690e493e261788f89059e17b433e4f898b3619fa7c3c5c51ead3e1626289849f07149430b85bb0a853e06109824c9eff14942df8f569edb3db43c94f7d8efa1d627bdc34d0a9d3de63ad87690e713dde18182ce9eeb098415e4f73823e03e27b8c42509593dbe212847a9edb1e543c24f6b8556011c38286b18ece1ac27b4c02f03ea06a40e24f67884a12ba7b2c0cd019617ea7b1c0f90c8603ea044c091011216dc7b0c071042a168a076c02d01d93bae3208eea9ebf14442e9446188b611842fd4f5d805a048c0334f4b8aa60dfc7a54f5b835207027acc32f07d60d7c1ae83e506520f0a1f5c37906f60f0a197c3eb065d3d5e10685a29e9700fc7a54f55807e07dc03342cd826e0b347a9c4ab0b45039e064812301cd3d4679f808b1e9f08242e28f4d8726168a7a5c1e1003e0d727a4c04106fe019a7a3c2311e7d3d1606480e69e873cfc04585c504713d0616381369e7f00ac04446d58f061b5279dc03f1e753cf60fa803f0352078279dc1e10012019a79cc6311e6f0c343484f35836e0b9c1db4f338b76185c33d4f31856a0adc0334f2f8cda18a4180868a9e5b3cb433a87850d561c243b582bd0b221792796c5890b1a3cae2f282bd1e531dbc3be870c9e4f031c075472389c23c1a354c66d05fe3c4c780868a876f130c19e860d010a148429b874d0d521b7c3918eff0b260eda77cc4251df212d4792c39906b53c8e3ca87089e430ffc1c783b49ddb3bb425a4f1f841a0bbc1694eff8b623bfa77dc5210c1e16ac77d4f1d8a4a150278dc6430bf53c661c984b29e2f17ac2594f158b8219fa789c66d05fe04c4170820505813c4618282ce9e1f0b9c0db8f0d81c634e2785c0f103253c2621284eb1e0f0e542564f05884a13ac781c39509693c063cb870b8f121c2a77fc08504513bf610982ce9df706dc29b4ef9872a109425a4ef784c20b0a77ac7950f253bce25985f905a93bc604281629ddf12cc776c42b085a0082775c52703be1572197c32f06c13ba631e86969dcf132c1c7834d07b5) (q (ReplayFast.packedGroup 6 0x105c7fc42a185423f82044c02b01111fd60178f5a8f7300ac7a847a580563d0a3cac62b1f9d1e260208f588f07010477c43b78b620eda3c0c5c91dcd1df6291901e8ef705443fa474f829e1d3a3bbc5231fd11dd62dc902a8ee7098c80447718c6a1ee23b3c66f1fc51d860138fdc8e9701b47a042c18cde0b02298c5210a61152e291854a8377009c0dd41b9804e06e219fc029067d03ce01a80f281cb00940724095806602520e6c0370399073e01b81ce869f00e41a7454d8a4615323a3c7890e951c7e3ca87608d9b1e54366471b8ece1c6a36dc7670db51b5e3b386d68dd31d9c37446bb8eee1aea35bc7770d6d1c5e3bb871e8e031c5c38046f98e2e1be2371c7170dc51b4e38b86d28d971c5c365473b8e8e1cea399c7470e651c9e3a387268da31d1c36846c98e8e1b223b4c7691f691d363be877a8de71df437947318efa1cc23a2c77d0e991c5638a87a48e431c5439046eb8e8a1baa36ec7450db91c663c1871880071e0400146d98f021b622f2c7750bc91dae3b985e48ecb1dc42f247618ed617922cac7650b291ace3b08594808f1acc02346ad8d5a011a389c7130e2e1e7434542bd8cde0af2162c66f05890afe33782be858719bc16146758cd619d2345c66d0d1514ce29085328a6b148429a45378a4214da79ac5b11e693c960208f2487bf01041ef4077807601da1ebc5b907ad3dce01e8f728dbf16dc36f5013841209327e8c4ef1fa13d8e01e8f629f4700f47d1432f80820cba073c02d01cd3d2e0fc8f4a9e8b00b47a24f4780da3d1a0f0c03f03c10d76020835c86c301041b0435b80820d6a1acc04106b10d7e020835e838700bc0e1408f8056023a045c02b011506c629581b0866714a419940eb805a03aa2aec5270ab93c9e0168f2681f700f407d40fd807a03f2080c03d020103fe01e80fe813700ec04d408d80560232048c02b012103a601680e881f300f407c45438a4a150a2adc5270ab5156629385588aaf149c2ab41c1805e07020e4c02f0391071601781c4838f00bc0e3434380620d0a1a0c03106810d1e0188346868b00c41a2434980620d222a2c5250a89401e01d90068a8316cc2a046a58b72404a001c6a5000510a61b3840286630d7429483310bf5109e21384290041407e2e3854ca00f02dc1f180769fdb082405b80bb04963cf411d43df87be3c9203bc07701353e86109830f04993bde29381df203d22be26e84db14f122762d581b7044919a631a85270ade3e82268c52b0b3e071411d44cd8cd213442668a788cd32a0426b8aae8ccf199c2f38668904331ec6b5814d1c691fd609c814d18611f7e08f811d0cc51ee624b84768f271e4c0a8815518211e4e6bf814d191d1dbe61e8d2502b638d2150c03d007e0a823b1c4c3067a1c223adcde31b4205f466b47099ade38240a08c808dbf10142e943d78816174a024c05900ae0124002805300aa1b7c2e885d30ade40c47f6805900ae0124002805300aa174c2e8856f2062157c79c86df0cd600c42a0876f0b5e401c3848825101222bc45c820505fa18b47ba85230b8e1c3c38987690e2e1a6c3ad87630f3a22747f485950d1610241eb885e8e13014c02b80550ba215bc02c8f3b009200142e990310abe3ce43ef8249040616843c98ef70e121f443dc8f748e13181c29085af0cd606dc12f8821204e0bf43ca880b0e121dac31287f505853bde30385210b5e19ac40a87ef1186097431681b7204e1e54384876b1dee1fd62f2812f083a12ca3efc6070b5e17442b7855f0ba63ce433582f90f26081441087d11f861ee638487950f0a1f7a3c9c6070a4216bc3e9882710621ee43fa81b70b8e1024299881b0e9213743ca87931e5d401e02c80570092001402980550ba617442b79031202640ca410c205036e097c80390268f732084418476f80b2015c024800500a601542e985d10ade40c42af8f3920261b7c33587a70f821eb43e5860b0a46097c31285c720661ea417e902f0f1a1e2c3c287690efa1e543ad876f0f263fa42f2868b0696113c20e84c90f721edc248863508e140be0188541205e1ef2819c2b30612408a818c213060a09341248f3b05660c8c0d1840901351f7e01885410fc6181c2d387dea0470bdc18f48218d3620827f6c02b005e0b641208fed0fa60ba43d64f6b821e3daa3efc7db0cd619d43ef84c120461f5a817c7b30c0e169c33586750f72130481187b0a05b149c80f502b841a08ea814c6310d21409e29087490a6640962af85d08dc31da43705023805600c420883cca04305045a443f788120fda80fc56f0c66156280cc4090ba522fe2b785d086230c44348472b8ed21caa3aac74f187605046ed474f8272053461646df8ba215bc45f855f0062150445a90130f8e3ce446890210fd6171c312866d0b56148430785330e921d343a787950efa1da438487550dbe1bd480c854d039609241018213105a097c16d901ea04306dc3f5501f858608a480ec14104f5406e28981a2a0330c241828811105a081416d8f74a02f09dc80ac74f0ed21bd2809c02b005e4046104823a9e533ca42f2500f89ca1472806c1b716f9402e20485cea0130acc1818298a00f1e5438482bca00b18d4248865e8a8314942a047598eb21df439445418c2a15e42a050038ed21d3a3dcc7cb0d361ee23efc7ef0d361f7a7f4c5c70a951abe3bb86af008d) (ReplayFast.packedGroup 6 0x11ac06980faa2eb0fb403b4f73819e3dca8b9c3ef06b145c60ff81fb0a8545be1f78fe2a2db106c8b5c5b707951d3e3a78bf9027a300a845c5c30bd2422a8b0c59f0a4a14ac8ae808b00ba45828b4c44d168d459e3a38756a2cb01cc7c5515d8b3e08f25bdc03d007e42f258bcb7d16f62ea413a8b16979b45745e6836d17b908fe017802b047d458e2cf85250a5645860e28238a2bf0e0c1a24b7d96fa2c641378b1296fb09c41398b7ca2bb0dd41b88bc4a2b7456c0a7813d161d456e58c813916a545568aa8aed029a2c628aac14f22a94566006804b0115455e8a58238a2ab054c56e513986fa44e25f2cb1f089a2c325aecbe5027e2d728a9c12101d945460b0914f8d921c428a6ca47148a1584521442987a210a28a5c5250a5644a28a4cf230ddd451e00a808a96972d445a58273161d45162978b68a28700e401a8b3a951b00540744a8b8a4a149c5468561151544ee2f785f50a4e14a423b847507ca0d6a89bd13722754506292852b03fa071221ec5a9067a10f289fc3e9217d44f62928529068944ee5b6850516dd44e6293852908be0d7289bc5090a162f5a7e0c38106852ec60ff85d0971300b47e04b2997122ca41398bb0a26b048c07651338f2e1c2c15f5131a2622be40a68b26a26305440aa8adc95fb2f9c09f8afca25f0784124512d8176106a36cc6d90d5944ae26e8a74a25307ec0e24afd96be2f9c0a8815516522bf47e0c0c900da3e2a38bc37f1f811ac6358848888031c5c20051278b360932892c37d09453f060fc8fc0a2470ca41a2471b8e361d02890c39507e9447e333911d83ee07822aac5530aaa197a88dc269042e0b3a88cc54503fa3c7288bc1251e89445605e8320a22731d4732821f1cfd44462db841501720f22887c5b7080a0fcc86f83c8a21b0e4c258510b9e62019c2c1866688e3124431a91090832105c79886630cce17ac2b783df08e144262cc85d2a20f18dc14d51058baa106428684171e62199a3cac5230f29440e3098fcaa203062466750ff823603ea87ec5f90952086416b50fb8c261e0287cc11d01fd43de2128470a1eb0d5c31f8470a1e70bc47bb50f189be3d9a877c4df209143b62b485cea1d7138c34750e983fa0722873c3850691439610282bc9e170c0478550e38b060124033501b817a406a870c6570ca617ea7b2cf6521b106e613981b881a3034c06885faa1bf01ac0598f3f011642fc86ec3912199436e00d811b03ba03e21e6c3cd0b320f1286cc12101d1435e08e81f705260ae286ac5cd0b4514e61c285b70a71434e2d98584a1a3016c25250cf86fe0d7a48dd0cf090e120c48d50cf924211fc49550cd8b8a41e2865c64103be1562864c5990b4208e214fc3bb077e168a14bc29f0be60a5a863c01300cd14e629c8342852b03542fd428f852a0a3c2fd50c587ca11b41ac50c380da022a796cf6501d515ae1948f2d0ad60d1204ac12b064501a60348094a18316dc2d1453d8a7a0d1285fc06b0166026a85ec5f70bde0a72037c06f217702ec04550b98c6e0a627c8c0311f2142de21284749a7b009401480271a792f465e88b930a922f8a213c42708e9110e30584429e5b0de479650b584c63c6a859c12501d942c6094849f00be068a857c16d02c9059e0428166a15b02e404850ab823603fa7e4c2131f9142a60598090a14f05f466850a58de609e2851c0e304f142861398c38a0df1824837509f8626084c7cc85f305ad4276131830305a1426e1768ff8a133107c8364ff98c123fe283ac5a920e9425e10982d6a12b033c07d509384ba0a2a188c63d0621424613185faa11f02140718164a11b170c845c2f50cf53dde1318f76a1130bc477ec26306063bf2843c1b70c1e14ca842c25d1fdd17762ee868aa09f0bbc827508385460a6a840c61f1fdd41fe2c682c2a0fb163433a507b841208f283cc2090b4541de0db8276a0eb0cf429b50738c7e17ea832c60b0b5e4192316c5c70c5a1e64797503b8c1640ea838c5cb1e5d41be2d68674a0db03c42408454a0d703c41a68458a0d3046407c50678c7e1562832c2e90ce918b6291862d1fdd3f0e10282e31f852cfe59f903ea0c709847df506180ca018425344a1883e128282fc5a10479417613082bea0b7047c07f505980ba01840d1505782620afa6e8cdd102e233e282ac11b01f11cce17587328b7f16fc2a250538b7a0d12828c2050581413e10682cea09b01bc79f504b824e019a824c3930959411e19e84c31da941063199040a08b1b240b1432d8bf60cb41a050438c721a3a396c3051df91c5e38b872ca08315ac2ab473381c605820d6c1ad0381110e07182eb088619d4399878ea07f1cec3b54f63819e3d8a81ec39507e140ee1758674a073033c81bc11d01f11b7636e81cca06b37240c48ec2a0670934127821103c140c609180e8a05f097c15f502b9bbe11346f0502781aa09b400b8136a03f02b4375c0470dd6095a7a8c5a91ea1402606480ea9ff316bc33a46b98d721ab27f4c6170b7619e27f1c07301353f862cc86789de30674778443d8a6210f439987508f03170433c43ff87fe1e027eec63b1e6d3f3e1788f329f6b170433d4f71819e03e27adc0470dd609627acc4df1ee13d4619e85309e87169c33a4f418c621a3a796c32906b9000e00186ac885300e42144ef98cd63cb2268c52509a1114e29184529dcf))) (q (q (ReplayFast.packedGroup 6 0xdbc19f51638b2e458a836c62f20d918b6336862c9de312f4778433180820cc28b0c59722c14266317909889a3165c268511184c246e27e8c10b222112361bb848c891300f424443e187323f421ddc3bb07c12ec62dc8bb0837307ac0dc453f83fa14fa8c0c1192301466e0fc919aa25b144c896515d8b2e45723cac5c90f2943b62d990eca18b0dec862453d870a14f2034c09f00d1426e262909aa0e31374838477d8c4a1df23bbc6250eed1dce31b87729e4b01ac792512382423d121bcc37922450f7e1bd83dea373081417e82bc99c305c40ba8ce0a36f46342ab4eaf841a0bbc1838eaea36b0bd433f51b38c8215728d8c38b094d46b605d8090a34f0e1c2515111889a031407950d18c2a150a866c0b707d23f8a29fc53f0389431e2088419218e0d02246c1170c9e123280dc0bd03453fae09481a29e1704a480d4d7d82f232aa03dc07b00f2168a6b8c2110041307660e815b1a0528561f480b708351ee61c890c08913046c7f5428d84c20a3437e82bc867f122419f46818c761a421d8c38f076115ae2f585f10cc50fae1bd835a878b017c868435f8bd61a02194c35f0f722a642b58a9b1dc20e4c1f58a6f09ba172c64c812f06520be418483051396284479782e50f2e1c2c82e43298f720d7c54c856b15363b841c988771ae2285409483eb14de13742e58c99025e0f1425684f1065246b250acfab20b2068c38e80bd224e0f221e2c39310ee065c2fc85f1084a10ac5448a15078a3c2c09389cb1aeb0c2414d43eb87260faa6b8c56b1dc20e4c05a8d7107d70fac88884ac87d70e4c21283ea9ae33f8c64cc4b109661094278456b9dc20e4c2b584ef193212cc81a830d20b235067e28f97206534fe1868f80993317c479b456b872612b42f8868e86bf1ee469f84c506be12b42f88425155e15ac26d868f159515ae3dc8d3f19321314442835f095a35042128a15155e3eac6be8d09086a12042268d71158e35d42b591a69a831314071899686bf1ee469f84c50986296c64c8d4106be4334888c4eb07d543362628acb0992130c52d84f1084a12cc8888fe30346046c54085cb158e18747d58cf3227646cc8668305236224d28d9c5cb219a093449a8213236133ce2db85d286bf2b1c7d584ed155e12042778a8109da285455791110b6e3cdc2f885ef0d1a18e425985a315860d7c6794d419e721ee426284c314b634fc64c8d4106520fac2784f0b9e161b4c3ce8f2ea3631aa451343bf877e1dc60368fd31ec10ca6093811b1f561094275877106520d6c8d5c56f0ccd0ca602d8fab003214a47e88329235245b47c38f3ea35346ac1e14d4191523eac82c81a30e3a0f1405a80bd1a8200742158fd107e613c431a84771f4203e2827c2630606413a1e2cfab20b2068c38e80bd0789285608d8a1501f6414e21684ac87d710141f543c5878a414c1e44d41878a0f242de91229a7f1314261839314b5326609481a300be02e405e80b52162416426284c314b6109444283c9078a12b42de85c509d6117c55f8345126a2a0400f81c3132e038c0db8d411a7e0f4c64c47b989721ee27d9c26306063eca1f5d1110b6e0fac0d183c30a521494887c063068940d605a8fe2942b046c069909509651ee625f87b889db109427684ac910b04840748f45019a12ca3dcc4bd14920e4c3dc82f906360c3455384d5222216dc36f81a314e6018c094811b0b9640d425684f1110a1a2c30e8625154622fc55048858b6e1e5c3858305142a174c789913b110940d655385eb0be246a27e8c019003a10ac09b84b28f7313f43dc43eb8b6e101488783c306520fac1ae90ed22451ee625e8a490dbe1ee2442d0cd12451ee67e88aa7097a29241c98885095a12cc2788393222216dc0d180630252048408d87b900da01e41e4913b0b451ee604d824d0b3e168c3dc8213142a0bfc6b4815b18f13f4625e8a490726221425684b309da3f4454890b114e613f434891110b6e17bc31c863d0b462a843c48fa319e701e41a6809b206a33ca8d7c0b91ecb01b479f48858be2109485888850d222a9a442c42b085a17c42f584bd14920e4c44288831eca43f425881350042446c18e91a98cc646a27b2c4251522133c2fa85f10bd63d9450a813105fe46bc27e8e02a35f10b409b806d095231f40ad8d6ca35b1a6454b4fb385660a6a770c4c7098a290276dcfb31ad933e667c8ee107a63b6a8d5c5c51e7e0f328d4c69d1545469e2f885eb0cbd1d061a6856108a50a4608e829101f1122e777874109150a5606b82948dbb027c62d46bf8dba1afa116c22d0b4507360d381cca34b0a7c04551a386f60f9c1ac51a187d2467e05b809aa33b09cc156424187ce026a11bc2370b36090238dc0151e7d122638d8488a337154c0f0519986f60f941ac5197870a0d128cac37f06b9464e095865d0716128a8c8c0b90115463e05c8f3ea31b0ca41bc8340a31707fc03351898af2461e2d985d0a30b034407d518380d602cc0455181818e03ea8bfc007001e019a8bec005001a019a8bdc05b00be129a896c387017a106a1f0c51107c244b28bcc76d0eae153a3fac1ff0b091d0e2468743055907d60fa87f4a2ef16e42e9500b823e4252792c0b31e7d1c7601580b900cd1c661b28327069e0cfc38c871c8e0f16cc805408d81760eec038808c88d70dfc2a98f24808f011c38382a881a7) (ReplayFast.packedGroup 6 0x439292fd0030e4a3d441dc855f236d47fe0e38b23836e0b9c69c4af78656153457b8f97211228a257bc54d0c0614b47cb899901c60b7412f927b05ea24dc10281b724be09ec1c987810dde17ac79191ff09650cae940832b250929f62e584dd0d510cae2a682f106563fa4510432b8a9a0bd416c832a8d6704c4789914f02c90e362e386a8865715342da861d0cda180c7f486791262264c2f5820501c6097c591838d072a0e4c195926914fa295c2e584c3010a16c46078c8115ee1acc8598fef08623232591c99304be038c102861d0cda180c32284ad09661324097900905863f64943849d1552107c2408b230bc94a1e784925b14f94a162a68f971fd22b02941c42521694a0693d854c8ecb01ec09b472f8c06107c240871f0e5d159e2d5825f05b643940db91b88acb097c102861d0cda14842d581b70eca179480186e10df2421c44e822904ee159c2b280a9054f0a9c375527b8b6a19fa930cf230e911536184854ca36f0fec2ea454d8a9a49ec513904f132e038c49a88a9114e084c7e4813502663e2c7a68a5b24c246da93dc54d1f2e180c56582ff0262265c12f80e305ba46ec38686f304f20a8c191832924f549fe2e5868a8a9b0c242a6527d8ad217422a6c6990a9a3e5c5148699209e24dc17684c51332038c84d878f0d9222ac45682131f9204bc09a813302ca3e2c0428f4d14b9153634c8f970a993cae5de8f2a8a9b0b9409884c50c06266412f80e324f60b0c101858d0b1e08141248eab207624dc0e58ac50f1a16e430f8fd70ba2157c2a6527b8e1a1c4437986c904f20584151819706450f761fd83dca4f316e411d527782f605828e8d1cf23a212b293ac5610ef949ce2dc823ca4e3158484344ed872613b2936c2091d55480605a809a84cb099490041bfa116170c1048fa520f23fd411c823d037e3da4133d0bf049506fe84585c30c2e06fc2fd826724d949be30b8992a4db16841cc839b047e0082935c08f23aa01c42595269a35a174a933c5b50cf11d9e7c68766a4cb2b2c26e8a80a4c7098484c841f248e1cd2930cee10986296a92fca5d15823cd44cc51b7810a40248ea8c0e9e3b15a48db8f1c8693439c1a483810b9d49762908f28a4b7172c35452478cde1c2c9234d719fa635c425952598c82156291ac405246a47da895c4db2255495e2f5847aa4ab00648cb5253826a04cc7c5525189de1a3a842c959210a26ba927c40f068949362f4867aa49745248dd52498596168a923c5910ed935c6215842d1ae2168a8fbc5b7080a47da922cced1b8605c471a524387020d22920c5ad14ad48fe0ac8c26a0f3170c845907887070e0c1a4523d8c2e16ec2a2523b806200bc2a251db883e476a91cc24903ba3e3a91bc393079142062919080a46b3c941f9523380ba1612918d18d1e3948be0428c73058e31ea206c3c9081a0f2a916c59d0bf5485e1308609242d48ae1bb848aa453107c8f645918b22178415e5227872a12c290bc41f242d48962488635216d488e0a08c46a443038c6b5521f81c61fba90ec36f0915486e3198556a43305f467d52178c5e3be290ac55f2195484e01f80410ab948462d0823a8db71b6c35e520f9fc609328f6c52323d948361ca84e1096135c610a8d70a4170a5409b520988723912903c61f0a95481621285faa407137c87b520184ce00828ffc12f058547f60ef829898d319040ef829c98cf31a41d38c66a3f704e46fc51ed8c563fba8edc481088138a671491ed23b53ba6017802b046d0c5618a8ee8a3f3006400e8136881b10341a251f787220f228facea7075231aa7a6c5b71e9942163119084844f02142d88226a3e7358c639814d1c5d47c62d887689b3f367c0c58cd4a3df333c6cc818b1c610a4606782909d3b05640ad8e2e9c53476c21b843b1d3935f666b8da103163922674cce91afa36fa674c17502e233a2670cce11c5147b66ac84351ab538a67148d9703163332670cce11b6605e465451eb99fa34c40c58c96a3d331245f6818b182d479e10982d2a3cb17c425a43c19aa237d40a08c5e877b0ef41e085a2a3c337e4713813b18d5343e7b0808a86570cac1a34821a3c2343c0a88820a3c718cc2ac511999ce38bc0b88dbc8ed744643b583409043343c0a28dd68edf20843b7815102aa3012687cd0f027e347a8f0ce231aa204e46fa51df9aba37e40a08c6aa3bb01041aa8020a39702ec7b24eab83be0922750d1cb095936c67558db108a23a828edcea91aba10e474f47878f0e168425851d98bf20b2425945518a4a168c1c9839904920d040fa85448a8707d42a88542a2f3006404d476ba23201941c281c10a8511663178523069a45e43b582870e76116288cc545223207022a7cfd70a9d0a861318fc9084a04d421582a103ba0082742ce871aa210e474251d78c3a189c54751d580da023a7cec4e71f39474e5238085124114ce2d386070a6547461cd8020a39f10ac1cc84ac9f0f0e4c7c351cd8a4e21f47c551cb8bea168a1fac4e107e9472610491c78b72168a8e2ceeb21960dfc1ac4f578b720e547ab50ef884a43ba33ec67d2387179c3484fbb8cfe16647dd51c1810a0b9c62651bf8cce46f628985d49fef105c7fb51bb84be0b7482b50e584be0b6c87251b98c1e1c3c38690030de614cc3258276a2f3148c8bc4743822e1d0a871c58121c5431e01890c6867f)) (q (ReplayFast.packedGroup 6 0x180c2a8894d13be23b412f82db01c61dac4ee86170f0208423b5c5610b560caa2a8c645037e0a142b28349100610c621882118c2e16d42e887790af610ac2a882110ed5200e3228803093a0d5417e82610c3a0d24142866f07261e0493d85eb05b212cc256812f09920afc3868fd923fe1e7455585c70d15200e32281bf050a15941a48425011210c43bcc6170b6a17442e992970af6401c50a8551096a08448fc876a88630a1432283490861159617a8321063e049c5d882b8886316d42e885d3071216143fa9059064502262da83930f0249ec7f485e905ea02221a4c1bf050a3f141a489e50c4616d41aa86030c8a1de4558841f0a8610c452e82610cde2b04290871f0e9240947a8454393320e4c3c0927b1fd217ac16c82f5158212cc49b812f01c645221a4c355037e0a141a486030a86275420f894d1006201493d8fe905b20bd44ee856511d9150e322877886932efc29382850b6a29d41ca85a304061b7c1a484318c2e15a4218908d0a8648c42ad43498c8a12741aa82fd04c2187414285b50cde180c1a48ac51e561c3c386900323fe2934554833d1ea2192475f4f2b86aa0b747ba4ac58c8a12744c5896b1326120419e8ebe94eb0a142da8a750c8a06fc5624a758c8a2efc24e835505fa098430e8527050a19bc1c987811e9a49ec2f5820305b212b47ba84c90e1a3f648ff879d24fe29d2562c5d10ba615c42b98ac508353c7600d8136977f19140df877905092ef616e92848ef316d42e985d10ae62b142da85d10ae2174c162877908352b1602d80bd05720c8a3bcd27d0a4e16d41c98f4f01110d5614283550d221d362f392668c5b0c044d74355837e26bc514830106a9153e26d909886ab28a414281bf135e180c1aa8a2312b209742a78a19083e136c316454f8b6a17442e9855f1e12282c838879b1fae1df40e58249049e08548cf4355837e26bc14285b512b20974152866d0c46180c3228355093a286420f8481177a1db43bc90250ca110be2f38fca86ab06fc3368355085d10c62da86171e3910be4d782c520e2282a1aac63f037e26bc4ac825d054a188c30187990dfe1d3414481cb0aba15641aa855f0ad2465c3288a210a424214218842f1d810b1621284eb21ea3c12142c2c5050a06fc2a78ac505f6275420f84810d2a3f1426484ef13be27142e4834d0e82114c4ee855f230d2b160df91b50a9e0bf45658ab1083e0bf413086230cde180c7958ac523da1e2c5df8525098a0b947a18ac09e5719bc2938bbf0f163fbc290927d15812efe26282e5213619d449b85ad1e9e29722a7c1bf0a9e0bec4f1454f8d0206fc17d928c88b33fb494a4285858a289c266866b0d020a1450c410181a20402142c41f037e26bc31186030d2a3f1426484ef1446282c2e4834d08b241b4142854f0e7113369458a26858b06fc3229299058a1a0424e84cd13c62754262929a899b19bc94482610d02180c26282e5242e1a442f78131057e3f643c8909b0cea249c2d68f4f14990b1694c81bf058a133494989e2899b191424e866f037e180c311826124ca2b2c557841f090247fc5df870d207e13341ca8f2b05b20b8482590c912693cae5df82610cde3cac8888203238e24d2932c69925390b160df82c5236b4a344f142c5a53206fc3118261254a2b2c09891b51586171c16282bf1fb21e743458f0924c90b165658ac30b8e04c416c82e1126a3c241628fd90f3a499434542c58b7209841628203253d46d694c92a502620984301904b057e1c3437991b5132d412e45388a905b20b8449a85b922ee1744190831f017a15c42b9904aa54b09843018699098a0b9409882bf1fb21e4484d8675126e16b42d38a5d15820e4c951c52523914a8638586a720fa0af294fc2491e7a08e294ecab1098a0b9490b52998c8a289c262929914521a0424e8a192537120476452998d32289a94bc24f03f240ca81fc1bf13c619bc81f527d8b6649f294ac38908354a4e0df928ca52313bc7e651ff8c0647fa864d1c904124324947cf3d04914a3634c89e4a5171a6451452898c8a1a0434a8aaf093a132481f4fa98abe3ea2943c66f040a47c61c791f0a3ff107c2408bbd1fdd46d615290a2a1eb18fc1ab90f51ee611ea81fc2610902107c311860305f641b45de903ea3230b4488d900923fd420e09081a2a02b0c2c33e4af780da4642389c1c71e1d1536071825f065706dc843901504f506fe2a6832b15ee1c4c17a81be8e271c4c2a69083236a0bc492d8958a36b3f2c2f691b50e5a496e47e8f3513fd46d67e585ed0e5a2562841c54d0b8214b493d878105e217a41c9808987c217442e99197082a02241e54379880a48d41bc83c28e27153438989158b8646d20dfcfcb0bce17ac0df47138c3a19b4290854d24f60b64389908301c6097c92d890909861cbc4938f09122a4a162e5813105fe1374899868aa4b7038c30181312291420e30188db12d6130c94247138a9a16d433c85ed0bd6179c93d82d90c3a19b42908603072612cc256812f0992496c071825f22921c4c493841f09021db47f7871f0e6a1c343778455057e09e407782f921051c4e78489150b960bfc38991baa293097c10281b70586452413d525b8a9a16d433c85eb072612b4264861d11b6496c34186df09e1496e784925b12f14a1692f870f1e25497e042833d0b56497a940cf2305fe) (ReplayFast.packedGroup 6 0x2bac6388c6f0d0a0e7c3b4406f8b7201bc11b4aab841208e2542c28524f501be11c806f22ed0a1634e828494f308241244977882233ca47ed1111fb21e7438782fd0b961bbc54890ef14924a1c2908523153a49f4550428591fa0a1434c8a9912ee0a1447e82d90c460984538c9230b7240649428a7292ef23f415d897584360bda48cc5b5203123f647e85fd24cd23f617a8919083a1a7414282d904c225d44c0891d222223f47f48a9292eb0a1416c862304c21c8c7f48975250a25da4bac261250a25d248cc69d050a0b64130866f0b6a24644c0891d222223f43868a93210249f454a491985b2098417e8623248e1e5c1428fe90cf217ac391891920e225de14282d904c2244c53888fd22212466130866f11b2260c92e911091fb06dc2d591b8850b0a1434e80e08a9f16d42e842858d32153c14246f1895e12c42f58fe08a9f0aec1f082d90b6a19e42f385eb0e46153c145c4df21e23d641cd81370036001c00780cf084e11ec247849306b6174414585d28a9f16d433c85eb0e46180c17e862304c219bc2a7905d1eea1644097858f095e132434587990de63fbc20f86f08a9f1c34379854f0de3188c13082c5250a25da2a7c70d0e6e153a377c5cb09ae1a2a142c2850c060b6417e862304c223f42dc90190dde1bc4923841f058a263a47ec2bb05ed1bbe3cb87350c4622bc34585cb0a9e29e219cc40909c2146a142c60305b20bf4130827d050a0bf43118261067210c692582c486734a144be42c58c060984555428b8ae63fda142d0ef09be0f3c1ca84091e0a406416285d507e204bc2d9855f06960afc38790031fae1ddc5328f510861058e34c81bf05160bf413e864502c6067c8a9828506360ae403281ff094617542048511115e3b6c767428582c6454c17e82610c4623f414283391fb21324270850f0a223d7c3ce83e10baa14e43458e290b960a944be4163864a0a8c17e82610c46180c0b1891909920b7454086ef1dea3c8c345858f1ee92466192864506911f86104824a82c7058c4c743498fc204ac28c428b84fa06fc322828b033e0d2415c81ff1eb21ace2cc85d08693454c0cf819721de1f74878812f069225c447084c3010a0a14170851da08a1c42145c1bf064a0984311827d0c8a0a2c28e82b90fba07fc35985d5250a102448c451d823a14723c1d18304950a2e13e8645064a24b415184df084a0bf41308623050a1c3437f828b051203bc0e5851d057207fc2e885d50b32166c20484b51fc6092a28ec4df084a018c24984730a3a11d4204863f0f0647e41ad492d80ba016c15c48fd8cda188c13e86032156067c3ee892d083e120447e854f01e2143c59f4339864a09f485582610c46180c47e82e1250a29e436f901914a616cc19c8ab491fb19b43118603083e153c26d80f10e6a2d143b647e18a32469c28d47dd84123ba42dc85d30ba208e47fa81fd1fed155e20885d482c70bf4130862301e2153c192873d0546058a1a9c5710c7e0d4c2ab46f78822146a359c2dd11c110c656682c51509084631f8474837f180c0df821105f2038435982d908620bc417a89af11da253487280e304be1c34379827b036e3fa44ee46b3a4f610c6108830d01c206fc8da4379854a424a1a4c2a501c60b746aa433989860a1492f870e84f30e441bc40e184220c1407041638e020a2a070c0e104220be4301830d145209840b1899881c3084418280e0844f149c1a440e1886216d410882f90c06174404485d30abe0fec5d886f704c203840b1c2a505ba038c925827881c325ac3f087dd098641c40988979072a41e446d8f1305c208142d880850e1e1c4435987250dc21b2407083b91dfe089c0b1833903d2407a37bc603042210c404485b50ba2157c5d889ff12b241c426182a504ba038c505839520f249a447e925b05ce021451082790a4a3ccc37b8fa506320c5c3648245187205940b58bf0976310c4301879b0f321e5c80186f30e162ec41308285155625ac46d8f5124de42325d8c60313fe25647a882a504ba038c510827905b23cca562d25b144129d67db8678886308441828699144e098433686230c0629d4784843095570a94540c0e305ba09e253aca8104c24a14401c2dd132d10c62188aaf0e6a107c401876c8eeb003c3ba49c589de0e548f29250900714844018abe900b16e42e848038a4649f456145658a7e0af22a8c2e31f8614fe7c686748863153c557420b841614fa1aac6f304ed08460df864504220d5421889e305e215947e58f3311da17b44a6855113b91a060428c0288630d5410881bf10061a044ea841f09021a044ea8f9f09923f144ef84ef138a17243a0843113b9200e0df835525191de630191da86ab0d543bc8f9f04211de61aa84ef0422191410987791f3217cc16b8213086209348668fe30baa017c91947799f8a0d523bac04d01d10d561088f8906a91546071919086ab0d541088431842614942d98fad049a401c2e943558c060d545658ac11332169c26282a504ba0bac071843120750d5610881bf0d32265c55f821306aa09241268a5b1ed2460c79a87751269150e09381a2886342943c543558b6e0e4c1098ff504923eb429585270bee078416b805724a50d262129072850b0b8488842118c060a141aa82110a8619140df8565069210c22a1c7812386150a108c645037e0a142b2834906aa)))) (q (q (ReplayFast.packedGroup 6 0x400c2184db585c64442452cf5115911c4e75789948513189c26d868a83bb1c4c0ee8f94850b07fc15c41dd8e260774142893305b20bc456389950c1622943c586f304260c1416b825b049a092479281f5051249f455e81b71bd6407462742898e26427c564830504260b5c12d8fc913c20774452878b0dfe18a412481cb05120a8c191821720b20782452c2f1158e0a147c38932842f09a410b82d68e270c1438948a3898a4882389c2851266228c142893305e2446c4528fb50c2e2a5c8048713132922960ee8285126629648ea808518da0b9c4ca48a3958e0bb44518a59098e3dfa451c3931146229409981351f161882671cce31c5605c46da4f7f83ba0a144998a5923aa48ba7bdc1b71cc12ab62e48f7a83bb26545568ac9050a0be47bf8ac7060227841098fc9114a228c09a81331f1609240ee8f8f1f5a0be44998f4d0b66092452c91d5157a3da42638f8d810a06dc6294aad9efe2b1c17c82851266084c3488f970be617bc31d89e105ae2ab47d180f11e9a29648ea84c71fbd3e1e84d8a969eff3f6c56482f11dfa0c044f047138e262af2167c61101c609ea142c2cf157a14947bf8f8705de0a12757c4c70b5a40ea167c2ef059e16a648a8ac6859f413c4f08eaf15920b3c52c85a9132a22944518f95026604d47c584c71f1a40ea167ca97059e17b42f985f71e5a26540718fb5158e0bac2628d62859f265454b860f041a229445182cf05aa0c1c564904f13c204d40998f151f162b1c2d382eb098a19d47c6c7851eae3bd48388a7e9f0701b40104a1b85fe286a7a8c2fb1f2e27823a0c5c90e813ca61bf835a9e2716e483d4413872631c41e584131ec93afe2db841118e30e4c1e14bf1850603ca59fc30b1f891dde2b08776946328440b189ca945f08a40548224945b121c0df4a2b819204da1fac39507e9288e260909b24be1e3250dc4dd0d15284e7b2805f00b60684251851e941b13142638a469407021464045dd8b0a175215ec66d0b960e3c3b4870f0f36177415e46d78dae1c124d9c66d04c23ca47ba495d82620b0a480c4c109da400433a42c18e161a9c83e82c08ecf426c09887668edb17b42f391fc8e6b29e42dc81d70ba2174c1c485848c4316dc7d644558b6e16e448543b1920228bc50983b1145a1a7c34c8a2314623e747cb8a1b1366107c310848101e21db439a8455099213643478a0d0be23c4a3b6c901145e13145094735920228bc1d88a2d0d3228c47cb89b30d3e288c7ce8a1b01e2284c2408b3f120228bc39a8a130d3228c434f8a231f3a286c310841f0cd61db44ae43b1920228bc1d88ebf14450ec64ae8901145e284c2628bf1145640ec3c687250ba6284c1fd8409082228345018c71076128ae4808a2f0b5a169c5018a2b082231be2bc85d497e3284c2db85b30b72280c5f88a2a920325746378a231fd228ac509927b05ea240479a8977140531be4ae8a13033a12e463786790cfe179c3098a2d0d3a28c43488f9706320c5c4d982a51c4d31be7f48a2b142617042e18c6e9e570df41ae4f13872a13bc2564edb80e604da75fc69f0d3628b479c8a309d3b0e248c54c71866a0cf42a08a2a98df240479a8a0297e33cd4480476d84ba18443b64bdf884a1c8a5dfc0ff01f218d40684bb18b6a184c33c4b4584d60b5a5a0cc3902b63482566c391080a0f0a1a4c2e706910d5683282e9036e0d543c54ab58162317a50ad1b707691e0e1048783047926467c181f50ab11dfe2d592708e7b053474e43f588120fd2377c6270ddd1b4e184926c8ca3183483a45e589be4892276c60d1ea110c62d59086869316ac84381b7202d0b162db85d081130b14044869f05150b1604482e5098a180c2768a1481c33f3427186d2811302247ee8645058a138c070849d090e12e418682fb1d910b167e6808885173f540df40898112058c14580e1090e058c48a873d142a2ad40b189150c06188c47182a5058a1be43bf8a710ca102260b18089051710c44d54089857616d493d867905b2179c2f5872305160224264843102c62d144c84089857616d433c85e70bd61c8c145927b05ea285426180890c8a09f4378900923aa3e8c2f282a501c60d246ae45e5942a130c0b185e513210a2e1f0828a8f271e4c7248d3102b6312250ac08902c610c44b944ed8b5a19d427687848e7b0b7417088e28da73cdc18685d10ba618e494b838914290226218808889db3c8c47e443185f610c2044c0890d3e25dc0df408981121cf407084ed1fba263c17d8131033a1b4a276c0890e7a0384243864509da3c5424e84b905f6067476483191c891cf67ea808982c60aec04489aa8e5f0e4c2e08a748da7107c56680f1099e1cf436981928bcb03c420f86030c4609843378b41184a17943978fd902b223f25a2c2fb0c06188c9314b3f97be416c5a045518b5e1542575c4c50986294a1a4c31d06912b36267906c8b7716ec91d4ab5826223f48a78ef0950b016c20d4a718abe153a47ec26105f6415a342c5cb23e116c62dc9018873f180413082a5036e439416d83550e19058e54286990d3a058c0708a98850b16e42d0839b047a42ec8bb4163873e0b7454286990d3a0a1415d8163130d0e7e4bb8699150a1a7414282bb02c6188c1308a71149219bc10d8205222223f42d880850e1e29cc370839509c2102477f83f507e206cc792918d2226) (q (ReplayFast.packedGroup 6 0x18484089aa80c301840978fd281b3412c35b40618b3e3fd48428b7f0a4e14ac06c8f271282092c0f0811900c23d148258b5e928323145aa824712812316016852b0a5201cc064802081b323142cf8ff5018e42145bf85250a4e14ac4d280d900c2015402d81e1038a09245a590171fc60b1c7848a1e934b42145bf859f0a4e092c79e811920962ca206cc8c50b3e3fd484080c7210a2dfc2fa85f7159e296478480ff01b2269458d82c7143f287c0788b35165e09cc58649a596fe17bc2cf85f70a4a149c29585e91e7a45040e2824900ca0b1c19883b1143e03c44d24acf8a4e03e4567802f1e7a3e2c0398940959f2c6c5a582c71db5296685f859f0a4a149c2958007002a026c02e81e1038a13441248b4b058e0bda462c59f2102031c5bf859705760bdc8229141023208ec12587eda3061b7c85f46b78b3e092408c8bc08ac708142b241198a4e14ac072c1f903c1031e4628acf1766426408c8b3716fe2e6c06380ad014602a45b38b0515da046c85590bf01f2033c78240c7a10a2ea40638119166e2e6c0f7896301ca1b9c12b40e5a10a2ea45cd81ef16fe296458c810f0fe21fb429287030d6e158c35782ad17720d8c32280891c56039403080c101f1158e3f6899f0ac61aba08cc0c7210a2ea45bf85ef0a4a149c29585e905062e340f081f9177219847e140c7a10a2dfc293852b02322e340f082471e7a01845828b17018e2cdc0be8f4516a5031e06380f8823342145d48b7f0a4a14ac1418b37165603e40308119038a2df2595d08517521494293852b0a52031c0678b7d228207145dc80650a922ed41ad8f0506b92b3e2fb90250e5a2b3c4d582e512c52b3e17582dd146d26965988b470a922cea4a0cb4d16560a0c5a848c58a4e409456b90a5118a149c4a08525159e14ac0e3900d1349231629390851752230c4628b7f0b3e14942cb852b0a5208e411e8f3d171a092c14190bf00d62cdc01080cf038a018478280fea14b149c2fb872d05ca0ec284cc5f70e59424e031806505714216842904496c72dac5b1854916e9421e293852b22392f0e293852906ba13ac1ad4b85970a2a6c2628aca970b12fc25c8aa697072f0c2978b8296272e1421c8b12a0eb183483a501da03a2e8a842d0930b2e42142e984190a4e2dfc29581ff03c2167c2f48ff504920adc18b9086a127424c17c852521322b042af859f0b2e0c5c1829141133228a411c907d126d4266842865d0a4e2dfc29581ff03c2167c2cb85e9056e424c18b831b1fea092c33d9137016e438a849c52716fe14ac0ff81e1211b167c12450878cf6438a842c5270a4a07fc5bf858500c60ae25bfcb7f210317a42cb8678a0ff1b8c114507d886249848725021a0422c3e0a6813b161d41ee0ff8fde96ff2dfc82281ff0b2e0acc7ef85d2a0f3167c2cb8238a0eb169c48050738d4a1f2a810d021162141b61c58e2aa0c7017c02e8e2a96ff0c248318b7b96f617bc2fb829b0532046c29285970a4e174c2e88389017a07e4871858496f307ac0f78b7896372dfc5d58273163541a62cb85d2a0c70c24191505b8bde17a4331505196ee14bc5c7504b8abe41162cb85d0a07f0ba48064b61a28a2d82812c5972499407e28784aca03b2c5421c8b9c9e53149c2948f28a02f033c8b24ffb816a09327f2c27104e6398a7c3cf870b153c3e78787ca9fc3232c468869f11553f7e1c48e2a9f973f2c28585091dbd3f2e72285051c853f0e4d4899f0ac226927dbc9ab01c62a9a7dac59b0ba1354e6a986891a993e3e34e81bf0d322a627c3c1bf15353dfe1c38fe49ef7386c711821f188d196e32d84609eeb1a747ba4f0f80aa014c016802f00b21fbc7f38f0f110d3dd60df88729e370b9c3f5426584ca3c6a7a8c5810b06019a77fcee319f60f4c76e43f9872a0fe2564c051009a127a31cc63924252b1e0268051094519460b88e3f07a6390a1bec37d070e0fc2274c4e90d29176e2b7921a87bb16e480985d301260f72221c12b093d108e1788fba884300f4020847a86ef109431a85da83db038c757878f0d920594040808302c21e2c398878d200618242d6833d12021944221844503da0ddc0da8421084604540014a03867a280a55ec33d1add2ab619e84c30e692a5e2c9822894ff022c04885b91ec12966063906893c33ab463d81591ad5147617080850a3a2782512c1ef1ff527861709050932b0b9c7bd4277823a4252112c7970e161e64379879b0dc2400c2d5820504be0b6c30781b708623dd41128277145e09ec29b837103e23daa499d07f2075229617e92168e6b038c6b744e789ce1a4a389c2fb20c517f60b58cee8bc342ac19145a98d36162e2c585a883bb077451282ff0b53178456385a90f0216a42f08ac703ba28942f585fd0c2e3c644ca8abd152e04bc16e80e32292245449945a994b216a4499899503ba289417082050bc22b1c872870f0dc23bfc0db8fe9157916a62f085a88da70dec1ae45e18bc224cc38989e10b72174c369830920261cd480392a28e27077451282e511fa3f643c885e11266229456487131e9e17bc79b48a583ba289417288fd1fb21e743c8907114fe1b7c389c71314b117860ee8a250b161d9c54b45df8c562ab22edd22d0969175e312868a8b17077451282ff11490ee62ef85d70bb6178477c43b38772162c1d94e2b8a4e14942c24deb8f1a) (ReplayFast.packedGroup 6 0x31a1dfc6790651031e0218361077e011404e8feb008a031c2cb859f163a08e2063c3610a5e01140218231069e1b4c2f485ef0b3a17dc44289db1f56416414e8b3b0632198c063452f808a14bc2cf8597063a455a332cba501462c2a297c04306c20efe8d6809d077e3cfa1b0c043013a0a4c19a859d0bea165c1e190c30965031e29786650e42031a022cfd3015e011458080a316c90116057804516da17d42ce90cd0959011605780b116c9010e02180a9008a1b041b0834f0da62e7c59980a9174611340578b65013a420c054809f160602741498335162a40740a08083169e1c641e78fe28e430a4c19a852505062e445cb9051089a193c559434f8bde17d41a784768ccb2ebc1418b928a5f0a4c2f485ef0cca149429388c516261c845e8852f17c523162928527139a273c4a58b4716511c861498439145a2f944ec436186c2010a297c52f13cd1b06022809d1fd6010c05480af16c9011602180a9015e01141b0851316c90d8605480ab174101162f785f50b2e011423b847509ca2cd479485ce808b010c1b08044878f16742cb83ca86c302a40578b65066316742fa8696808b011402180ab05260cd42ce8597078e2cf45e78bd7089a2f5c1498bd9075e10d451f40458086027c05582930a4e14a4369919506c22cf45848bd717ba0fbc5ed844b03022d644628b2108722a2a021c0af15c6010c57980450d822bd4052833115b51b0628986c08663010c1988af28d831b4c1a7c37b227501160218af30a4e14a40228afb0d821b4c1a783608d83010c579804515f644e40578ae30a4e14a47d5835b22760d3e1f78af5014a2b6a198cb4b15cd01160218af3015e2b8c04e85ef0bea13240228feb08e901162f785f70a4e17a47d5833080872b7c4e98add01862bb45a8804303162b6a021c45105260c9c0578ae30086011404e8fe3079e0d3c0c6872115de1b0412380f315ca0a0c18d8ae896a306045704aed95ce2bec0578ae316a22b6c4e9809d0a2243341f48ae11fd60d2c2f785f508ee2bb427849d393a62b9e57a80b115cd274e4e98adb16a3028c57349d3815e2b8c56f88c515c206044e98afa96970f9c59a4b4785260cd45c1854920a12cd6293852907d512de193834e815f02b425b8b35015e2e845a58b46969b054409f8b1517122d3a5a5c175217e0fa45d34b4796660e0489f8b4f02de2e9a1b5c36b1ddd2cee82d8e2a967307fc7c84b3797c205445924a8b8bde17a4545865f151d2cd605680a715cd2c365868bd2966306fc4c04b2f8bde17dc293852b03c2091c14d4b2b97c645a45ea40c79716031c5d54b1d8a4a14ac82c81c4963714142c54b1988ea2c5e08d81a293a714444e94b0d97c211345a14b0783f2092a582cb4915c605245b84aed960a2c1c0a1814115d92c1e56e814716312c162f783190d212b3e18d824c9283046c84a4381807a033c4a0429385262b3c1c0913c95fb2c445b8815b15c52bc628680bd1fd52b3e149913d070a29662cb85ce943f17bc2fa89f1807a010423b429385262c744f88b690b3a22124f8c293163a3c9c59c8293163a05a40b88b57118a2c1a4e9c1212035272600a90d8938716742fa84ac918b00ec46246d38a4e14a43694533816a068a149c5330526274c57880b90b3a17d42cb8bc913920f0c34bc51109590a4e4e98af101720a4c5d680db0bde149429585e920b2068c4e1811b02522e3c59c90bd178e198c0e282830c9a1a5a4edd0591387167c293852b03c2270c1848ffa93a7056c5e449c38bde17dc0d1811b1ae92506295852900563e0a149c2930a6725045b44293852602f418d8bbb0a8617bc2888533179525060a88bc8852700941498b8f006e270c5ce81e513a62da408689410dd5274e149831b211927260a2815b16ae430c57849c393922f12149c941178a2724149494186c6270a149c9d3210e0a4c59c81051282009435786e7134a2e724e9cb9d03d2452c5c049c981622e724e1c5250a4e2f141b98bcd178e19743fa49a58162095a4a0c037006a2e3c1498b388d2f2e0458e8273129d14ce17c86970d12018225bc0a1015a2c0a06cc0d90b2e17442e9811983f23f7a06cc5ef0b2e17a406c866102320c24191867916f503661599086818f0a1c59a406180c20be45bf859f0b2e092408c85d080c32dfc292806113da42142f785e9018e19842af853301b2422c17888f712a641f44db40d980c2031c29982d9210a17bc2f486630cc22dfc29389f1102a205c29289ed0b2e27dc2d386070ba6160c77389e501b2270c4a087570d4e274c25b867481b32dfc2f785e9210a198429289ed13ee181c2d3855f01b125062af8817080a10544e490e30f2a125c4ed49018b3a17d435bc50d095914ce2f785e9210a19843318b7f102e165c33d83250252165c2e980bd21c5031e5bf852500c227b42cf85970bd2031c33d89f70ba2174c7ef81fd047223dc81f8952818f0b645bf852500c227b44fa86010a4e27c42b085970ba6031c4fb85a70d3e279420889c301b324044e940c796fe149403089ed21160bc447b89530ace26da030c59f1fea031c5bf85270a560184126824b0632412c0f0811900ae2bf45ba406196fe0364182806121020bdc0634061818e018435b85330b3e165c3f6823a8a670b645bf859f0a4a149c0d98f3d04920c148258963133e14cc93088fc8d6f))) (q (q (ReplayFast.packedGroup 6 0x1e3c3648fc90fce04bc84746d3847e21fc005867103ba25dc42484c104a23fe43c28f230f1a400c0048057101a44444148213060a09243f381e124fa1b4c4594251847e0ba43f3423f8e42094411f83750e6b19443d8472184a2117e35287c684a308fc0058251118e1cd4426425187f208fc015803104a2210c2e0845e84a309443908f150fad1c86128802d005600bc0db8b2305ce31340ad8e6284a3094432887d684a30bc4128800b0e42206439ac9771ee91c8616c86010b56002c0b1825f0ca220e43fc80e306561dac2af90cb108919462e0802b0062117e1c983ca84a300b4015802f10fe18343f381b704a20b64178882901c645245fe81491a8509463f382e710fe00b40178f0c847f117c390823f06ea09443e18f350fcd09461ba8721067a194402a802d005e00c402b82510f5202243d682f105721e9c1528d591cba09d474542518e4219441288f350fa109463908089067a194402a8057057209447de87d284a300bc01882a50e6908fe22f87210ca20fe402a805711662024128823f05721f8c3de82a5005a00ac042880a8e6b06dc72e47218ca221fc3fe800b02c63ef440e465187f2015c02c865110fe21e43009089103a0c2448a85b50a9e1f6c3d986790abe161412f876d05460d22328c4c307f20dd4015803109ca1e9c50187e289cb00b401884e5067a1cd2272c02d00561ef404280e3181d117e22f86a5010a1f1a22fc8c700163e3c02b805500a601643908361118e220c016802b0062117c240889509be304421c8c8288bf015c02a805300b21c841b0802b0062117c63f84e51905117e02b805500a601643908361110600b4015845f0876303460884e589be128a22fc05500a600ac0028059191e3234251850f0a1a139422f846310ca026c612865117e91c864418055005a00ac02b87eb05721c843fd880b81c630023fdc8830e42015c02a82b90fd600b401887fb005a0ebc0718d5c90030c1419147fb81c635623f7d16d079907760ee86990d3a229a0eec1dd0d36231a3ecc5211fe11f2e1108e568ef30bbc7744741830a05f46d1471999b2060465240fd9bba429c6cd400b80163ce407e46179a5e488c6f146039c7a482469740fd801603f430183750f95180e44383f911721fbc79a90fb10a116fe607821f1a85059630a85be81fb41cc44387ef001600c42a08049117216dc79a88508017002c839800b110e232c0b2861701fa20c43f7825f12ea1fbc16c860307f20bd445c921f0f9616ac3b5832b242a230a07ec00b02ca20c407e80571dd21f2c443802d0056487c7878c0307f202147f0897710a1132e6018d230276344a189c1131ab503f616c8ee90fde0b6c3e5400b82ca002c0038005026d002e0b2800b103a3f54439805500b2129c7cb87fd05f603f47ee886c81fb3e5c02a800701f21ff443f848301e20c346e0400b801603f4145cfd50b1503f6145800b9f2e015402c84f3094e002c4e280fd0e3202243fd83131f8e202a189c4cb083e121c1894719883e121c7cb881b09960c347e2882706271d0434f825081fb03f47ee881e81fb3e5c0448fdd1001002e7cb880d00aa014c003800b00ae01641868f371f8a18ec79d88bd06ba03f4448847f138a21841a68e731b920a1c761425184a20224188c82507f220b2128c80907f220420b2c16506220c4c1098250847f0bcc11f425180aa014c02b80591f8a1a5479d871904a11c8640887eb054a231a38cc053000a13bc04d4165910e232c38c8efd05b23f24097821321e6413c46887cb243e13147fc878b0f1e1cc4364877902ca058444c808510a243bc0ce88aa8e33205446588870fde0a9402b8055057200b4015921f18021c646ae815f1aa91c6601682f111a2487c2628d5c8c2f205444388cb011220c22b1c5af0ac516ee89385d2887b183421e436186c2019c264831522fa45fc2dd86170e32026c3ec90ef0e4220d426e88508fb31f6426e84d911311f6643484db10b11c8642a84dd10b62194390881b05fe04c429f87d88e43215426e885b10ca16b430484c3005a3f2477e82d90cea1e3c364872101c61f6242dc85509ba1324261803107f23d9c42f8137067a0c3c678818f1d8114fe12f8611098216b429f4855805a00c42648315243e130c42a88d107f235bc19e88b890ab132418a802d0fde487c75782eb0f0a1e3c79186c90e423f24418813124ee46ea390c12f026e0584187817902f6327238ccf0922fe0d84033861701f613241ca84ad0bf2102400583f106ba432c63491930a291b4e19e8efa8d830acc191461789920c5430b86c109b61354784888a8a7f0b7c29f82be8d83132418a86171156133c78488988b770d8403384c9062a221c1b080670b76135443946178c2e137426a885c8c2f21a426988aa8b770d8403384c9062a16ec44384dd10a916ee264831506c2019c44384db17be21b21fcc6170b750dd617a823f8412170c11f436189920c5401d804106c20dd41fc886a86eb132418a836106e90efe01f803b0b4209421b0c3bf06c214be26d84dd10b50d86020803d09920d821dfc041007613241fc4375808200f426484d911360d863218f6e815f0dd437540458616139a021c0451686010c0578b2d018f165c2f483be808702bc0228b2d00860a4c19a859d0b2e0cc459e80a515fe0f0c8c140458b3a17d402283610d2e) (ReplayFast.packedGroup 6 0x4da3bcc63121d514de2d385370cd91c1e2bc87068edb124431a92028ed7136c797476989be146236cc131096d14de80080270052181c29b41cd804e00dc36c81cc800b00147bf475f800a3d42132c00504c91d6600291d08ea700146b84745800a4772150c00505411cd600291cc8e4300147fb4489800a122238fc005221511c600284708deb001487e46e3800a4412213c005084d134600284d08d8300147734219800a0862107c005041d1ab60028ef28d4b00147764685800a3d52340c0051e910086002802080cf0014033467b8be6198a336c6071e8504062fa85f10bd60402003c66b000d19460df8a3086ab182c1aa43498c1e0d22309c5b90f05011631d80448b8b172c50d45958c22171225bc2db0b29090605b8240872f0d9425b407d872e01f2273c63b09cd11562d98454859b0c34809412382460494333407b80f60b32070cf9701c10e461c8923484f316dc13c460d8cda1a122e2c25f150116f630890a28b2b183c8a4454d882e431a2a5d0912415151617288fc8a5b001491c44e5800a494c7e9446f82d632ca22fc39507e511162cd824a887f174c2cd8ff48867010401e84250c6a11da1fcc5b707850ede61083ad1b8d0a3e6e683d31b9d04760bb8173196903fe1f685a281a70474069828f01f203fc23780d0874b15cc2e843a3800a3cc21d0d0070136106c03a90c086ef001474e4375821e09cc15441cd83d207321b0c023013e1ab2195c54b0eb20f6a188cd6d193a062c68242c3898e12f45654229953e06dc30785ab04be081416d831108620cac3a487531e461b8c161814104510c4653882db040a097c54f81b70c1e16ac553836120ca0c4413d837505861c3c370815b04510c462af831086eb2a9c1b0906505b6097c0db860f028a09ea1b0c2db040a097c0db860f0b561e343c587850dc21bcc791822904f60504161431185b608140db85ab0dea1bcc80186e10f163bec1149065075e0b14525425184ba0a9401841dd814602a45fa416582160424754407d842a026403e40fb888a176421f4059861e015e109824880ab16cc2bc90d080a715c42e74049982a05c45f540318c1e41da017c40909c240f2016cd4d18ba0534710400b84ea09cc631400785d216b429081b700163bec01690650f1a1b840038768805b0e841d7907f0b29002e17485ad0e921d4c3a2875f0dc61e2c11483a520c9001e1d18228800b001c002867103ba01242db800a80570c24360400b806207742a086a50cf6001430480e30f4e1f8c51187d6800f19ec002867103ba001c26286a50f4e094429680490b6e13943d84007800e001433d800b036e014c17684c11ff21e3c364802b005e065c0b3402b805a00ac3404053800a19c40ee80310a8201242db8842805f001416c867b09823fe43c786c90ce2086c17b8305005a00ac0428c05215e2fea005c0050ce219ec0ee802d005600c439080490b6e1f5c19e8085180d001e016802f0cf600142628d42800b19ec0ee800b00aa014c016802b000e00bc018805700b20014182877902ca1fac3e38311116a06dc78d83b701c621345918d3b07260dd4164830110220d8431b82b30536351407d84df09d61fba1bac165062222d400287790f8e19ec3f581b7005a0c1401780e31a7600ac5fe8b2300aa001c7e48d0d102203e409d8cff1a3a0a0418e8d36862305940ee86150a8a213400287790f8e1fac33d802d005609b607180850986303a0b2cfbd000b19ec0028311105a0dd43d687d31e6a194440c40058cf60774002816510221db43f580e308be1fac016802b005e086c17b8b23180622d404286150a8a21320b2cbb103b9002630685ab0a9900160ee80050012059488187c682cb19ec136860d0a42002c314802d005e08141bb87eb05b606dc4d98165086634e21bbd10303b909b60ee91030ed5002600281dd05b2002413683f90ed509b616c800b22221c3c801867b03ba09b402485b7109a0cf40b2426d8cf61944538843109da1f5a004c00b000a09f433d81dd000e00243e385bd0c26153c11f826d0abe1f042e383770e9213b439a43f98cf607741fc87e321f6210c26184e48b7b1f1c1fc87bc86ef19ec306852104c2002c17e862903ba19b477a8f230e3e1a2c888905d083e132409783770f6d05963e387eb2222498477d40058cf60774016802b000e0014017803104120dd40b288b504761fac07185c5109a0cf409b81311a2d151601780310b7a15120b2c02f006205923d4d06520023bea33dc7a903ba1ff43e188790d4a1ecc33d8883009216dc41c87db036e097430380550056001c01784c7010a470417b8355060a03e46278281183119ee0ee86130b6a19ec35287b30f8621e43d487fd0016153c17887db0abe207417e907c8f5307743d48bb111051ea63e1887903ba1f6c00586710d3621cc3528ef700920c2415989770f66166c1918839049246fc0e5855f0f521e3475747c383ba00c42a047a9a0063f5c218877d0fc91db63f582d91dfa20b416d8ee90f8d1dae0188541116909460ee80310a820942390c1dd006215043f146338c6615bc32f46d38b6a174a11fc56f0a9d0776005823f0d320772128c6a50f7907760ee86a50f8507763f386d3105221fc11f800b0ce207744bb8849098209447fc92810f091b4e369887f047e002c33881dd12ee212426082511ff2)) (q (ReplayFast.packedGroup 6 0x374a49ec17302ee32aa49cc15102ae04fc68949179b42062466b415382a6245c639813b1bf9057e0a5815f184d054e09e815702a512d603b84b4918b23146c0814d192122f645e893902aa05445ff493b806a372a461c8c3193d24e662f814d1aa124c62cb859d078524a60a18de284e322d413a82711c99222e01a888a924f017c02d84a28eab20746c7474f8ef6346409d8c0e89971d3c2658755247e342a48fd02115c62c3c56e813915c1245e0aa813f1859054e0a98c309217311c0a38de291ff30940a68d0691df310c0ad8e4291bb368471a817f1bc5234660581551af1232e0a68151190922f671188bd1a3d231e8d4808a9123166482f473d918e224439e8bfb02be34ba463c8c702a6053c0ab8c0e918f47cc0a8815518051cf60ae873d188d224661d873d1a45041e0838890918b05440aa8c12918705340a88bf4917b056c61b48b982b6312a0d5c1ab038d22d67278e7504e6352a03ac01700ea44ba119c26b004108b6119822c9167166490848ab84e63a9a453cd4f1cee09cc72948a5804a00a40118c06911700e444548a383de07a469b4891912233f40848d20804f0094013802317f9216e67e8d250312325a07ec85b01f921660bc8ca281fb03f442c8cb70312360a083c10d020d0d861b086b500d1225601a88949133428461a489580663292189c11506252246087810d020a365a42dc85910b605dc0b98ca290ff04440828c2281430284665809f186d041e08981071a0121e643f88791925028605380a117dd222e0198cae910f028c0548bec910705e40b88d0890ff05c40bb8d0486d700e41b5487982e63272439c5b7159921b628084f9191d21a628084f91afd21964328e7903d2397a432c1eb03de3952430c27104ea396a42fc1eb23391d3e26581530e9d11de31f847690bb333c6ed817d1b311d560a1814717f5132e3aa84ca90b7362c6ee8171197d216642c818302da05fc652485981fa05ac0b48cac8e831c643a0816902de32d238cc8590e821c6242cccb71b06062c6f2485598b235240a08df090a3361c680814118350d7e1af8722909b12448074849824e02f41bb400580760012422c1ab038104560888115022e34821f9c59d07e5210e0398079049920e605a917307de45e2068c0d121fd20d6094849e8e8305ac3a0443d9972375c0b88d84883f107c21e4831a3763c04144482d9cd23a4c1398d6a9053189c26d86a88c5f107c317906a904f038c0db8d42904b38d46b581391c0906be0d781e0903f23b40788926903b03bc3ad816902e2331240dce39075e310a40cc13f027235fa40ac25f04c2254a404c25f101120464088c8f1822051461948119022384c0ad8d1a902305040a48d7e901b3ce4525480b840a097c4ae480984ba26ba3fec03f03f2019a3fdc19d026245444ae47f9a15246b489047ef82b2054c69847cba2261f2c10e822318c11f2e3e58c548fd73e6c6b647e7958a28423dfcc751aca0534718475d85fe1d72114c989124a08a450b475d93ca0bec51447518052009c0118c508e931d2475c84fb1c591d2627c850b1c611cee0fa82488e4f3fa4500471f9fd2298a323c63120520c5c331458f83d23d6a269c4d3099e29ea06fc4d52255000e06f80028a7f021446c448b86d2122a276cd9102e2331a22ac5c70c4a13b419e80850e921d4477a87270d1613e41d943ff936e09744b14245848a401c2d142df85be23fc182853e85bf0ffc49f82df1262115434e893a88ab0ffc49f82df12621a6c5d8893c85bf0b7c49e891f0a7e0be41ff893f11ba097c8dd82dd0e1a1bcc5d885951276191c48c858e85bf115416f88dc88ab0ffc49f8699127614fc22a830911dd115629f82f908a914fe38f8bb107fe24fc29f88ff05fe24f4172891f098a0bdc75647399cc23a241398d5e8e3f0ffc49f893b0e3e0ffc49f893b0c3a14fc47f869d126216d446e82dd04be19e42f587230b1f4a1448b453f8a7e0ffc49f87bf0b1e24ec39c893d0d3624c4250802a8e73163c49d853f05660bc418f458f87fe24fc2c782f10e3f1a6449e458f9dfa14fe1ff893f11de14fc49d81630d3223fc7c4893c8a7f23bc1ff893f0f7e2ec449e869b12621284180853e894306840cf84a10ebe46f229fc323176224f448f88dd226a228a250c1a1033e1c7c3af84170ba911c620c841707460c8a22ac91f04c22ec449e83ff127e18a43df860908aa132426288a51df224a420e90ef08e2237448584b5025e14fa22ac60904c20ffc49f862908aa1e5c345858f0b0e25dc2b284c112151156304826107fe24fc314870b2542491c82e84c1083a04bc78c890a87ff3f741ff8fc712710ffe4948f9711de3f34277891709c624c431784c907fe157c3ca875d0e76128448f43ff92520ffc79c893a87ff3f342778917069a3e5c47780f109c624c431784c90906115c39c872b07fe11542e847e59aca09cc732472d84d21cb23f1c213061e3aaa22fc40b012e117a3edc69f15711f6612f87d88faf157c0e5877c8fa712cc06680e88fa307ec11b47c79ec246923e1c02301523bba35cc0351fa20da435c452d816a45ba1dfc2131f920c3c1df852c8f83149430a85fa815f07c405744a181e212823dec213060a09323dbc69b15451ece55085d78b8e175a3d8c2f11e291eb62da85a283b7076c2b992588f4f0c1c814478380da) (ReplayFast.packedGroup 6 0x19842c180d90b3e165c24b85d3000a092a196c65d208909b667d816b1c2507b601e80fc839b286c71041ad8cba175207dcf3904da07b419681cd092a18d413682ef076606b407d855f0d36290448e8981152637ac757432d84da07b40e683b3092a18d413682ef035a0e0c07d90b3092e0b642af86570cba43a422e869b1dc20cb404e8bbf08821184071845488c3264c83a896a88ab34f46a88d5d1ade341c6bc88a3006a04241b686ea88830bbc8d680bd158a0c8a0e6c26d039a07b62ea86b3084a12cc32d84ac839b125431a826d05de0ecc0d68bb1092e195c874845d039a292454c8923130e2a7425e8085036e314c5df90ad23aa3c9423741cd84da195c22e84950c6a0bbc1d981ad21d219742b785830abe0e0c5d880fb216607b425c81cd12e223844d1899d12a20c0422a41cd8972038c6a18d511ade07346bc91ad181e087c16f833d121d07366ae8d4303d602c41b6850b10d234bc23184610632341c0d7882d0212351c4db81cc8863131484d866d05bd0ece2db85d10b6e09b424b8583060a174c0028f8084db2ec417b880517620bdc24b826c865b15e42c1855f0ebe227c83a884084db16e445f82091fea1b0a0f6ca5b132e2ab455f41bb8ac6081c2b2416784be4a1207dc63521662ec424a82d908fa2e1407d82ef0b2a06ec0b385d507f646b40d6838303da24944c48a4b153e16bc8328085036e1e3439286e1152e0ed20f6c26d1222238c3e682df03da04bc3b1426d8c12426c3c6878b0e4a1cc4379826d133e25cc19e8085076509b6136844114c506b630a85b3035a45c42bf416797622e140b3892513124194800843082cf15e4874855f0d421b54196909b0f1e1b240718827033a059c53144318abe15e42188a9e837716dc0dd85d08883038c0db84410bc60b3a0ddc0fb0cba06ec7f588008b2b2e148598aa713563edc4a3859514d61b2c13691ad18dd16561c98620840f169c16f40fb81f62ec424b849505b20bdc2dc88bf040e20142ca88890d871b0c3af479f802e3c722cac5b9117e1b0c2ca46d592e641d44cf46c38b72174c80d802b1fd91a8652e9075158116562bc85830abe1d7c7f3907510a5081e5d882f70b72125c10388890b29081e24b8bb105ee16e435085d10c6a42cc24b8657040e003402588ad0fe6217c7f580e30d851a862dc88330b2b1744103c75f082a45da0ddc5b7082a174a07dcbb1154e26ac3088a3704be0bdc10d8fb715962e1432282d908fa1a843cf86d5033a04c43fd8161040e1b1439886f31e9e03ec2ca827b14d60cf40f581ba8d9729ac5538383157a2b5222ec6351f66117485a45bd84ba16f2361c19d0262342a2a0c25f02c21b0c3658f230f2224ca196c91120ea0b7a0d6c0550c2a15040d6832c959b35f45668dd302e233ea56fc18519a12b767008c770282359a4e9c58b037e290242cc71919a61d066ce817d1bbd1c6638c8cc102e2363238cc16b02d232ba276c7410e3213b40ba885890bf0a5409b82c9240920562128f188ef733a48f74313832e1dea086c10d06251d0609787408f5b043c42f44d389aa134a1ffc81507fd14ce08d853286eb07ac1ba45378172274a187c5270f5907b629b81ec85430c3c150432b8b920caa057c0b1015d2b6e6a2821f1821273e16383228cb74764163865b139d2b360ba817919652b161638616956704fc09d8af8951705bc0bc8cc4950339e41398e54927700e449d457f8c2a15fc3304a7b83fa06c2538cd731c1605046424a318bce495a328c58b0ca23e1a516cc1702b633f2511cbed02b6325a50dcc3d043e38624dbc28104fe36a249cd20d00ee12c2494ce311c92057469841579aca055c6bf48ef92523b8c64783a91da9232e46588ee8297288c86f814a875b319c1d683af1d3524a64948c83074e322a494c3ad075e3b4245ac59b0491206e45a881a8297286c0a5813f02aa30ca0a5cde50292312209ec929027a37940ab8e12827b04f40a58e48925338c46ff813f1d7904e609c8929127234bc09e8d18927324e40a58d0a925304e44db814f125104e609c8d231272358a09cc9b71c5e04e46fe4819945a20646f281451a61206640c81511a3528b67098d7f02723922511cb5d16e5286e6478e130276392250bcd631aba09bc6a148ef981205546b946178c2e1dec4778c2702b6342a477c149028a2fea468c8d111de34aa468c8d1029a0544644423385ee085c1194a03804a3daa4f3cc9f17ea0504662495d828a2572169cf1f209a0b4a49fc9e7127e05bc0ba8d8e93cf378c6d081811c9101260aa804893a7451c86c48c593a63b5a1ecc3d91c9122e682981369007200c5134887918a392c45c8d328143221c05049db8f26276c6be817511fd276e4ed817902ea054464949dba3d2056c8f543d99c7e0f6466b49d387b233da45ac3ad074e30fa138c2711169273e5788322938b09a401049b782ba24e40a28dda93670c3407e427184e235241378d3492eb2d945a68ba48ef71dec30b813f02aa2fe2443c0ad110d25760ad815d1859242e0a08145028631ca455ccdb1bce05f46d2481d99ba37cc0be8daa8eb736e4672817d1bf512960a9890b1c5d025604a84a48eab39bc4558d78887b10f43aa816b02d2329a3aacccb02fa36523a7d1410475185e3a7861688df1d5440e846f0eb5252e6bc8c890282383a49fce1302d2))))) (q (q (q (ReplayFast.packedGroup 6 0x109a252cc73165237f20a2d1df094a05240a28c00894b30ac0ad8d1082bf0d941b48ed282a712940a9815f0eb9193e6ee81451a490f561b983671db10f460a8815517ed045646283d107aa33d2089c64f24550436086811502250b8617089030fe5044e712810f022634b20f8c1f124552cee01a803319552cd61b9836d1d611cc661d87311c3d21864308d3b04de355a599c1fd03812cc6598858a885f10bc3474b2d9d7611346df4b298282358a591c1111a052c8625f84bd13812c760db8c54962b05046bd450389fa140c622815b1a592c0e5818b138d3a291a587cd7b1c8a0534646492fa01203ac2168f1891bb24ac34e892e8fb723743ed8aba96132c2434d869d134d1fce17287f2961326ac34f89a8960712e425e8a4a85c3240c170896092070b9c16e82eb12052bb657682ed05d6238a228c44908a236ea580cb011606055409f8c28960737d409d8c5e9603375c7118149186d2bd68f08af502aa04fc6154af595ea376257fcaff1602054409f8d10960347ec6ae4aff9bb2389c0a28d2095f72bec6ae8e27029a31aa57dcb4102a205546004af5829230e2579c617058e1dba577c4c70cd917fe2ff860b13190f2620885b707912bb64d582e7128d2ba6486816311c915d689986ee85c30b7417088e086a30d442ba921a8aef07642bb91e2825b28fc04489ba8247048c0964ae784760bda572c69914092b1634c8a50957b0e940334aad9d6a3acc2258db6954b29440b189ba953f0d3419543bd8c92192c748407181223cfc48783bd0b6e01c41e14a8d919638fa04ac1d101291f968ad8b66824b049454647bf8fca3a3a0a7c14f0f7d1fbe1c9916a829f1fbc624814f18210d860198360952f16642e746618be61982542c08518a92a0e2f585f10cc1298e2598a2b8b320e4c68749b783ee0ae24a2c9451a4926d637a84b2934700940118c02890f07ec0e0447f88fe121a005cc03001631324ceccfd02fe342a243ca3f090e294222ac45519da370c0be8e0488ab1154662817f1965251664b81831a151e2695182091fe514ee422853b01fe1e22494c929128e1a7c4a249298d3a1a6c4a1457d8afa15ec03348d59d6e38340a18d76878f0f1c71983c71bc2060c66a48a382ee060c6f1478983ea1e2231bc6370cc617b414e47ff870a1ff23e6c2410032468a3dbc7ff01e221ba2fec7b702da17f23dbce0702ee331a2fdc6590caa17ea23fc48308fe291a396c16b02d232aa1e3c3c71c0605ac67543c782da05dc66142799106328209ec0fb0b3e16742cb8ea11fa613c41498335027a09e449891cb078d09e63db8fd2827b0a4c19a88730279055e8a08238827b1f347e940fba4f603ec13c813d02ae228c09a8133239e1cb40104157827a3e5413c81572012235475e415784f240244ce892902ba055a106c20d24e5260e18089e285d333bc6e281711c6d04f613c80fb05d204f4451d22701bd04f6174827902790ba607d827911460ba44c180df133b3af4718900902a235924c1c0fb04f2228c8e78395095a17ac2f88983133a209c1f8865f0ade46524cec58b1f0e06fc26d8a8893070ba475e86df1245228e1d985b9064a22fc15982b7100a174c7f6875e8767162c0df83b281bf037c55884d9150509e693d88a3130609e486f84a49307228c13c846f230204e248bc98305d60bb446d48a3922e437c451873d131304cc075491793123e8c13c899d060a05ce0b989172489267607d91191007200c17282eb12b126261848320930f169c920475d987605246ed427984f203ec4918f190bd617c4796813884f309e4434462d8eba18b45144933898e2972161c2c314b909e649991d5239609e42784983926a0b9c4cb49718c6e3eca499c0fb1246437427849239dc2296c2618a9885d324cc49182e91ffd24ce4cb895905c6236a491c93505b6289a487c0bb235a413414f48dd8d361a7455b48d59252053c6bf48c38b8248da451d0df00e628ac39e489f8176430a3ecc1df052d1e26422824a8c131824303860b13051d4e15986668d5b072c38940fb8d9613ec07d86ad080f43343de40fb81f61b2a13cc5b704f20e44876878881f703ec20287d881f713ec278889f072a101c205922709660f8453f83e9085a1d4c03e859b00420c9407d8f5d0271227e27d84f10816430c434c73d10bf039c19242078b5e081a413c40708160e8c192480185fe0c044da47fb85620abc03347f385da23523ecc4f109f51f368b0806d22b91ede80491d50e791e2e33787d88e63087c70b46cb8e623f2a27dc6cb09f5105634c858a881f105420780668dab018c54244fb8daa13dc27d8e448e63140428184fd1c811b2e27a86ca8dab3b942848e488d9713f42818e468d8735b474a82731cd51a862ee81890b29196e66c81891b45178e3c98f651031177647f8da08b2b230c66b458398ae351c0a68e1c8aff35ac702814118f5159615283488ac709cc10f88d68a17278c1528996892f07442ee446188c21a7434f8aa688c31edc55243af85260ebc1d38af4874302dc1d0445d9ba648647094455830606246c744419b0e32ec0b88dd8865b0cb446e43b39f1e2a6a0b9c3b302e605c467643b39b8605dc659432d865a05cc0b48e04865b363c0b68dc2815b02b471180a9188d02b605680a718bd07461c583870ba903ee0e8824a800b18d407d85e9065a) (q (ReplayFast.packedGroup 6 0x3eac8918065058e0b2c17882ef027a433405a852d0a6640d407f82430baa3fac0d183910b663bac8748103079e0624095c12b0a02162c16181dd0d32142c5a3412b8256077458484fd097a229c6bb8ea5190e158c73641dd8b160b0c34c8982831324ec432802703122c243aa85051d5239c41398d7a8313162c0c483d5080602ac55a41899dbe1934753413d8f7a0192095cc7702b6359a046c065058e0bc404683230baa04f41d986cb025646c209ec5d503fe3e5c7e2909304850236203806480f701a43b78177031228b40b940698b2a2cf4511406580ca01a45b9913500ca01a403d808d125a04f404881390726082a09ec1dd027a0192107cf170cf102367cb806503ba0c2403d832105ee2d942788425165e023464c41dd80ca01ec7e98139045e2ca40ee40959b1205c465e407b80ca01a403d84ef217e3e5c49690c317023d9203dc0650f06003c25484ab23f201a403d8095125a430c7b28209100a16dc1168238812b01b415782b1012a17548bb91d50b6e1b7c1e1906909e214f41324095881e227a03dc06500da12ac034831700f63d948e582f700be2d3c2ea8fe9012901ee1eb90bf20250196034913500d201ec7cb892d0a8613bc107891f09960c5c5bf8fc50d22179c06980fd0742026c0328074841f3e5c277879f1fc6083c7e2911d049d01ee034807b0a860c6c05e822b816a16ea04ac30f0fe901ee03491350c2e01a4073807b0a8602d405e820f0b7501ee03480e7041e0c84255822b05ee3fa43cf84870ede16d404a85d323f243343f78fc100f61b545aa80a1004e22f42818b0f0b2a14240198e1b1a5e3dec71e81e902220dbc7ad409580d2039c1078321095608ac17b8fe90ede13ac8fb86d304ee025403d90cd0a061a82115c0e714f2083e18d8b5684170bdc78b8780827b13bc85f82cc80e319243268e9680d308ac7d59059047601a405c81a3009a3f4c5158a7f0b6e083c038406980d208ac11d84ef027a0c7c3488b7f0be2406c78c86d4827b3eac27783190d1a49ec10582e1027a048414e901b2211082e8bb88910b72201410580bd22d908f611e8e1107772d2c722429d9fa612cc2f58f2c847701a411d8b6c8487175486985d2847701a4277822b206a2dea115cb6900d1057e05a824e810f057c115407b9f0e2cc417f87e680d301ec03480870476090c67990ac848701a4043807b22ee08ee05c8fab07763f4c64c840514fd07767e98fb11931021e04385b503ba174a0afcb5302be2b720eec08700d201ec0ee901a8457380c63c81411ad107761f092671fd217ac3f784b3072a1b520afc64d16350436252895d180605246894087821a0b84043806900f624bc09ec32909490436789808780d201ec82c82f709a2021c1158fb109e2326440a91090daa406a043c5b9116608ec5a7820f009a406a034c4ab00f601a48d79059010e458c8e4408781722c5c57b91af20b20c6404340c1a2f63faa034c07b00d224bc060927b05c203ee19483b308c2358c0718b0880d303048fc807b1f564164497831905ee3fa42da926703920d142f385ed0ba612ac1e58fab20b21224866901b017a2bc48b6829b02060f3c1f28651111601a425e84b9160501a6013886500d23a1462f8e871cf219348e9406983ba095c37586e50d6a057c642806919e90306255807b20b213448e4407b925e160c07d88bd15f607bc39e80c1072a13ac09e82f70da616d493383230ba23fa4840849d219a0f942f385ed21d201ec2d1810d01420f1401380cf048600e414e86510dd6140c1b48b0e827b03ec06083950b72201409e91c8878b2a344658d2902b6310209ec59f0e9d03ee2c180c10f06003c27583f3027a3d948e583c50da60bdc07d413d87e60e543ae813c87e70a4c19a88732186227c8c1805f17860fca09ec783001e13ac24e813c8b0724bc30b80c1171210142058a7f0bea298a060c92f16ba2e0c45e8afb03de12ac8fc8323064a13c42238b89219a02845c582f70b6a3fa484087ef0daa153c1848257236201ec2d186511ee21b9c08680c10486140c35d85dd17e2160a3f7d24f0fdd2e2e19185b9100a0c248e48b81252a149c7f64b8996fe0c925c1cb5d064a42fc5bf889f23962e067a780d90fc12dfe369917705ed2d76497861709e2109453184f1084a2cbe88484b29653442405d8a2a94f316e453c8b5d2021298e05d8fd314c524be804892f01d603b406684b3072a1b54884490383de07a472c4087810e240c5948b2f1e9d0326064878296fb016c076423d847a30bc0aa8de0847b04fc0a48c44841708dc105823c96f7416418c8d4080e341341628e2b00e12dce05c854296db0c3418f4b69861a0c8a5b2c6d30dbe46b25afc01501d50f5e1eb86df01152d763c481f486af0d5c23b48a39146335a5acc8b51f5905366b6814d1c6d2d5e18b873c96ab07442534b539aae31940a08df683e319240f8491788121452173c91712520b9c58449f593ee27d434f89e496a339a4741821f18f52d3e2cd85d28acb1a7434f8ad50aca27da5a6cc791d02087c7334b4b827632325a3cd5702b6319238dc0ed01d6016c38d4b439aaa318c0ad8e8c968335fc0ac8c8e967b05540a88be88f8f02ec3e34b29a02641341264903849e29e4792422da28208b2462c47308ea18fc1ad47f3829a34123aec22f046a168a213c4730082) (ReplayFast.packedGroup 6 0x95e7b682888473459c3bf407180e20ef4766420d84f247aa0f1cf2701da03ac804805b002a10b4781809b09d9070e0e18d9f02f205d465841c39ba2391a0c4c4dd14ed05be0b78189030e05ec0c78cb6831305bc2fe8de5030633620b7c18902de2b7c6ee416f82de05e465f41898bfa38da0a6c14d18f9055e2f6867a823326d43c340fb894211c2032c5f100c903e6177820c81b306ac39d40c782161ae2032c42d0541018626c862e80870bfc41840298052018406380648053411403080fb005100de4e98a470d3e2922014c06100520b1414983351262019402182c2805301940149153006e2be45f08293164e10e45f38043100a19248e9403780ca2014856402980c20194132802921062c9a014c02915f2010c1498be106de044406c83a917b23f7c08c8ba503c602a401b40d997c20a4c21c826500ca010c2f785f5148211fc03a8b1880c30184149833503110186032859d0bea407c84080d900ca010c2f7859d0bea0b547e990eb095a221457b80610a2203e41d781438d32292206cc293066a03645f3815702860626208893082af01942cb85130b9d050e0148af905ce2f8403282930b3a17d4593843903120ea434b8bd881b30a4c19a8157028624c406c415780ca144c83440d9852600a457c814317b20ea4014806522a62be45f08293164e3f4c21c811102b203620a1c33100c903662f480430a4e149493384f30a5229145218a47149218042d386750f1a3f5c06c834b232a1ddc7ce806081b32f84032829317a60c9c19f844712822c32014c0650a6e2bdc5938b5b0286460c585803317c2019429b8b2702220a4c856821b06de00a45db8231174a19942c78b8680cb010c14983350a4a149c29580d900ca013c01f80410472055c5b88b6316ea22844588b610386422c25f88c082af01943ba8065009a014406c8043094e095c07c82cd09fe21da07dc04320c203ea032c0d9008616742fa84ad09ca019201bcb95006e2e9412d829281f7010c83640d9808617bc2fa80fb061e03642868421158d03660218239008200f414985250bd2287c12b841102ae0364595834f09820cf493388b6869f003c00680430a4a1cd4440856110f5095e50f80430472010401f803d0a4e2f9c5ca8bd3161a095a187c04301f608e452c4157808200f40218239143e0364595803f0a4e212c423818909022f4207dd08101f624040ab40fb82ae0a4c19a8931008616747e98f59124e445c07d418980861494293914c81f7430c07d415782ae147c2cb85d100860622173d0091fa50b565068a6709862a8a0abc51f0832104402185970ba23f7c0fe8fd309ca430c0ab42c3a0b23f7a132c04320c5062683d832482af167c2cb8ae682ab3c9c276411f80c603b207cc0f905250016248800481ff0144025841a81f310d421d8b2481b30a4c292883d10de0cf4446404382aa055c0218129203641a2021c157216641a40218189058603fc8e5404382ae05548348387000a110c07d80bb1fa63d1c07c821b159225d414985270a523cac16a8365093e047c8a1804302060a4c01480d904ca3d6a16acb6b163e05445e941578bde17a40ab866284cb099416a4157a26a055c17380bd20d10b9e0aa85ef0bd2150c33141578b3a17d425682e701f63f4c1c0834f113e03e42f785e90cbe055c14983350bd221cc323830e82af167c2cb8156861f055427842e781f63f4c8bb80f885ab2de45cc415582aa270a166cb3716dd0b0e3f2915b1692050c588426583d207945bb41559fa6055407c8265058614348bb42c38a3e0a764bb889e82ab099414e815516090a7613280fb0bde17a488b80e70cc5099628785e90bde198c7e984e1206a167c567425b80521baa12bc549111d08ee11d869f0d36233a11dc8d30d3a232211cc051009e38aa0aacab316b605545704233810a29a2116d0ed0485082e2d985b70a723f042ea416b93ea1a6c34e89f2827b04ec62b412b8dd2095a046c69f146901f66468b151c2101d603a807d0bee167c032808d05aa03e403e808d01ff41e48a0880481f30a4c19a91d5239624c2046c07d011a01d40328fd31e4a0b1c7c0408d85de0192043c81509e101f603a90df027901d603a85f7011a01942cf8fb880eb01d4046909f00c901d603a808d1f2a019203ac08d00ca05ac1058075024203a480d826b045901d6032808d02d6082c7d590591f92021c03e84f1084a01d2043c48902362d3c5a280f880eb41647d582170f7a02d490083a11fd6084c12480750baa466c23b407d80ca02341058fc900fa3c14855407d84161b7c03282f1011a05ac82c831d1f92085c17781c100fa1ef4109809704923fd48ba83e907de0b5c07f8feb035e021c2ea825b0bf208cc2d9812b06ae157c199833504722c24494856504761a6c18089f284772b4c3d48ad8847308e442a885102fe207c615821f1bd108e62c5850b0d3227d41528998841705ac105422d969e0b5a105c08d00ca185c191903104d6425a0b5c30500c905a62208169199a05f46cb416982d605a46544189a2aa2b8c5b381591621023604681891f56416471590448313402407dd13115f9023607d8189011a01940eed059063e049c15c901b169e3dda07dc08d24f60194106818922460c1c17380fa831321a4046c08d20b23eac03282c703123f1412190cd1a7d0626046831d20b2))) (q (q (ReplayFast.packedGroup 6 0xa161d0828481ab03544e28136822b045477f432f8c2248a2183c4e3095e17c4875428989760cbc4d386790bd619fc16c830712be04c41f084e90b163f5439189a912f60bfc2e583dd09be2634144857510521e6c13088df1fae253c8e289a10f2a157c40243dd865e269c274858b1faa26a423c830707c226141ee899b0e5e25bc1a3904689d30c1c1f0832f134e26141ee899b09e612e403a872f12de0d1c19e8fcd1daa13544d443dd865e3fa44d3432f865e3f5419784bb203212ec2e8832f07ba43bc4b784df12f626a425d87e90abe13a44d083530ae6129c21984930a3113a62e584dd060e257c17f85230bae1e6c7eb92870efa237c0e582cd22ee401c3f043dd92f626a4197898d07ba25dc4b743dd860e257c17f86ef0f2e1c2c1ee85210a4616444cd89a105c615a440288de87bb0e3c183895f05fe1bbc3cc86ff0f361cac2e584dd250e237c16683dd22ee0c24803894f0d5a1f82197c58b0ce212ec5848f97061a3f342e985d11f8a0e2427f9296860f3ef4183858b00ea3e7c58443079f7a269c25d8539060e13a42738fc512f626344d0834d1f0a3f3484f8f97061e0cbc4a78fa301e2372a29cc6ab135114de6e18c1f02b63412296c0b5210503fe07f843e877b0ef41b2440582961012295c4c5008514a679c852780ea3f32292cbb1037d142e067905489ff0fa41a544e5800a20d2268c1fb2252185415c44c1846e22443c4436b87121ff20f9c1f306d511d623a8db0851f0a3c65a445980ea3b92219c1a1033e019a218c4c120dd107620c9176881f11bc163911886f3124431a8379200a17ac4f886670baa105c20c83a28803182433a43b38f662a9a1bcc5810ade1db426f8379073f473c1ad4397924a137448943798bca0de4204884d07ea046c05a875e86f312442194367856600f401f863686bf1284192435781e20de20dfc58b037e010a112c7df06ad077e1b383a908020e5a021c043142226040ef8a9b044a2a641af8a411d5e1e1477a839f14de41c434c89cb0b163f2409a87bd240200aa1cfc981044a0d7c52089230086284410982d5060a1ef416285b32152247454980d91f190d7e0218a110693084c1c842258086284417880431e2228420efc04314223ce40afc0751f3d010e4c0815f15360d2454484db05fe21c443a804307663e3c8c48a9306be2a542eb822503be24721afc15f15360d24544804315320ecc2b7902d1dee20140e589cb123a1c4c37e8db48087057c54d82ff05762ec43288043152a19041cf404386922a240af8a9b0b8e010a1a4c15f15360bfc1a48a950c7e0d7c54c839f873e245448e439f9762162c10d84d10ace2a4a1afc35f06922a540af8a9b10e221d433883b31f1e46242b7866915262014537891d044a17121afc349152a057c54d86290c3a272c77b858a8693057c54d86250a8e0bfc0ef891d21ca3f643ce85c51e1229ba0efc5b9100a45dc166844105ce0e54184845882bf3f747cb89cb15120bec7cb89cb01e2149448e90e50e1a1bfc79c83790b1504b60ef855923661f640ff812702be1a02070c96901c2294c51f835f13760e7c52882a5069228ec0968a5520e21e6437985bd05b249ea1afc0e114a60d7c20789fd01c2294c93d812d14aa18741a48a3b05b2097c096928514a9103e070908914a50d260708a5306920d7e5d88a50869325a420e80e114a613fc2078a4f0692241c2e182f306bd103e20e80e11f9e294a1a4c41d04260384529834921e626ea1a4c0e114a613fc12e82a5081e0d2220ec9fd025a295427f82ff073e294430e80e114a63fa4527896923761c343c5841d0e450e7e07084e4825b03845298bb11fb629444fe8f97025903864b48527120e10c44fe81ad14aa142c318863d14a226ec17d839f149e16cc0704527835a2954292c30d0881142e0d68f3714a910c60d68a5509fe138c7cf41ad89fe20f40d684a1158906b60d68699005629420d6c4ff137618a40d689fd154a09842a282e51fb24a143c88a3b08121c1c8bb8431147d06b627f883d060a1a6452884a101f60c8c0d6851e8a131ef42e98501a00e0c3a27fc50114a6293427f8a550d3e3ce452844ff89fe14065268bb114a214045d88a511fb627f40968503976201d418a45018d3a295227fca530d362932272cbb114a513462b48990894f1c842e9449f8e9a3cda23fc005063d11de519869d146d1016202881888eb11342258ea288e32d3c125437d87162a5c1be445183ee0922221c01f03c111068bb82cd200e404a1bcc62306f1108657488f888372524044896e881f10247d44407955a114459642938c562a7a132d1f904c903d62128409082e190c87b847506b603d4149418989b606220e1c1c30c9a3382202d18109d90fce05b8fe287cb273c192402980523d4a1ebc02916b10f2e01490d4878700a43e343bd805249221d7c0290a750e8601485fa872300a47a643818052243a1b7c0291f610d96014876486af00a48c2424580520912068c02901a1034e01480d2869f00a4310434b80520e8219fc0290a950cd60149204866300a4796432780524a0a187c0291f590b9e0148f4e85ab00a47d242cd80524722162c0291ead0b0e01487b8852b00a414a42a18052438214fc029053d0a4e0ed872084f316bc2d6891080c301847bc879484cb006400f83990d49096e109815705ad) (ReplayFast.packedGroup 6 0x6fa11fc63b00ea1a3a10cc0f901f6147a0ecc47f000a125432e800f222a17520aac2dd205d052e0a58155103106ae0ae877a82c701d43974143904a3454327403b852a1e0a01bc805071245da015c02b006e127c5254037805616d401d82ff006d00ee01581431372058c4fd8bb1148e1a74015896704be00ec5228bb1148e187c0218919177a28e20b1c02b12ce3f3c181904f05e243cc5218905035626520a1c02b1762291c2da8163006f14244fd402b806e00ac7ea8a4a8057292411f8037007629141bc8a3f005627ec3d38349149626e42e3876b0f363f5c18280fb068100ae406803701f2050c01589b8828700ec522803706f228fc26d82ff0bae1e5c3858545149100de524803700861a6c406403b851a292c10c8353051e010c0ec82c50076012c2498768807700ec52386d302850a3e1468a4b00762c4a146c2190c7e3cda10cc2191f8e292a10cc03b148e050c51f803b051a245448286d3081228e42e588291f7a27ea029c053043201741474053882e014a146c367148d08fe34c8a468077203401d89fb047e29242b7856502470c1407d85d4807708fc524869b00860de451f8627007626e417e8122807703e42b781db0ea600f401d851a824703e411f8a490ade201448282e3040a40b40e58ef70aee26e42ea828d009600ec07782b702450e86874854e871b0c3433e4377969e08ec7da43678d3a010a1afd109095907662b981d920cd0d3e025824283e7221c57d83c5055607cc382434992e21dcc159830306923bf419180bd02360dac3a983870a2613921a4c30312e20d2407c822b162d0d26159830306450d062e985d50fae22d206ac30520261fb4260400d801a0352172c00d06bd0b16006843284cb003413240f5801a03d2147c00d094d08ee00688488433003455e41ad801a15f208cc00d02310456006882681ff00343fd40fb801a03ea07cc00d0941022e0068b3880cf00341bb4065801a1d7a028c00d0eb101360068064809700343904041801a1c7201fc00d0de900f600686e2807700343604021801a0862009c00d004100460068066801f0e8c006c04b00820034009803b00a200fc026897701160044007850f0a260fdc08a8341106e23bc02683a101f20de4297886b09b2226a007c00f001a03fc09b803c81ff00ec3de403d80260144026897706821dd407f8011001a012c045803b007a01f44f38709087234640be8d0681ff013407c837906ce004402085db007600f41fa886f10ae21f43db834d1b950046026897700221314263883a81f3013401f80f90a2210fa07cc03f009a03e4289843e81f30034025804d01fe1044045803f008200f423984bb06320e8400881ad080e0b9417686730a7a20cc07c87ce835b0e840d6801081ff010401e8473009a00ec1fb84bb007e0c6418d83a1002213a407f81ad8476226a07fc041007600f426c840708f20a3c67c82e501e21934291882a809b013402581a3007f004401f84bf098a131c0d68043107603fc1e441ad802200fc26384c5072620ea07fc97722b100fe01f803b007a2b3201fc03f009a012c007800d007600f407f8137035a25dc0458173058e03a439e423b8d32224a0d6c011098e131407f8977107503fe00880ff097e14aa07fc1ad00221a6c07f803f0956003c0068841069e04da07fc03f0022003c006803b007a0e7411d813701fe0b140b987bb05da103a11dc539035b00fc007800d035a0d2409b41ad874200ec0088853098e00f40d6817283db05d466841ad874200fc007800d026e004442984c7007600f42a582c70f9e0bb488c403f8742004401d803d035a00fc42984c708dd00fe1d081ad007e25dc45641ad807e0e340f681ad100d07b601d803d007e03f417c84ed0992004402081ad00ea176c45085d70f2e1c2c2a287bd104506b61ee803d007613b4008801300a20fd423784c5035a3afc29083450a7621f20d6c011007600f423784c7098a13b426f83f507ba01040d68837069a21f42ed8699109500fe1d080110ce208ec0f68525002212fc1c683a1007600f429c881707ba067401f85490a9622ac3e785791176181c2a88305106514e634d801083db00ec0f6452580220e84338823b09e60e8400880410bb63ff2290c4df10de0d3442b438d807600f418480fc807f00fc01d803d0ab5004601d87bd0021013e34e852480230134025800f001a013c1d084bb0a960c2479f8137071a004441787f7176220ac07482b90faa0a940a2438d8f9e1f243d58bb10ab1004625d83090742004446988171762233c0448888802312ec1848041002214843228bb10bb614e445488c10c5213541c64521809a012c00881a30076003c0068137007a01d42764011807600fc125859b0976152c184804d0082004402780510ba63ed429085630a9a070491e85850aba179c33c4521807600fc125859b2032080c25d82f917621484433456995061ada2b3c56b0965159634d80428ac7204c41781631191156e6c98cc902fa37522acc7af02c61f122a5c2091fe914f6020803d09b6374c76e844d1dc911e6020803d08f114ee020803f0ad2156a29cc80f1762204a291c303101d148602085db1182148c4bb8379109e225c306879b0ddd13a64318699061a21aa25dc03f0076093a23cc4751b650f76020803b007a21621d0cf970c7200ec027830d2065)) (q (ReplayFast.packedGroup 6 0xe615d8bb1215a04b4644813b1fd2323c28a8383216604944528c0f06da317c0588fd50de23eec1b08319063a314c63d8c6b10ca1a2408782730fe200e40234141826230c209dc07510da06fa096d0ad1fd202f409d90590a86420c0e48c6b181e04b4629413b833e42b42898c8d09e63fa4338813b19221924351927b023e1e8418e80ed024a1cfc6358c0f0872123209dcfe921d208ec62980ed18d6303c096c13b2036144c096413d9fd20e742da9269188e454c607927b023e0494178831d18d604f413983a118a504f64ab833d12b504ee093812918d604b6646864d04e60a22092ce3d215a320208fd0e72486175208bc34905662ec4184902302270c2422040a38226028c36e411399ba02a45f940f381e63b1c27b8ec481e7141427c8eca81df197410c40bb88560cca033c0bb00cd036e2f6866081a703bc23a40cd95e61cf2063c00113cd03167ce823e815f0b6c40540ad8c8204b2055cc6f0459029e16e8540813f1a6c25f89ed12a6074c47b408d88ee1a6c046409b82d6278c20a89e480c725644b0869b12c500e618082fb12c5009617090ad02190076430873880332bdc17391ae80031fb40008c31004600947938d8f006a006405a9083003a37bc6fa80a903ca027c18d83191bf237f408482830442069c6f68f5b04a60d8c37382c50e0607f4155864b1c29007605a812121063c9c6c780351862008c6fa80a9003a026c708850f00c6384c01c81091bf20c6c0c68e048137008c7938d8f016a04848418df50152007470784f3006a042c01c87fd0ffe0dfc7048e0b089a077c1e780d28073383c6fa80af1c29007627980350a22144c1b58e131c223854085844b03e100660128b5f004a03ac00080251e4e007406680cb0156468406d80391c12147c03a832d003203b43e0910e8073000405591a11c1e378c06d8e110a0e009461880a71e4e363c01c8b7d013500e61e783ef1c1611340ef4001813e00e40a98317000202b406d802501da016c8ba856700e9030e08f84fe815b00e4055c0251e4e24fa00cc5f100ea1a3431a84f107da12ca000c03915ea009490681110072027c58081ef015a009479380ab0212031405b809b048e00640618283022e0eec00081130f9a0fac223854701e61b6c0e74001818e3f4400086be822f009405b81250135044e71f813b19090446859851e81b742cc01240d393924802061c13d1c39027e01c809f004902ae612813b1b41027e793832c80fb18d4002866280c70e2c3fe4039804a02d4841920d00ee2212012c617016a009403183190afe05fc01c811b034601f413e90f1215501f630b8025016a018c1e0831d028a0c642bf817f0072046c0d181ef015601f4326811705561c1437489a51296144404f40ab8c2e009405a8063063215fc0bf80390236068c287809f830e2042031c4a51216051c60740399a0e05046124025807234646188159094a009430b80b5063a0f040a2809f00c638541c58385071201f438483cd129610e41d4802a80c7185c6188d19004a056425283c1063a051408780a900c5027e08781ef0152004404f8ded06ea087c38286e904b1027e0fe8e1500c7192c51240399a3230c401286170206046c0938d8f028a00d4061803901e61af403183c90781018e04f8617025201f4031837306d2383c53883e70695027e0cf86168073185c094807d0236363c031844708961134709883914e1009603f80db004a279c04f80d2804b036c03f8159094a185c0a080b5063a0c6401281450afe068c140811b1b1d009606d807f04fa185c012807d028209bc0ac84a5063a0c641e081450afe02a413f864d05020c040888def1b1e00e486d90ab14e2139c8cd86671199009627980db00fe0564252861702820094289850f1296204418e831901560f040a2857f021e07bc0c68d8f2156119c2148e0a81a709f40a080db00fe0564252861713ce034c089807d0a1e20440c781e68227036c03f814102b2129413e80d313ce00cc30b826f0223044427980db00fe056425286170282009418e83190342067c1e081450afe07bc326811304fe487470a8def0ffe1c22069c9e70c2e41647d583190afe11540c790ab0912384c06984631296141403e426f888e09f407890ab1b1d079e18c857e834f079c0d3826f0ec21b5c15443618f3e071c7f482f684b700548d0416d870e144c41a415182a205b40ba8179183e1fb4656416d85d21fb463e41519c6e366c61e818b0fda33420a1ce950316337a069c07502da0d4c0a187ed04b6132c00283610c5a0544069899d01c6010a1b0c2b30646096e0a18353016a150c58b8feb0746096c316416d82861fb4189415193320bfc18089591f9225320a1c36102860d9c0b68177192a0544662436781fa118c1e38945008610dc451414386c2050a069c21305ae17b4069815686c341647d581bf17620d9c002831d06520f142368b17091202e42bf83c113ce29c403e894b028a0f540c183d303de045c1b08c30879307bc3e143c5837e2ec4194845486cf06fc5d8832906ce11521d1c157220d0d9e0df8bb106522c5c05c89e113ce12940c18c3102b234621a9cf39037d0d06104927883a737ac83241b183a606c217ec6f70a361e4c44f881885330a5c7b1829885c72d0475e42958ade0394238428f80ca102c04b845f1e9611c2146c4bd1faa) (ReplayFast.packedGroup 6 0x22e1718d6502b631d2035cc5b02b6352a00ac01506360ddc12640178a22406a00ac015063a02d404e81a31dfa035a00ac01516e60c7400b85d50aae012c85681fb00dd005e00a80b9063a07fc11d81ad0116442405c88c719e6005c85681c500dd005600a80db063a01aa00ac2af0166037400a40b3863a0abc04e4015856a017418e831b01660b4c00a40b385720c7418d87d101da0434059801481db479c17040dd863a49ea06dc31d01da037418e909d0636130489380da81bb0c7484e82af063602d40d180dd09820b8402586d281db44d408640dda26a0c740864015863a0c6c0fd905903ee093c45a8aab01b63c949069201002a03a408640db8cfe0b82035c06b013b0c6c06e821308a20ae404e80db049d037618d80dd0a86406c11540dd8636068406e831b01f22d3c4db824881bb1e7c11d80d7049e07dc0f0868505720dec90d40d7a06a01cc39180d7026d027615c80b501f2068a035c2b901ba0824076831b202602d40d18011093201ac11b809d049101ae03590bf0f4a0d4494740dd81ba03b689a813881bb0ae45d88f9505c20c6c06e824d1e4a03b408640dd842a03b48c7810c81b70c6c88d81e104263e541269035016a0d4400840cb9fca397c13a8e8c817f029445740bba3d6220c6498175041902ce073903101960b4204ecf690352134479e85552081017e3c085eb0f6217047f48f1908260f84040805f068901860a18dac801b003401ec56f016202cc8d5400d801a2ec401e80610ef22a9a030c0611762003401e8aa10b8e02c41bc8a910c5625dc015864509e629cc1c7834d09ae02742af857921ce433c3ca832b153a1d5c1d383ab07fa1d1c74c85310a6a176430781eb0e86114a04ec5d501622ec41bc800d007a2a44550862b12ee00ac1fd840914e60e3c1a685c90ef22a9c26b829307b6157c394872b0cce036c39b8f7d0f3611f42ef83b308ae072c17c828721722742030c379081213840178917239e0df41ae403d92ee0292006cbb112ee0de407c8117013a00f42af856f001a147c204806115d5027628c809d0a3502c607c8379056e0ad4058804b2326147a059c5d50d6615a2030c4c50986270451e806114c902c615b804b0ba9027620c850d093601943598499095a003c541400d801a132424d809d0162106403286b3096102c626491090961027600680f90139029626384c50055027626483792016445c4bb851b08120fcc44f89da801b126c058849b12ee0de432291890706029432b91930ca601942b7822501da027420c910901ba138428790cf020e02ec006861710422bfc059808f144a005c13e8294801b12a48ea82a1017e01cc00640dd883202de07c851a814b126c1bc85d50d6614340528f45096102c6402841d00c9029620c816d0a1a178a041c19f034206b42ea405f8b82017c3b88f3e810347e41c9840c80f3000c7f4802b21f6170433f86790bd61cbc1c98f1900ea01e420682f123f101e6001802b0b8219e42f58f1900f224548e54079800600ac2e086790bd63c64036808121f61cbc03a84df0cfe3fa403c8c71124e457c79f82f323f10206001802b21f61cbc2e086790bd63c6405888c3122a46ba001c915000501e628f81bf00ea13ea001c39d0006065c01c807910d2054a03cd1d50e3604e201cc2f1007101de2da92688073000c0ce8197073a3fa45d881bf07c20d1c01c851f0a321da48d680771e4e4024075825b006501de1f0819b0332065c18988a5219a12ac034817702e21dbc18b88bd15f607bc0248fa3019e431413e813700f20f2c443864b03e501261e888fe8073065c1ce90b300720c4c0408049201601dc270850d1fc62344034817111fe0e9c1db40778a36276c8038073117101260cb8f591e12137c03b80490f2502060cb892709be146c3c980b7009305e40344039a3aa024487889268067065c237813f0091000e5d88003098612f41ce8fe924f616d49338fbd05b249a42f58043051a40641f08229068e00cc01c881b0ed2105c1ac91d70102020c042853f11f6059c4894083988a31042268c171e4e185c5fd836104ee226457d864d051102065078a6d02ce25fa01cc00324f616d493385eb098612f4021901906321b4c28886f1095a0fcc0524033898612f4021839d006644b4287835e806742cc26184bd0086206c30b84190a1a0fcc3cf85e300a20e5c067808523d1000e01c800301023fa404282df010601fc011839d176249ec18e9153023e031c1e081450ec61c2401981ef0a7e248419d82a68163144403a40819f7a49ec0018039010a0c6404080b10cf2166406e84ad085a210c09b40dd89c240d489340b1863217ac33b8723206a3d7c25680a58b420932040c3190f3e2ec403a81bf0182499c2f385eb0d2612b4028839b019e109c48d88dd099e1162001c0390006020403f900905e21cf2040c039000601fc1788152800700e403f8003008f000430b8f2708dd000e7f48039010a0b7c1ce91f90f3e071c70d83471c7a0cec19e83371c4607a404280810106008c29f90090f6a06d469780dd000500e61ce813d0072311c8ea81311bc500e6856814105762ec4856812d191204ec01c84df09c23f541f0850f191a0dcc2798fe90f3e448c81a8941038e303c0138bf510fe314c1a38033014a049421c8c5f045207a435886af08061b9c2e5882904b1)))) (q (q (ReplayFast.packedGroup 6 0x18e0018062811b000c046421f8006200204dc003013508760018b208433000c584421580060b82108c00315d9083e00187da841b000c49442018006248a0ffc003099907ee001846083ef000c40141f380063eda0f8c003170907ae0018abe83d3000c56a41e7800627ba0f2c00312f9078e0018ad083bf000c4a141db8006299a0eac003156d073e0018aa6838b000c4f141bd8006265a0dac003158506c60018aca835b000c4fb41a98006289a0d3c003155d066e00189f28333000c56c41818006296a0bfc003157505de0018ad682eb000c5434171800629aa0b6c003128d05ae00182f682cf000c4a84163800626aa0acc003131d052600188e0828f000c4e041458006281a09ec00314c9046600189348217000c4e8402180061862009c021042e046416b8399073609ac009403b827200ec39e4105821636ec0828d608217042c59140679e26201403391768197032c50b41119b06052460b40fb81261c643a040f7996e05245f640f5800211ba076d0cd206a147a027d0cd0001003e001800f11ea1314474400f8006013c47680f511ee003c2e588e70812171c47888f50baa15bc07b400f800603d447b804f11da23d408888eb0d3223cc8c480ed027a105c20c80fb001e0be417282d904ae19b209ec00311ea03d447b869911e64624076804f11da03e44bb88e5022223ac2ea851f11d2157c23e841e8223000c07a88f7009e23b447a837901ef1a6447940f5809e3f54476404f800623d434f869b009e23da06fc00301be2b2c2678aba81bf000c26a84db155d03160018328810302040628c5d043a313a062c22304423942040ce611cf6087c636407f99ce062c6de4079800603c44fb40778d96010a034c4d301bd013e79c88f2806300c483e404984be0bfc15f4031836e16ac307820505b6097c387870d20061b843798efb113a28bc018827b06e207bc50140038006013a004d1530221000e00480490de216d480c8a7522120fcc7f4891500fe402404091cf24ce04f4001851900d2402c03b89da80d30e6c2d085ed00a2124c02581db07be28c407b81b10025000e37885b514ea44248e7927b1762144c18e800301ea0142001c07724f6402493385ed0bce25047de83190536000c03c80e31aa6108407084db15b50126369891501023fa4001927b09be490c288850d083201dc2da901900560384062861700a612ac7f180690c2e16d40b88049019e0ef2062c02b201208f424080c4827f0eb48fa8e9e827b245404080c50c3a3ef42da90190006235c4aa8a7d12c902063d889150b820e4c10790ef21f63fa404091cb1425013602683bf0959014e02986031c7610dc693413b924e3f8a029c603086a10ec6964051a1e2014426f813b0279014626f84250922123c029842300a218fc878813b026604d423d874504d20cd430c8145058a00542b681d5037a0802028d0f1027e11a426f8053084a04cc7ac8051028a144c884414589be051428d413fa1e2109439184df084a04ec23d848f073d014e26f8265091e10940a390f1027611ec029872306b5014e249813f00a5051e232863f0926123c248802f21e20d3c02e8fe31eb2168458386b2828b10647ac859909be473c7848425027a124c02581450be60e941f5847a828b1684359836b14f5050e05a9035096905060ba87f2827f16647ac413d89be473c7848425042211cc1f585148277142c7b98518826f097c3028fee81a7034c6d88db3089236ba096c181030a32ca093c29f113d03fe7c98f3d01fe15ec7b44125856640e2083c015063d022625e84b9005501fe87485d0809f031402780098006002202fc0bd07960e5494a4045a2a6078a004cfbd0012017c092872700563fa40628089020e0bd4337896d05be01fc12f80af0a062cfc022870d14be0cbc0704107818a3ccc0158089202a01fa02fc1070e3e00267de8009093e041c50440098012017a092cfd51762058a004c1070b6a17442af8f97018a2ec41c6802b05b20bd4044841b0012239202fcbb100be25cc098802b01c612dc48a8910818b0314083cbb100bf3c5439782f500be01d2062cfbd018a2ec40018a04818b03145d8891500062432062c003176200ac7f48a610512038c36c403993d601fc4f68039018a2772077c07f13da00e44ee80ed13d603165d8869d13d101fe07689eb00fe275c5d880c481db03b44ee869f0d3627a479c89ec81db01fc4eb8f9d01da27b203fc07f13d603bc083869b13d9041e03f89eb01de3ce434f89e880ff2ec44f4810701de133c4f6848309e6111c0ce8075085e1a5418c807e820f27a434e80ef93ba00e47ea89ec81bb124428c407f893a391a01cc03913d20de44bb89bf176227ac03f810705f20bfc4d880f9064603bc09140398d3200e448a89ea80731a644f585b524f640644e385cb09ba187416f80390d5226fc3d889b080ff16e403f9019138d01fe06e85b912ee26fc26380ed13ae16b4093812500fe0b348bb8341200e1f8445f8f3c824f0be42204125871e1bbc3cd8725076a0fec8bb41078d3227a44eb82df05da02dc4e386ef0f2e1a9c21889cc816f138420480b681db0de406ec69913d1036e8668073048211ca032c0650ba9005609380148167046c0cf80b317620ca461240b38236067c09381291846306c326858b09fa309204eccc50316363a035c06b1cf9) (q (ReplayFast.packedGroup 6 0x462402f81c701950156018800d097e06740b580431c92012625582cc8087017c0b54031801a12fc0ce803102d6110418c8de28063003425f8dfc801b0d4c0fb80a7022600c45148189022e18b44d7880900921c04021800d1d5e1e1477a85d720e20ec4505902d0cd2072c7df8a18808707dc08980311452062402486f9022e20244d786df0086282c262818320e206cc3cb80550d4e19b45104049822e26bc3c8879d1d5e41c400686df141500c60fb80a70226097c01880af0e1a3f643798791037e010c0f881830cda06cc02a8ac0806304c430582ff03121a640248fd90f221e7475785d7026e18a40aa85b30b6e16e452b883f006224220aac117117e277a09bc68b0b0e14ac33a411392b226640c48117129a151431482611fb24a143c8897923121b7c4c98aef12d5029e29581f702260d4c09b8f09014e266426e8978814f04c4305825f037e010c07180a702f605543868fd90de61e440c186750366163402a81bb05ce261a09bc353145213747848a0a8227044c50c84db09b228a49488a0a822707dc0dc84db026e2664089806883031ccc02141138dbe297475787851e4602be47e80af13ca044c49b413789b207dc09b929112f104de264869505f204c40aa860b0992410c335870f0e1a3f647eb86ff0f2219d42c385891e821a3c34a858b0c3618f417c813706ae113c4ef8181240d06e6264898b03723f643c8866d155246240df41b98262012447e8ab1062a27520caca811aa1060e17582ce80bf08248bb82e700be20120c0c55f0ac217442d980ee81cb09240ec80e5223d051628090ec81ff211439d40898112080206cc7ad0dae06e206ac18d03d902e60fe83ae80e70bbc06a4059841a24da020c63503b242da01cd0f90bc1001e01c868905fe0c040208687022e07144d79189088214240778207001e25342db89bd000e164c2638eaf010a074c3c6855f0e4a2852020c6830136162c34c81ff1f42016482785091f9201cc0fa80bf023216dc2d9808f00ea060402081ea80730c0417f86890d061a6c34e80390136023408985090f7a01640ef82890b6e16cc85481f500ea076c0f18041810a2c7201cc69b0602045c8c48441043e003c01c85090f7a059c06c85b7215206dc10e814518a5000606280010236068c05a804101fe3b3c67d81831c2501060008fab20b2122479380b90082031c0ca81bf09f213dc46a4195818e0c6c2b584ae808300047d590590236010479380b9018a0b8a063cf67030d000606280008173031405c81a302360006000809c81733d9c05c8319018a06548c080c6832b02d4062809c818f031c408818f0afd055e0f4816d036e058a03ec5ed0646055c03e8186832708644cc41898d3216a2060c18701f200140604187a16203e6289812901f244240e88f590945000e052800302e2130c0e740bd817a061a0a2c145001d061e05a9120830b0efc187416180a210941fa90191e0a190c03985b300420cfa0afc31f002a0c8204bc0970f7901be0378f98812b217439680948267133c7d3412d959a0a4407540ff81fe33140c38cec81ff063c0c28e04813b1174096809c81d703ac6f18cd7030a3922075ca8b04d9038613291952079011e07884cf032500de2dc9019041220145558f13083a03fc13340298266162c7ea8029157203ac0c4402983aa00a41758288805304cc2c581d50052065c01b8a1d067229dc0af8ab905fe08841dc897701c216b415e8203040a24ac16685b922ee058425583c3008d00de01481970266162c01b81618a32101488b82fc806f03ac53b81330b160a242718ab90b9600dc4bb80e0806f065c0ea839d098e3abc3c28ef51e5e27648278303125600fc0098323010a49ac13b86fb18f500a6099858b03aa03ac4bb80e1098e00a450e83050f7a015c0098441215240d40fa8f7b125500a6099858b006e057c55c80eb14ee25dc07081d5098e16b409882ff0772147415e892b040616e40148f5f1bc500de0af8ab901d629dc099858b12ee03840ea84c70b5a065450e813105fe0ee428e8161057a24ac0498203059a00dc402824b08d607e416283d8832b0c143de878707e640d428d416183aa131c09882ff032a1b3c2ff82c082bf0a2c099c1d509e61a6c2948ab881d7075411182130452057c26482d50f0e16940978133151e131414480eb05d640ec071878f0d9205840bd8d6a82bf088c112822b02be2ae2115c1d5044a16a2114c30504450896111822909c20892114c213058508960ea822304260dbc49580e10ff2131c7d74223943a088c495820906dd088e1128ab903aa13bc18a89d905f6088a112c1d50d36162c17f85b11256088e3b38a8e844307542628a8e82ff40e45a29036828b02140a3406f9faa01ba02ec05d241d01be3188526807b16e4104917707860d02006c17f14120514572800d022e26b2006c17f14120514572800d04fa05fc50481450d3627fc204837901f2175428f849b051d003601e8145001a0b6417688f904fa01bc79e8612801b05fc50489f90b96051411089ff0d320034502878506f23bd43b580e0801b05fc50481450d322814006866d2312280201ec17f1412051434c869b140a00f44ff4221828a05fc34d8a0882ff05fc7ea89fe82ff051479c869f140901e603c817e83db062c0f640bf93321a640de4003800602fa012c0030049) (ReplayFast.packedGroup 6 0x59c10982490396079c02280ef0b661422024c64500e607d40e587bd0fda084c1c8806f1f921f8c0c281d70b66011c0288049043206f2028c645001501263228075009206dc02281b5027a135454240498d3a07aa023c0190022000c24b80ec808b08e493a404389be0062018c51f23261752001c003008a1444021851110bd000e26f90cd0a22011c1928277000605cc0ae80e70061011e26f90cd0a2200348e5804700f609dc191404781ce0c8a022c2c70001010e14e873c807b0a8428f402f8056000400983191f29006600c8033005700040088021a06a1ef200cc01901ba00640288001064e00842d9818480330064019801107e6146a00cc519005600242768019005e1d2c2169049001a49aa00cc519005613b488b802b003100be85989da805700cc8058518802300bc20480b709c240640b0859b0b6600ac28b80bd007a175438b801104920c14070403d89c21024015819f0a2d00ae05b8161005e102427091250252146a00bce29027e00aa008c5730ae20042004c009002d00ee0608106806f0f9c1bd834a806700cc3c3800080670c140004025a00e4422004c009004900c643c885a804b035465681791b35005e00b82e88033006405d402389ee06fa00fc50b168a415200cc1ab1599005e08e865a801b0bbc000400b80b208340c481188007338c49e80328003000c00b8019063241640009123002a1e7c02f830d06120704005801f001a254c34d8166801b000c00b8019061a000402f801522460c6410a879f20b20704006800b003e018c8c482f9025e41747ec87910046135427a899f0cda058a011c00305f2005c0cb800b000204bc00c805f042a0c3400a912306321e7c82c81c1003e018c82e87110da2011c7ec879d0062058c0ac814920e202bc27581e4803f0314065400b801a1914000879f002e006482c800300be07048d782150632448c00a8037004a002c13887a30152240c095400d802e000c00c800100be0854184830d05f2065c097809b0076417438886d1001a011c328400d803e000c00c830d041e00340d3401f802e000c00c8001061201d4011850b20b23eac8fc8425003e3c2c78488c48077000c00c830d011a015200fc243015600841134019802e03e400180012246005418c819f0612142c00c87dd042900660d0819f01ae2cec0828019168601ac0f7801f0a2200ec045401f8146268c00f806a807701fc01d818b183900ee64d815b17e5007e2ea84710dd60d8c3fe4003803e000c00b401f820e005e00f8017064100ce8808d98803f005c00088690002007c25582cd0002472c2ea800100da023c00b80c9003e0c94019897700e900de00681bc803f005c000879f064a039c01d803709e6067400f85d51f6a049c939814f042a121c26a87310a52016200fc0370002005c1928291003e1dec01e8748803f000400b83250522039c10a801f0176057409640378002005c19282910086007c3bd803703ed010e0008017064a0a4407382150ef61fb439e403d8b9a091201dc001002e0c9414880e7056e019c01982150baa1dec08a83f28067196432a803a8047409c000401b945a177200bc16b0b72000400b80cf06c9005e0b58017062e110200bc00102d6005c0118323003e006c88b89da8037005c0b58323003e028410d801b004633840f782590dda1c5428c81c309f6009600686a280470004024816a803f16e412291768037005c00090091179005e0b582310079002606a817b031e3292000c001002e05ac117823507862dfc00b40018002185c0008f2702a603d400f801b09da03f40198317022203dc44a8169014210f4084817d03de309c01183e1004a010c27984df001214348cc823d205603ec326848a8087021c04440259e4e00044d9401b8002006c0a9401f8002054c00f801b8036011200fc0011e4e054c0b584ed01fa16c418b8075072a12cc859856a8037000430b801b00122d7c8d0401b8002185c0b580c322ed005e000806902a604e479387ed0129000e0b583190881000600b8001000602d400b89388007005c0638017244e12bc7b384b1221a17ac2f8800122a616642d090eb01a214541e1809d0006204200bc017003605ac28891768037005c0cf80690a22442400d87d30219006e0d08511014e020c88485d50122463c92a83f8802f010c03a9059002a045c00b80eb0baa15bc00d818708b63fac15080b5035e111200dc075002a005c07585d50ade01a402f85b7215a166c8c4905903920c7c08b801b049614b4012401b9f56416412381e10146007c00d834320aa1d4459d881d0eb6240c59a86eb020603a408240eb9e161734333401780d2017c2e980170702048408640a7833e1f72034c2d9042a16e416685a111220f0c8844055801a06a2022c04500d212bc7b380a709da05bc080830b244e0152034c04500d2029e3f6861680d344340a5830721e2483400180ea80ab3d9c034814a80630034018816b00aa012425f819d1c91015602180318f3e0034018869b097e0674717801520b2448c02a8075063e045c17c83ff20ae017c8c48fd903821e44065866d133d0156006819d097e38bc8919059002a1e7c73f8e8f1aca02bc0f7810f0d3e09543738703055a1efc02f81c08063003425f819d006201540538e2e815f086c8d781c10f95029e89180150f3e003425f808d00c6))) (q (q (ReplayFast.packedGroup 5 0x14248d584430415001e03a8509239e082a001c03d000a030400a80191f56416417c8213003e0034037800300ea1ef401980b5206a3c940d18249004a1b7c00780db006e001c005809b0326005c07880d301660a941194017841e2ac2007c2430baa154c1f840038006084c17c803d000a005403e82d70182199c3de903507c60f2a001c21305f200f4002801500fa0b5c00187bd00aa40d2001c03d001a001410982f9002a01f416b91af025e006406080c50cce157c0cb82d9000601bc26483cd002e001c13c87bd2312024c20087850f1e1b34364819100720a0404f4005803200f4001806f003601d4007802109e2001401f87bd231214242db811f014a014c0278076807f006400d807500de0084278863505f2084c01f900905ad00fe2f683308043006400d807505f2025c3de83e906460adc032400f80de00f40068019033a003c010801b00ea000c17c83230546001c4f291890a12097456085b712660d52007c00f060224da01cc1810041006e01e8033001a084c17c8323131205fc0048f2500361e4a00cc0390031006e0bd818d003500e601e84df005e003417c8323007200fc496801100263f8c4c48f6500f500fe17c80b1064500f617c815e80432664180894c80070be4020803f00de012402280510042057c02c80130592000c01e812280b30be4020815f00de0124022805104260164278800500be085c16b85ed0c66039202fc06f0092011402882f900420c8c15b804102be00fc09a82c9050a1ef48d085d480b301bc024804500a20be40108323056e010404b87bd01324684032404180de0124039804500a2008417c801900660c8c09282b50082037c003918901fe01e40ab8da6804300840378049002a011402882f9063e03042b5805502861ef202ac015063e03042b58f06804301bc024807300aa0054022805100b2084c17c8107018201f433382d7224646bc09a805f0042004406281950b7e038c0f9830102150086109801500fa008416b405f83ea43a405c9201049d01660b1830102cd0156007830102d901460cc83010335012617c80450092084c1df87e31f92413c3de83d70722045c0c287ed03ea075c0ed81df051216cc04281e3008e06dc2c5819d1869012602282f900de0d240cc802f000d0116322807300de0be402282130f7a09240fa804900ea137c0088013027603b2024c16d072205c404287ed02c6084400c8033036204bc0ce8ef10d8e1b1480187250de63c840ba82d50b6607a40ab82510efe30d40d681770a6602b2022c2f9060201cc10987bd04920e44024814702ce003c022805101de3cd408540518b660512022c073001e) (ReplayFast.packedGroup 4 0x3a0c4168ec910ca2d4401a816501523d6c46d848511b1002600783210026003c1f2801100ea00243f680130596003c0398005000601bc81c80e702a20534005814108a203fc0e64009801e0044009800500ea002481c83e4801f00ec00980050a160044001806f00320b2c18e912320b23eac03a8017206a00941248509001e173406d80710052162c099809a802f01d403083110136005c07182a503f6162a00cc1dd002300bc003c0130006001c02d8f45019a1fb47c040078026057c00680031eca26243b740059f9200144b88303209e000c037800700ea00448d79123002a0a5c77e81f50182002c5a6801700461b0a00bc289043202fa008c303064600144b8800700ea0c0c00487ed00060544827806f055e039c0a6802d0282002c07f8a1a800f00141818007002a0ac415780e70096004400484df0061004600187ed0199001e181802b064500161a480051282001c02180c102360c0c001901b00ea03cc0df4007a09e0c0c131800502360d244a08015053207d489191af000601bc040801d11c6010c03a88db09aa1faa002c3490606015c86b83228007000c002811700ea0132002c0030fc63f2410982f9069200443de81850b660174023400380320014001852d0f79000e01e80050182005400c905905f2084c00180070492)) (q (ReplayFast.packedGroup 1 0xc7c4c48667001a46bc00581a5001e15e40e4400f8c8a03146b58e6916a20364749400b802a0c7c00691af0076199c4c480031666009c062853718f6) (ReplayFast.packedGroup 0 0x418280050006004c0088009000e142c82c80150076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25127 : (runProg 6 (evenMask 217) (s25127,get4 s25127 0) p25127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h90 h96 h106 h109 h110 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u88 := (R u120 (R u96 (R u87 Z1217 87) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25127 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4334,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1018 u88 88),Z5526,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2052,Z6737,Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z7364,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4580 u106 106),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1347,Z5736,Z1347,Z1347⟩,⟨Z2245,(R Z6859 u110 110),Z2245,Z2245⟩,⟨(R (R Z3209 u110 110) u125 125),(R Z7655 u88 88),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R Z545 u79 79),Z5110,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u15 Z1572 15),Z6042,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2468 64),Z7042,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3579⟩,⟨⟨(R u15 Z718 15),(R (R Z5375 u90 90) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1857 68),Z6370,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2709 120),(R Z7168 u110 110),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4394,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,Z5566,Z1090,Z1090⟩,⟨(R u57 Z2091 57),Z6756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3002 57),(R Z7425 u88 88),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4656,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1393,(R Z5781 u106 106),Z1393,Z1393⟩,⟨(R Z2291 u106 106),Z6898,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7713,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5154 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z6146,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7071,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨(R u96 Z804 96),(R Z5409 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1929,(R Z6470 u88 88),Z1929,Z1929⟩,⟨(R u117 Z2751 117),(R Z7198 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3889⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4488,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1128 u88 88),(R Z5665 u106 106),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2159,Z6786,Z2159,Z2159⟩,⟨(R u121 Z3040 121),Z7474,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨Z1471,Z5842,Z1471,Z1471⟩,⟨Z2365,Z6925,Z2365,Z2365⟩,⟨Z3430,(R Z7772 u110 110),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z657 14),Z5186,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1760 u106 106),(R Z6217 u110 110),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z7089,Z2607,Z2607⟩,Z3729⟩,⟨⟨(R Z911 u90 90),Z5452,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1969,Z6594,Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z7260,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4170⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4542,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),Z5695,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R Z6826 u88 88),Z2221,Z2221⟩,⟨(R Z3100 u128 128),Z7522,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R Z5086 u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u14 Z1508 14),Z5966,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u109 Z2429 109),Z6989,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3531,Z7834,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z675 14),(R Z5338 u90 90),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1817,Z6294,Z1817,Z1817⟩,⟨Z2668,Z7132,Z2668,Z2668⟩,Z3805⟩,⟨⟨Z967,Z5491,Z967,Z967⟩,⟨Z2005,(R Z6674 u110 110),Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z7302,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5531,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u120 Z2064 120),Z6741,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2952 57),(R Z7373 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4588 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1363,(R Z5754 u106 106),Z1363,Z1363⟩,⟨Z2264,(R Z6870 u110 110),Z2264,Z2264⟩,⟨(R u64 Z3221 64),Z7688,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z554 4),Z5131,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6078,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u64 Z2473 64),Z7050,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3589⟩,⟨⟨(R u15 Z722 15),(R (R Z5381 u90 90) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1863 68),Z6394,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z7178,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4410,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,Z5571,Z1101,Z1101⟩,⟨(R u121 Z2125 121),(R Z6767 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),Z7441,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4668,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1415 u32 32),Z5796,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u109 Z2334 109),Z6906,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3333,(R Z7723 u110 110),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z590 68),Z5159,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7075,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3683⟩,⟨⟨(R u65 Z840 65),(R Z5416 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z6494,Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z7223 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4130⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4502,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u119 119),(R Z5670 u106 106),(R (R (R u87 Z1177 87) u88 88) u119 119),(R (R (R u87 Z1177 87) u88 88) u119 119)⟩,⟨Z2194,Z6790,Z2194,Z2194⟩,⟨(R u64 Z3069 64),(R Z7483 u110 110),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,Z5851,Z1479,Z1479⟩,⟨Z2401,Z6933,Z2401,Z2401⟩,⟨Z3456,(R Z7787 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z661 14),(R Z5315 u90 90),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1764 u106 106),Z6234,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,(R Z7107 u88 88),Z2623,Z2623⟩,Z3775⟩,⟨⟨(R Z916 u90 90),Z5463,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1974 u110 110),(R Z6614 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2818 53),Z7273,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4550,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),Z5706,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6833,Z2225,Z2225⟩,⟨(R Z3104 u128 128),(R Z7535 u110 110),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5092 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1518,Z5986,Z1518,Z1518⟩,⟨Z2435,Z6998,Z2435,Z2435⟩,Z3548⟩,⟨⟨(R u15 Z706 15),(R Z5354 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1827 4),Z6318,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2693 120),Z7140,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3830⟩,⟨⟨(R u4 Z982 4),Z5496,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2012,Z6713,Z2012,Z2012⟩,⟨(R u121 Z2932 121),Z7309,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5544 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u120 Z2070 120),Z6745,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2956 57),(R Z7388 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4610,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1373,(R Z5759 u106 106),Z1373,Z1373⟩,⟨Z2274,(R Z6879 u110 110),Z2274,Z2274⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7700,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z5137,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1592,Z6110,Z1592,Z1592⟩,⟨Z2489,Z7057,Z2489,Z2489⟩,Z3595⟩,⟨⟨(R u15 Z727 15),(R Z5389 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u117 Z1900 117),Z6422,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z7185,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4418,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,Z5580,Z1119,Z1119⟩,⟨Z2138,(R Z6775 u110 110),Z2138,Z2138⟩,⟨(R u121 Z3026 121),Z7450,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4676,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1426 96),Z5801,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6912,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3355,Z7743,Z3355,Z3355⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5172,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u65 Z1700 65),Z6182,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z7079,Z2581,Z2581⟩,Z3710⟩,⟨⟨Z859,Z5425,Z859,Z859⟩,⟨Z1945,Z6526,Z1945,Z1945⟩,⟨(R u53 Z2763 53),Z7243,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4510,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R u87 Z1181 87) u119 119),Z5677,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2207,Z6798,Z2207,Z2207⟩,⟨Z3076,(R Z7503 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z427 65),Z4730,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1496 u125 125),Z5860,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2409,Z6937,Z2409,Z2409⟩,⟨Z3465,Z7805,Z3465,Z3465⟩⟩,⟨⟨(R u14 Z665 14),(R Z5325 u90 90),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1797,Z6250,Z1797,Z1797⟩,⟨Z2648,(R (R Z7114 u88 88) u110 110),Z2648,Z2648⟩,Z3782⟩,⟨⟨(R u87 Z944 87),(R Z5471 u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1982,Z6634,Z1982,Z1982⟩,⟨(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z7284,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4561 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,(R Z5711 u106 106),Z1300,Z1300⟩,⟨Z2236,Z6842,Z2236,Z2236⟩,⟨Z3158,(R Z7557 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z512 15),Z5097,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1530 96),Z5998,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2452 u79 79),(R Z7012 u110 110),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3564⟩,⟨⟨(R u15 Z710 15),(R Z5361 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1834 4),(R Z6334 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2698 120),Z7149,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3839⟩,⟨⟨(R u4 Z989 4),Z5502,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2024 u119 119),Z6720,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u121 Z2937 121),(R Z7332 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4374,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5552,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2076 120),Z6750,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z2998 u90 90) u106 106),Z7402,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u87 Z323 87),Z4618,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1389,(R Z5772 u106 106),Z1389,Z1389⟩,⟨Z2285,Z6887,Z2285,Z2285⟩,⟨(R u64 Z3265 64),Z7705,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z574 68),Z5146,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1635 96),Z6130,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7064 u110 110),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3633⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5402 u90 90),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6450 u88 88),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2740 117),Z7192,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4474 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1124 u88 88),(R Z5653 u106 106),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z7462,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4690,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1444 u90 90),Z5815,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u14 Z2361 14),(R Z6920 u88 88),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3422,Z7756,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z653 14),Z5178,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1723,Z6202,Z1723,Z1723⟩,⟨Z2598,Z7085,Z2598,Z2598⟩,Z3721⟩,⟨⟨Z885,(R Z5444 u106 106),Z885,Z885⟩,⟨Z1950,Z6562,Z1950,Z1950⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7251,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z4162⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4518,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5690,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2215,(R Z6818 u88 88),Z2215,Z2215⟩,⟨Z3093,Z7512,Z3093,Z3093⟩⟩,⟨⟨Z436,(R (R Z5078 u90 90) u106 106),Z436,Z436⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨(R u15 Z2419 15),Z6943,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3498,(R Z7823 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z669 14),(R Z5333 u90 90),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨(R Z2661 u119 119),Z7120,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3787⟩,⟨⟨(R u87 Z950 87),Z5478,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1995,(R Z6658 u110 110),Z1995,Z1995⟩,⟨(R u57 Z2917 57),Z7296,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4566 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,Z5723,Z1311,Z1311⟩,⟨Z2240,Z6851,Z2240,Z2240⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R Z7639 u88 88) u110 110),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z5103,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1553,(R Z6014 u110 110),Z1553,Z1553⟩,⟨(R u64 Z2462 64),Z7028,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3570⟩,⟨⟨(R u15 Z714 15),(R Z5366 u90 90),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1848 68),(R Z6354 u88 88),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2703 120),(R Z7159 u110 110),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3859⟩,⟨⟨(R u68 Z1006 68),Z5521,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2029 u119 119),Z6732,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u121 Z2944 121),(R Z7349 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4341,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5527,Z1023,Z1023⟩,⟨(R Z2055 u56 56),Z6738,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2949 57),Z7365,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4582 u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1349,Z5737,Z1349,Z1349⟩,⟨Z2248,Z6860,Z2248,Z2248⟩,⟨Z3211,(R (R Z7656 u88 88) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z546,Z5113,Z546,Z546⟩,⟨(R u96 Z1580 96),(R Z6054 u88 88),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2470 64),Z7043,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3583⟩,⟨⟨(R u15 Z719 15),(R (R Z5376 u90 90) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1859 68),Z6374,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2710 120),Z7173,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4396,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z5567,Z1093,Z1093⟩,⟨(R u57 Z2093 57),Z6759,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3003 57),(R (R Z7430 u88 88) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4662,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1394,(R Z5786 u106 106),Z1394,Z1394⟩,⟨(R Z2292 u106 106),Z6901,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7715,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5155 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z6149,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7072,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3674⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5410 u90 90),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1931,(R Z6474 u88 88),Z1931,Z1931⟩,⟨(R (R (R u117 Z2752 117) u119 119) u125 125),Z7199,(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,Z3890⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4490,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1166 87),(R Z5666 u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2161,Z6787,Z2161,Z2161⟩,⟨(R u121 Z3041 121),(R Z7475 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4706,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,Z5845,Z1472,Z1472⟩,⟨(R u14 Z2366 14),Z6927,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z658 14),Z5190,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1761,(R Z6218 u110 110),Z1761,Z1761⟩,⟨Z2608,(R Z7091 u110 110),Z2608,Z2608⟩,Z3730⟩,⟨⟨Z913,Z5453,Z913,Z913⟩,⟨(R Z1971 u110 110),Z6602,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2788 117),(R Z7261 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4178⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4544,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),Z5697,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z6829,Z2222,Z2222⟩,⟨(R Z3101 u128 128),(R Z7527 u110 110),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5087 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1509,Z5970,Z1509,Z1509⟩,⟨(R u109 Z2430 109),Z6992,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3534,(R Z7837 u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u14 Z676 14),(R Z5339 u90 90),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1818,Z6298,Z1818,Z1818⟩,⟨Z2669,(R Z7133 u110 110),Z2669,Z2669⟩,Z3806⟩,⟨⟨Z970,Z5492,Z970,Z970⟩,⟨Z2007,Z6682,Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z7303 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z5535,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2066 120),Z6742,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2953 57),(R Z7379 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4594,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1364,(R Z5755 u106 106),Z1364,Z1364⟩,⟨Z2267,Z6871,Z2267,Z2267⟩,⟨Z3237,Z7689,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z555 4),Z5132,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1586 96),(R Z6086 u110 110),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u64 Z2474 64),Z7053,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3591⟩,⟨⟨(R u15 Z723 15),(R Z5383 u90 90),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1864 68),Z6406,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7179,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4412,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,Z5572,Z1107,Z1107⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6768,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3013 57),Z7444,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4670,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1419 u32 32),Z5797,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u109 Z2336 109),Z6907,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3341,Z7724,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),Z5162,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),Z6170,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7076,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3684⟩,⟨⟨(R u65 Z843 65),(R Z5417 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1938,Z6498,Z1938,Z1938⟩,⟨(R u53 Z2760 53),(R Z7228 u88 88),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4132⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4504,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),(R Z5671 u106 106),(R (R (R u87 Z1178 87) u88 88) u119 119),(R (R (R u87 Z1178 87) u88 88) u119 119)⟩,⟨Z2196,Z6791,Z2196,Z2196⟩,⟨(R u64 Z3070 64),(R Z7484 u110 110),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4726,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1481,Z5852,Z1481,Z1481⟩,⟨Z2406,(R Z6934 u88 88),Z2406,Z2406⟩,⟨Z3458,Z7788,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z5317 u90 90) u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1765,Z6238,Z1765,Z1765⟩,⟨Z2634,(R Z7108 u88 88),Z2634,Z2634⟩,Z3776⟩,⟨⟨Z917,(R Z5466 u106 106),Z917,Z917⟩,⟨(R Z1975 u110 110),Z6618,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2820 53),(R Z7274 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4552,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),Z5707,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6835 u110 110),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7536,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5093,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u14 Z1519 14),Z5989,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u109 Z2438 109),Z7004,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3550⟩,⟨⟨(R u15 Z707 15),(R Z5356 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1828 4),Z6322,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R Z7141 u110 110),Z2694,Z2694⟩,Z3833⟩,⟨⟨(R u4 Z984 4),Z5497,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2014,Z6715,Z2014,Z2014⟩,⟨(R u121 Z2933 121),Z7311,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5546 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2071,Z6746,Z2071,Z2071⟩,⟨(R u121 Z2973 121),(R Z7392 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z281,Z4612,Z281,Z281⟩,⟨Z1375,(R Z5768 u106 106),Z1375,Z1375⟩,⟨Z2275,Z6884,Z2275,Z2275⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7701 u110 110),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5138 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u87 Z1594 87),Z6114,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2498,Z7058,Z2498,Z2498⟩,Z3596⟩,⟨⟨(R u15 Z728 15),(R Z5397 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6430,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2735 53),Z7189,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4420,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5584,Z1121,Z1121⟩,⟨Z2145,Z6776,Z2145,Z2145⟩,⟨(R u121 Z3027 121),Z7456,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4682,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1427 96),Z5804,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6913 u110 110),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3357,Z7749,Z3357,Z3357⟩⟩,⟨⟨(R u109 Z644 109),Z5175,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1706,(R Z6186 u88 88),Z1706,Z1706⟩,⟨Z2582,Z7080,Z2582,Z2582⟩,Z3713⟩,⟨⟨Z864,Z5426,Z864,Z864⟩,⟨Z1946,Z6534,Z1946,Z1946⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7245,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4512,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5678,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2210,(R Z6802 u110 110),Z2210,Z2210⟩,⟨Z3086,(R Z7506 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z428 65),Z4732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u125 125),Z5861,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u15 Z2410 15),Z6939,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3467,(R Z7808 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z666 14),(R Z5326 u90 90),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1799,Z6254,Z1799,Z1799⟩,⟨Z2649,(R Z7115 u88 88),Z2649,Z2649⟩,Z3783⟩,⟨⟨Z945,(R Z5472 u106 106),Z945,Z945⟩,⟨Z1984,(R Z6638 u110 110),Z1984,Z1984⟩,⟨(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R Z7287 u110 110),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4562 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,(R Z5715 u106 106),Z1302,Z1302⟩,⟨Z2237,(R Z6844 u110 110),Z2237,Z2237⟩,⟨(R u64 Z3174 64),Z7613,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z517,Z5099,Z517,Z517⟩,⟨Z1535,Z6002,Z1535,Z1535⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,Z3566⟩,⟨⟨(R u15 Z711 15),(R Z5362 u90 90),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1836 4),Z6338,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2699 120),(R Z7154 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3840⟩,⟨⟨(R u4 Z990 4),Z5506,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2026 u119 119),Z6721,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u121 Z2938 121),(R Z7333 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4312 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5554,Z1076,Z1076⟩,⟨Z2078,Z6753,Z2078,Z2078⟩,⟨Z2999,(R Z7407 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R Z329 u79 79),Z4620,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1390,(R Z5773 u106 106),Z1390,Z1390⟩,⟨Z2287,Z6891,Z2287,Z2287⟩,⟨(R u64 Z3267 64),Z7706,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5148 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1638 96),Z6134,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7065,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3637⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5405 u90 90),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6454 u88 88),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2741 117),Z7193,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4476 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1125 u88 88),Z5654,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2154,Z6783,Z2154,Z2154⟩,⟨(R u121 Z3037 121),Z7463,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4692,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,Z5816,Z1447,Z1447⟩,⟨Z2362,Z6921,Z2362,Z2362⟩,⟨Z3425,Z7760,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z654 14),Z5180,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1724,Z6206,Z1724,Z1724⟩,⟨Z2599,Z7086,Z2599,Z2599⟩,Z3722⟩,⟨⟨Z887,Z5445,Z887,Z887⟩,⟨Z1954,Z6570,Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z7252,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4164⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4520,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,Z5691,Z1235,Z1235⟩,⟨Z2216,(R Z6819 u88 88),Z2216,Z2216⟩,⟨Z3094,Z7513,Z3094,Z3094⟩⟩,⟨⟨Z440,(R Z5081 u90 90),Z440,Z440⟩,⟨Z1505,Z5954,Z1505,Z1505⟩,⟨(R u15 Z2420 15),Z6944,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3503,Z7824,Z3503,Z3503⟩⟩,⟨⟨(R u14 Z670 14),(R Z5334 u90 90),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1814,(R Z6278 u110 110),Z1814,Z1814⟩,⟨(R Z2662 u119 119),Z7123,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3789⟩,⟨⟨Z952,Z5480,Z952,Z952⟩,⟨Z1998,Z6662,Z1998,Z1998⟩,⟨(R u57 Z2920 57),Z7297,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4568 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1313,Z5724,Z1313,Z1313⟩,⟨Z2241,(R Z6852 u110 110),Z2241,Z2241⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7643 u88 88),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5105 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1565 15),Z6018,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2464 64),(R Z7031 u110 110),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3572⟩,⟨⟨(R u15 Z715 15),(R Z5370 u90 90),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1851 68),Z6358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2704 120),(R Z7163 u110 110),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3860⟩,⟨⟨(R u68 Z1010 68),(R Z5522 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z6733,Z2030,Z2030⟩,⟨(R (R u121 Z2945 121) u125 125),Z7356,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4343,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z5529,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u120 Z2059 120),Z6739,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2950 57),(R Z7366 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4584 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1352,Z5741,Z1352,Z1352⟩,⟨Z2253,(R Z6865 u110 110),Z2253,Z2253⟩,⟨(R u64 Z3219 64),(R (R Z7663 u88 88) u110 110),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5128 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6062,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u64 Z2471 64),Z7044,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3585⟩,⟨⟨(R u15 Z720 15),(R (R Z5379 u90 90) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1860 68),Z6382,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,(R Z7176 u88 88),Z2716,Z2716⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4398,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,Z5569,Z1098,Z1098⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6760 u110 110),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3010 57),Z7439,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4664,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1398,(R Z5787 u106 106),Z1398,Z1398⟩,⟨Z2293,Z6902,Z2293,Z2293⟩,⟨Z3317,Z7718,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z587 68),(R Z5156 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6150,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7073,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨Z811,(R Z5411 u90 90),Z811,Z811⟩,⟨Z1933,(R (R Z6478 u88 88) u110 110),Z1933,Z1933⟩,⟨Z2753,Z7200,Z2753,Z2753⟩,Z3892⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4494,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1169 87),(R Z5667 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2162,Z6788,Z2162,Z2162⟩,⟨Z3052,(R Z7479 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z398 1),Z4708,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,Z5846,Z1473,Z1473⟩,⟨(R u14 Z2367 14),(R Z6928 u110 110),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3454,Z7782,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z659 14),Z5191,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1762 u106 106),Z6221,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,Z7092,Z2611,Z2611⟩,Z3756⟩,⟨⟨(R Z914 u90 90),Z5457,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1972 u110 110),Z6606,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2789 117),Z7262,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4180⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4546,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),Z5700,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6830,Z2223,Z2223⟩,⟨Z3102,Z7528,Z3102,Z3102⟩⟩,⟨⟨Z464,Z5090,Z464,Z464⟩,⟨(R u14 Z1510 14),Z5978,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2432,Z6995,Z2432,Z2432⟩,⟨Z3545,(R Z7843 u110 110),Z3545,Z3545⟩⟩,⟨⟨(R u14 Z677 14),(R Z5352 u90 90),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u4 Z1822 4),(R Z6302 u88 88),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z7134,Z2680,Z2680⟩,Z3809⟩,⟨⟨(R u4 Z976 4),Z5493,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2008,(R Z6690 u110 110),Z2008,Z2008⟩,⟨(R u57 Z2929 57),Z7304,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z5537,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2067,Z6743,Z2067,Z2067⟩,⟨(R u57 Z2954 57),Z7383,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z277,Z4600,Z277,Z277⟩,⟨Z1367,(R Z5756 u106 106),Z1367,Z1367⟩,⟨Z2268,(R Z6874 u110 110),Z2268,Z2268⟩,⟨Z3256,(R Z7693 u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z557 4),Z5135,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6102,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2485,Z7054,Z2485,Z2485⟩,Z3593⟩,⟨⟨(R u15 Z724 15),(R Z5387 u90 90),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7181,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4414,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,Z5578,Z1108,Z1108⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6769,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3014 57),Z7447,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4672,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1420 u32 32),Z5799,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6908,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3351,(R Z7737 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z595,Z5163,Z595,Z595⟩,⟨(R u65 Z1694 65),Z6174,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u65 Z845 65),Z5419,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1939,Z6502,Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z7239,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4506,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u119 119),Z5673,(R (R (R u87 Z1179 87) u88 88) u119 119),(R (R (R u87 Z1179 87) u88 88) u119 119)⟩,⟨Z2198,Z6796,Z2198,Z2198⟩,⟨(R u64 Z3071 64),(R Z7501 u88 88),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4727,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z5855,Z1487,Z1487⟩,⟨Z2407,Z6935,Z2407,Z2407⟩,⟨Z3460,Z7789,Z3460,Z3460⟩⟩,⟨⟨(R u14 Z663 14),(R Z5320 u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1782,Z6242,Z1782,Z1782⟩,⟨Z2635,(R Z7109 u88 88),Z2635,Z2635⟩,Z3778⟩,⟨⟨(R Z938 u23 23),(R Z5467 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1976 u110 110),Z6622,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2897 120),Z7275,(R u120 Z2897 120),(R u120 Z2897 120)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4554 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u90 90),(R Z5708 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2233,Z6839,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7552,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5095,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u14 Z1520 14),Z5990,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u109 Z2439 109),(R Z7005 u110 110),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3551⟩,⟨⟨(R u15 Z708 15),(R Z5357 u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1831 4),Z6326,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,Z7142,Z2696,Z2696⟩,Z3835⟩,⟨⟨(R u4 Z986 4),Z5498,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2018,Z6716,Z2018,Z2018⟩,⟨(R u121 Z2934 121),(R Z7316 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4309 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5549 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u120 Z2072 120),Z6748,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2974 121),(R Z7393 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z304 u23 23),Z4614,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1377,(R Z5769 u106 106),Z1377,Z1377⟩,⟨Z2276,Z6885,Z2276,Z2276⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7702,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z5141,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u87 Z1597 87),(R Z6122 u88 88),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7059,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3613⟩,⟨⟨(R u15 Z729 15),(R Z5400 u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6434 u110 110),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2736 53),(R Z7190 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4470,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,Z5585,Z1122,Z1122⟩,⟨Z2147,Z6779,Z2147,Z2147⟩,⟨(R u121 Z3028 121),(R Z7457 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4686,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1438 96),Z5805,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6914,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3382,Z7751,Z3382,Z3382⟩⟩,⟨⟨(R u109 Z645 109),Z5176,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨Z2583,(R Z7083 u88 88),Z2583,Z2583⟩,Z3718⟩,⟨⟨Z873,Z5429,Z873,Z873⟩,⟨Z1948,Z6542,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7248,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R Z4151 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4514 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1204 u23 23) u32 32) u56 56),Z5679,(R (R (R Z1204 u23 23) u32 32) u56 56),(R (R (R Z1204 u23 23) u32 32) u56 56)⟩,⟨Z2212,Z6803,Z2212,Z2212⟩,⟨Z3087,(R (R Z7508 u88 88) u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z430 65),(R Z5074 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),Z5862,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u15 Z2411 15),Z6941,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3489,(R Z7812 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z667 14),(R Z5328 u90 90),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1805,Z6258,Z1805,Z1805⟩,⟨Z2659,Z7118,Z2659,Z2659⟩,Z3784⟩,⟨⟨Z947,Z5474,Z947,Z947⟩,⟨Z1986,Z6646,Z1986,Z1986⟩,⟨(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z7294,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4563 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z5718,Z1305,Z1305⟩,⟨Z2238,Z6845,Z2238,Z2238⟩,⟨Z3183,(R Z7633 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z529,Z5100,Z529,Z529⟩,⟨(R u96 Z1541 96),Z6006,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u64 Z2457 64),(R Z7018 u110 110),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3568⟩,⟨⟨(R u15 Z712 15),(R (R Z5363 u90 90) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1837 4),Z6342,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,Z7155,Z2700,Z2700⟩,Z3841⟩,⟨⟨(R u68 Z999 68),Z5507,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2027 u119 119),(R Z6727 u110 110),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u121 Z2942 121),(R (R Z7339 u88 88) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4382 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5556,Z1087,Z1087⟩,⟨Z2083,Z6754,Z2083,Z2083⟩,⟨(R u57 Z3000 57),(R Z7419 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z334,Z4650,Z334,Z334⟩,⟨Z1391,(R Z5777 u106 106),Z1391,Z1391⟩,⟨(R Z2289 u106 106),Z6892,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3270 64),Z7707,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5150 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),Z6138,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2505 u128 128),Z7068,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5406 u90 90),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1924,(R Z6462 u88 88),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z7195,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4480,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1126 u88 88),Z5661,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2157,Z6784,Z2157,Z2157⟩,⟨(R u121 Z3038 121),(R Z7464 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4698,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1469,Z5840,Z1469,Z1469⟩,⟨(R u14 Z2363 14),Z6922,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3427,(R Z7763 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z655 14),Z5181,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1729,Z6210,Z1729,Z1729⟩,⟨Z2600,Z7087,Z2600,Z2600⟩,Z3724⟩,⟨⟨Z894,Z5447,Z894,Z894⟩,⟨Z1957,Z6581,Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R Z7253 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4526,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),Z5692,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R Z6820 u88 88),Z2219,Z2219⟩,⟨Z3098,Z7514,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z446 14),(R Z5082 u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u14 Z1506 14),Z5958,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u15 Z2421 15),(R Z6972 u88 88),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3505,(R Z7827 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z671 14),(R Z5335 u90 90),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1815,Z6282,Z1815,Z1815⟩,⟨(R Z2665 u119 119),(R Z7124 u110 110),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3791⟩,⟨⟨(R u87 Z954 87),Z5488,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2001,Z6666,Z2001,Z2001⟩,⟨(R u57 Z2922 57),Z7298,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨Z225,(R Z4572 u106 106),Z225,Z225⟩,⟨Z1341,Z5732,Z1341,Z1341⟩,⟨Z2242,Z6853,Z2242,Z2242⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R Z7648 u88 88) u110 110),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z543,Z5108,Z543,Z543⟩,⟨Z1566,Z6022,Z1566,Z1566⟩,⟨(R u64 Z2466 64),Z7038,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3574⟩,⟨⟨(R u15 Z716 15),(R Z5371 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1853 68),Z6362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2705 120),Z7164,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3861⟩,⟨⟨(R u68 Z1012 68),Z5523,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2031,Z6734,Z2031,Z2031⟩,⟨Z2946,(R Z7358 u110 110),Z2946,Z2946⟩,(R Z4330 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4344,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),Z5530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u120 Z2062 120),Z6740,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2951 57),Z7367,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z270,(R Z4586 u106 106),Z270,Z270⟩,⟨Z1358,Z5752,Z1358,Z1358⟩,⟨Z2254,Z6869,Z2254,Z2254⟩,⟨(R u64 Z3220 64),(R (R Z7678 u88 88) u110 110),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u4 Z551 4),Z5129,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1583 96),Z6070,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2472,(R Z7049 u110 110),Z2472,Z2472⟩,Z3586⟩,⟨⟨(R u15 Z721 15),(R (R Z5380 u90 90) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1862 68),(R Z6386 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z7177,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4402,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,Z5570,Z1100,Z1100⟩,⟨(R u121 Z2123 121),Z6764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R Z7440 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4666,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1410,(R Z5788 u106 106),Z1410,Z1410⟩,⟨(R Z2294 u106 106),(R Z6905 u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3331,(R Z7719 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),Z5158,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R Z6154 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7074,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3677⟩,⟨⟨(R u1 Z814 1),(R Z5415 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1935,(R Z6482 u88 88),Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z7212,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4126 u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4496,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1172 87),(R Z5669 u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2189,(R Z6789 u110 110),Z2189,Z2189⟩,⟨(R u64 Z3059 64),Z7480,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨(R u14 Z2368 14),Z6929,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3455,Z7784,Z3455,Z3455⟩⟩,⟨⟨(R u14 Z660 14),Z5192,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1763 u106 106),Z6226,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,(R Z7103 u110 110),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R Z915 u90 90),Z5458,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1973,Z6610,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z7266,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4548,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),Z5705,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z6831,Z2224,Z2224⟩,⟨(R Z3103 u128 128),Z7534,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5091,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u14 Z1517 14),(R Z5982 u88 88),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2433,(R Z6997 u110 110),Z2433,Z2433⟩,Z3547⟩,⟨⟨(R u14 Z678 14),(R (R Z5353 u90 90) u106 106),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u4 Z1825 4),Z6310,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,Z7139,Z2681,Z2681⟩,Z3823⟩,⟨⟨(R u4 Z978 4),Z5494,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,(R Z6694 u110 110),Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z7305,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4360,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z5542 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u120 Z2068 120),(R Z6744 u110 110),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2955 57),(R Z7384 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4604,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1370,(R Z5758 u106 106),Z1370,Z1370⟩,⟨Z2273,(R Z6878 u110 110),Z2273,Z2273⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7694,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z5136,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u87 Z1590 87),Z6106,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2487,(R Z7056 u88 88),Z2487,Z2487⟩,Z3594⟩,⟨⟨(R u15 Z725 15),(R Z5388 u90 90),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u53 Z1874 53),Z6418,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R Z7184 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4416,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,Z5579,Z1110,Z1110⟩,⟨Z2137,Z6774,Z2137,Z2137⟩,⟨(R u57 Z3015 57),(R Z7449 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4674,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1425 96),Z5800,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6910,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3353,Z7738,Z3353,Z3353⟩⟩,⟨⟨Z599,Z5164,Z599,Z599⟩,⟨(R u65 Z1698 65),Z6178,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z7078 u110 110),Z2576,Z2576⟩,Z3707⟩,⟨⟨(R u65 Z851 65),Z5424,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,Z6514,Z1942,Z1942⟩,⟨(R u53 Z2762 53),Z7241,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4136⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4508,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u119 119),Z5674,(R (R (R u87 Z1180 87) u88 88) u119 119),(R (R (R u87 Z1180 87) u88 88) u119 119)⟩,⟨Z2200,Z6797,Z2200,Z2200⟩,⟨Z3072,(R Z7502 u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z424 65),Z4728,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1495 u125 125),Z5856,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u15 Z2408 15),Z6936,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3462,(R Z7791 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u14 Z664 14),(R Z5324 u90 90),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1787,(R Z6246 u88 88),Z1787,Z1787⟩,⟨Z2639,(R Z7112 u88 88),Z2639,Z2639⟩,Z3780⟩,⟨⟨(R Z942 u23 23),(R Z5468 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1977,Z6630,Z1977,Z1977⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7280,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4556 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,(R Z5710 u106 106),Z1299,Z1299⟩,⟨Z2234,Z6840,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7553 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z493,Z5096,Z493,Z493⟩,⟨(R u96 Z1528 96),Z5994,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u109 Z2441 109),Z7006,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3563⟩,⟨⟨(R u15 Z709 15),(R Z5360 u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1833 4),Z6330,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2697 120),(R Z7148 u110 110),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3837⟩,⟨⟨(R u4 Z987 4),Z5501,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2021,(R Z6719 u88 88),Z2021,Z2021⟩,⟨(R u121 Z2936 121),(R Z7328 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5550 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2073 120),Z6749,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2977 121),Z7401,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u87 Z317 87),Z4616,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1388,(R Z5771 u106 106),Z1388,Z1388⟩,⟨Z2278,Z6886,Z2278,Z2278⟩,⟨(R (R Z3263 u119 119) u125 125),Z7703,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u4 Z566 4),Z5142,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1633 96),Z6126,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2502 u110 110),Z7060,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3620⟩,⟨⟨Z758,(R Z5401 u90 90),Z758,Z758⟩,⟨(R u117 Z1913 117),Z6442,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),Z7191,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4472,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1123 u88 88),Z5586,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2149,(R Z6781 u88 88),Z2149,Z2149⟩,⟨(R u121 Z3029 121),Z7458,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4688,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1439 96),Z5814,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2360,Z6917,Z2360,Z2360⟩,⟨Z3415,Z7754,Z3415,Z3415⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5177,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1718,Z6194,Z1718,Z1718⟩,⟨Z2585,Z7084,Z2585,Z2585⟩,Z3719⟩,⟨⟨Z882,Z5430,Z882,Z882⟩,⟨Z1949,(R Z6554 u110 110),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7250,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z4154⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4516 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),Z5687,(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨Z2214,(R Z6814 u110 110),Z2214,Z2214⟩,⟨Z3092,(R Z7509 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z431 65),(R Z5076 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),Z5868,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2418,(R Z6942 u110 110),Z2418,Z2418⟩,⟨Z3493,(R Z7819 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z5330 u90 90) u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1808,Z6262,Z1808,Z1808⟩,⟨(R Z2660 u119 119),Z7119,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3786⟩,⟨⟨(R u87 Z948 87),Z5475,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1988,Z6654,Z1988,Z1988⟩,⟨(R u57 Z2916 57),(R Z7295 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4564 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,Z5722,Z1310,Z1310⟩,⟨Z2239,Z6850,Z2239,Z2239⟩,⟨Z3202,(R Z7637 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z535,Z5101,Z535,Z535⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z6013 u110 110),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u64 Z2460 64),(R Z7023 u110 110),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3569⟩,⟨⟨(R u15 Z713 15),(R Z5364 u90 90),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1838 4),Z6350,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z7158,Z2701,Z2701⟩,Z3854⟩,⟨⟨(R u68 Z1004 68),Z5508,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2028 u119 119),Z6731,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u121 Z2943 121),Z7344,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5558,Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3001 57),(R Z7424 u88 88),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4652,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1392,(R Z5778 u106 106),Z1392,Z1392⟩,⟨(R Z2290 u106 106),(R Z6897 u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3276 64),(R Z7708 u110 110),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5151 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6142,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7070 u88 88),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3645⟩,⟨⟨(R u96 Z803 96),(R Z5407 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1925,(R Z6466 u88 88),Z1925,Z1925⟩,⟨(R u117 Z2748 117),Z7197,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3888⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4487,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R Z5663 u106 106),Z1127,Z1127⟩,⟨Z2158,Z6785,Z2158,Z2158⟩,⟨(R u121 Z3039 121),(R Z7470 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z384 u88 88),Z4702,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1470,Z5841,Z1470,Z1470⟩,⟨(R u14 Z2364 14),Z6923,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3428,Z7771,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z656 14),Z5182,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1734,Z6213,Z1734,Z1734⟩,⟨Z2602,Z7088,Z2602,Z2602⟩,Z3727⟩,⟨⟨Z897,Z5448,Z897,Z897⟩,⟨Z1966,Z6582,Z1966,Z1966⟩,⟨(R u117 Z2786 117),Z7254,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4530,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),Z5693,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R (R Z6825 u88 88) u110 110),Z2220,Z2220⟩,⟨(R Z3099 u128 128),(R Z7518 u110 110),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z452 14),(R Z5085 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1507,Z5962,Z1507,Z1507⟩,⟨(R u109 Z2428 109),Z6983,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3530,(R Z7833 u110 110),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z672 14),(R Z5337 u90 90),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1816,Z6286,Z1816,Z1816⟩,⟨Z2666,Z7128,Z2666,Z2666⟩,Z3801⟩,⟨⟨(R u87 Z961 87),Z5489,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2004,(R Z6673 u110 110),Z2004,Z2004⟩,⟨(R u57 Z2926 57),Z7300,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z228,(R Z4578 u106 106),Z228,Z228⟩,⟨Z1346,Z5735,Z1346,Z1346⟩,⟨Z2243,Z6858,Z2243,Z2243⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),(R Z7649 u88 88),(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R Z544 u79 79),Z5109,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u15 Z1569 15),Z6034,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2467,Z7039,Z2467,Z2467⟩,Z3575⟩,⟨⟨(R u15 Z717 15),(R (R Z5373 u90 90) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1854 68),Z6366,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2707,(R Z7167 u110 110),Z2707,Z2707⟩,Z3864⟩,⟨⟨(R u68 Z1016 68),Z5525,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,(R Z6736 u88 88),Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z7359,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4332 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25127 ok25127)
