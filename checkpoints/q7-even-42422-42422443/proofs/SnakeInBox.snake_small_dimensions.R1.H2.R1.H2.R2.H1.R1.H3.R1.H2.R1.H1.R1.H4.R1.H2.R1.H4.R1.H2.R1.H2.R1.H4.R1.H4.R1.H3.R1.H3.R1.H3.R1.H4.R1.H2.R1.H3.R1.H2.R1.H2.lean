import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s21141 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113254932594716) (lf 155659) (lf 155659)) (node (lf 102266058326154) (lf 1022398488668962828) (lf 102266058326154) (lf 102266058326154)) (node (lf 614427) (lf 8560117993903508357140) (lf 614427) (lf 614427)) (lf 1729451534465302624)) (node (node (lf 43432789794827) (lf 1134993975837900830) (lf 43432789794827) (lf 43432789794827)) (node (lf 103916399648923) (lf 1022407286104293408) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510223393) (lf 84668301426714) (lf 6510223393) (lf 6510223393)) (lf 3522875)) (node (node (lf 10805780631) (lf 123151745204270) (lf 10805780631) (lf 10805780631)) (node (lf 118211393151171) (lf 127558583386200) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056431) (lf 999902477678215228) (lf 2056431) (lf 2056431)) (lf 3441023)) (node (node (lf 86441664369572064459407374) (lf 1144037459110920246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 131406606491791) (lf 5903651735997144842254) (lf 131406606491791) (lf 131406606491791)) (lf 8389566565) (lf 1135024762902249558))) (node (node (node (lf 565253) (lf 1026932871938015260) (lf 565253) (lf 565253)) (node (lf 12550824083) (lf 1022401787338113038) (lf 12550824083) (lf 12550824083)) (node (lf 6510338079) (lf 6789122477532624715798) (lf 6510338079) (lf 6510338079)) (lf 3326221)) (node (node (lf 1543675923) (lf 9298167906335885885470) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810925) (lf 1022420480512458788) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 7674692299359418548256) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 837756402512576650) (lf 1117005965339246638) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7047159881) (lf 8559955859918876213260) (lf 7047159881) (lf 7047159881)) (lf 1941709) (lf 136348502523932)) (node (node (lf 1318945) (lf 9298194943326812946490) (lf 1318945) (lf 1318945)) (node (lf 14027432137) (lf 6936804512115580141582) (lf 14027432137) (lf 14027432137)) (lf 8121147447) (lf 1144052852877934716))) (node (node (node (lf 335897) (lf 1035951066443415580) (lf 335897) (lf 335897)) (node (lf 103915996881045) (lf 846758100450377748) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025162911) (lf 8560117995003019984918) (lf 123710025162911) (lf 123710025162911)) (lf 3326231)) (node (node (lf 10182836931263069331460) (lf 102258474139692) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 69823216672799) (lf 1022420481854636088) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608413863) (lf 999889283538468900) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 18143888187405) (lf 1135006070465806388) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388872717) (lf 6936696424625011425292) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415) (lf 123154362794030)) (node (node (lf 11208532131) (lf 9372081008709192351820) (lf 11208532131) (lf 11208532131)) (node (lf 134154513055892) (lf 6936651393026784149524) (lf 134154513055892) (lf 134154513055892)) (lf 8120901689) (lf 112155286667292))) (node (node (node (lf 13624254603) (lf 1134993975837818910) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 1022439171270885398) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 720660608680460314) (lf 6510338129) (lf 6510338129)) (lf 3457327)) (node (node (lf 7895918115861830975622) (lf 1135030259721961516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13758931139) (lf 1130517868296405052) (lf 13758931139) (lf 13758931139)) (node (lf 15638241481) (lf 8560136028093227171896) (lf 15638241481) (lf 15638241481)) (lf 3391851)) (node (node (lf 34636831121431) (lf 918836583665713206) (lf 34636831121431) (lf 34636831121431)) (node (lf 1695823) (lf 999876089398935564) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 138547525812278)) (node (node (lf 88859811120682653817520134) (lf 9298276023513268551766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804653068439) (lf 720657308400746516) (lf 135804653068439) (lf 135804653068439)) (lf 1024061) (lf 126450682675228)))) (node (node (node (node (lf 1138823) (lf 136347495350300) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 1022407284762116108) (lf 34637770711055) (lf 34637770711055)) (node (lf 794653) (lf 81369766543380) (lf 794653) (lf 794653)) (lf 3260675)) (node (node (lf 81605370723245044522893318) (lf 9297996769550045495326) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1126003273486450842) (lf 1022420480244023328) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101313184) (lf 738678303980027936) (lf 15101313184) (lf 15101313184)) (lf 3195205)) (node (node (lf 12416458905) (lf 139646432886830) (lf 12416458905) (lf 12416458905)) (node (lf 8486466154191170060422) (lf 6936615359831718608908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 999913472794427454) (lf 1859755) (lf 1859755)) (lf 3244417)) (node (node (lf 88521357582479) (lf 1144052852273938486) (lf 88521357582479) (lf 88521357582479)) (node (lf 8781650092566125297806) (lf 693632413846421518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114405) (lf 1035951068658057312))) (node (node (node (lf 1613957) (lf 1144026463994478620) (lf 1613957) (lf 1613957)) (node (lf 33538930286629) (lf 1022418280012775438) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376054863) (lf 720658409657204758) (lf 6376054863) (lf 6376054863)) (lf 3326223)) (node (node (lf 10403094675) (lf 9298275992726942973982) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 124805576327204) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 936836688792502304) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 102264984453258) (lf 1026943867054456878) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027399365) (lf 675616915825278988) (lf 14027399365) (lf 14027399365)) (lf 1957999) (lf 138547525812252)) (node (node (lf 10625473221738958618640) (lf 8265069198701746569292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 712787) (lf 8560117990604973473806) (lf 712787) (lf 712787)) (lf 7986798679) (lf 927828389891653660))) (node (node (node (lf 1253511) (lf 1117018059967332380) (lf 1253511) (lf 1253511)) (node (lf 9002839869819446395028) (lf 1044959918052671508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202699579599) (lf 8191201127926667378710) (lf 140202699579599) (lf 140202699579599)) (lf 3211553)) (node (node (lf 810731505810817156) (lf 927843783054671916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548449) (lf 1022431476971077688) (lf 1548449) (lf 1548449)) (node (lf 9076870067985174806694) (lf 6936804525309719674918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 2214830093) (lf 9297996781644673400884) (lf 2214830093) (lf 2214830093)) (node (lf 114912724082829) (lf 8191075021639542636556) (lf 114912724082829) (lf 114912724082829)) (lf 1941713) (lf 139647037456430)) (node (node (lf 8338730055520019054755) (lf 9371909873022863589454) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 52232775721031) (lf 5903651739295679725588) (lf 52232775721031) (lf 52232775721031)) (lf 136905708437736) (lf 126450682658844))) (node (node (node (lf 11476885643) (lf 837756396002197534) (lf 11476885643) (lf 11476885643)) (node (lf 11511308765289616048152) (lf 1022407285701640218) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690018337) (lf 8191093043734633545754) (lf 53332690018337) (lf 53332690018337)) (lf 3473717)) (node (node (lf 1253401) (lf 1144040757645852716) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 999902478013808700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 8560181064089500958776) (lf 909387) (lf 909387)) (lf 3482023)) (node (node (lf 52231030448159) (lf 1116994970222805046) (lf 52231030448159) (lf 52231030448159)) (node (lf 52232104501263) (lf 5903624714399380570126) (lf 52232104501263) (lf 52232104501263)) (lf 2023603) (lf 1026922978682372154)) (node (node (lf 126455045701766) (lf 9298185957018279116896) (lf 126455045701766) (lf 126455045701766)) (node (lf 1108007568553951382) (lf 8560009907512451268628) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089087) (lf 98959670804508)))) (node (node (node (node (lf 1335435) (lf 963872580610506780) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1022420478901846028) (lf 1466419) (lf 1466419)) (node (lf 8389402701) (lf 5903651740395191353366) (lf 8389402701) (lf 8389402701)) (lf 3547567)) (node (node (lf 113260302033030) (lf 8265069173412979130398) (lf 113260302033030) (lf 113260302033030)) (node (lf 1548349) (lf 1022425977802244128) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 8560036935707285307424) (lf 827491) (lf 827491)) (lf 3162439)) (node (node (lf 32437673631771) (lf 1008908577555300398) (lf 32437673631771) (lf 32437673631771)) (node (lf 4899528773) (lf 5903624713299868942348) (lf 4899528773) (lf 4899528773)) (lf 9224444023323630321834) (lf 9060073500)) (node (node (lf 122606218076311) (lf 9150512904345811009594) (lf 122606218076311) (lf 122606218076311)) (node (lf 53331750412365) (lf 720654009865863182) (lf 53331750412365) (lf 53331750412365)) (lf 2072821) (lf 1135032459349426276))) (node (node (node (lf 581639) (lf 1135020364117164060) (lf 581639) (lf 581639)) (node (lf 93091568025198314593337380) (lf 124804099719182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989279) (lf 6936723451720333836310) (lf 6375989279) (lf 6375989279)) (lf 3277077)) (node (node (lf 12013723795) (lf 117653515911212) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 1022420480646676518) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 7674737335355692335136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178841)) (node (node (lf 33537319477275) (lf 1135032458745249838) (lf 33537319477275) (lf 33537319477275)) (node (lf 5302231115) (lf 6789095450437302304780) (lf 5302231115) (lf 5302231115)) (lf 8523735119) (lf 1134993976576671774)) (node (node (lf 10625756950164884619280) (lf 9150593979034708475980) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430134467) (lf 78071231660046) (lf 14430134467) (lf 14430134467)) (lf 16712130791) (lf 1035914782559158300))) (node (node (node (lf 109961364422788) (lf 1135033558256893980) (lf 109961364422788) (lf 109961364422788)) (node (lf 34638441930791) (lf 1022418280549646358) (lf 34638441930791) (lf 34638441930791)) (node (lf 1144037465621446862) (lf 1044917583901868054) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326241)) (node (node (lf 47832447049751) (lf 1144016568389681196) (lf 47832447049751) (lf 47832447049751)) (node (lf 13356277955) (lf 138001326260284) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 8560136018197622521894) (lf 66527500754985) (lf 66527500754985)) (lf 3457381)) (node (node (lf 4093878293) (lf 9298122882434240004148) (lf 4093878293) (lf 4093878293)) (node (lf 130306155323533) (lf 6936804511016068513804) (lf 130306155323533) (lf 130306155323533)) (lf 974899) (lf 1026919680147488820)) (node (node (lf 88255274414891845003001860) (lf 9298194954321929224270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103367511432038939215151174) (lf 693635710636474388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905708339384) (lf 98959536537628))) (node (node (node (lf 42333143932939) (lf 810734797969588254) (lf 42333143932939) (lf 42333143932939)) (node (lf 136351858458776) (lf 1022420479841370138) (lf 136351858458776) (lf 136351858458776)) (node (lf 794713) (lf 828746997992718362) (lf 794713) (lf 794713)) (lf 3211577)) (node (node (lf 5972893719) (lf 98959670804526) (lf 5972893719) (lf 5972893719)) (node (lf 98531217785703672605851654) (lf 1022431477910601798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 936852081955291196) (lf 614443) (lf 614443)) (lf 3252619)) (node (node (lf 34636696870927) (lf 1135019264605519926) (lf 34636696870927) (lf 34636696870927)) (node (lf 122609573945547) (lf 5903633721598635327502) (lf 122609573945547) (lf 122609573945547)) (lf 1859795) (lf 1008918475777507404)) (node (node (lf 3825541157) (lf 9298276029010826690656) (lf 3825541157) (lf 3825541157)) (node (lf 66526963769431) (lf 6936723450620822208532) (lf 66526963769431) (lf 66526963769431)) (lf 140204511772910) (lf 963869282075574300)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135009369000722460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550840499) (lf 124803965714444) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 693636811892932630) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 2214731789) (lf 9298122870339612098590) (lf 2214731789) (lf 2214731789)) (node (lf 33539064438813) (lf 1044959918857977888) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 828750298272432160) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 3959644179) (lf 1144016568389681198) (lf 3959644179) (lf 3959644179)) (node (lf 5973286981) (lf 666609714825691148) (lf 5973286981) (lf 5973286981)) (lf 8389500973) (lf 117656804573212)) (node (node (lf 999887088878043286) (lf 9150593969139103825978) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 123709085573325) (lf 738668408375377934) (lf 123709085573325) (lf 123709085573325)) (lf 2023543) (lf 1135033558995271782))) (node (node (node (lf 1630343) (lf 1117010363385823260) (lf 1630343) (lf 1630343)) (node (lf 103915996995749) (lf 1022439170734014478) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364418591) (lf 6936804516513626652694) (lf 69825364418591) (lf 69825364418591)) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 837768490630152236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705583) (lf 1022425978204897318) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 999887084515426336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293529)) (node (node (lf 1946378261) (lf 1144050653250650158) (lf 1946378261) (lf 1946378261)) (node (lf 13758980291) (lf 693631314334793740) (lf 13758980291) (lf 13758980291)) (lf 2089199) (lf 126452897726508)) (node (node (lf 15100813471) (lf 9371972922318135263308) (lf 15100813471) (lf 15100813471)) (node (lf 16376283332) (lf 5903633724897170210836) (lf 16376283332) (lf 16376283332)) (lf 16577781975) (lf 3087368220))) (node (node (node (lf 1812062219) (lf 1144052852273938460) (lf 1812062219) (lf 1812062219)) (node (lf 34638307581975) (lf 1022425977131155478) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918370892693662) (lf 6789122479731647971354) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162407)) (node (node (lf 118207768879251) (lf 1008923970718318636) (lf 118207768879251) (lf 118207768879251)) (node (lf 1613893) (lf 1022425979681292348) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 999890383050096678) (lf 136904835916005) (lf 136904835916005)) (lf 3506535)) (node (node (lf 18144022454287) (lf 9298194940028278063156) (lf 18144022454287) (lf 18144022454287)) (node (lf 8707800064226900869260) (lf 846753699920838668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669) (lf 113258757996598)) (node (node (lf 125356406513796) (lf 9298167937122211463254) (lf 125356406513796) (lf 125356406513796)) (node (lf 122609976631447) (lf 8559982885914686996500) (lf 122609976631447) (lf 122609976631447)) (lf 2056379) (lf 113254932529180))) (node (node (node (lf 9463480452) (lf 837756396002263070) (lf 9463480452) (lf 9463480452)) (node (lf 11584834534455804051482) (lf 1022431474957811738) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 794657) (lf 846761398247063578) (lf 794657) (lf 794657)) (lf 3391803)) (node (node (lf 3825475609) (lf 102258474139694) (lf 3825475609) (lf 3825475609)) (node (lf 118210990497987) (lf 124808529117264) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056429) (lf 891816086218522684) (lf 2056429) (lf 2056429)) (lf 3416479)) (node (node (lf 52228882882575) (lf 1008923970718318646) (lf 52228882882575) (lf 52228882882575)) (node (lf 122609573945487) (lf 675618013592076302) (lf 122609573945487) (lf 122609573945487)) (lf 2007157) (lf 1008919575289135182)) (node (node (lf 3959791659) (lf 9372063008604333998182) (lf 3959791659) (lf 3959791659)) (node (lf 12691900403601495359512) (lf 828743699457835028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523849849) (lf 1135006070465789980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117653515976732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 1022399588180606988) (lf 33538124849165) (lf 33538124849165)) (node (lf 1558297153620230170) (lf 846758097967349780) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 211114689265784)) (node (node (lf 43433863667727) (lf 1144001175226859550) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399583387) (lf 1022408385615937568) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025113761) (lf 999883785980330010) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 12416393367) (lf 126450682740782) (lf 12416393367) (lf 12416393367)) (node (lf 127008023109831) (lf 5460875833932270125068) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 1044938474623008828) (lf 1958091) (lf 1958091)) (lf 3473791)) (node (node (lf 88521357615255) (lf 1135033558256894006) (lf 88521357615255) (lf 88521357615255)) (node (lf 8781650092566125297862) (lf 6789095451536813932558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389566517) (lf 1144031962157006934))) (node (node (node (lf 1155205) (lf 1035940071326973980) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 1022405085873045518) (lf 1482805) (lf 1482805)) (node (lf 53332690001999) (lf 6936696430122569564182) (lf 53332690001999) (lf 53332690001999)) (lf 3162383)) (node (node (lf 1812111379) (lf 9371954882630858309662) (lf 1812111379) (lf 1812111379)) (node (lf 68723570810909) (lf 1022424878559035428) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 846764696781946912) (lf 57731139018789) (lf 57731139018789)) (lf 3211601)) (node (node (lf 86871821664394) (lf 1135020364117164078) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490512069) (lf 5903633720499123699724) (lf 13490512069) (lf 13490512069)) (lf 16980484325) (lf 138546786828293)) (node (node (lf 18144022470681) (lf 9298276008120105762874) (lf 18144022470681) (lf 18144022470681)) (node (lf 15101206733) (lf 828740400922951694) (lf 15101206733) (lf 15101206733)) (lf 8523800679) (lf 86864505847836))) (node (node (node (lf 598041) (lf 1117015860944044060) (lf 598041) (lf 598041)) (node (lf 6936804533563976614036) (lf 137998641905684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202833862863) (lf 846759197478977558) (lf 140202833862863) (lf 140202833862863)) (lf 3408159)) (node (node (lf 10268876947) (lf 117653515976748) (lf 10268876947) (lf 10268876947)) (node (lf 69823216607263) (lf 1130506872911527992) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394310) (lf 8191246171619522560036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139)) (node (node (lf 33537319477269) (lf 1144013269854765108) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436448781) (lf 720652910354235404) (lf 5436448781) (lf 5436448781)) (lf 1958121) (lf 125353251864622)) (node (node (lf 11476967587) (lf 8265105228598277226574) (lf 11476967587) (lf 11476967587)) (node (lf 16376168596) (lf 675621312126959636) (lf 16376168596) (lf 16376168596)) (lf 66527500640313) (lf 113254932512796))) (node (node (node (lf 10403045515) (lf 1144001175226777630) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136309) (lf 1044959918186889238) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 8191075029336124031002) (lf 794719) (lf 794719)) (lf 3522863)) (node (node (lf 963853893275631750) (lf 1144037459110920236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13758963909) (lf 103360737509436) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 936849882932035640) (lf 16712016073) (lf 16712016073)) (lf 3457387)) (node (node (lf 52229017165847) (lf 927843783054671926) (lf 52229017165847) (lf 52229017165847)) (node (lf 52232238784583) (lf 1044912086343729164) (lf 52232238784583) (lf 52232238784583)) (lf 2056439) (lf 139647037456438)) (node (node (lf 11208507526) (lf 9372062999808240975958) (lf 11208507526) (lf 11208507526)) (node (lf 135804116066455) (lf 7674566191972782178324) (lf 135804116066455) (lf 135804116066455)) (lf 139105000128748) (lf 136347495284764)))) (node (node (node (node (lf 1204359) (lf 138546787041308) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852390) (lf 1022408384273760268) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1024077) (lf 999880487445446676) (lf 1024077) (lf 1024077)) (lf 3416479)) (node (node (lf 86871016292486) (lf 9371783745845017919518) (lf 86871016292486) (lf 86871016292486)) (node (lf 1126003273486385306) (lf 1130506871300915232) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709957996704) (lf 738678305724858400) (lf 123709957996704) (lf 123709957996704)) (lf 3227973)) (node (node (lf 828750302635278484) (lf 918836583665713198) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486466157489772093574) (lf 639588117061419020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056395) (lf 122052099637310) (lf 2056395) (lf 2056395)) (lf 139647037456389)) (node (node (lf 122606352326807) (lf 8265060181606887161914) (lf 122606352326807) (lf 122606352326807)) (node (lf 8781650092566125265038) (lf 8191048001141289992206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2040053) (lf 1117015861950873696))) (node (node (node (lf 122887) (lf 963883575726948380) (lf 122887) (lf 122887)) (node (lf 33538930286613) (lf 846754801915494414) (lf 33538930286613) (lf 33538930286613)) (node (lf 8523604055) (lf 8191075027137100775446) (lf 8523604055) (lf 8523604055)) (lf 3178773)) (node (node (lf 12013707411) (lf 9372062969021915398174) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021045) (lf 1044959919126413348) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132933) (lf 87966836310048) (lf 130307766132933) (lf 130307766132933)) (lf 3424599)) (node (node (lf 837756402512576650) (lf 1035951066443415598) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15638012101) (lf 8191029985643268849676) (lf 15638012101) (lf 15638012101)) (lf 8523735143) (lf 139647037456412)) (node (node (lf 87046200935750735069642768) (lf 9298086866831360507980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1761491) (lf 846754799432466446) (lf 1761491) (lf 1761491)) (lf 7986798647) (lf 963857187447488540))) (node (node (node (lf 1646727) (lf 1135032458745249820) (lf 1646727) (lf 1646727)) (node (lf 9002857884217955877012) (lf 1022401787874983958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976598687) (lf 936831191234363414) (lf 122609976598687) (lf 122609976598687)) (lf 3244321)) (node (node (lf 1237015) (lf 1008908577555300396) (lf 1237015) (lf 1237015)) (node (lf 1515681) (lf 124806918504504) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 828753595062485030) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 4093911069) (lf 9371783757939645825076) (lf 4093911069) (lf 4093911069)) (node (lf 112713566560397) (lf 8560009903114404757516) (lf 112713566560397) (lf 112713566560397)) (lf 1908945) (lf 837768495797583924)) (node (node (lf 1351717) (lf 9298167932724164952142) (lf 1351717) (lf 1351717)) (node (lf 52232775720983) (lf 6125012668180596998164) (lf 52232775720983) (lf 52232775720983)) (lf 1121531563521933496) (lf 136347495268380))) (node (node (node (lf 13624369291) (lf 1008893184392413214) (lf 13624369291) (lf 13624369291)) (node (lf 12416622745) (lf 1022408385213284378) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 747682204699901978) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 1677910037) (lf 1135043453861691436) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 1022439173821022268) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 936849883469054008) (lf 909355) (lf 909355)) (lf 3391859)) (node (node (lf 17044242358287) (lf 1135009369000722486) (lf 17044242358287) (lf 17044242358287)) (node (lf 100949364644900102929465414) (lf 6789068429939049660430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056419) (lf 1035930177937129530)) (node (node (lf 2751782949) (lf 9371972933313251541088) (lf 2751782949) (lf 2751782949)) (node (lf 1108003719927611542) (lf 6125057704176870785044) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523604031) (lf 837768490630152220)))) (node (node (node (node (lf 1597579) (lf 1008908577555300380) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 124803965501452) (lf 3691421747) (lf 3691421747)) (node (lf 6510190621) (lf 6125012669280108625942) (lf 6510190621) (lf 6510190621)) (lf 3211529)) (node (node (lf 1140973581) (lf 9298086841542593069086) (lf 1140973581) (lf 1140973581)) (node (lf 33539064504365) (lf 1022431475360464928) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 6936804522011184791584) (lf 843875) (lf 843875)) (lf 3211591)) (node (node (lf 2080612379) (lf 1026922976333217838) (lf 2080612379) (lf 2080612379)) (node (lf 5436416071) (lf 6124985642184786214924) (lf 5436416071) (lf 5436416071)) (lf 8389501029) (lf 9060139036)) (node (node (lf 122606218076303) (lf 9298086856935755857978) (lf 122606218076303) (lf 122606218076303)) (node (lf 101553310987325458780586000) (lf 7674566188674247294990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16980549813) (lf 1135032459483644004))) (node (node (node (lf 1171591) (lf 1144027563506122780) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337364) (lf 1022425976594284558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523603999) (lf 747680005676646422) (lf 8523603999) (lf 8523603999)) (lf 3293461)) (node (node (lf 14161207443) (lf 138546786975788) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 1130506871703568422) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074085041039229092) (lf 891800693055733792) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211609)) (node (node (lf 2214830107) (lf 1144039658134208558) (lf 2214830107) (lf 2214830107)) (node (lf 630859) (lf 6936669403027247153164) (lf 630859) (lf 630859)) (lf 8523735087) (lf 98965106622508)) (node (node (lf 10625756950164750401552) (lf 9298167931624653324364) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14430134419) (lf 999877188910563342) (lf 14430134419) (lf 14430134419)) (lf 16712130775) (lf 1116979577059786780))) (node (node (node (lf 1138699) (lf 1144040757645852700) (lf 1138699) (lf 1138699)) (node (lf 34638441930775) (lf 846759199962005526) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008928926440472734) (lf 8191246163922941165590) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195173)) (node (node (lf 84022336846697872777953286) (lf 1135019264605519916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 882808887701962812) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 891803990382592038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408231)) (node (node (lf 4093878285) (lf 9150593965840568942644) (lf 4093878285) (lf 4093878285)) (node (lf 130305886822541) (lf 828739301411323916) (lf 130305886822541) (lf 130305886822541)) (lf 811059) (lf 1035926879402246196)) (node (node (lf 98967120789636) (lf 9298276019115222040654) (lf 98967120789636) (lf 98967120789636)) (node (lf 103367511432038939215151126) (lf 7674539170375017906196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905574121656) (lf 3624255516))) (node (node (node (lf 42334217805837) (lf 6862999530218191224862) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 1130506870898262042) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 828746999737548826) (lf 6510288929) (lf 6510288929)) (lf 3227961)) (node (node (lf 2214797333) (lf 1008905279020367918) (lf 2214797333) (lf 2214797333)) (node (lf 98531217821732469624815622) (lf 124807858028614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164704931299370) (lf 103359999098940) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3449251)) (node (node (lf 52228882915343) (lf 1144026463994478646) (lf 52228882915343) (lf 52228882915343)) (node (lf 122609573945543) (lf 6124994650483552600078) (lf 122609573945543) (lf 122609573945543)) (lf 1859763) (lf 1135019265344110668)) (node (node (lf 7046766629) (lf 9372063005305799114848) (lf 7046766629) (lf 7046766629)) (node (lf 12691900407449987498056) (lf 747678906165018644) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140204511772894) (lf 1008905279020367900)))) (node (node (node (node (lf 106501) (lf 1144016568389681180) (lf 106501) (lf 106501)) (node (lf 12148170915) (lf 1022439170599796748) (lf 12148170915) (lf 12148170915)) (node (lf 6510338135) (lf 8191048005539336503318) (lf 6510338135) (lf 6510338135)) (lf 3178765)) (node (node (lf 5435957261) (lf 9371909846634584522782) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860077) (lf 1022408385884373028) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 8191183119025716002848) (lf 1892579) (lf 1892579)) (lf 3440975)) (node (node (lf 3959644171) (lf 1008918473160097838) (lf 3959644171) (lf 3959644171)) (node (lf 7047028805) (lf 7674512144379207122956) (lf 7047028805) (lf 7047028805)) (lf 7315497005) (lf 123154362794012)) (node (node (lf 999887088878043278) (lf 9298167921729048674362) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 14027448525) (lf 8191093037137563779086) (lf 14027448525) (lf 14027448525)) (lf 8523817079) (lf 1144040758115811430))) (node (node (node (lf 204817) (lf 1135024762163740700) (lf 204817) (lf 204817)) (node (lf 99517816152213) (lf 1044959917650018318) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364353055) (lf 828744798969462806) (lf 69825364353055) (lf 69825364353055)) (lf 3227927)) (node (node (lf 10182728842672787832836) (lf 1008905279020367916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 69823216705567) (lf 124805710544934) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 747687702258040868) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681)) (node (node (lf 33537051025421) (lf 1144052852273938478) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758980235) (lf 8559982881516640485388) (lf 13758980235) (lf 13758980235)) (lf 1958095) (lf 138547525812268)) (node (node (lf 15100813465) (lf 9371981929517390020684) (lf 15100813465) (lf 15100813465)) (node (lf 14094467220) (lf 6051207677487115059220) (lf 14094467220) (lf 14094467220)) (lf 2039929) (lf 98959536521244))) (node (node (node (lf 9597722763) (lf 810734797835304990) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 1022431474689376278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1144036915261587614) (lf 6936696432321592819738) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3440941)) (node (node (lf 118208171548823) (lf 1035945568885194796) (lf 118208171548823) (lf 118208171548823)) (node (lf 11953940559313576148996) (lf 1130512370738184252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 1044926379994890278) (lf 16712016103) (lf 16712016103)) (lf 3178857)) (node (node (lf 34636831121435) (lf 9298276004821570879540) (lf 34636831121435) (lf 34636831121435)) (node (lf 1062963875027697804) (lf 846753701665669132) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056437) (lf 117656804573238)) (node (node (lf 1368103) (lf 9371954913417183887446) (lf 1368103) (lf 1368103)) (node (lf 118211661586583) (lf 6125039689778361270292) (lf 118211661586583) (lf 118211661586583)) (lf 2072701) (lf 117653515911196))) (node (node (node (lf 112159649513604) (lf 1008893184392478750) (lf 112159649513604) (lf 112159649513604)) (node (lf 11584834534455803985946) (lf 124804905238554) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510288977) (lf 8191201130125690634266) (lf 6510288977) (lf 6510288977)) (lf 3440955)) (node (node (lf 5972959257) (lf 112155286749230) (lf 5972959257) (lf 5972959257)) (node (lf 118211393167559) (lf 1022439175163199568) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 8191246184813662093372) (lf 1941707) (lf 1941707)) (lf 3359103)) (node (node (lf 52231030431767) (lf 1135024762163740726) (lf 52231030431767) (lf 52231030431767)) (node (lf 122609439695047) (lf 7674521152677973508110) (lf 122609439695047) (lf 122609439695047)) (lf 8389599349) (lf 1135020364855738446)) (node (node (lf 3959808043) (lf 9372081023002843512934) (lf 3959808043) (lf 3959808043)) (node (lf 103972048137830297584074776) (lf 7674674278363839266836) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523849825) (lf 1144013269854748700))))) (node (node (node (node (node (lf 1138821) (lf 123151745204252) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059428) (lf 1022401787203895308) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 794701) (lf 846758099712180244) (lf 794701) (lf 794701)) (lf 3162371)) (node (node (lf 81605370651179753903570950) (lf 8264979101420431556638) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 102816351084699) (lf 1022418281220735008) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101313232) (lf 1044919782925123610) (lf 15101313232) (lf 15101313232)) (lf 3547567)) (node (node (lf 10805780629) (lf 136347495350318) (lf 10805780629) (lf 10805780629)) (node (lf 7896134315035445444742) (lf 5903597691702104670220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 999907975236206654) (lf 1958059) (lf 1958059)) (lf 3506559)) (node (node (lf 88521357615247) (lf 1135043453861691446) (lf 88521357615247) (lf 88521357615247)) (node (lf 8191291231262545068174) (lf 693632412101591054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852564533) (lf 1026943869269082208))) (node (node (node (lf 1220741) (lf 1117004865827602460) (lf 1220741) (lf 1220741)) (node (lf 33538661834789) (lf 1022407284896333838) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332690001951) (lf 720658407912374294) (lf 53332690001951) (lf 53332690001951)) (lf 3211535)) (node (node (lf 1812127763) (lf 9371972897029367824414) (lf 1812127763) (lf 1812127763)) (node (lf 68723570745373) (lf 1022425978070679588) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 8191201133424225517600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369)) (node (node (lf 102265185853586) (lf 1008923970718318638) (lf 102265185853586) (lf 102265185853586)) (node (lf 14027399367) (lf 6124994649384040972300) (lf 14027399367) (lf 14027399367)) (lf 15906676941) (lf 138547391594524)) (node (node (lf 18144022470673) (lf 9372062984415078187066) (lf 18144022470673) (lf 18144022470673)) (node (lf 15101206729) (lf 7305739393590442262542) (lf 15101206729) (lf 15101206729)) (lf 8523800663) (lf 86865042718748))) (node (node (node (lf 598057) (lf 1135030259721961500) (lf 598057) (lf 598057)) (node (lf 9002857885867424759972) (lf 1022425976996937748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025097375) (lf 7305757412386998288406) (lf 123710025097375) (lf 123710025097375)) (lf 3490079)) (node (node (lf 12147925139) (lf 138546787041324) (lf 12147925139) (lf 12147925139)) (node (lf 1548473) (lf 124806918291512) (lf 1548473) (lf 1548473)) (node (lf 9076870068535266394278) (lf 8191291207615796346916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291)) (node (node (lf 2214830101) (lf 8264979113515059462196) (lf 2214830101) (lf 2214830101)) (node (lf 5167947789) (lf 7674566187574735667212) (lf 5167947789) (lf 5167947789)) (lf 1958097) (lf 125353386082350)) (node (node (lf 12013838499) (lf 8486466157483194499150) (lf 12013838499) (lf 12013838499)) (node (lf 1761367) (lf 7674521155976508391444) (lf 1761367) (lf 1761367)) (lf 136905775456441) (lf 117653515894812))) (node (node (node (lf 11476787339) (lf 810734797835321374) (lf 11476787339) (lf 11476787339)) (node (lf 11511025036863824265240) (lf 1022405086678351898) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 8560009910810986151962) (lf 53332690018385) (lf 53332690018385)) (lf 3375413)) (node (node (lf 963857191877664902) (lf 1144039658134208556) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 15369576645) (lf 124807186939964) (lf 15369576645) (lf 15369576645)) (node (lf 1117020816129425608) (lf 101160975843384) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539307)) (node (node (lf 34636831121423) (lf 963872580610506806) (lf 34636831121423) (lf 34636831121423)) (node (lf 44535523106831) (lf 936825694213242892) (lf 44535523106831) (lf 44535523106831)) (lf 2023651) (lf 963872583899070522)) (node (node (lf 126455045701766) (lf 9372081014206750490710) (lf 126455045701766) (lf 126455045701766)) (node (lf 1108007568553951430) (lf 720657310145576980) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1139548161054703804) (lf 138546786975772)))) (node (node (node (node (lf 1335431) (lf 139646432886812) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 1022418279878557708) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630813) (lf 936830092259754004) (lf 630813) (lf 630813)) (lf 3482023)) (node (node (lf 927828394254614662) (lf 8265060166213724373022) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9224218816401005428890) (lf 124805307678752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709957996704) (lf 6789149504627947126816) (lf 123709957996704) (lf 123709957996704)) (lf 3293509)) (node (node (lf 1269787) (lf 927843783054671918) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 7674485122781442850828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 127550328864830) (lf 2056363) (lf 2056363)) (lf 86870478536732)) (node (node (lf 122606352326799) (lf 9298077849736501100602) (lf 122606352326799) (lf 122606352326799)) (node (lf 8781650092016033906830) (lf 6789122473134578204686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114357) (lf 1135030260460388448))) (node (node (node (lf 188423) (lf 1008919572671741980) (lf 188423) (lf 188423)) (node (lf 31339638464533) (lf 1022420479036063758) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376054815) (lf 6936714444521079078934) (lf 6376054815) (lf 6376054815)) (lf 3195157)) (node (node (lf 14161191059) (lf 9372080983420424912926) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 1022418281623388198) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 999887084515213344) (lf 134705812644005) (lf 134705812644005)) (lf 3473751)) (node (node (lf 18143888236565) (lf 1135030259721961518) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638077641) (lf 5903651734897633214476) (lf 15638077641) (lf 15638077641)) (lf 7449927759) (lf 927828393717252126)) (node (node (lf 10625756950164884652056) (lf 8265105227498765598796) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1728707) (lf 8191201123528620867598) (lf 1728707) (lf 1728707)) (lf 7986667575) (lf 1008893184392282140))) (node (node (node (lf 1253509) (lf 1144039658134208540) (lf 1253509) (lf 1253509)) (node (lf 9002857885867424645268) (lf 1022405086409916438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202699579551) (lf 82469278171158) (lf 140202699579551) (lf 140202699579551)) (lf 3277089)) (node (node (lf 47830836371475) (lf 1116994970222805036) (lf 47830836371475) (lf 47830836371475)) (node (lf 12617973920) (lf 1044959920468590648) (lf 12617973920) (lf 12617973920)) (node (lf 66527500755045) (lf 7674674288259443916838) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 33537050976269) (lf 9150503893848021368884) (lf 33537050976269) (lf 33537050976269)) (node (lf 130306155323589) (lf 747674508118507532) (lf 130306155323589) (lf 130306155323589)) (lf 130857723298000) (lf 1008905281637974068)) (node (node (lf 55528894341157) (lf 9371954909019137376334) (lf 55528894341157) (lf 55528894341157)) (node (lf 48934106488855) (lf 6789095454835348815892) (lf 48934106488855) (lf 48934106488855)) (lf 136905708437688) (lf 138546786959388))) (node (node (node (lf 7453250302387237781643) (lf 1134993975837835294) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622837) (lf 1022418280818081818) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 747682206444732442) (lf 6510338081) (lf 6510338081)) (lf 3424567)) (node (node (lf 2214797335) (lf 1144050653250650156) (lf 2214797335) (lf 2214797335)) (node (lf 56630687948871) (lf 1044938474623098940) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 882808885621538876) (lf 811083) (lf 811083)) (lf 3424627)) (node (node (lf 34636696870935) (lf 1144016568389681206) (lf 34636696870935) (lf 34636696870935)) (node (lf 100949364644899552838074382) (lf 666610814337318926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056403) (lf 1135009369739460666)) (node (node (lf 3825541159) (lf 9298194964217533874272) (lf 3825541159) (lf 3825541159)) (node (lf 1108007568553853078) (lf 738671706910261268) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093884494345342271550) (lf 918833285130780700)))) (node (node (node (node (lf 1335443) (lf 1035930175722176540) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 1022425976460066828) (lf 3959857203) (lf 3959857203)) (node (lf 8389402653) (lf 693636810148102166) (lf 8389402653) (lf 8389402653)) (lf 3227913)) (node (node (lf 2214731791) (lf 9371873817837565493278) (lf 2214731791) (lf 2214731791)) (node (lf 33539064504349) (lf 124805307891744) (lf 33539064504349) (lf 33539064504349)) (node (lf 811075) (lf 828750296527601696) (lf 811075) (lf 811075)) (lf 3227975)) (node (node (lf 3959660571) (lf 1116994970222805038) (lf 3959660571) (lf 3959660571)) (node (lf 5973286983) (lf 6789068428839538032652) (lf 5973286983) (lf 5973286983)) (lf 7315693613) (lf 112159246352412)) (node (node (lf 122606218043535) (lf 8265105217603160948794) (lf 122606218043535) (lf 122606218043535)) (node (lf 12396644407632502259728) (lf 720654011610693646) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007269) (lf 1144039658604183652))) (node (node (node (lf 1237127) (lf 1008923970718318620) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593222676) (lf 1022431474152505358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 69825364418639) (lf 7674593214670058078230) (lf 69825364418639) (lf 69825364418639)) (lf 3326229)) (node (node (lf 14161240211) (lf 139646432821292) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 124805710331942) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 936836689329520672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227993)) (node (node (lf 15944730714125) (lf 1144040757645852718) (lf 15944730714125) (lf 15944730714125)) (node (lf 647243) (lf 693631312589963276) (lf 647243) (lf 647243)) (lf 7449731119) (lf 102263641554988)) (node (node (lf 10805829785) (lf 9371954907919625748556) (lf 10805829785) (lf 10805829785)) (node (lf 14161584277) (lf 8191246159524894654478) (lf 14161584277) (lf 14161584277)) (lf 17114783975) (lf 1134993975837704220))) (node (node (node (lf 1006739467) (lf 1135043453861691420) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 1130506870629826582) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144037465621446814) (lf 999881586957287446) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3260709)) (node (node (lf 84023517438318590189256710) (lf 963883575726948396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624729795) (lf 1022424880169648188) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757367775272) (lf 936839987327385638) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424615)) (node (node (lf 1302559) (lf 9298167918430513791028) (lf 1302559) (lf 1302559)) (node (lf 1062963875027697860) (lf 828739303156154380) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 679987) (lf 1144013270325116980)) (node (node (lf 125355399856260) (lf 9372081009808703979598) (lf 125355399856260) (lf 125355399856260)) (node (lf 103367511432038389123694614) (lf 693635712381304852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072827) (lf 102258474074140))) (node (node (node (lf 80999653353768227677749252) (lf 9297969747952281223198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638710399003) (lf 137999044558874) (lf 34638710399003) (lf 34638710399003)) (node (lf 794705) (lf 8560117997202043240474) (lf 794705) (lf 794705)) (lf 3277113)) (node (node (lf 3825410069) (lf 1135006070465789998) (lf 3825410069) (lf 3825410069)) (node (lf 98531217821735768226848774) (lf 1022439174492110918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 999902477678002236) (lf 1958125) (lf 1958125)) (lf 3187075)) (node (node (lf 52231030431771) (lf 1117005965339246646) (lf 52231030431771) (lf 52231030431771)) (node (lf 131405666967751) (lf 6789077437138304417806) (lf 131405666967751) (lf 131405666967751)) (lf 1728691) (lf 1144026464598868044)) (node (node (lf 7046897705) (lf 9372081019704308629600) (lf 7046897705) (lf 7046897705)) (node (lf 12691792317210438467608) (lf 8191102047635353419796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204511707358) (lf 1035926877187244060)))) (node (node (node (node (lf 172037) (lf 963882476215304220) (lf 172037) (lf 172037)) (node (lf 12148170899) (lf 1044959917515800588) (lf 12148170899) (lf 12148170899)) (node (lf 6510338127) (lf 8559982887014198624278) (lf 6510338127) (lf 6510338127)) (lf 3195149)) (node (node (lf 5436088337) (lf 8486511167091189219358) (lf 5436088337) (lf 5436088337)) (node (lf 68723570860061) (lf 1022418281489170468) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 8560118000500578123808) (lf 1859779) (lf 1859779)) (lf 3457359)) (node (node (lf 102815008776339) (lf 1135019264605519918) (lf 102815008776339) (lf 102815008776339)) (node (lf 5973352521) (lf 666609716570521612) (lf 5973352521) (lf 5973352521)) (lf 1941733) (lf 125353386082332)) (node (node (lf 999887088878010510) (lf 9371954898024021098554) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027448521) (lf 6936723447322287325198) (lf 14027448521) (lf 14027448521)) (lf 8121147495) (lf 1144040758250029158))) (node (node (node (lf 335889) (lf 1144031961552699420) (lf 335889) (lf 335889)) (node (lf 103916265447573) (lf 720657310883774484) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025162959) (lf 7674674279463350894614) (lf 123710025162959) (lf 123710025162959)) (lf 3277079)) (node (node (lf 10182836929063844724740) (lf 1135006070465789996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307647519) (lf 1044959919260631078) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563297027211302) (lf 828752495550857252) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391835)) (node (node (lf 1946378253) (lf 837768490630168628) (lf 1946378253) (lf 1946378253)) (node (lf 927853687049044106) (lf 6125039685380314759180) (lf 927853687049044106) (lf 927853687049044106)) (lf 17114718439) (lf 102263641554990)) (node (node (lf 123156108132504) (lf 9298276018015710412876) (lf 123156108132504) (lf 123156108132504)) (node (lf 16376283284) (lf 6124994653782087483412) (lf 16376283284) (lf 16376283284)) (lf 8121032793) (lf 3624239132))) (node (node (node (lf 10403029131) (lf 837756396002181150) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 124804636803094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 720660606935629850) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 118208171532435) (lf 1135024762163740716) (lf 118208171532435) (lf 118208171532435)) (node (lf 11953940561512800755716) (lf 936852083230507068) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257865) (lf 846777889176649784) (lf 15638257865) (lf 15638257865)) (lf 3260777)) (node (node (lf 52229017165851) (lf 9372062981116543303732) (lf 52229017165851) (lf 52229017165851)) (node (lf 1062962225558880396) (lf 8191201122429109239820) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007267) (lf 123154362794038)) (node (node (lf 56628540153895) (lf 9150621006130030886998) (lf 56628540153895) (lf 56628540153895)) (node (lf 135804653068487) (lf 6789122476433113088020) (lf 135804653068487) (lf 135804653068487)) (lf 1024117) (lf 123151745138716))) (node (node (node (lf 13691363460) (lf 1026907583170396190) (lf 13691363460) (lf 13691363460)) (node (lf 11584825526706189451290) (lf 1022439171539320858) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287299617) (lf 891797393312825370) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 5973155865) (lf 113254932594734) (lf 5973155865) (lf 5973155865)) (node (lf 127007486189767) (lf 1044959922079203408) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941675) (lf 936852082492309564) (lf 1941675) (lf 1941675)) (lf 3383707)) (node (node (lf 52231030431759) (lf 1026943867054456886) (lf 52231030431759) (lf 52231030431759)) (node (lf 113813078204559) (lf 675618015336906766) (lf 113813078204559) (lf 113813078204559)) (lf 8121131109) (lf 1144027564110495822)) (node (node (lf 12550758563) (lf 138001326563388) (lf 12550758563) (lf 12550758563)) (node (lf 12691900407449987383320) (lf 828743701202665492) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8523817057) (lf 102258474139676))))) (node (node (node (node (node (lf 1204357) (lf 126450682740764) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059404) (lf 1022405085738827788) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1024097) (lf 8191201126827155750932) (lf 1024097) (lf 1024097)) (lf 3195139)) (node (node (lf 81605370723237347941498886) (lf 9150422816960100646942) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1126003273486450858) (lf 846764697520144416) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709957996704) (lf 936833390794637338) (lf 123709957996704) (lf 123709957996704)) (lf 3178821)) (node (node (lf 12416393365) (lf 138546787041326) (lf 12416393365) (lf 12416393365)) (node (lf 8486430125394151096454) (lf 6124958620587021942796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 114355115524158) (lf 1859787) (lf 1859787)) (lf 3539327)) (node (node (lf 122606352326811) (lf 1144050653250650166) (lf 122606352326811) (lf 122606352326811)) (node (lf 8781587041621250719886) (lf 7674539167076483022862) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980582645) (lf 1026943869403299936))) (node (node (node (lf 1351813) (lf 1135019264605519900) (lf 1351813) (lf 1351813)) (node (lf 29140480991253) (lf 1022408384407977998) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701855) (lf 7674566193072293806102) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 10134659219) (lf 9298194927933650157598) (lf 10134659219) (lf 10134659219)) (node (lf 12685107381) (lf 1022431475628900388) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 8560136014899087638560) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260753)) (node (node (lf 102265185853578) (lf 1135024762163740718) (lf 102265185853578) (lf 102265185853578)) (node (lf 15638012103) (lf 675616914080448524) (lf 15638012103) (lf 15638012103)) (lf 16980484301) (lf 138546786828295)) (node (node (lf 53328528793629) (lf 9372080998813587701818) (lf 53328528793629) (lf 53328528793629)) (node (lf 1008921229322191048) (lf 8191183109130111352846) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523800631) (lf 918821190502694940))) (node (node (node (lf 79791760605869320014184452) (lf 1144037459110920220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424759956) (lf 124804502585364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862815) (lf 846759199223808022) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 12147957909) (lf 139646432886828) (lf 12147957909) (lf 12147957909)) (node (lf 12685090977) (lf 1022425979412856888) (lf 12685090977) (lf 12685090977)) (node (lf 8781695141208057757862) (lf 999889283538681892) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 33537319477261) (lf 9150422829054728552500) (lf 33537319477261) (lf 33537319477261)) (node (lf 114912724082885) (lf 720652912099065868) (lf 114912724082885) (lf 114912724082885)) (lf 1941737) (lf 138547525812270)) (node (node (lf 11476983971) (lf 9298122896727891165262) (lf 11476983971) (lf 11476983971)) (node (lf 48934106587159) (lf 675621313871790100) (lf 48934106587159) (lf 48934106587159)) (lf 136905641238713) (lf 123151745122332))) (node (node (node (lf 13624270987) (lf 86865042849822) (lf 13624270987) (lf 13624270987)) (node (lf 11511308765289750265880) (lf 1130491477735243802) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338137) (lf 738675005445144602) (lf 6510338137) (lf 6510338137)) (lf 3424565)) (node (node (lf 963857191810515078) (lf 1135033558256893996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369609413) (lf 138001326473276) (lf 15369609413) (lf 15369609413)) (node (lf 909411) (lf 1044936275599540280) (lf 909411) (lf 909411)) (lf 3285391)) (node (node (lf 52229017165839) (lf 1008908577555300406) (lf 52229017165839) (lf 52229017165839)) (node (lf 52232238784527) (lf 5534689832924518449166) (lf 52232238784527) (lf 52232238784527)) (lf 2023635) (lf 1026922978548154426)) (node (node (lf 15436406918) (lf 8486529217773582450784) (lf 15436406918) (lf 15436406918)) (node (lf 999917328870719638) (lf 8191075026037589147668) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105000128700) (lf 139646432821276)))) (node (node (node (node (lf 1204363) (lf 927843783054671900) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 846753702403866636) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1024029) (lf 1044916484390453268) (lf 1024029) (lf 1024029)) (lf 3514795)) (node (node (lf 113259295359110) (lf 9298077834343338311710) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126002723126591642) (lf 137999447212064) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101198496) (lf 747685503234785312) (lf 15101198496) (lf 15101198496)) (lf 3342661)) (node (node (lf 17044376608787) (lf 963872580610506798) (lf 17044376608787) (lf 17044376608787)) (node (lf 1646665) (lf 5682263784414951669772) (lf 1646665) (lf 1646665)) (lf 1663147) (lf 8925855772)) (node (node (lf 87421577519247) (lf 8265069188806141919290) (lf 87421577519247) (lf 87421577519247)) (node (lf 1712209) (lf 6936696425724523053070) (lf 1712209) (lf 1712209)) (lf 16980549861) (lf 1144037459715145824))) (node (node (node (lf 319495) (lf 1117005965339246620) (lf 319495) (lf 319495)) (node (lf 33538661720085) (lf 1130506870092955662) (lf 33538661720085) (lf 33538661720085)) (node (lf 8523604047) (lf 738672806421889046) (lf 8523604047) (lf 8523604047)) (lf 3227925)) (node (node (lf 10403111059) (lf 98959536537644) (lf 10403111059) (lf 10403111059)) (node (lf 138551150198964) (lf 846767996055027750) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 1044923081460006944) (lf 128108474179749) (lf 128108474179749)) (lf 3490135)) (node (node (lf 18143888236557) (lf 1144037459110920238) (lf 18143888236557) (lf 18143888236557)) (node (lf 1044949476249747652) (lf 6125012663782550487052) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449927727) (lf 1008893187010068510)) (node (node (lf 10625756950164884652048) (lf 9298122895628379537484) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1728659) (lf 936826793187852302) (lf 1728659) (lf 1728659)) (lf 17114800375) (lf 1026907583170199580))) (node (node (node (lf 1646745) (lf 1117019159478976540) (lf 1646745) (lf 1646745)) (node (lf 31339772796967) (lf 1022408384944848918) (lf 31339772796967) (lf 31339772796967)) (node (lf 140202699514015) (lf 999881586957074454) (lf 140202699514015) (lf 140202699514015)) (lf 3293473)) (node (node (lf 47832446984211) (lf 1135009369000722476) (lf 47832446984211) (lf 47832446984211)) (node (lf 4765294659) (lf 103360737296444) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 846767993571999782) (lf 57731273498665) (lf 57731273498665)) (lf 3424613)) (node (node (lf 1946329101) (lf 9298086853637220974644) (lf 1946329101) (lf 1946329101)) (node (lf 114912724033677) (lf 747674509863337996) (lf 114912724033677) (lf 114912724033677)) (lf 974931) (lf 1026919680013271092)) (node (node (lf 88253503491431971867082756) (lf 9150621001731984375886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232641372183) (lf 6936669407425293664276) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933496) (lf 139646432804892))) (node (node (node (lf 15944059559947) (lf 1144001175226794014) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622809) (lf 846761398985261082) (lf 16711622809) (lf 16711622809)) (node (lf 6510288977) (lf 6936804518712649908250) (lf 6510288977) (lf 6510288977)) (lf 3473719)) (node (node (lf 3825410071) (lf 1144052852273938476) (lf 3825410071) (lf 3825410071)) (node (lf 98530627489893313900199942) (lf 15234433086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 891816085010497596) (lf 811051) (lf 811051)) (lf 3506547)) (node (node (lf 52228882915351) (lf 1117004865827602486) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912858300615) (lf 5682272792713718054926) (lf 114912858300615) (lf 114912858300615)) (lf 2056371) (lf 1144016568994218042)) (node (node (lf 7046766631) (lf 9371981940512506298464) (lf 7046766631) (lf 7046766631)) (node (lf 9076798001593970114710) (lf 6789149498030877360148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1148555360443678942) (lf 927840484519739420)))) (node (node (node (node (lf 1597587) (lf 1116994970222805020) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 1022431474018287628) (lf 3959873587) (lf 3959873587)) (node (lf 8389238813) (lf 7674539171474529533974) (lf 8389238813) (lf 8389238813)) (lf 3260681)) (node (node (lf 5435957263) (lf 8265105202209998159902) (lf 5435957263) (lf 5435957263)) (node (lf 68723570860085) (lf 1022439171941974048) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 7674674284960909033504) (lf 811043) (lf 811043)) (lf 3260743)) (node (node (lf 3959676955) (lf 1135009369000722478) (lf 3959676955) (lf 3959676955)) (node (lf 7047028807) (lf 6936642381429482881036) (lf 7047028807) (lf 7047028807)) (lf 8389501005) (lf 113258757996572)) (node (node (lf 720663361889681550) (lf 9298122885732774887482) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12396644407632368042000) (lf 8191075022739054264334) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007221) (lf 1144039658738401380))) (node (node (node (lf 1368199) (lf 1035945568885194780) (lf 1368199) (lf 1368199)) (node (lf 101716973740181) (lf 124804099932174) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641437727) (lf 8191102048734865047574) (lf 52232641437727) (lf 52232641437727)) (lf 3162391)) (node (node (lf 1220629) (lf 98959670804524) (lf 1220629) (lf 1220629)) (node (lf 34638576082975) (lf 137999849865254) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 8191291205416773091360) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 33537051025429) (lf 1135043453861691438) (lf 33537051025429) (lf 33537051025429)) (node (lf 13893214411) (lf 7674539165976971395084) (lf 13893214411) (lf 13893214411)) (lf 1958119) (lf 123154362794028)) (node (node (lf 123705863954585) (lf 9298185946023162839116) (lf 123705863954585) (lf 123705863954585)) (node (lf 16443285653) (lf 999877188910776334) (lf 16443285653) (lf 16443285653)) (lf 17114783959) (lf 1144001175226662940))) (node (node (node (lf 1812045835) (lf 1144050653250650140) (lf 1812045835) (lf 1812045835)) (node (lf 30239992635415) (lf 82470016368662) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144037465621381278) (lf 6125039693076896153626) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309861)) (node (node (lf 84023517546408279848181766) (lf 1135020364117164076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8338874188302428700867) (lf 891816086956720188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 91265371193382) (lf 15638257893) (lf 15638257893)) (lf 3457383)) (node (node (lf 18144022454295) (lf 9371954894725486215220) (lf 18144022454295) (lf 18144022454295)) (node (lf 936861435992506508) (lf 8560117989505461846028) (lf 936861435992506508) (lf 936861435992506508)) (lf 13651122103079349665842) (lf 102263641554998)) (node (node (lf 1026919682161262724) (lf 8486511197877514797142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 122609976631495) (lf 8191048004439824875540) (lf 122609976631495) (lf 122609976631495)) (lf 2089211) (lf 112155286683676))) (node (node (node (lf 81000833945388945089052676) (lf 9371756724247253647390) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584834534455804051498) (lf 1022425977399590938) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510223393) (lf 846761396502233114) (lf 6510223393) (lf 6510223393)) (lf 3309881)) (node (node (lf 5972893717) (lf 1144013269854748718) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821735768159698950) (lf 1044959921408114758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941731) (lf 1044938474622795836) (lf 1941731) (lf 1941731)) (lf 3219847)) (node (node (lf 34636696838159) (lf 1135020364117164086) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912858267791) (lf 6936651389728249266190) (lf 114912858267791) (lf 114912858267791)) (lf 9224480056518695862450) (lf 963883579015348302)) (node (node (lf 3154485291) (lf 9298276032309361573990) (lf 3154485291) (lf 3154485291)) (node (lf 12691900407449987498008) (lf 6936804515414115024916) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1148555360443678942) (lf 1116991671687872540)))) (node (node (node (node (lf 303109) (lf 1008918473160097820) (lf 303109) (lf 303109)) (node (lf 12550824099) (lf 1022399588314824718) (lf 12550824099) (lf 12550824099)) (node (lf 8523620447) (lf 6125039690877872898070) (lf 8523620447) (lf 8523620447)) (lf 3244301)) (node (node (lf 1204243) (lf 9150593953745941037086) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 846766896543399972) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859747) (lf 846764695037116448) (lf 1859747) (lf 1859747)) (lf 3490127)) (node (node (lf 102815008776331) (lf 1008919572671741998) (lf 102815008776331) (lf 102815008776331)) (node (lf 7047094345) (lf 8191020978444014092300) (lf 7047094345) (lf 7047094345)) (lf 2072813) (lf 126452897726492)) (node (node (lf 999886538786652302) (lf 9371972912422530613306) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15101206735) (lf 747675607630135310) (lf 15101206735) (lf 15101206735)) (lf 8121147479) (lf 1135043454599921784))) (node (node (node (lf 598033) (lf 1026943867054456860) (lf 598033) (lf 598033)) (node (lf 101716973625493) (lf 1022408384810631188) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862871) (lf 8191183113528157863958) (lf 140202833862871) (lf 140202833862871)) (lf 3293463)) (node (node (lf 10182836931262867980292) (lf 1144013269854748716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216672815) (lf 846777891659677752) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 846766894060372004) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 4093878299) (lf 1008905279020384308) (lf 4093878299) (lf 4093878299)) (node (lf 1679437) (lf 6789122472035066576908) (lf 1679437) (lf 1679437)) (lf 16040911055) (lf 117656804573230)) (node (node (lf 2617548835) (lf 9372062994310682837068) (lf 2617548835) (lf 2617548835)) (node (lf 134154513055892) (lf 6789077440436839301140) (lf 134154513055892) (lf 134154513055892)) (lf 8121032761) (lf 102258474057756))) (node (node (node (lf 11476770955) (lf 963857187447603230) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 999881587292880918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338137) (lf 7674566195271317061658) (lf 6510338137) (lf 6510338137)) (lf 3408175)) (node (node (lf 711652314142883974) (lf 1117015860944044076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 112713432342723) (lf 1022431477239513148) (lf 112713432342723) (lf 112713432342723)) (node (lf 16712016101) (lf 846777890921480248) (lf 16712016101) (lf 16712016101)) (lf 3309929)) (node (node (lf 18144022421519) (lf 9372080995515052818484) (lf 18144022421519) (lf 18144022421519)) (node (lf 1062963875027648652) (lf 8560136003903971360780) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007251) (lf 126452897726518)) (node (node (lf 56628540203047) (lf 9298194958719975735382) (lf 56628540203047) (lf 56628540203047)) (node (lf 122609976533143) (lf 6936696429023057936404) (lf 122609976533143) (lf 122609976533143)) (lf 1024109) (lf 125351036829724))) (node (node (node (lf 1171471) (lf 1116979577059983390) (lf 1171471) (lf 1171471)) (node (lf 11584834533905444192282) (lf 1044959918455324698) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288929) (lf 936833390257618970) (lf 6510288929) (lf 6510288929)) (lf 3506491)) (node (node (lf 10268893333) (lf 117653515976750) (lf 10268893333) (lf 10268893333)) (node (lf 127008023060679) (lf 124809468690520) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 8191291220809935880252) (lf 1958115) (lf 1958115)) (lf 3408255)) (node (node (lf 86441664369572614550798358) (lf 1135030259721961526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 122609439662223) (lf 8191029986742780477454) (lf 122609439662223) (lf 122609439662223)) (lf 8121131061) (lf 1008923973335646294)) (node (node (lf 12550758539) (lf 1022395190134030348) (lf 12550758539) (lf 12550758539)) (node (lf 778267) (lf 8191183112428646236180) (lf 778267) (lf 778267)) (lf 8389599329) (lf 112155286749212))))))
set_option maxRecDepth 524288 in
private def p21141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b826a4c36f05aa0c1a697c55d0aca172268cc5330876020c6998d49041d315e2c484df0b912f6e2d185ec967b16cc58fc58b0b99174e1d583be8ba317442ac85d295cf14ec19b838895c305140a48b1e95b72d0c0a78be095872e04582813516d12ace004800b024529562c585c8945f14ec271839d0a9912ee249852f0b56077c25d4795805200941dd46cb8b160f02332c4910d9619942538231099609842e5476589361d9232ec6e90cb90fb629d83ec8f0b07ec68c476f98ae2cf409a8bda8ecb136c2d884c48d3b1ba434e47598da22d0409a8c5a8da304b40a08b328d9f07ec15882768cb71b443748668840b081436786f30cb51d5e6a5867c8ea734bc2ab474f83d62af23a5c53b073e1532262c537098917be22685ee8e8716bc39fc5390be11cf62d985c88e6b1ba43684127824e0094014856d0ab60efa311c02b0dea188c04244b98a5612e230ac6f10c2a011a328c6a903561a0c3284733872a1e5402344a182060142093c1271b4a1d4c3b284a10e86158c2ad8d350b991bae28585cc8c6f1ac42b5c6f50c6d142e084805089431e1425045018a5a16ac6c286d304ae12c637c86eb0aad128628580330a0200e41c38037006a1284258856b15c22b0c5178ab315b6295412a83650eb115ae006856f0bb2156c0ea82450e7d12c626d856d006a00e42b183eb001a175c2ec826d0e9e15ac25887350e662b9c56d83cd14a91cd62eb85d90ede1cd43ab874b0e7a0afc1508ad08ecb152c6d2473f8e661cd4150874a8e670a5c14d8732896300dc2eb85d90f061d943ad84b10e7d1dae0d5876b0c7518b637b862c9b570a5c46548bf917e0a5c4684da986320ff26d3c64b0365368e3ce85fb0f1136863ae85fb0ec51d063a485fb0e81365e05080d49393365c20d841d083e27226cbcd97139a10a44ed4d97885610bc4e14d4593ea10ac4ec461d9a8a1872336c6f30cd91bb637986ed0aad1ad637886b49b2b191c55bc6f50c451e4635a876b8de2192a3b4c42b1b291d4e6d287430ac6156c2e6826f0ea51d9e2d1852b07d60fa420c82eb0bda1b5425c475389b6158c2ad85cd0ea6176402881e70eda1e643a3876109630ae4258475f8dae19f23a9c5d70f4234d23a8c2b1131119862d483d10cc212e239cc6f70c3915ae3b5879d0ea61d7c39c81cd052e0ad465f44b183be2ada093c7430ad6158c2ad8d97024e137c25885cb096600a4028800d0e9f09b40e94127824e1d0e2b1855b09c61722093cda31b2e1e143c885d70bb21d3c6d08743024e0ae4568474f84da1d4469a8767052e1d3a3a8c769052e1d423c8c7910f2601426d2c5630ab617226d1c5630ab617326cbc5630ab609bc2e647858ac6156c6cb47458f0a1e1c02847438e8a1d0c0284da18ed21d9c0284d9f9a3619aa30bc0470c2e1ada3cac7950c29367618e80fb08fa366e1fe83971b331ad43cac6f10d49049e3ca879700a10496093800f0249365e16285cc9b2b10bc4e343c384f6364420143bb8776157c1e14d938442087c6ac4d918d021a143624d8f8bae16d429e85f09b0f16b46c34d4d8baa35326b6cd6d0be11aae37986aa8d3f1b2434f494d929a147c4ad4d8d8d0a1a0236bc6e90dad362e2238d129b13085c1598276929b1484205894c9aa7124c6a94d8781a2097a6c2c2ed0971360e099814517a136061cd83869aff0cdc1aa4d7d865601426bdc4cb0a9935e63268d778c2e011a339c6f10ce535d635c86778d8e19da6b9c3a907a535c6290854c9adf17641d74d6d8ad20a1a371c6e309e517be29c85ee976b0bb45da4d619ac21aaa6b5c3ab07d135a62b085750779359e02781bc8beb02bc07343af8a7217d21d6c3ad075e00626b2c5d90bed0a3e2ec828e9ac70af40ef8c3287db0e7c1c543e787da159c1f34d618de61c0225ec4930979357e2db85ee8cc7147c33141e58936127c0f24d5d83721fde220848c8d87103c3fb428b8bb20a2a307c60f0d85356e37c86bc9ab30cec19c80189aaf005c09146d58daa1c02370c49d093e0062331c5d90b220aa42f2460b892613cc370860b0cbe1b4c37f820f097a0da42f646118c22198a36ac6f30da935560fd820a9a2b34542794d5385da12f2330c6d70dd21ab2306c5ed0e061834330820a9aa3141428082869a5734ac2f64d4f83f6085c13f4d4d8b22178a6a5c6e90cc1352633086e90e05185e3738616849b0b441834243848615841264d478c5a351637b8648815b02b405585769a8708641434cb38ad215d41f24cb1996232cc1898cb499630c5418e8cb09a83009408380509a7f07040ea4d3d8b2e091a688c03905aa0cdc182437b89321274174430b86f63444185830906e60b441aa4d1186460c941aa437b86f6344269dc03700a134e605480c89a6f02a408380c887af0f741eb85768d2300e419380508cf302d40914079804601e2329c6f70ca5079e01b81e68c871bd4348418184fe060433c86f90c85163e2ea85230b1e179269ac26f00a134ce2d382c10bd934c619680509a5f1bb4379867a9a5b0c0400c4d2b9a3a09ea68bc4910b0a145468b4d298432092a693c499096134960e582049a4709b41234d21822e09fa68fc49905ce12d268ec6ff1a371be433c4d19842a09da68bc1cd0951345637c86e09a27175c2fa46fd822e09ea37dc6fd0df5344616a830c9a1f108c19882ed06d5) (ReplayFast.packedGroup 6 0x153272ac59d0fc2167c2cd87db0fce10fc6b045798af239543ef85810b0a1f943e88e57855a179a72ace550a461f9272ac57b0fc6160c3e88e4b89be392a729c1f904ed39460fc87b89c9f132c36e4dcd8382078a146c575095637341464d7f873235fa726c5690489392e13685d087830b9c1e04e498f2a0142711c13d02d6189206cc015001e03647114e4781c6391605980b10aed390e02d80788d0b1a143144e41814202f21afc4f50a060d621abc35f09f60d5a328c09d0ca20e4a255c21f03fa0a321a6c4ab069a0ba271fc4fd0a1e0d6a71ec0a3025a02ea1c5c6850c810e161c2838a9c7715642b383bc8c471a0c31a435180b2188a1a4c34906a2144271cc1f1003e00b40778d769c6f028405d4e3581763874366430586e60f7c18241e1845a0782657ccab063a32a41908cae9c67017403d4e3180d2048a0f0c043008a074406086570c6506fe12a81bf03c1189602a808500ee1ce43124caf8a9632ba717c05b011934b61d88e2307ca03746964e2d8816103c40f4d7d805235f2715c59f07e2106c1e84cfd9a0233f42358ca29c5301640424e27863a2bf2712caf3157612dc58049f393e613344f54e2387620fa2106c1fb04191ba619186e8839f06fc0e74e218052008c1ac46e783be1b9a70fc10101c9387631686389c3701740914e198586385e29985ec9c2b05ac5c84e1383e635da708c289051615a428285f09c1f02bc0704e0d8a0a0a3a705c2ab0bc938262cb85768c1b14cc3064e07839a16142534e058b2617926f1c5910bc937861548de11bc61792701c2b703f634826e4c1cd04611846140857689e7020c198820f0c2213ca6a8c5f31a2615a46a8453f8a7e3722700c4cb097537fe2958df10e0234ca6fec2a7059937ee2d98df49bf30eac1f54df78a6234ca6fac58d04da17326f9c0ff01bd37c624985ab0dd937be10c82888ddf14d43774ded83fe0a2a6c4c1f9053636226f5c0830a6a08326f4c15702b631326bccd790351379e1308b3c9a4716346914d7381a216b46b94de5842e09e26f1c4f509fa1b7a6f0c5590ac235442f84ddf83be333a6eec1090379376e2ca832305d137661de83bb0b2a0ba26ebc3ab0779315617083b8848f08641234bb798aa057c5db4dd58202037a6e9c2190aed3746032808c9b9f07f46e6c1ff0759372e02f80789b930c0c1c14dc7854e350a6b0c5b50a7a17da1e9cd6107a51a9634a86a4838b07140e94dc585a20c126e1c6a90aad37061d583b8815b02b411b80c89b7f16bc2f94dbd9b2e1b8a6ddc3b3070d36e6031808a9b6716dc2f94d9d873212126cbc33507521b4c36c8d5b0d3e1aa4201836d02d60f526c2c107019135b615d855109d5357e2a08db29a9f0b9c1dc4d2b8c0e189268cc06301191b76292859505ce349a1c8c3910db9148e2918d4c9a1f150468946f98b22179a37bc5411abd1bd629385e28de702bc06f46f183f609fa34dc69b0d560f42377c1f70d1d0e1628183848dd30b4418446658b0a1992305c5350c1514062498500876700cc1d9466189261982373c2bd1a311b9604e8d9c8dc716a46c246df8bae35b2185c03906151b762968d0e8da3050c36846cd805a365a25cc493097117be2eb85ee812300d404846c98562353a363c05d0cf1129624884a48173007405c41d1803e07420e7c01f039d0b6e01082da80eb006c03a4077803601da06ac02d01a9035e01680d681a700b406940bd803a02f2043c02b010d02160158084811300ac04441e1805e0782060c01d01810b7601082dc817f007405f40bb803a02ea178c03105e10bce01882f285df00c417742f780620bda17ac03105e91aee37c86cc80071b9c00146558dce1952357c6e70db91a9e37386a68d2f1b9c34b468b8de21a2a31dc6f10c7518be378862e8d2b1bc434a46a98d921aba322c6c90c891a3e37486e28ccf1bcc33346838d061a3a34cc6830d751a2634186a88d0b1a0c34c46598d8e1b7a32bc6c70cad181e37b86068c331bdc34446058dea1812309c6f50cb1155e377855689e71b9427940478c32011a304c613008d000e30480028c0f181c0014681857214cc08a81fb1a55154634086850e0e17b2275c4330576045c13c855504f613c42a884eb0bda1bfc35ec6f90d7a100a253c491094d12a624884a89a9300e46a447438bae1d0a39fc5d70e7d131624d84c495cf0e6c57341278baa049a1d7c5d7075d357e2eb8d5e849b00e412645f5806a17d26a1c5d91a8534de0128d369a73009469c4db780ba01e20f1c03703c507a601b81e8861300e4184430d80720c32183c039060d0c1601c83048be7175c2f945f18bae17c22fbc5d70bed075601381d48bcf17542f341c9893e072216bc49d05ad032601280c8811f00cc04744c989361322070c03501c1038e01a80e281cf00d407340e5806a03926dac0330121022e019808a811b00cc046407b804601ea03ec02300f9037e01a80de8967126425944c78936131a261c49b0985074e01381d283b3009c0ec41d7804e075a174c02905d10a1e2ec828685131764144428d8bb20a3225ac499096917962ea85e48bc717542f141e5806e07921bdc02906f536ce2eb85af0be1181630280029b63034461d4daf8eae083a1d9c08b00ca019e033851087630ec41d980189b5b36b4650847b194536b6240847f19f93696284850700da)) (q (ReplayFast.packedGroup 6 0x19f433d87350cce129c2df823089e714d42794ebb89263aea6bac0fd1ae93bce2718e489a5b112c696476789261d9a6edc3ab1bb53b960b28ee49a8f03cc6a34d978862365a777c0fd1df9388e1908ef28ed702943b540d98126388a026c04d01b135b62198d6c974f085c5d34eb582063bfa1b1c31506c53ace1908eee9b3f00d46cf4ea7812e3aca751c0f11d4d3a6e0f58e9a948f03ec523462581261892716c4071c590d36196834c86eb0c9c1ba433986563ad20e7c1eb039d0b7e19c82de9cb3064c7514075825e01d2371c52d0dc5371628e8e58860b0c9418246cd81d61b3225cc5a3097117be2db85ee8fab08443ea4d498646371227cc3251a91049e27c8126849b0c8c1264d3f804e34fa5d3c1f9056a09da335c15f02c62e9a1fbc4b10cd6096a1f9c3f300860fda780c6af0d6d3bfe13885b301c50ed61da83b70aed1a5e34b83f486c70f241b182ee9dfb170c1334efb805a03c430a4ef98b1212ca033c08f00ca019a77bc44b07cd3bd61bc81931a313bce0fa8ef181fa1852777c0fd0b860ff2776c5050a1e0e3230ec61d0365193e32b864e897f01ac034851086eb12fc1ba83069dd714ec19b85210a21376e71d83bd0776376c1f54d9f8202014212fc21704be367c13b4dd38bb2374a774c55f0ace1732773c49d093615c42b283e5064a0c1a772c0951cd13b8e1dd83b90b2e34e2770c219054e348a76fc4db0ba13b7614d88129db71b842c582d10aee087c00c4ed98a42152c6be83549daf14dc2614ed585da13343304e3781d638da769cd770d6e0fea768c51d0965347e02a8ed08a4b149468f4ed1812601da745ce8b00ed3ace02c8eb29d9f16f41fe4ecd831606f2717c37f031a38ba765c5c307f13b2611682689d8f0e6c174421d843a34f2762c00f00f13b0e1798ead05b53b0626081e8874f0d3c1d3489f914622842fc889e8ed703b40ab876b01a9034e07781f501a6099c31fc6770c7d383e0c18e0e9d7f0154049808480f7016c03d4ebd869e01ea003c00700160142002c005001201421a2c34500ed3aee25886d30979000600080769d7308f46c24e3d81e638f205ac0b502513ade11e8d3680bf017c03085109aeb0ff46ba82689d6b12bc1744eb386ca0212758c16b1c513abe01180509d5b186434946f788921bda755c51d0e953aa60c88e0e9d4f0f3406a479183561e441fa4e13803e03c401683211c253a96009808e9d470dfc68c46cb87561b2a71ac0eb014205bc09c8e3480cb01940474d47828a06ac6a380ba9d430c8c1bf8dc48da31b445878131162d3a7e1e68a629d3b025451a4e95845603d405c4aab81d60284069474f9d2a1d3c5554e9b845e073a74cc63101753a5e02d808a80eb026402b80749d2b07cc0f78a9a9547008400f8aa29d0f3a1c4214821904613344104e93847e39f2748c05b011d291e07680f314ba3a24523463781aa18dc1fa4e8f8d6e0ff2746cd39009239c2744c0ff1d113a2e30e81aa9d13029c0644e878932126c42084cd107d3a16018802d14b13a0e23f8a989d0315942b8849b093a0fac1f48373060d39fe73f85bd0b7e2b2a73fcacd0b822c0273dce791cf539f624c849f03ad0dee37a837a9cf72a4c23d8a949cf311fc2408af89ce3009473842dd808e1a0c16e4e77869e0ee2524ca99026605147398a7f1492012469c4e73826639ca73ac5e91391298657a8aff079a2982739ca7f028a05245248a1d1ce302a402e86e09cdf10ac20f89948c2f185c1fa46978d2e1ada735c3db07c615da734c64b03611bd62c886f49c570ea47154e67843e382e0fe82869c0b078c26442df8a420e8416f83589bef15242a285108e1f00d4019819e8df70ea42014211842235bc3f38e690fba396c37d87b90fc91bee108870f0e221bec1d28d350fbf152c2e846fb891a06ec02884e30ccb0b2c2e8453f866e0e6c29f42119c0a1f9c33282110fc61bec3ef87e50a3e382a3efce050fce08443dcc5f90fc51bee2c985f90fc9084610887db1bf6199670287e704221f6c20c87d11cd21f7472d843d08821f943ec87a30bf21f8c73785b318ae1f7c3e982131bee1bec3dc81cd0542162c3324e558a6e136c2a64c578b66315a704c49b0b720bf2702c2110fb637fe2db873e8557147c1558e0485fb0eac704421184221e8c17e87e7088e399a17ec2fd04221e8c6dece5b0fca102c3eb858d874614a60dc848e85fb39a43ee4211878a1c3c38881551cb61f9410885290b1a1f9c22d85f90a561f8c3f084db0ba216c4261826f05fa01422c6c2111cd6110c3ec852d0b1908461088dbd0b321cfa108c2111cd6396c3f28155078a116c3a5852108161f5a6dec2111cd6396c3f284190a72110c3ec8d8f0fa61f8406882ed066a0ea41ea86ad0d3a0dac205838f1ae21f5a108c4cb1cd6396c3f282110fc617e472a87e71b7a16366c787e08423132c1d48e6b083215e426d84df1cde1f843ef85a91b7a1f9c3e98d331bfe1c0c10882130e6a1f44253858d054e072c13682449cdf396c3f285190f7139b629083a30a991b8e24986e29cd71f7473387e71cd317f42fd87e30fca0aa42c385e69ccf1f746f08e658fca1d0c2ff87e29b7b124c20c8443088e1f643d182ed1b79398e08180e49cc30c0c2dc83e49b4f18546d34e5f8b161bd268fc5951a3d39763f28e5b8a3e353272cc4d70a6e) (q (ReplayFast.packedGroup 6 0x2de7b585f9056a168410b81cb016e0e8c3f281fb017e14ec0658d210f6a11146ce40cb866e14cc33e8d8d1a961c1c10685ed00fe10641a940bf83f614cc2fc8f6b056a168410b8f6510621c0c38086ff066a1b5c3368f3d10a2371442587cd0922145468a40b78bf23dac0e582b5042e02dc1cf87cd03f202fc69080ca817f02dc1cf85f91ed6072c2d080bf022e032e3da8445046102fe1cf82b509d2032c41d40b78bf23dac0e58827016e17f415a85a11eca20c438186ff1a361f3429887290e461c9c39282b5042e07e41498e53187e09fc69084910926125424b811b02321ed44258851000606e46e2864d0c623bf40d680bf018e28f20e5c0b71ed617e415a85a10532072c08a840d11a63c2c119843d09d223720e5c0b7052a0a647b585f9056a168464981cb0dfe346c119cf491165072e7ad85ed08323d8c3b440b79ed617e46b685a1016e072c1cf87cd03f208cc222843d078508ce1398231024a1ed408b843318f508c60dc848c83970ad40e58f64816f02dc6b6823107461484119853b066e1d2c7108d7f0aa60b8c01c86911e8a06ec16642338bf23dac6f28d8d0e0e02dc15a85a11e9d08c62d082b51ed602dc2fc8de51ed20e7c08a840d09d226bc065c43d090902de7b585f9016e1f342fc8f6b016e1fe42bf82630e4a0ad42d08217174e129c33d8d8d09ce212c33687071076147412e8f65087a032c1cf874b091a0f9c0dd869083971bfc68d8ba70f9902de7b585f90b4237944db80b71eb214fc45940b7936e168415a85f91ed609e4131857f1bca085c33d86670462072c292866d04ba032c11980b7094e2544498853f8a7e3c2a7aec1bb00a126de2fc8f6b0b4209e44db840d11a53d6615a8d8d0e0e3d9a4dbc57f04c63dac2fc82b50b42085c5d384a70cf6199c11980b7022a103427489b7135e16546eb49519b1a1c1c7ac8f610bda10647ae4279856a085c7af82791b1a13a438389511eb610f41cf84849ed71be46b6c5fd1ad9398612683ea9adb396c14882b50b4217e46b688e1108a2e9c33e86d71cc2272c08a84e913b210344d98f0d099624b425c853f88321a0225cc39b066e14ec29f838313da0bac25c4f518a6624b2730c2910bf2396c6b688e1174e363438382b50b423d526b6c5f91cb63dac7a88f6d073e17e472d8291056a16847b787cd022a13a446e83ab087a398424688e7037214ac6b6886089d33634383867f0c1e0ea421585ed09d2100a7b7cf511eda17e472d82910b4207e47b7843d088a3dcc1e1c83b0f6a0ea408b83c29ee73d447b6839f1ede11142478273024a0ad416381151ee332042e08c709edf0e7c164848c9edb17e472d82b50b423da47b5c291174e37943e64f698bf236343838f4f9ec23d8c20c8f4e9ecf3d5446b4f659eaa20c27b1c3ab0b2e12241de83b9037206ec06280df07ce0fa42dc824c9ec3363438385f90ed23d3a273cd8d0e0e19ec1d4842b09ce1bb27afc1150ff13d761d583e707d215642dc824d077d3d6e7aa894e9eb317e46494f519cb63d427abc30307dd129e0e68515094d3c3629d8f0c9bcb0ad408a8de49eab14c421785ec9ea714c421a85ec9ea309cc1574f4f8bda324e2998f4e96a32d44649812f18dd3d3e2988922898f14dc2634f4d9dfa1fda17fc4dd0b7214dc17f84c29ca70ad47a08e530ff13d2e07f80e29e9304543644f478f1e17e43c644f3857a124c2794f4584d601427a1c0350066065a7a0c299174d3cfe0ef867b0cda096a0d7c015024106b60d6803b035d155e29685569e1b0e6c6b846ad9e1a1ab279dcf3b13353cf62d081df097616fc12d46e783ee1b9a279c1df09e53cee2fc899c89cf139c2f64c3f83f21d4e1988c3e89db13c427687531a4115062a0844f1a251afe1598217022e1afa79cc4bf02510f0e15d84331ada13a41e14f37897e048279ac6e313d93cce3a9827c9a4f147469348978856225a798c5b70aed27ce28f85e289df346c2778d1481c303fc07049cd93e627ba2a9c39b0aa63ca2448c891086610c44e64f2f833a0664031808e9123228c21788909e5b04541e14f2b85061442785c39b1e153ca6290839b19353c9e1cd8f25866e0d626b0c14d165934962278d608d1f124c29683350d1d12ce69284b2937713344dd45539c860e1a277c4ef0aa609da791c5b10985132601b80390991193e32781d09b2b02146ca81aa9d17015c04c812f1d153c6e2498f1a9e4314542524f1f892614b43474f1d80ba04a278dc5a90dd93c662a08f188d7f1afc36286ed1b1a13bc13f4d9785da365c3714f19866e0d4a78bc39919370cdc1ad412b802e04aa103c0730a36081a61fc51b0d1d2eb6614817917292dde5c78c2302f232925bacb751892059c5bb4b7582c6057c5d6466b8cd6326c6108179171919ae3358c3f02ce2dd278ac33508050d4e1cc838886970d2c1a9851087ef124c2d581df07ed3c4e27a850306a9355e0098d569e23017c03c4adb95b605140a48b189e1f1414284850f1b753bfe01a803303393aee10f8eff051d12f629682ed1b2e12f22abc5ad09260bb475d855704b21aa41ea44b583a612d2786c6d709793c2e19b852115ce390c1ad4f0983f6085c0ef8f0784b6082c782cd4b0cdd39362ac8e4c81c3029c0704f038a3e1cfc2ac85e49dff004400a81229dfb0e940284e53842a0a4c72944a78b0a) (ReplayFast.packedGroup 6 0x9c24c81d703ba1e5c46344b9893e009c24c870b03ae1e740ee8877114a239443140279e2a14243858dc70936127c0f481dd0ae61e742ae824911be2ab43c1825914a2029c07f80e3004e2cf449c40278936127c0f481dd11be2ab421f8573004e1574124870b0f3a096452880a701fe038c12285091b8e1d8c25c85cb0b76152c1648f4d1cf6167246fc1dd0e161e742ae8573049214246e3849b093e07a41298251149e029c07f80e3167a237c2e08aba91bf237c4d245cb8a12371c2e581dd0e161e7424d849f03d2238c2b284990aba2ab43c18935126613342e789388b9715740ee8573048a092424d849f03d21e74385825304a2293c01a89f1014e03fc07181dd0e161e7424d849f03d2238c2b980270aca15741648f4d0b962a0c4dd847f157523960e688c691c72b341288abc918f2a7412881e515351e760ee8f230f3a077416489871cfe152c73d848f13011e760ee85650aba17342ae84f70bca262424c81dd0ae6127c4c3879d118e07541508245128522fe526816b14450096012849f093a018c05480188f2f24cc0e688b4894f22fc4d384a712bd12de5278a63096e2962385c70b03ba3c8a385c1dd09361e5c3858ac50b822bba3cecac10b822b923cbc49b093e07a455a478385621d8e40a81df12311d2639987ce8b5716ac29782b11e111c2e4fc898703be24e20eec57303ba0b1428484f709fe0a1c2a682cb0aba179c2b285c904c215c424c849b0e160efc73b8749074a0e842ce876311ca3b544dc80730e6628423b1ce8316011d260f28d410072238a385c1dd09ee13fc2a681e50ae2126424d849d0aba0ca417483bd1e1a350418388e28c0315c42ae8d4107790c7e3008321063e2be2300ce271601140618b8315160110fe3b1879d03be1d221e3c11d023e1b821a0c4f71a990cb621f894a83bb0d0422e832d0b76126c24f81e90996152c0ee826f1de507762b284ff0a0e15c424c849b006a00cc01c870b0ec61e5c3ce838707d61df43c182ed15e22ae45198af314b20c740ee8097078e3bec28087090b021802471c49b006a1d8c3ce87491d02077c3c18abb149e0f3455c4341865a126c24f81e904da39f4471854b0681238e24c849b13de27ac497898112ae077c54d81cd11c51bae2b2855d0dd50d061658e7a865b126c24c832d09ca013c162827109160c9c1878ad5093e07a4284857303aa0b2c73d828706821ccc47787cf053a2342399c9cd134e0a9440d434195462a245728adf15422ac456c80fb013a00bc0f580470e661a241b28397145a390c1a049cd85360a6442c459d8aa2238c4f7899d125e26042ce821703f214bc0ef82b11e0d23a6002807891cb126424d88e911c926ee24c849b139926e624c849b137626e279fc4f709fe153245fc8bf05420a6c4a54ad58932126c79f434194222b541a08ade9e7f0cac2724e778ae2157473b807c9e4715942ae85cc937f0d3c17449bb937626fa474c8ed099a23a278ac499093e0752782c5710aba0ef2196c32d1e4d3b5642b884d099a214a6f9c08f032d30de0688c369b0314ec01c8033066e360229ec53d0b6a1322649c4db1e451aa628c8c9287a30ea436c86a908e20f426cac03500720fba695cd2b0109354e2328ca895c3050402a8d9493e3029c6f949b184322b82107cd871e0a083a0c0c2170301082e297820a933305645d9495387523c5246fc2b11271210e2d284390bd9097e068825e8eaf16a46a945938b56164a2a8ced5133215444f8875711be07e41488843022a0ab44a9821504fa19f432e86f5040e26c23abc5510df227c237ec1fb1bd61d5c37e427b83f609ea793c49b09321392105c2b10786077c3ab820a843f087c0fe828e9ddf2d4c0978c949db72eac64f815f18853b56421840f0cc627c26a9c52d1aa51b7e29c86de9d7715a439f46f180ba00622a8c40f1085153e2aa854f057215443784e578332018c0ce40278b2e009c012824888d711ac6834e538a5a3b526b8c5391ae1394626686e29c430ea408b84029c07380c2aa84029c0b14dc70246ef89221bba703c1c30401379615381249b67132c7864d9d830a34626bfcd7f1029365e15c886c9aff02dc4c146ef8a2a1bba13dc2b704f535ee48282b5122935b60dc8118992707dc68a46ad8d5a0f520c0c0d1030130fe2d48d96974f0c041f74ae1854e0a2251ec4470be5268616c83b8902b205472d840f134126de1d18356936714e46c549518746123a498c2fb0709234e008801502511a760e381e286db1a741b648b381ca037c2d98e448b0f147c2c385e290df041469c484b866e0e6c1aa44b38a3a135c259474b83fa3aea393c1f51ddd0136024804c8e4b16947a947238a423c9a367c5151c0d199e01c8eda8c6f135c36e45a195c22f9c0a78b488b27085c79f83c28a7f0acc43744e99a360f0a273c1fb1ca112e615982b110dd129e14988ee8917164c72b443f856223da1e1c2170d9d0d4e21f8db284ff07ec13b42798b723d5a119c2d105d108c60788636841b16541de41cb8b2e0ee41de82e30395046e0a9814b168504661cf8445091502fe01a80db1df902de7b585f90bfa0ad42d080b7108a045408c8f51023602fa0e5c0c700a1046e290867d1b1a13a436b870713b23d542f689cb083214ec1cd8d7b097104662fe8f6b0bf202dc42280cb881a26ca05fcf4111c1)))) (q (q (ReplayFast.packedGroup 6 0x2a62043ca070126006c03f8035014e36940c8831708c100ee02685cb0076021c54880890932127419182e9067e00e42b8855d15262a5418e82eb077a39c423781dd14c90bae28384f706b5022624c849d15220c8c174833f093609344718373140e2a5c312817d1519021e2e58499093a021c19488e305d20cfc0448a150c4a05543ad40898932127419482e909360e6c12640878b9600a424c849b1e7e0cac0448039010d022628384ff00fe0e1c24c85cb1e7e0cac014849b0e2e021e37584e4807701342e584ff09ee0d4404383830a9a00ec24c849d06520ba419f862502aa0bac0148d9f06523a0424c849d05d2238c27b86211e2e120c1b340858eee15942b883e50906229201dc8e3065201fc0148389140a016449a808900760214313863b11ca280c01a8da50a16029c50680f514010226471808903ca282c1048a128713238c175856509fe141c2b883890306061c50183ef071a286c1e7882a8113238c03f8029140a24d402c80890c4e18bc31d88e5140600d46d2809f014e02ec500493582e2284a1c4c499093a0ca417488e309ee188478b8483071123960528ea314311d6e1d18621873206f230dc3151de1021e24c849d15260ca447182e9140e0cfc02a809300ee186c55b808703ca2a0c1048a8c862f0c5c01585710aba388c1de8a851d262a040f98efb13e229322f1c4ff09ee0e0c2a643898aca15c41f2877706cf231c415435185d60c4c026835106ce141c27f838f0b96126427b849d07120d6c174832b0a990e262e5850705d613fc03f838f070e01f41cc871705c63aba1b3c50709fe01fc1c7838714ca0d9c38b8e711e090d9e04b8a0700aa0d0c03b8621152a1a24237839286a311d428382eb09fe01fc1c7838706a2102c1a0883086a30bac189809707261a8455b8ea70a0e13fc03f838f070e043408b85090ae60a3c407404d8b960d9c0268a650bc6238c5498097152a11bc18e807d067e0774548836507261a8455b81131d4d077604b807f09fe141c24d824d0dd20d841c4839307be1a840ee83508bc7299409e8a06809b0d9c2e585e3009a0cac1948f3e809b15c42ae83bd09ee141c24c849d05d20d6c1cc849b009a09340148d9f126a014474088e5006e04fc09e8a111406285450c8a0b047a0f3450682550eb523960158a7b140a29dc52583150036024c0a980f1079a29c411e8241081229b453481f10c2d0e66014857109321274027804912860ba2026c499093a141c27f807f009a0e1c1948f2905d10136284850700da00a42b2849909ee126c24f849d00720c8c3748da505d20d6c1cc8373009a34b40de45e380fe172c27f85070932126c24e88e30bc6093419186e907120ba421e844b133e06f22f1c3670b9623942f149a98be211424cfc0290ae201244a1c1cb1269178e28388e309fe01fc1c3838309ee15742f18d2f12860b2c73f4943881e274a1c1c32b070524d62b8855d05c60ef40828007019124ce206840f1355239647188e514f20b2409f8ade91cb126c1b0824d012e0d9453b807d027e04e456c8a4515e611bc17188e50b763c9c2de8af691cb2bcc18e8105067e239456380fd1b3523960038eb891c7126424e8329137d237e2b28571093609341f789c8918f298446383c907962962463caf3079e29723bbc1011c1d008e01a80af00450e0e2b28f2705962c7a1b3cf050b960d9c1c18507093213dc24e88bf0eee0ba245fc32b1e7d1dde6db835a8707126424d849d06520ba41a78383049a1ddc50d8a9702a60b245754777805615942b883a308be22fc54a8a0715220f141f5801b0126054c18a8e891512090475b8a81150a07c407e80470d321dda45fc499093e117c54a8a071522024c0a9831515123adc54280fd117e03fc06381d7149a2a0479183cd1c723c9c35b8ecb153122fe22f8eb7150a03f418a8d391d5209045268a81079a38e435b877787f2170c230c54b1531117e082818703790e0e24c849d06523b1a1b3c4190152172c2b284ff0a0e15c422f8e7100ba00e46ca8ebd02520e0c1b38d650eee10ac013445f8b96126424e845f06520ba41d184610652106403f80290aca13fc283857109360e3401c86e907d203fc02848a5830606f2230c4191dce10642b284ff1cea17dc013445f8832141c2e5807f09fe13dc24d838906b609341b388a5117e117c2308af8917f10344d448a5883212121b3c36706d22bc2431c3cd0ed5208635a8e688f3b15942b8879b806a00e41f547979c263a3a3c1c10503791d8e2f088448eab029c37046f18bfa17e442240cb9c5a032c378470b8932126c410447788ee052440f40cb8812032a378ce2d108a101441345eb832a0faa2e5c5710aba0ee2012c0330049008e24f849d00461bc20c2c1851b71167627f85f08973063c6dc443f805e07bc304432d831603920e7c203039d09ce2f5802683bb22fc0ab8159143d009e24f80270932075c3ce870b093607a40ee8a9b0b9609cc15887970659077624f80270932075c3ce870b03ba094454e859d093610fc25c879d0e1614242b9878303be0a3c3cd83c68b97126c24f81e9004e12640eb84b90f3a1c2c0ee85090ae62ab454d8253149e00d42e5828f1d120f1c51f822d0ea9172e19685cb039a23422e5c99f056224ca2cec79711ed12e6385879d09720af401388f70e161e7425c82bd093e) (ReplayFast.packedGroup 6 0xe8c743405b8062152c2b8855d0b9600c419483bd09321274174833f00462864013809901d21ce402d801b160207941c68e251576021c21f40e980ee347c02b8a37004a29ea043ca190936291c1b3823d1d262b9455482030f91016e24c849d0b960ca4174833f004e126c12682eb06e60d8451b8aff02ce1892018c023004e068428384f706b6016c0188a190686123c23b4031804e016c04e85cb0932127427b80230a0e0d6c174832306560c3c0278f051cf203ec04383f50d6a192c07481490266052c50a8a05142200c469c824107dd03a604e81b2810f009c07d805b0b96126424e84f70046141c1ad82e906460cac187804f00963c1473c802909360f140438e7315ee07741b480e1104605541768650810f13dc283835b0aca157404381f503e603a413985cf02920d0c385882484e7126c24f8e9303d21d3a074ca091d262832043c3c501d239e424c849f010e006c1a88e9303ae283411185c31ae903a674280a701c5021e07d809d1cf235dc35b8ece80b7172c24c849d09ee008c283835b05d20c8c195830f009e012c78280271cf200a457c8a1715fa2bc407d801b02920264018805b01d2185c1e283cd0792021c52d8afb1d523692074c1f503e62b247498aa6810f0f141e683c914b62bec0ca80e080b702a405383f914f1008e01385cb11c6008c13980330052016c76286e0804715c42ae83bd1b6e03a4011846080f7126c53d8a691496007c0f9802d0c2e0f141e686e914ed008e0438027047a008c09983968047021c74985710b96238c011831f004e39e401484d100f60e2401a81cb00f901ee2e588e31d26009c18b81e50e9e117c019807b05c6350222fca2508be289a268ca7f14f629a407d81f308be0794535445f803e00bc6d343ff806a1d52043c5cb11c6008c0138e7909a2009c1b385cb11c60c7c24c849f03aa01e402d807d067e021c1ff845e89a3008c2e588e3004e01f419f8133010d118676280c8872f052c53840e98b96238c011831f004e39e401485710932127c24e855d009e012407482e903960ef4061833f1d12361474681d70032016c1cb83ff14fe117e18b8a3a87ff0c7c0138087062e28d451b8a290b861b92043ca7b14f2021c3724397804e06842e5802914920e5c0998a7b14d21e5c52543978266021a011c5cb0aca0cac7828023020e2c7c7934023893212742e5832b05d20cfc782802711c639e424d839701f6008c01c824d0dd239c41b083c508be29e4099876b14b60ffc1ef8afa88bf0c741c98d9907e9008e0138397093212742e5832b05d20cfc471802308c22bc2011c397093212742e5832b05d20cfc782802711c639e40d085650ae2117c2308a79004639c41f58a5b079a123c3bf445f872e009c2e588e31cf204cc22f44619e4e16ec372445f821a009c24c849d0b960cac174833f11c63c9c2dd845f006a35f21cbc499093a172c19582e91e0a009c4718e79034211847388a7b09a20e5c57944d1804e04cc2e5849b0dd20f143b583ff14ba0f7c57f43978b963c1401381a111c639e41958499093a0ba42308e7114f62be419f8313072e1a8455b84d11c8628da268c1591d4d118657c80330072360451b8af306ca123c3bc445f8dca29e457883f990c6296a1f7c351143a286450480fb08e607cc30b403b82ae00ea1ccc47314310e362808af306422bda1c4c0fb01da29721c1c3511d0a28ec51b8a2513fe287c519832101f611cc0f98099079a185a1bdc031005e2ae21b4cafd068628721b3c0fb01f22b2a1a8c01f0036282218bc02b004e172c24d81590356191c3268ab71c520d8412683171aee007c5538ea715490c5e0f2874e84e7027474e41dd96023a7c57b408794f629fc2e18a6c809b207420789ae8077029411840278076172c0138a23009a152c54c8499093a0ca41748a951a5e021a026cf3f06563c9c01985650aba18042e640278b9615942ae804d0b96126424e832905d20e6401383a30379009e2e583290ae2009c2ae83bd0932127417488e303ba0e8c18b41dd8aca13fc4ff813d144207742fb8a3904e628c218bc5710b960ca42ae83bd0932127417488e30aca13fc012818d031217dc1cd88df143604f453e42eb86ee0932013c0270b95022623d855080a304040de4027805215c424c849d0aba178c19482e9077a041401380511a5e28dc51d80878b7a11c4042c3a30aa1009e2f183290ae215741de810506f6126424e82e90aca0e8c0428a3708e21c6c39f8ef30aa21bc40134085865200a42b8855d077a0414028c03300a1013645f8f3f1e4e0b2c2e6403b8b96013401d80870b96178c78285cb11c6126c1b0824d00fe00a40828089006a029c0428da48113172c24c849d06520ba419f88e309360d8412685650ae20fac044861f1a3e28541b48a1b09061cfc22840898b96126c1b0824d0932127419482e911c600a417583a3118e15c42b283eb106a107457a8a1b01122bfa175c49b049a15c42b283eb09fe120c4d441dd8906117a044c09300361ad4015831501123bec30d82cb14a102260828499093e014401b808903aa1d3a044c041062a126424d84e50b7611c41fe408789360d8412680290aca15c424c849d15220d941b48a93152e0ca447182e9140e0cfc00d80931a3e187c35a8f05152a0c540438a4d07d60f3477d80f1106e0fe426885bb1e4e)) (q (ReplayFast.packedGroup 6 0x3bc050822b017925b62b08575077125a61a7807c874f0ca41d3479181f61e424a1c4af1a7d08ce0ac8232926b2f4462e8141166923e6215883491e32d942408b4691cb04d40978be091c706d408548df88aa357c22948d7917e1eb408a8884917f045c0898812912f22fc44b88a3085a276a464c8c9193211ec64b48c9890211fc6754737981633d45b0814d0e6d225e21988968e6f302c67a8cc10e6e232232dc2bf0fa90e361c6865b1a2d232611787ba918f16cc6b548bf8842107c20d889a90e322fc47882c310e122fe15f82c110c92296452899d13020ac449748a5914a244415f8966914b0ae415a8900910720ac4b682c310f1218e48c8869058223e229fc2b50a7d20ae15c82b1056e220a12dc5a704b5208e23684671955207664a8c89045a2f823efc00708fe12046834007995611ec6544005800a001c09447c99836057c5c547c3836a3bca3ceccbf19ba08b460147979d22065a10dc21b03a91e5622084888ccb06ec77986648f1f0e943c5c5cf0fbd1df62658d708ef3077c29782bd03f6085c6d78d2087a316b40ef82ed07a21d5a3bbc0230aed1dd60aa81df01a2078c2fa8c328ee3088408e82888ebf300c5fb825117e11d6e18c82da844f17fc4f14225844a089c603475589ae349a3a7c2450436078a3a6c0a11d29035e12980d68e8b02941e585068e830ae470b473796c2080c660469b8a562f6a313cae71d2e3ca22e6c1b51c91168e1d682d68aaf16bc2e643d5899639b20dbc1b71c910f4e21c80d107a61a6a12bc557075210d417685a30e4a189c38085dd0d5637c412b83d48ca30afc328472d8ba20b2c247469b887234ca05cce9b045e195431880b886d716a4176852d08520cd41d4869b06d50f1e3ca83c683971e540e540bf8f2a02fa38ec7951df91c2e3ca8d9e8ccf1e5433346fd8f2a373a146c79505190ec63ca83b08a171e5428546eb8f2a364a372c7951ab10eb63ca83ac8dc31e5437046d58f2a34ea348c7950d2100663ca80188d431764092465183be189a326c8c911ae0a743e1463b9af60afc15c8968867b01ac19e462f8bae3cc2313c7570daa1c922c2c0db033912c62488585042612c20c0c2b3030101d604c80748c4b0adc37e462181f206ca2a9c53b0aa50e1e28683868c3b0404766454f8a66153a30dc52d187d185e2168d728b270ac42c940b981d602e224dc0a30935009e1888026848f165c123460b8b2e374a122c5970489092e2cb824a8bc70eac2f146098b46182a2a9c3370aa50e1e27e8f0e8173028405c4385854a0a843fd404b806600e40258385070e115213dc11104f50e1e30b804b070e00cc01c86090756178c2fd85fd1a9a1e7a30bc617009600cc01c86090ee2102c6a6878c8c2f36040254387870e14ec02543878f1e00cc01c804b070e0cdc20287748c1313d427d83868c0315642af83ea8bef03441768c5288c3074c23045e3807200d42d983ea810f002403c404b809206f422b85f7010e012c2f1872e809717dc024800d0096178c3bc86090f1a122c29186010e6e07543a68745039a3312304c039006e00cc01a85f90f161d941f38da30e821dfc0418bb48c03012401c800d0066012c24585230e6e07543a68745039a330c1b28b9a8bef1e3c3be841d0bc711e423a8cb689cb0cac17384e4893704dc74a42498b2e0922120c0fb0266090206fc10301be03941f08e44870336d41c083b287f314841b487650936049c72a83f90d3a34446fb45cf8f2a34d22e5c361083a22422e4c7951a61141e0ab80d48a030ffc42a840d13790ffe20583fe89ff0b3c18882da89ef059c0d544dd86ee023226dc3ab0b660f92268c5d904323822267c2ed1c5512de3ca8f5c8943162c1de449f803a006c588426783da0954133863f01ad104620889f508262162208c411082e211a24ec5b314a9005e009801702511266031812888ef03c406a4075825e187403a44618a3a137c77c445f8f2a00d4250443f84a62aaa1ffc40f10490fe62908537074213742a643ef89761d7c1e143998a1e0d621cbc39708f611fc5f14397981a12045f2420b83f6082a1c6c5851b910e260ef875687070ae40fd8f2c86f7165c69443698a6e324a1b3c569163d0d4615f81cd03be32ea18fc5b109b6172218bc3a91b8635ca177c55904e50bae5f28b47026a3182139c567077d08ce0b9816b185507965cb816f16e107762ba83be81d3317470a8c2481a72c5c5ef812f179d021e219842f0e590216191823280f70c941bb8ea5060d016e05b880a80af09540694031850e0492014c5650ae20fac1928e80804f0b3c1774023804e008c014803102920e62018c029004e052401485710aba172c0188329077a126424e82e90046009c099814b140a284475b854b141a28642b2855d143a173c2e18084805300c42a5805b0046126424d81e5005200d401c879d0e3e1c7438c84b703ba0f342678057142900a60f2805b0ae215742e5803106520ef424c849d05d2008c01380290aca03a402b80871a82173a02bc1e5004e016c07d8499093a172c018832905d20cfc2b8855d077a008c24d801b013209cc74086e9071a0dec304873900ee347c78a80570706009453f847300f509ce013809901f6172c01480a701fe0ffc06f805302aa01dc39c8649048311cc0d540e98ae2126424f874f0396075a043ca1d08e6) (q (ReplayFast.packedGroup 6 0x1e2c2284aad9cce1dc400c4aab8ace0ee2554c8190ff20a4c3e64aa780ce065a3d2c4f10faa2a9c16182bf0f492a9e40682bd0f6d0e1642c83850f9d24265aa8b2904aa2d3a431c90910c51e2e3c58a72954b173c1664aa39bea15a469142d786520c9416b478b873a1e2a45cc2a5117129a614d8a688fd70a6c15087ea937b26344de80b712e1016e40c805b10a92a8655088890586245a550c2bb1b2d2a7662a82e10b2e34dc1dd4a89951222a254dc5a50b4e25e254cc5f90aa111e61d08e4888eb11d423c847119692a560548f3688c7118c54a4a9788323c2c4e44a9588e211e465c4a9388e211e46514a91881e211a546ce6f1339228e451899a9513222405b8880878f14242b983c7051d1d4649d8751134d2a166418c0b026a2d8252ec53b073636ea2d0c5a11b6e2972541c59b0c19289e2fe8a2680b7016c42c4a819e7617e4451c8a313e9289e2ff8a2694ff16e47024a7d908e201405b881294ef1bc4423435d8a42143c0ff807906b929ce53985ff0bfa2162539c8550bf6215a513c9a712be24ec4c489fb04c6164a451c0b712fd0d7e1af854c8ef3020c3bc48959a3a1d02448c5fb0e351f2615b88a286770cec047431b82e62e42119c507057e218a0f2c2cf06220bca06ac23303ca1f240b1831a8003191c324856b0e72000406a40ed814a03b2210ca73084210cc42345cb8b96224420f889489ef025427b40f381e629da3a2cb7516ed14fe2238a2684670434119443f81ea10fa283c2b10a7d12f607d874481db03b428341eb8b5212f20dfc1eb037d29ee0758e4094f3110c78c4a7781322b82333c5d90ccd29ce3db841f0f5929c616182bb10c51846308812494db10844484a6b833a3bfc057801894d31f2c3df80b70f792996204840d123518462ec861094c72c8c0a78bb8885f2c140a78b68883b10bc20e841f106510be423842f105926d620789ec878316541e0463b8c7626d44d282b1130d26d631d8938935b26d421589ac94c303cc05d48f991f2211c20d883c91f3107c47c4a3f947e04fc0a58c62947f32940998c7a9463298451f8a31027e2f22530ca3f14622f7a52eca5d18c604e45f34a5d826605145eb4a5b9b960a3a52cc09501322c22528c14b026629ca527cdb701f128e651c8a4f165a053c5e44a4f827a04e45884a4d8ee226c40644a4b84360762524cdcb0515291e0548128948b02a470d4a3d86ba143c0e486e4944f28f468985691c19274619a89d09433289c097812d162926e650c8bd31372317a50cca19137204bc58d4a1994322f8a107c2bd041d28fe0a88a310272316a51dc87510b60a6c4394a39828a04cc0a48b0e84cb08b41324a3784da091251ac1ed19a128ce5198c17170e05dc63f4a33946a28cc5bd4a3582e205ac62548e78526239a512c40d144928ce0b68bae946305140a58133179d08e611c81c4943f287c642815718a128b66548c2702da317a1ccc4fd0731288e0a58a22945304fc0a98b2c944b103c44749f9944a2f640a08b3a937304b40a08b368437086c69e47598dca26e40d746d19cce1dc44fc421b8436090a053c0a71e95034e36880d30eb235845e44a27966205045e64a25825a04bc5904a23829204cc5994a218fe6211414b8812943f056c0b08c1c943b28740a4814b16bd28765a58153194d03e650e80f902a2054c5884a1d829605140a48b1681f32d040a78bde81df03e40774a1b97d22d2c09a8c64943304d45a24a179872337412c8cc881b333a45d48c4118ea03645ab485d90ba0a5c4304a0191d60a5c46645a381e635e20d7c5a3003104ae00881ae81df28045dc80ef17b9004e009812a939b27346718c4b04aa33524e6c9cd187a094461a49cd84a6096466649bf84a6096464640e9939a03a2100c1af0401128e0168a168637059c5b740e981d226fc5c0817718210b760ab816102c6320a07cc0f301f1015e0528056803f007c251831b05b9285e017802b16e52856115822d18590e2e1c583ea941730640b08c8089eb17cc2f884f50701280607a80f301d630820f7c1ef140127364df89cd02ca05845b749098a7e242204dca0b142a026c04b8b04942b2d140498b929417026404e8095161903e607c80ed177d28265058a0916cd136619582d1010a13641834a13869e0ce2508c039141b0c8c72441a981e606a2505c15f02ca2f0a504c16116d9281e1ef80e6909714844254a058d9a387471b468588ba06f2013c3651d4e1a140134a03968e04ec630423b8b2e08ec2bb41ef83de07d46464a01992207b464e49ff845608bc65e463f81523ce221fc1f11d910e2e0c883e485eb0f34751838b05e909960758253087e18fc13249f99bda0062368c0d3028e1b424f5c5b907d5278e5c78c5b02d6308a3acc13702762c42069c75901a5273660a8c5d02be2e124dfc9bf02e2056c0b68b70937f03a40ac815716f108ce0f2823302ae05745bf41e5937e08cc0f249bf970230440bc8c6284cf03bc13340d986860d9406c49bb843226ec2458818937708642b48ebb103617e46fa881693730b8400c420f83be10dc176820e93570344619466f8cde08643fe85690e7e196c40d466f8ad21cfc33749a98bfe215a337c66f056a0ac43f3466f901a14d615c87d289e313c415b82b30fa513c63d182b10f490db62218d0e841f020c29a8d87041e19bc278836c933f) (ReplayFast.packedGroup 6 0x30441a83a911f2160c42383f90b0221044028257105908160e6810d018221143f98583106a204c51082150f8e07e413e8a770cf615441fc884107523c6a0e6c0c1108a102c40f40c1894a198c54884a50cc6129406089351362087c0658521152e0e6c2a885f9158e27644aa88e1096a07dc2bf81d713d207341028451139631a466384ad027217043348234840b14540e68f0d09960814367439b88c214940ec83f903ce103c4aa892d12fe27b41a889e881831294086811d023e03041538dc70a120b842a885f9158e27643c680cb1a8a0e6a170cdf51c9609b40e18e4c81831294065852b023e047454d8525018215442fc8ac713b21e344bf8533078e0afc17085ed139612b438140c1894a032c292852b07f21604060892511e624b448f890112560ea42c182578426095a2c0c5210bb214ec6c083371e1a28bc1e385110f860a0c55240c183ee0fe406089d9138625e44eb8519066a0afc0ef860881830fe420780c08a57047c08e89c91b020f1c1704525881e23821cdc8e105c2272c2c084ad0d810b862ec839b1dd601e40fe82e0895b1b5c19a86ef13d2149417386dd095a1d54295458193b2254c4e542e180320b841cc44b585ce165425a452b89963cd2281c133080512ee08a8952894b396c46584a51e7615444ce858b063e20542958967132a169448888a50ca2263c54685ed0e061b5c25d8db311d9129625285510b36140c4fa892d1a8a1a02289c5bd0b7e3392281c4a50aa217e454844a58b16103c18f89ed125a25fc2c983c304c219f42e886d71c010fbe2c5831f1c9609b46fa8ee90ba21664265858b114a0fbc28983550da61bfc25289ef125e12ec4c044a5894a140c215869a8a0724ac2158740894b25e449284bb13ad0fbe494897d07de279a100c56504010d562c086bb134212921a5c52d05da394c3308e4f107d0d2650c850280c301f403c834906961484030835485230a443c2c7850fb915ce2fc85728b37166c562493593621262376c5ad042e1bb244ac5211e211e1615c88950f0923b6206898a91cb1bd403e48d7926a23945a1812d1631140e5ee8b3f026a3162060c97f0182272a27dc4fb0a06153242ecc77180604d45ac4573857224b202bcc7719ba310c67b8057199d089642e8225195905ee2588c5d02f630422b8c8d717c101b60ff806c840315742b985710eed01a6034820086f70dec51648d796d205c45e4421184223184655816d1851222644488d7189a05ac5d848d782da05c45be440188fe100245dc8bb11de17fc47648bb8bfa17ec47544e189c239220e1c1c303a90f4e1e98b8c81f703ec65580fb18c205c45ca4889971232040bb8c18910715242a283b280ef01dc51d485d844a2ae2425cbb3190605ac627478b87760ca46ec476389560a2c0ff87588b8f0af444145c58b8a056c4cc45c5990605945c54225844a0b7460d8169182915de2e385c50aed12c60b78175184912a623d8c26880311ec62f43d398b205c464a437b86f6056c0ab8c4a86f731fc0b08c16844b056c0ab8c4e842337a450540fb81f632040ac8bb08297120464340fb82b605945c4407790ba0a4c150888880eb008c37c884b00ea01dc44b819911f203560538a3080ef01dc03a8e67112e032c08f83ad155a2a74166407580ee212c3c5814b147e211c51f8835108a08442998805057e16942f686ff0816207c1d4828d044a029c0cc87ad01aa03441e98e43183630ac5958a5f080203ec3548074844b38ec1e0860b107e12c43f9414b80ee212c3c580cb044a165c733837b015212a408f805d00c617d40a587458f5a1ce620788a082971d143b1815302962d22254c3ad18aa00621bdc3bb06f60b9c0ea4225819601dc425878b152236dc55d83bb01f20b6417082e7108a20d410887f3107e16941d485830a26089470c87ad023e2ab2112c4910e061c0439a86ed044a12a224ccabd11762b020d6cbb3189e057c65640c18ca227b203bc84b0f1601dc060889703362a3447c8d45053a2b32060c07710961e2c51f8845018231ec6808ca501f6235c45f840b1d162d74721819a81831e2c4cd40778f1601dc47c8d451392212c20b8f0b135901de092815510961e2c56c8223133634046528a47019603ec0d6833f0c921ce431680c1180e02a4094849900a6017452c807716b92b66086884b0f162ad45748a91148e211441a88130f8e1fcc1d485a503f208542c18f32948f32940a28ad9180e01745234ad9994a05245ae484b8df2212a564c1931b7122ee55e82a3054a22ea4cdcac91197266c152829d1195266e470829913352886510829d0546251256ac92f158f17e4496484b8f162b1c4254acd9c86288c565484b8196114422a85211096154c170830b0da2032c290839b1caa29f653e855095232a444fa4a7d94fa228e20788a295972d0409e8c5a958f36dc5634ac9908a3b743e34ac788a23ca40654ac58b3e276a560c7f305421f1a55ec8e1108a0a7c4aa4abb9a6e0b3255acabb156a0a846d54abb92aa251414d88ba956b2384149899a8f171be43c54349869201f23c5c46308ea1e2c1668451073a117a337c66f1a791e2e231878b08aa065c55a84508693372c1a44ab998c605b46154ab586f211d24f0c5fb0bfa27823c5c46308ea1e2c22882cd15630e746a0478b88c611443c5839b08e91e2e23a8e3301f2))))) (q (q (q (ReplayFast.packedGroup 6 0x10242a88a910bf225fc49688e1057e07dc541400785aa1104065806d003e36dc0c88029000e0b5400f81911b6e00a422085ef11c6026c2a883ab071615641df82e31e8e3922014c5210072238c508869108f20d7a003c06d003e061c16682af05060b542ec8db70322026c0038029030e0e5c23f814111e1026e2d98ee907d5001e036801f0322061c16682af050617646db82d5000e00a60148df7068e0eea003c187093e0644077819309460f140aa809b1192001c65883ab13d60e2c2ac83bf05ce13940ec81ef04ca35dc254863d01ad01b600f8187059a0abc140811f023a17646db82d51a72012437080bf0a4201b41ee83d7076a16540ec8a3c817f0b5422080ca80db007c69c8049030e0b3415782830502047c08e8db70eb207240ec86dd05ce152c1ab40578a3e175469c80a90756013c1f383e9002e04a42b285b9097e14ec183401f85aa007c0198e4300da0b240da818d031217340cf82ff017e1be402b40bf8192003c1f382fb011d01b616a806d08821fdc05f819880db396c16a801f059a0abc0658033078e1764721852107de019c03285370a8a0a3c19d85690aea17aa00fc2d500da06d406e806d05921be400f806d0372032a00fc6f505aa01b426481b503720b242f78267003e015c1f787710a420b541cc8035031611e4126439985aa2cf41cc8479074221743758da10ec10e861d0849887330a242ba8398874322ec14f83f880af06e416a85ef052a21744528a27167a18ea00fc26705aa01b426481b503720b242f78a4900f223a414a801103a6015c0c58ae70742148419f83ab0a060b8c3408543003e2294513863a803f163466e8bab197e33c46768cf70cd21bbc04b801e80af01b413380790592292414a81b511d20b5429084c9037217bc0aa83ab167a0b8c38286810a86289c02b426785aa01b426481b503720b242f783c502aa3a245268b3d052a1c14513863b04cd066e06d80dd83ce0bfc36a406d80da01f40cb8e89147101b637a8f4305aa065c06d8e4903360f6474480dd059a0abc10f86e50f0a0b7c036478594b615841de476f8b7e303a3b4c989130e17fc4c044c98a6e13223b1cf470aa11d5e3b18757126d1d8e2fe85ff12751d5e2fd89388e0b228c2a846ef83ea28d2375ca1704a6094461846cf96b2053c60146c58c12375a35dc149028a2c0a307ce89118d067e1448569051607fc387819f0c1e023a354c40914f90d663548359167d1aa60988147166109665df8bef04b22fe21acc13b18b109361ac824d0ec513262dc82ff099217321ccc289051615a473083988d03008c1df855b00bd19a607e80f518091456083827088c333f428a84608ccf1764795434b86961dba326c2fb07cd183e733877100320ec45d346098ab2157c1f445eb8bd60f922cdca2314522b2a2cccc5d02722f82293c5271c6510a62148b1d025e2f52214c141025a2ce21a5c34b162604bc5e5434b828204b4597433b849a0cea132cbe519160994614429586960a5421445819946160463c40578c76015a1acc39906b20a1c37585690aea365219dcf2506760d622c9cc9f18ee04b4601458d805e00ac5ce4583921204bc6408c6d04b230622c0c12f16b501b603680188a9f27fc5f6822917f114ae09d8b4484cf310c66e8267199d14961d585b30716047c333451588d2119465045099cce234a281c6cb049a136a25dcc6f02722fda25acd01079a3122256c2050a7e0a42252c415082625c2230ccff08fa3292113c9e1044e27921fcc3f90bf617f44ad43ef9b0217641e383ee88530a7445c43f992be17fc4ae434b852a0d2c4a44295853e0a5415188ce87df3bac6e58f2885ab102416a43cf87920f3c623439b873605240998b308737316409e8b3e85ab09f4331829084fb0b5406089b3081e0a44060827d081a06e46e389b11bfa09ac6db83830ee61c74247427d881e030413e840d0b1a270213ec40f018209f4206858d135d09f620787690182103413e858d123909f60dc839b04fa0afc2c6840d12e10e6e2c6893286b70e8c290835a87070e8c71f435183be334a148ce5b05210d2e14a8299117909ce05382731c8d0a4614882d59ada0302148c0c1136603042078291037210344a8898c84fb0cd41d487250dfe356c2018503021a04e409e8be104fa2d0a148c40f05aa24ec4f289d5052204543628d8d0d92262216ac1150ed20b544e38927066a153c1c1829911b90b562d282d50522183c38287250e820ad448342d592460b5434042e199f633e41e58c4485ab0a643264291885212ea13ece890f2d030606085411cb6030410288350e861544422882d066a10a46c7884107521f1c065852d09260d2c2de86e30da61aa43ee425785aa0cf2102c0c1040a1cfc2ac89f2840b0304102840f13da15044bf80c113b2272c39f85590ace2384496852d066a124c0ef81f70eae1b4c68a85150196353c4f442358b2a349a102cd8f018107366e386fd0c1503060e68663039a122c06088130fe6073428f8847106a16946f188f90521073606081cd040a29dc2a882a7042b0b846e342058182204c4cd81cd108a29dc1f78550839b030442288470fe6073410287c7043e102c40f87dd0bf2154423083f9100a20fc0ec884103ce0d42102c0c1108a1fcc42388350b4a204c51088f90f09073606088450fe607341028a770aa2) (ReplayFast.packedGroup 6 0x34e2a88787099a1e22035c0f9002f008c1648016804b335c626825519c9005e00b80070bae012200bc01701a601ac012819f0bde113c2908539014e2a9a012c02504ca034a035c0170152001c153819d033e04a4035844d004a08142eb839681a7001c15680ca802f005c0cf85d701a5067e0038049854e0ab43544017833e00940038049089e0a9c51c80490e7e15a42b382c50a72234c00b85d70492075428e851107820cf20cfca39033b379400340ef8b2e15a472340258a1a13f42828f110049019628284fd1c9213842a683291a4d017e3b485fb0bfa2612012c0250a0a143427e8007054e017c226844f058a01942f8856901de029c31f819681df141428684fd1472092425f8e0680bf001c02f823d01de067c1cd40ef800e017c282850d09fa0a9c31f405f800e012615382ad01ba2b6a012c5050a1a13f478885050a1a13f400382a7055a0124077823d13e2069c1d9869d1b1e03a402f802506f606741cc847f110a22742d5886a834f141428684fd152903be02485050a1a13f400382a7055a049446b82c507660d242f885690b6e092434e8e070696003c12880e701d2017a024c5050a1a13f41d9800700920ab415389f1024a03a40e44049800e0a9c09282ad11ae07240c98307056e0b0c4d385ff1349001e1008006803f0a7c43a4007800e012400f85d901a701f429c88948093001c00f85d9000a01f422b85210a763c4200fc201003d0096012825304a22c94609812f183d00961da8255169a323c0978c6a803f007c0f780071c220b2400280070bb2007c0f7873f0ad20a3c27e83811bc2009474480e9000a03ba012c005000e176400f81ef0e7e15a414784fd070216d410f81e91c2216dc2ac8de10696235c06980df0692009412885c100921544104847f1585034e46b800501d20b141a4825100bf21fc43d85ff1101012648288ff07e2240200fc05f000e07bc15484ab000a007c144828b0ad215d411081ff0c3a06f41f5804900320c0422b405f800a115200fc2a903de034c28a82a903de034c02f8e89000e176400283590b82154400f88830cc60e840d381c886b30d645a843b5984a2c9c0978c14873326fc610437b9dde31c2154c2c9058a001c15481ef0bb200140e483991d1203a4108888307020dec2a3808908f615442de8a1f19390e6600382a9032600140e481ef0732235a1bcc3791b690a0e035812283df07bc100c0070bb208020f7c3bf10de07bc165861d05d6001c733800503c61be443783a10d9e015c1da828285470a8c152885a876b3ca422b4283850612941da8900877f07bc55d80f885070a0c2098415111d072644f81c90bfa17fc45643b585860af4208897287330b0c15e8768872f37dc23a4283911a105c45041ef800a001c14182a90bb207bc77580ca86fb0df456d816502ee298a1cac91b082e24b2189c31305e21a941ca437d8d7610ba1afc3410b8233821a3cd3710de0b321a0c5bf0b7a337a00fc05f1b5a007c200847b0a550cee6da80e884e3013c13843078326154479d85730f910be62de85c119cd0bae71d873e85ab2eac621816b18ed02262e08088850326f44e041c9915217ec45541a7834e278a003c005024a001c16582c50392145406942659dd607ba0e4c007058a0b2c03c800f1b0a00140928a30833b160c64c405f8b02280c0a381311671001e002805f000e0b240e48f2903dd001e002812504ca017c0698349055e176c012812511ae17042a8847b1372152c003863b0bd2363c30181e70e120d2c33982510e4d017e002823500f201f4290805f05920a042ea819d0bcd0a061648295049a175c06e8ad0849b01e403e85210499017e03e852100f2001411a82cd055e17541a0805e84f31c8c19b86e914b9099613282679cb60aba132c0050f060b32126c02300bd08d629c853b08ad07be2298dff08ad072637c80ca833f067c2e084710aa1067e0cf8b39029231820cfc133027a2d1a0cec55d00bd052e2db859d0c5d035e06b85c10edd03be2048738800b0b540a580ef000a047e463849d09b60c9c22f41098da2047c00c40ef81de00140848270833727b42fc89ee81df0b540cd80ef05aa066c0a580050d8a036c138419b829600147448d370331052e00282c5000a052c0c3819b1a6e03e20cdcdb702970014165814a83271d5c56a85508297064c002814b058a034a0c9c0051b0a003c16a8e89089637ca0a5c0050596052a06ec0dd1149052e472814a82a3390c0cb414b8296390c16a8151032e0f643c2415182960abc518414b800a3b146c2411d823a149436540ef8756128206ec63b0bfa17fc3a840d797fa16f4600409b98e22fe409b8cdc80db12ec09f81511799015e3758a1718860954667402987560c9419483e50ab2174a012c42905d5007e240847f16ca04bc0a5400793f2286a002c01f000a060c16682d5000e00d406d8e491cb60b540cd8183031e3a2406d82af023e0a0414180250d22284417c8a6b039208d40ec4025875638ec1c54005800e0b540128005059218242f34005804a0b5400f80071e5e0b34154805711c619340024025800e007c16a802511c60f9c01c8609075628341df402587ce00e443780a9059a067472b83ab1e5e00941f482af0a7609e41be83010ad20a0c33381e7003214740ec81c8800f396c00382d503b6110420c85ef167a)) (q (ReplayFast.packedGroup 6 0x1c3c05f8d810ec212943bd82b106a21e82090c747027e00243b6829903f6002c01981210e62044415b827b0cfa197410387731b021dec0418b84840f081c09f44a58ec21db405b879e88a3341462783cd1a1510ee01c803709ae131a1f6c7470f32077c3b043518e8e00e401b853d1bfe1e643c0876105da0d4209fc13f1cb61ca209fc13f0e5622441f681b907da114477f43ed8e1a1c4c01c803308a20fb438b813f0e5610ec01a84a506d202b438f85f70e31129609f84a50e55114622887171b02102c38a4451827e1cac2288719094a04fc39580ad112111461b084a9027e0f1422d81b908a112a6255870d0962110422287190e2e04fc3958039096a12a438f44b58e2604fc39586510e2112c638d813f0bf61caa255c155156600cc01a80e889530da4252c5f90e4104fe29e871f0e260f5c0ef85390e8637fc38c813f1b160db438681eb0e2d128e71d8dd707760f94042c5950109128620587fe893f22dc14d8940891b1b0c4ad894d1a991206203855082f705ec0ba435f98e230ec0b58ba2823b0eac2d9811d06be183a1d9c3b50765113e1538219146d11363a286f5111a10343d6443381821eb2218c0af1ba910ae00a81d2874304cc3b542038ab22aaa05cc20301710c5e774858b07410c161a78e3285fb0dcc6a4429f85a20c1211eca6d0b9506de2a5848e815b02b42e885b30e7a157c3cd826f0e3a1cb2056cc570b66021c093858b163e0eac0db8085015a136a0dbc3ab0b1616cc14f40ad88820c5a043c0ad047a10ac27183a3010e06dc24740ad8e8608f41d18127015a16cc18582fd08b6123217ec2fd0cc90c2e290853b07310bf6043823c815b0bf41d580ac85fb14841d182fd090a0c2c2a983a3090a1d0c22d40ad8856049c2c58b1f015a0ef211ec743074612142908c9b05fa397c21885e308b608f4389871f0e2e1cac1eb86510e3110c63328950885f202c42c883b10621944428442b92a219941d184fb010e0d6a112c295044910a62ff88f288270a5c14d88ae8803045c1d48400882316fc5d244019bd60cd435e865e87df045c21883351c050e861d085af0b6611521f5c44d01810f8615e89aa809b013472d89ae809b176c02643dd81ce02c41e343d98b66162c1d5877684bf07ec2d481df04bd045608a87dd07b21bd420287d687b3045473287dc87af04543ee8e5b080e1f9208ac3d70fb636f43d1842d0faa04541d48e5d0af21f4c20585ad0d7e1f5c2018309066a1f621ebc3d706a61f9a1ebcdbd0faa1e8c72e843305760f5c20584eb0fae17e46c683a30a421f8c3838e550d361f821ebc7d51cba0a5c3e88dfb0f710b762fe891885470a8c16e40bf800a122c05f43d1853a0a6439d43cf9b9a1d3a18dc00501aa0aac18d43378ab615b41de42f59a4a0bd2184c3370a7636047368ed90376254208ac115022e1e8a17ac6f70611089617a8aa884030ad429a87fc82eb218c4158201111505a6112816902e90f1e4f88e631a790f062708eaa877f25d44e781df12410b8617083cf096905f60be85c10cd509e616282868047008c13c404b8046012a077c02301dd01860118060876b008c3334273804609ca0e6c023039908ee011823a8767008c79b43a1804618421cdc02309e9037e01180de8703008c1c0439980463c421cbc02311650e5601184be80cf008c033437b80463baa1afc0230c150d760118e6a86b3008c1d9434b804614421a4c26b0e390d063db85f90f65084615a8808812303ec048821085fb148472a42cf859e0bca15ac2b50cb5087e10f82fd0f6d0a9627e85050a990a8e14e82a51199007e151801f10c10a8e00282a286371174220827c862f008c21e85b3167a127406f84d907d50c1e1538246833f15540cf42fd886610ac3d542f98a32145c3e042f58fd61efc14b87ba8213399c08442dd93460a6447542ad85f2144c68642a986820d7c681429f815a1b2a11ac235115909966c280ab051109266bf89fa815b008c08380ad0aed08f622e827c843f10cc216883c82fb05f45d6816702c62df20becbb7197105ee2f48a7082eb089410f817b05ba30520b8c977129e098c4e9416982d205ea0aec15d02e205d40b4817d170105c60ae85c518c605c45cb415d847a057418d8c5c82bb05740b38b84847b171465642359126226443688810ca2229a08fc11f1679087e0ae84b0840305542e341ef8b5a0c5a0d3c42307a1067e2d486ac833b293c5184151862a0bd209fc7210bfe1c6a08dc7470f32082c3b040f984da2ad2072c3df01c9009e1e6802681ab1174220829081a7149c2f24061809601840c8801701f2012c0308191002e001c51880d307c20bf411b82cc81a7012c00b806103220352025c06101a60544025406181a6012c00b80f91b9608d403040f994a2299c09f8a8a81a736dc025406b824a38c46a1404b802e166c204806b002e012c1668007047e041c6c7873f0ace37fc29c85970bce08140928d431cce13f4069854d1c7e0e541dc8d7d0efe1cbc3ae8789057a1dd2069c54b143a3b441dc80d306523502025c0170b3603e40358007002e165c2f3811b08ea1d8c0258d411b820b8c065411b802e0b32025c27d009601d207cc06b002e0b3400381070a8a15242cb85e7032603e431f8d43033a0ca472487631176017c549811b054a0afc3d0419d86ba032a07cc5d90d51) (q (ReplayFast.packedGroup 6 0x43c06f88de822304445e8812f023e2cd40a682c918ed04c607d812f089a06940b9412f8222113408f812f13e2235c721814302b904be08f844d18ba03a4721814916690446226811f022204c446b89f1025e04f45a1412f82ae04bc5934131822204c20b9c1010b160e5a098c11f0f0605cc58c8137026105ce09d813185922172088c44d023e0444721813102e6359c4748101021e037c0d18a4905aa26544b3813701a22f0a0d1c2c902e71134721813102ba03a40a1c0df1d8a039a098c9f10f0603a207dc44d023e050c003801701f637bc1ee8173022226544b380d1188604dc0988bc30f0630920b9c11f0286005c63b81a31c862cd40a3814d02e631720d1c11f0286005c00380fb07ba154422680e9111237742e0835e82e71e0c5e841438aa2113408f814302e6068c028815c834b176412d41a3889a050c08f8e4300a2235a0b9c169021e37747b881731c862a120b9c16f178604d47218b26828727c43c18168821f212c087817302de2de2087cb8502f2305207dc11f041e1e0c03040df863e047c12f80610b76113407480fb078a050c2c981a30ae232bc62e8a8f01ee0fec08786b30c5a162c1ec80bd01be08e440e41a3889a047c0d1812d02b22db20d1c11f089a068c0d2825f0286164c03085bb01d203ec1ef83c517a22e1463e801d00560c547698a750b160f6406f823918e207c46334143875a04c40a18bd0863f11346ff82ba82cb0f4c0ad816517050aee15d82c1057a24ba15dc9010586260212fc20f05962cf2107c11f041e001a12dc8bf14e9083e2cb8dd6823f0f5c08f8841041e363c423411f84b6204c1078847100a047c72d825f106a1bdc3bc882c84bf0acc4cd825e84b7083c4238805023e055439f85690b6a16dc420883501a2096c15383c703ce358c1eb425b87a2083c42387430aa215ec39f85b7106a16d44208805023e1fcc109826307ae0af41d483f6841f047c2f482ba823f10cc18f85b31bea20143f98213089a047c1f588470b4e0c7c219844b105a14c420c83d7056a083c2f687010cda379c12d431f889a047c1f5884715320f4208fc433063e047c2a8431f875e211c2fc83d08577396c42386f10aa205542048421102620d415d85510b66049c2c583ab167a127418f826f099621041cb87668843211c21c84091026201410b84368813211c4028155084210243f98213086f0f5c16085a7041e3864380866d1b0e096c6f3883488130554210880504da113c7708b3d1b9a27c41eb883508aa30dc107c1db03be1d94420419f841e034421b82ed033d0f4672d88448787053c71b427b977e08a45dd425d822a12042cf85ff086620143e382b31b12034410b867b0cda1aac12e85c10c2d045613d8115106a0f4441c427b84f61d0c41e411584f620f440883c30e86045441c43c39cb620ec408829b0f89045608a88030a72362c1a082b3042e0f0c33e867b0dae19b479e8d8f106d09ee72d883b0bf220e42fd827b10690fb63b8810887a317fc1e0ce5b1075000e0018e9885bb10b471040d58782035416e891082270f0406a8911022603541eb86f514c9044e2ff891681ab102406a890d07ae0c24485841707d9035606a886908320f4448783c106c20cd422d83d702261bec36086d71b1e20542078e51122e148c48940d581aa0f5a204ce5b122e0f041d785f912310f461e883ed9cb6245a1e8c3c10bfe17e4488835312310f0648a83c104f7081c13d848e8783245472d89170e8624642fd89108763360c2cc43ad98ba04dc5f043559cb6209a1a0ce5b0f6a0b9c3db835506820b9c3db85f90f66081c244434185ce1edc1a083558bf611321a0c2e7068202b4103848f073e116a1a0c34105cf0ebc17384490886113472d87b50bfe237c3d942e79cb61ed43a187b30bfe113429c82e71cda102c3d342e79cb61ed43a187b30bfe11341a987ab0f52132c39f85590ace16d43d886e30bbe102c36983b90f4e0d5417387ae8013002425b439580120f021a4c00906910426004810880cb00240324351801217320e6c00903990a6600484e0851b00245584075801201d213ec00908f106be00481ae84f700243c7420780121992102c0091de5072e00481ca827f002438e412980121722090c0090df90476004828c823700246be407980120ec2039c0090a15012e00483ac807300246a040198012006201bc0091c9100d600485ce806700cc685847d1a1100ce234846a80470e54091400d8616008a004c009081e04fa005c20508990026005866300161d1c01b80350236002429e873f07da1d842db8781001a0f84398400d9ade04fc01a80051362111c0c3804a801304fc004807900161d1c01c800d0f4200cc00282a70ec20afc03983ed14fe102413e4073827e00dc5a68153199d00ce3d087470e620b0c08d879f0a661cec01c8037001a00cc263843b14fe381426587930f0215f442187030e6a3c8416c820280671d84398873b027e002403c8747006e00cc01a879907da01ca08dc73b027e002403c803300161d1c01c8037006a0da43a187990f421d841f682bf02361cc4039c6e70ef636043b98073160e2c940b58ab3165d046e09f8039006e00cc00289b104da371c6fe81871dda06e466c811d1391002e09f80390016396c1b4876d07a2046a005ce5b0e76002c00481291cb604843a3876d027e) (ReplayFast.packedGroup 6 0x7047604071879a079202ec0991b6e283a025c0210d0e00bc543806f14de0b640388a0f00ba25b4771804b1c1602d2038c0210d0e00bc543806f14de1a2c30f86190c92010404c82d908e605241a28ee30356014c0aa867880df15ac0158a53005a125c24a80ed014a12f41e6860515d22b5c029805914560dfc047402f805e00f618c8ae2805f1a0c31a86190d461a1c32180210056294c0168497092a124c0178a41014238dc53d86050446014c002803d14de0254507805500e201bc5158d9d06c20bc456b8e5909ba2ba456e839308ca2b8a04ac02f0d0618d40158a53148238dc24a80210d0e00b424b80a10c0a00f4039cdb714dd00f6520813500b204ba017cae30042186435986870056294c020803d15d200bc3c1845d07ea36a41e685bd0b822b5c5768abf064e01ca01ec6190d6600ac52980410796119c1fa402f8056294c0168497092a061c0c68a6f1456029401e402b80821254248802f15a6025404f8ae90056290405383c501462b5c571831905b6186435983f508ca2b74192870a814700ac52080a7078a00bc569849309220794349861909fd00ae04a804314de00bc5698021092e125405180f1031228ac01580590c0a1a1c07240f1812a04040178ad30082387c1e280f10d662b8c18c868507e903c60178ad30c32039607e8ae2813f0254080802f15a6124c0c580e51c3e2b5c1e28ae3062a0b3c75680f0812b00bc5698021092e1254543809f02aa043c520810315d206540c88a2b14de00ac04a8059014604b430286470351043e0178ad3092a124c24880a7078a040c57483df15c62b5c18c8ec28207040c2368a86820704c4537813d1482029c08183c5021e2b5a09ec09f026229bc0c88ae9031e28ac0178ad315c60c64543804101e21864324814509ed04c60178ad315c60c645438131148203c43118e3c826300bc5698ae3063212542498491014e0f140818ec315ad040e5438131013a2b7419281028263029c1ed83e3078a00bc5698ae30632027c0aa8a87008227f424b8491027a088c2cb823b06ba2a7c11b8abf03e2193c0d8410f805e2b4c1888493059e1a5404f8a870082063c5158ee5159d027e5438ae3013e27c4520802f15a6010418c80f10c321a0c359863507ea38f41e285f514dd027e4f88a41005e2b4c249814515c60c6423480f115d21a1c34186430c6a38f45308a6f013e17d450383c5059e2b5a073c2d106ea0d3476084c1038e13e41a5403d80b21812017c02f065200f43858a86807b2b8c0178131157e00f40538a41028a068423f811f008212242e082fd15ae0c541fe86b90cb203dc2a58aec807b00bc0988abf15c611fc017832902060f1401e80f30642039c57640f380820fd2073c261148203cc24b849101ce078454f40e7895e292a01ec02f0652040c07983c500821ae435886b50cae1964321864b01ee2bb401e803f036500f652080f3034200bc24a849301ce0bcc01e809915ae043c50782d114262a7a081c0ff006d03ce0178329028a290407f803902522afc5768ae301ee3c04759402f95ba03cc55f8103150e0274571831d08fa00bc1e28141028e05145204147808227c40aa814390420fd20a0ca8715ba2b8c23e831d013a039e5718a8700820fd435a864b0c4100be0818a8715ba2b8c23e809d0082125c24a80a7148200740178a2b0056039c04f80af14de04b402c81590285039e0178a2b0056029c520801d02062a1c56e8ae308fa0c7404e80f3157e010407381550282192c0d58005048e0a420a0c0411c46185457681f103da2a7c4a18aae805f029c5208103150e2b74571847d063a02740798abf159e00bc07180e7009e05040ca8ad7090e0b446a482f502122292017c01d002a02bc0f18a6f155e04b40ad802f03da168a0a1c6050c8e06aa081cae3020203cc55f8add006e0c74080849509260cac1918aed15ae03dc36d864305e60d8c1e2832d15d103ce081811b14222bb456b80f305962a1a079cae308be0c3c56e8497092a124c248809d08fa03cc52089f1014e0f1409e82f3044608fc3498a9f0ca607cc0e840f395c62b7423e809d08be0c3c24a849301e6283c0a18a2b06ca0c4a0a1ce9702832b8c56e847d013a05540ca818f15d229bc1e4812d0f2103ce5718add08fa0684081814101e628ac0a18195090e047a0a1c1030de629bc567815b068103ce1b280f302aa05643798a6e827b0554002879082630ca422f410f892e124411681d081fb1254248875a81ef124c24885c303ea0c8426940f1892a124416d4043830610c2020c041157e03f457140418082290407b8ae28083010c4fe84950926010434980f114a6029c74483c50b2e08dc179835d15ad01060208653021e3a2452980f181e22b8a087c4970922088c11f810e825f28ac7218a0e821f074454f40fb94122f8206fc0df0f0603ec0878db71685043e06f89f10f0603ec226811102be043c09885b31bf239640974131889a237c087412f9b6e2c2a088cdb7164d043e087811102c6059c5938e4316f104460d68e4316c1043e6568c25168605e47218b9081f71e0c4f880df089a03ec087811102c636e40d64111995a05e46dc8b90821f037c0548e31024a043c03582871a6e0d9a087ceb7062d03ee08f8c25028e310c75b8317089a313c0b38db916f1037e0978783026203ec088844d1c86)))) (q (q (ReplayFast.packedGroup 6 0x21bc0dd80c901560a2416581b91d1200540f1800f011600b408d81290d22089402b803f10f2219c4158bab188631dc6798ced19e20084677402d8022002443782c90376032405582890372003c045801503c63a2437c82cb0ba200b401e822505520b5402b887e805b06ec0088009019221bc16480ab05120b2c2e8801503c63a2437c813f1ae20894016803a80130bac00483bb05ca0b2c02985d100960b2437c8011037208940ec802e80a706ec029404b8376012c029c11b0775012e16481bb027e0a946b48286808f36dc5244045858600aa020c28904423752017c03d0056337467b85bf091900ae2a7879c803727c410e8dd48023165c0dc82c905961be4015802f018a27c40088341008a120c6e0896d0772080c03582890ada3ba40048041008e0e6c2f8835f11123c4c00d40478682016c22d804707020dfc2a3832e808f178401f4045802206e416582c9005600bc4f880c512da080c242806b051217cc0048041064a0f9c10f8451022901061eb834109e20af43fe403d8c7605d40bd85f9151100460dc82cb059200ac01780c50b2e37044b683b9040601ac122811d1dd200240dc89f105921be40dd83a50e7e121422d839506120754008808b007a289401fc17b05a900f615180270bf21034140402f8b2e077469e402d80ae0aa44c2841712dd00ae00481bb02360b2c01585d105921be40dc82e505c60c8c194802d1c9a09143a781cd0e7e27c401789bb0076016c53487488077015c1548808805f06e44f8807d0ba200bc154802702a61784550851316c500be151863b00ae33c45ac834312dd00b603e82cb05921be40dc81c303aa371c008812b13e2022c0168a25068100b62e88889146614042e085bd01b100ae16482cb0486292c1728008804f1ccc468829d11dd00860b58026803b066c2a8401b8b821402001c3ab094500060108ad3005e00045208ae3007e012c01d803d150e000c5078305003a29ba001cae3000229040178045007e00ac52980a1003600b40208497092a124c0a783c3000618ac02980550c8628ac26e80470119012e571803f0056294c0008a410142006c017802115a600b424b849500b211dc31c86070096014c02e405988ba0114571803f005e00ac5298041007a2a1c2418ae902f205bc5158a6f00b2018c26e8ad6809700ac5298001148218b41e1404595c600fc0158a5300022904050801b005e0084569802d092e12540aa84770c7218b430380531d7a011201dc495092e00ac52980011482028400d802d15c600fc23b86390c0e014c0108ad3005e124c025836102a22b5c1b98ae90076017675e8a0e809700ac5298001148218b40108ad3005e0e9c022c3c3141d00ee0158a5300022904050801b005e00b41b083771456024c02a817900e10006571803f005e0084569802b14a601044fe84970926124401d8a0f00962a1c01e84730132052402c879103562b5c02283210c8e1924325800105a22bb407386130ca61ad419f8339155e0fcc54f81bf0b76074455f82230a29012e0108ad3005e0ca4082803680770084569803f005e0ca40158a53069e38cc537803b150e0414474403f878a012a01dc473074200fc01d4059862a1a5c02e404b805e0084569802b0096294a00dc02f00422b4c00d8969141d012e1e583cd15d20bf456b402f805e2b8a00ec02b14a600b402084970272029400e84950006016451580bb0c56190c0298493140a38d40aa8ae9011a38bc023c36105ee2b5a017cadd0056294c0178a87008e01bc05080cd00962902037c02f150e011c0398add063a00ac529802d092e1254037808f14de0254515809708f603cc35886b70c0a1a9c04080550726283c19f8e32812b00bc5438047011e0614537408f8056294c0b68ace809711bc082831d0082012c1fa407382aa00ac529801d003629045078e43145605ac537886f1c661b1c0e5406f808e00ac529806f145605dc5674047805e2a1c56e80471482041418e802115a600ac5298041092211bc03980a514de012c1fa83c507960f340678ae915ae061c3748dc510f9012e18e802115a600ac52986b10c860174025406f8056294c1e5806f15d101ce56e846f008e290418e802b14a608c40178a87020a0084569802b14a60f34025ca1115ad011e0108ad30056294c016801d0142011c574804b078a0f340378ad71456352404b836100e2015402c8073141d01c624b84951a55012e0158a53063a1b34320869908de03ca023c02b14a6028418e83cb08ca08c2017cadd013a11f40178a41008e00ac52980a11a8d00be0158a53005e012a037c02115a600ac52983c5079a3a8456b404b95ba06840258487009611f404e831d00422b4c0158a5300de0f141e68ad71d4235245158361088a023c3148ab70d12191c1c98241068601c2047c02b14a63ac475f807194de2914507406f8082050a02ec49509260f34179404b88fa11340108ad3076e124c08f80c1026600140a48a6f018a283c78e80d309a226d2010c495092200843ad8ae2807b00ac529815702be058c5378a2b1dea2ba2010c03d00422b8a023c02b14a600be0b08ace804300bc54386830c6a00ac5298021148202840a28a608043124c0158a530d0e190c0388ad700421a0c0178a8700de29bc3468659005a01040258107157e03dc576805d008e07c40f68a9f155e) (q (ReplayFast.packedGroup 6 0xb2c08f8029007e363c2f78043822a01042c585568083150402185ff109e010441740439cb6150442888310083069c1eb403f85921be4004800f023e06d4165802d805a00ee10285d0805b016c2fd89a880530b2416583071cce006c145828903a613f42b08367005617941fc401d801e002416482cb003a047c014802d00360a2415a83670cc626a442c402d85960b24007866f004a062c72d822500ad00a600e803a804b0ebc00a401d801e06d401082c90596001469e802f0ade009400e8056804b001409b806d1a7a15bc1298251182600760c5804a803735440c38e10802b0f5c15a802c801f0b2400a8e6703c6005416482cb001200840078307003a00fc012828b00360714015401b8592006c1658057005230ec66580a101d60b2473382cb017a18c432a81d31b6e32f40e78b52805308ac24685c10052095462640258ad2158400d8e670bb213f428282850d3a0d642f285f103a60724015835f004a123201fc01d0592005400d8e6705960c1c007802105120a1c6db869d03a6015c015848d004a2d4c61d8cbd1996053405c402580ae16fc014825500de314200ec2cb06ce003c00a82cb060e007416482871c620a2200ece5b0592006c00482cb04420a1c34e80570ba212642a589cd08f6009200dc0430081005602e8015001e002416482cb0036337400e8d8f03ce332c0ef8dff0e861cfc02a8e1f0ad230ec69e80d1156a27742ff89de803b003c165801b0592337400a803f03ce332c0ef88150012007400f8ab5094e17ec4738958803b205400e88bb053609244fb403f801e0b2c00d82c919ba002476f81c900a2387c01f8c3b0aa2034454089da80a30b2416585b9044a165c1e78243043613142578754807f387c6d8822680370054007800905920b2c00d803f00b2085c13f867d1a96018c02881db1b9a079c6aa802b0a66255c76f83f880c7363c0f3805180a2015a02cc0591b1e079c6ef881480b3018c0158dcd00b1018e4a289490bf6252a02cc057199e040470f81df006e0bfc40a401b802a003c010800905920b2c0318071079e006c69e8243003e15a402c8c3303be205426284d7149501c61158945129217fc2fd89470e86252a031c00900a2005403181fb001e002403881db03ce363c03b8ab5094e169c213860c80e300540318021045603d400782c9059601c412a8029091a01cc319867704d210fc0fa8cbb19b601ae16482cb00d501ce14a874c80e308ac619806f18a216fc2e8848c80df07b411580f5189a170424682690ce218b4329849b182a01ac61781cf022101ae26f8a4a80c7003c010800905920b2c1e7801b003e016461981ed03be018c6288c4d0112152c6254063845603d42df82690cea1abc626832109a9016611580f504aa00a402c8cdb03ea09a4338862d133d016666b80890a962732014c5c119ad0056010805900ba018c014822b002a044a031c00f00120b24165803f00c601ac0158dcd00ae10ac6ea406b91ea23cc24685fb0e8623da031c263085223d202ec5910021016609280588053002416482cb0051016600782cb0592026c1eb40299a7a15a400f873f0325007e1648aa2802b104c47a400f85960b240048029001e0054183801f05820af433180591aa21d0c00383d680b323dc49d82a11169007e1658029059200543318307001e007c1a0401585960b24014800f002a014c02ac2c905961cfc78185691a7a01da029c2bd0566044a007c053001e015a029c1e303ce399c6c78015846605d2007c0431c3e375400a800f0162078c045828919922e8410481131bfe141a01fc2c90596006c01780568053094c01082c9059600a4115803f142a373402b403f80120142014c009059600a418388710cc600fc15e844d10ee00f443a403f91ea23dc479803d8bfe1d0c246402985920b2c01e82b10a0e0acc0148864807b0b241658113057a0afc439888b00533aec69e402180a6008402182c9005237540588289001e00fc165803d0ebe09445e682750116016408940538042010c16480291baa02c414480b3002a0b2c00d8e1f007e00f43af8bcb17de09d408982bd057e21cc44582630452052c4438beb0b12075a014c02105920b2c02982cb007a00fc010818b00aa0b24004802880b309441048b6a80ab2fd41288bfe8053040401b811f0312062c080802901c61dc420d8114805317bc01489310839014e0c58101000a34f42b7804b81de165c2e98a11196500fe16482cb004204040048a43037a1874605803f000a165c69e824301de00dc52582e50ba500fe004811f08ce302201ec0210086002416482cb0d3a0a2c01f803d180600bc72d8224807f04040de83cf000900f6010804300770b2434e828b03ce08041eb8d8f005b0ac440d402180422f1c01082cb007600f41298bfc80430b2c010802f1b9a00ec01e82c9005a1a740048055009600fc2e880d7091a1544233827b04a6014c5ff8059030e0d0202cc28b179a09d440b403f807e04a202ac03b001211ec08f405384a605b40bb8bcd030a2daa025cbfb04a62f1201fc1b506820af41eb403d80123024238811e80770b2c164802d004200bc72d82c9052a399c0f1402f85920b2c1e7402d97ee300c1298bc0804309640108bf304aa2f0a010c25304a22ef2008c2c90bcd00260dd802d02360024101873e80130b2437c80110012) (ReplayFast.packedGroup 6 0x11746b78007017a16dc2ff8838817b11742d785b700b235bc00383c08177077c297819e8173000c08f401d9cb6007205ace5b14e502ce72d87488037396c00d40b19cb610ba02dce5b00b502ae72d8170814f396c0c940a59cb60722010ce5b0041028e72d80dc8143396c1fc409f9cb6274204ece5b1401026e72d85008133396c25340979cb6260a04ace5b12d5024e72d897a811f396c44c408d9cb6249a045ce5b1325022672d89c6810f396c42a40859cb6274a040ce5b115101f672d89a280f3396c4cb40779cb61f32039ce5b101501c672d881880df396c428406d9cb6241a035ce5b12ed019672d89d880c7396c4fb40619cb6261202fce5b126d017672d89de80b30a9c00c40579cb60d6c280405580061ef2013c0270f8101464118cad08fe342a025c3a90b3e124c6e184ce809320bc41985f9008f396c41840459cb62162021c6c91b221bea020c5ad0bba085c15983a909da0b741d486be807f0f4c0b28c7102b22e8a00cc01f0086006410c803904f213f428282a51bde00fc19380a90081010e10c85971a7a092c13c826b00ca070a00cc0450b2e179c00c82150006007200cc0190e7e1b7c6b7801f0ace143c1358349006e0e7416b83ed08a500666a180430432165c28781ff03fa01e4032803703aa0b5c1258019015237ba022c349003d010e13580c7060d010628781ff03fa06ba011cd3704c90016138801e80070024007800300c2123c09f831b0a920e8c03e85450046031c00240238012067451c82c50d42042c057828307650016004800f0006018424783a500720b34004800f00060184247813f0186396c744831b06f215141d18549055e176401180e91449000e00780090912118c2a883af00820b1402484630912001422680431d12168444b823d0c4e000a021c1691b7205f2020c00909120ebc23180750756067437c801f0082072c0654041800a3a2469b8169089900fe135811b0a9900ce0198cab1aa632b201ac207091e0e9401a40278dea1f3401387cf0a72010408f80871cda00fc6c784e4808317fc3a187ca807f14e42eb824d136d009e01f8587010e009c3e6403f8f9617e437a87cc807b0c2c79440298012123a006ce5b0ff200343fd840b080e1fb4014811e80770c0c77b402f840e123a016ce5b0ff100ae71d83bd077602142614029810e17e4246400d87ae00ac01487f1001a15043f787e91b1e1fd41c486d90d3e0e443f686f5080e1fe2015c00d0a72362c08f400d8052175c01587ef1b1e00343f68e5b08161fe2006c521001900ae1a080290fe21fa40158d8f0fe900ae0f581df07ad00a61a9811f1cb600f43fc40278bf6047a007c743001d002e005811e803f00241664011832e03a41a0400f8012003c2e8854b08ea151c2a1801f0022049c1cc811f0182002c15d80df15b5007e0db85d0801f0024007848f00220b140048074801f00d4271826f04da0b1400881271cb6002409f839d0a921514194832500ce0da400f858b14aa09cc1778d37032e03a422c8235001e01dc17085fb1135007e52a82ef0ad234dc1444011967a00d4271849c801f229407c844d1756327c0ac8c768013007c3a18e5b0022003c00482c90596009c00287830ba201ac0148415120e25044408045131100a649f844d057600aa013c80d100a17ec405401f8022003c004805d003e0ebc0038805101600962ff8808803b29cc08f401b8036007200fc009001e0082008c011001e002416482cb0916007c01085d70e7e37fc1d785390ad2093469e81050f0600dc01280bf05c609f41ab40258ffa0974405401f8596007c082803a8043017c4bf8a991301006e2ed801b05420a5c460401d918a25ac149894080230b2c0088105060d006e24f893c8023165c16482cb1cce371c10c824500ca0752007c0210592006c004800f020a06f400282cb079e007401280110bae17bc25683af0a72029c05f824d00ae09f44e6847b121204ec6398c1904a63202010c00f020a0b2c01d4011803600240078105037a00142cb801105920b2c1e7801d01ba00842a882a300ae062c67a846719e5008600d8009001e04140de80050b2e004400e80dd003600240078105037a00142cb801105920b2c00e802119ba1704679401d803600240078105037a0014155801c804b00240078105003606f40c182c90596061c2848025004e015c1d585ef000a00842c781d51c9a0fa2010c0090042266a013c1e90b7235aa012c2c9003600240078105037a001416583cf0012003c08281bd030e0ebc004800f020a06f40c182c90596015c06086f90043006c00781050596009c2fe803b0545006e16486f90012006c08f800f020a0b2c016801d801e041401b8009037a0b243b88109008e0b7c065401b9b1e003c082800905920b2c0de811f0bde006c021400f80120b24007801d030e008408f80251b1e35442f78dbf00820452012c00f004200740c3818305920b2c014802f004a399c33182b503c60e1402b402f805200240078021023e00740c382c9059600fc733804703a600ac39b841f0ff500a601082c90596091c01f4021801e00740c381830042002416482cb000a34f4123801f005e15a46db802900ae17cc06e814d169a2c9c12a8b52803b003c0da82c905960074002859704860d44525829905ca349a014c58f0435007600e800f0012))) (q (ReplayFast.packedGroup 6 0x11401b4013800e00840118013002e002422e8dff001e006c3ef4017801211746ff800f06e60072009c009000e008400c800d0056008c22e8dff001e37e42b480131cce0a1c0e98387059a0a3400d80a500123b6c07d803d045e0282009c007004611740108009003200ac3008dc11bf2158c0168dff001e01a4095801306f6074c1748ed10a96005a016c00700420024015839d05f60e1c6fc8569006100ae015804f0de5008e0108007004610f405c40238032001c010800d00060024022802b07ce008c08f402b88be0b32006cdff001e00246dc84b915923bdc01d807b06020fb4006802e804300840138023800e002424783a3003e0c943ca845f0072355c6ed4021800e37fc1d58019001200841668023004e04fc22083a3020e355c3c54027800e00966ff802880470f9c1f280af1d690086004848f00320d1c0108007075638ec1c584568043001c1d5801907ce0f940578eb5003d0076028801b8042029415e80a6802f028c3ef400d88c200cc00b80990082006c15f80d4800f0064001800f001200341eb8035000e00740118d6900ea0eec143848f05b21414090801f0a960e7c015820d04c202c41ff85e10942009c2fc8213071a2132011c003004636dc00e8035000e00246b4807507060a1a011c003006a0a246b4801d8006006401a8023003d0066001800f003e006401280351bfe0072012c0090692123a00bc017005a123200bc09d091900060078003003a013400085bb002e37fc02940018006003c6ff800700020092029c007006901361d78029800600a2025c2031dad01262208198808f0dc4169833c808b0e74498404386de095a020c099016e006a01ac001022900be001811f00020e7c6ae8114802b002419d4001806a0004022802f101a00540208340802b00d40008045001e215c2bd80b5023e00bc40682170f9e07e4059801504ee010c33d4015806a0052021c1b9042e011428c81f904ee19f408c8833008a0ea4205868f0dda20a442984910c6e2132000c035000200a608f800f0169000600780290b4a00d40178043074601242988435009617e417c87cb104a0a6c0008703008d0006198802f0f9607e432e87531e3e1244000884f1092099c2cb84b2809700d402d40438052010c0174047805e1d041eb404387ae139c15c8533008617e43e5882f0536146439286ff066a13ba021c3d70572011c39286ff1ab6346c1f78529068100a61cf8028806b00d41a0802f009a01cc10b82b307ae07ec08b842d008634840c08333066a012c03f8355008e29e408f404d880e002c08f40358a72003c01a83c5005e362c12e40358a82011c6c7806f05da14b4005811f0846003c04383f107520dac2028661071e1df41aa402f80a60154029802f101e00d43fe8057022a16c440a865107ad00d6026811f00a600d458f805280af013408f80ad00a500be026811f00a600bc026839f023d014e40b804d023e01c42fc800b103501360298817009a01563a1881a80a717fc038404d8bf601c2013c0770816009a025c67f0c8a19ec355861708e60344212817e807f084442b403d991230bc0af8b98805b0a84149807c804b000c41c400b936600241d785390e86001c6c7835306da00b4012800b11fe23f4481806d0c36102c2658e6d11f5002e003802d00a60db41a98d8f0e8614e41d780251b6a002c2fa80e107620f5a012c1e71b6a009401e81fb056e00fc0258deb0cbe1784274404b808227142f0820a807f00fc2078800807f1784312403d902a00f44b289630816186c1ea8960807b0af40ef8c8f173e057c041808d132100960128815012a022c05d8078804b10640fd82b7004a024c200806a804b009402e87790111009615b84190096034404681df013e045c021400b824a03a2003c73f0012001c0058569051e143c1b6853f00ca16bc2db802d01d2398c01f809114b6170402b400b800e26cc004802d000e00f42db85f50ad20db40328025001616d402c8d371b6e0df41eb807300de02ec023403d8ad2009401e82c7050e07fc09180a91c7500f62b485b70bea001c1b680650b6a0094086800b00b234dc6db8d6f083200b41be85e107ae013402a803d1001013606882bd058a310a025c06100c6020402f80bb0109009600389b3004a00b600182e6804b009400183d6804b001c2b485b70bea0db4032810d0b5e002c2da802500aa35bc20c8d57061a00b4041803d00c2025c30d82ed082100f60fb851907520cd4201840f0d821a3c403402d9002103c0354025800e007c153856906da01942d7800b01a20af45bc8c3b010602ac1d78569000e0db4032800b01a20af45bc808314ae16d42d784190e9607a42ee83e1049e0efc2e081ee800f0ebc2d78059000e01342038087009a01642d78007004a101c00585b50bae00b4037857f042610140258355007a011a012c5af00b2001c02680250b5e01640038072809b16bc026408d9866398c66b85c11995002e2db80bd0016236400585b50b6e15a41b689b311aa217c46188db1162020c15e81df00ca079c5cf40659ba23464147400b817a16bc005804d9ade0164003811e801716dc005804d074600a2005c0bd0b6e019400580650b6e26cc205808e80cb02f42db808d023e105c032408d8a3616d42db836d017e102c02e808d011207dc27940bf881a200a05ec5af00b2) (q (ReplayFast.packedGroup 3 0x123c24483a307ae003408583bb066e02bc0c88047076500362478489073e0e8c06380a904ce0ed402180470506012c3ca80b1002617e42058824800f00140008009091e04fc1cf85450a92000c00380c701fe099c2ec80670021001e0018009000a000424783a30a8a04fc1eb8489073e152c00582c5001e042c1dd8e3b053e130c00680b1000e00fc2fc8013881620a2006c00b0f2a1e94003c2ad013500160048007000a00941d2848e800b001422f801e800b001400680030012009c247839f002a0d02002c00d000e37fc0048005006e036c0248028800b00640078004801b001c00c800900420034009844b0b0a) (ReplayFast.packedGroup 0 0x6003c0048005058a0004005848f0a9615242a2813f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21141 : (runProg 6 (evenMask 217) (s21141,get4 s21141 0) p21141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h45 h46 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21141 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4802 u78 78) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5958,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u46 (R u45 Z2304 45) 46),Z7126,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z296,(R Z4964 u91 91),Z296,Z296⟩,⟨Z1479,Z6294,Z1479,Z1479⟩,⟨(R u64 Z2474 64),(R (R Z7365 u95 95) u108 108),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3596⟩,⟨⟨(R u68 Z577 68),(R (R Z5215 u87 87) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1802,(R Z6682 u108 108),Z1802,Z1802⟩,⟨(R u117 Z2743 117),(R Z7760 u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3883⟩,⟨⟨Z731,(R Z5493 u91 91),Z731,Z731⟩,⟨Z2023,Z6917,Z2023,Z2023⟩,(R u57 Z2951 57),Z4616⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4843 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1280 121),Z6038,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u45 Z2405 45),Z7191,(R u45 Z2405 45),(R u45 Z2405 45)⟩,Z3380⟩,⟨⟨(R u1 Z389 1),Z5040,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1518,Z6362,Z1518,Z1518⟩,⟨Z2560,Z7447,Z2560,Z2560⟩,Z3689⟩,⟨⟨(R Z646 u78 78),(R Z5265 u87 87),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1838 4),Z6746,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R u117 Z2782 117) 120),(R Z4040 u78 78)⟩,⟨⟨Z758,Z5579,Z758,Z758⟩,⟨(R u120 Z2068 120),Z6982,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3003 57),Z4732⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4884 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1331,Z6129,Z1331,Z1331⟩,⟨Z2434,Z7246,Z2434,Z2434⟩,Z3430⟩,⟨⟨(R Z466 u42 42),(R (R Z5088 u86 86) u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1572,Z6494,Z1572,Z1572⟩,⟨Z2649,(R Z7536 u95 95),Z2649,Z2649⟩,Z3738⟩,⟨⟨Z663,(R Z5325 u91 91),Z663,Z663⟩,⟨Z1937,Z6783,Z1937,Z1937⟩,(R u117 Z2846 117),(R Z4228 u87 87)⟩,⟨⟨(R u65 Z840 65),Z5707,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7043,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u64 Z3071 64),(R (R Z4756 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4919 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1394,Z6222,Z1394,Z1394⟩,⟨(R u46 Z2456 46),(R Z7302 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3540⟩,⟨⟨Z541,(R Z5176 u86 86),Z541,Z541⟩,⟨(R u106 Z1743 106),Z6548,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2704 120),Z7695,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3803⟩,⟨⟨Z711,(R Z5419 u91 91),Z711,Z711⟩,⟨Z1977,(R Z6853 u95 95),Z1977,Z1977⟩,(R u121 Z2934 121),(R Z4364 u91 91)⟩,⟨⟨Z941,Z5814,Z941,Z941⟩,⟨Z2234,(R Z7073 u95 95),Z2234,Z2234⟩,(R u64 (R u46 Z3174 46) 64),(R (R Z4779 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4810 u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z5974,Z1146,Z1146⟩,⟨(R u46 (R u45 Z2352 45) 46),(R (R Z7140 u95 95) u108 108),(R u46 (R u45 Z2352 45) 46),(R u46 (R u45 Z2352 45) 46)⟩,Z3323⟩,⟨⟨Z307,Z4977,Z307,Z307⟩,⟨(R Z1496 u95 95),Z6310,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7402 u95 95),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3633⟩,⟨⟨(R u68 Z589 68),(R (R Z5221 u87 87) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1815,Z6721,Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z7784 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3889⟩,⟨⟨Z736,(R Z5508 u91 91),Z736,Z736⟩,⟨Z2027,(R Z6927 u108 108),Z2027,Z2027⟩,(R u121 Z2974 121),Z4656⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4848 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1299,Z6058,Z1299,Z1299⟩,⟨(R u45 Z2412 45),(R Z7197 u108 108),(R u45 Z2412 45),(R u45 Z2412 45)⟩,Z3390⟩,⟨⟨(R u65 Z418 65),Z5054,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1530 96),(R Z6382 u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2585,(R Z7455 u95 95),Z2585,Z2585⟩,Z3696⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5292 u87 87),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1857 68),(R Z6759 u108 108),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2806,(R Z4044 u78 78)⟩,⟨⟨(R Z779 u32 32),Z5656,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6990,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z3013 57),(R Z4740 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4891 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1338,Z6162,Z1338,Z1338⟩,⟨Z2444,Z7254,Z2444,Z2444⟩,Z3470⟩,⟨⟨(R Z487 u78 78),(R Z5104 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6510,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2665,Z7578,Z2665,Z2665⟩,Z3763⟩,⟨⟨(R u46 Z667 46),Z5338,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1954,Z6790,Z1954,Z1954⟩,(R u120 (R u88 Z2901 88) 120),(R Z4252 u87 87)⟩,⟨⟨Z859,Z5724,Z859,Z859⟩,⟨Z2194,Z7053,Z2194,Z2194⟩,(R (R Z3099 u108 108) u128 128),(R (R Z4763 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4923 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1420 u32 32),Z6238,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2461,Z7317,Z2461,Z2461⟩,Z3568⟩,⟨⟨Z546,(R Z5186 u86 86),Z546,Z546⟩,⟨Z1761,Z6557,Z1761,Z1761⟩,⟨(R u53 Z2728 53),Z7716,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3830⟩,⟨⟨Z715,(R Z5428 u91 91),Z715,Z715⟩,⟨Z1995,Z6886,Z1995,Z1995⟩,(R u121 Z2938 121),Z4400⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5841,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2238 u108 108),Z7080,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3211,(R (R Z4784 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4817 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z5990,Z1235,Z1235⟩,⟨(R u46 Z2362 46),Z7173,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3339⟩,⟨⟨(R (R Z332 u72 72) u87 87),Z5005,(R (R Z332 u72 72) u87 87),(R (R Z332 u72 72) u87 87)⟩,⟨Z1500,Z6322,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7421,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3642⟩,⟨⟨Z602,(R Z5228 u87 87),Z602,Z602⟩,⟨(R u4 Z1822 4),Z6733,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2752 117),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z744,Z5539,Z744,Z744⟩,⟨Z2032,(R Z6937 u95 95),Z2032,Z2032⟩,(R u121 (R u106 Z2978 106) 121),Z4686⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4857 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1310,(R Z6066 u95 95),Z1310,Z1310⟩,⟨(R u45 Z2416 45),Z7217,(R u45 Z2416 45),(R u45 Z2416 45)⟩,Z3417⟩,⟨⟨(R u65 Z427 65),(R (R Z5064 u86 86) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,Z6410,Z1564,Z1564⟩,⟨Z2607,Z7468,Z2607,Z2607⟩,Z3725⟩,⟨⟨Z655,(R Z5301 u87 87),Z655,Z655⟩,⟨(R u53 Z1874 53),Z6768,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2820 53),Z4116⟩,⟨⟨(R Z783 u32 32),Z5690,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u121 Z2123 121),(R (R Z7004 u95 95) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3027 121),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R Z4896 u78 78),(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1346,Z6190,Z1346,Z1346⟩,⟨(R Z2448 u109 109),(R Z7263 u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3475⟩,⟨⟨Z512,(R Z5114 u86 86),Z512,Z512⟩,⟨(R u65 Z1689 65),(R Z6536 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z7595,Z2675,Z2675⟩,Z3780⟩,⟨⟨(R u46 Z671 46),Z5388,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1966,Z6829,Z1966,Z1966⟩,(R u57 Z2922 57),Z4292⟩,⟨⟨Z888,Z5745,Z888,Z888⟩,⟨Z2210,(R Z7059 u95 95),Z2210,Z2210⟩,(R (R Z3103 u108 108) u128 128),(R (R Z4768 u78 78) u87 87)⟩⟩,⟨⟨⟨Z237,(R Z4937 u91 91),Z237,Z237⟩,⟨(R (R Z1444 u84 84) u91 91),Z6254,(R (R Z1444 u84 84) u91 91),(R (R Z1444 u84 84) u91 91)⟩,⟨(R u64 (R u46 Z2466 46) 64),(R Z7344 u95 95),(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,Z3582⟩,⟨⟨(R u4 Z555 4),(R (R Z5193 u87 87) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1788,Z6630,Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R Z7735 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩,⟨⟨Z719,(R Z5452 u91 91),Z719,Z719⟩,⟨Z2005,Z6902,Z2005,Z2005⟩,(R u121 Z2942 121),Z4488⟩,⟨⟨(R u4 Z984 4),Z5850,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2248,Z7097,Z2248,Z2248⟩,(R (R Z3259 u95 95) u128 128),(R Z4790 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4824 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1268 121),(R Z6010 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,(R Z7183 u108 108),Z2401,Z2401⟩,Z3359⟩,⟨⟨(R u4 Z345 4),Z5027,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1508,Z6342,Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7439 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨(R u45 Z618 45),(R Z5234 u87 87),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u4 Z1833 4),(R Z6739 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2762 53),(R Z4016 u78 78)⟩,⟨⟨(R Z754 u95 95),Z5569,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z2058,(R Z6950 u95 95),Z2058,Z2058⟩,Z2999,Z4704⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4873 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1319,Z6090,Z1319,Z1319⟩,⟨Z2420,Z7238,Z2420,Z2420⟩,Z3424⟩,⟨⟨Z461,(R Z5074 u86 86),Z461,Z461⟩,⟨Z1568,Z6422,Z1568,Z1568⟩,⟨Z2634,(R Z7480 u108 108),Z2634,Z2634⟩,Z3730⟩,⟨⟨(R u46 Z659 46),(R Z5311 u87 87),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u117 Z1903 117),(R Z6774 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4172 u86 86)⟩,⟨⟨(R u96 Z794 96),Z5697,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z7038,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,(R u121 Z3039 121),(R (R (R Z4751 u78 78) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4903 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1358,Z6206,Z1358,Z1358⟩,⟨Z2452,Z7296,Z2452,Z2452⟩,Z3498⟩,⟨⟨Z523,(R Z5158 u86 86),Z523,Z523⟩,⟨Z1712,Z6542,Z1712,Z1712⟩,⟨Z2694,(R Z7602 u95 95),Z2694,Z2694⟩,Z3791⟩,⟨⟨Z707,Z5410,Z707,Z707⟩,⟨Z1973,(R Z6839 u95 95),Z1973,Z1973⟩,(R u121 Z2930 121),(R Z4328 u91 91)⟩,⟨⟨(R (R Z916 u84 84) u86 86),Z5800,(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨Z2228,Z7066,Z2228,Z2228⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4773 u78 78) u87 87)⟩⟩,⟨⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),(R Z4952 u91 91),(R (R (R Z275 u72 72) u78 78) u86 86),(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨(R Z1470 u61 61),Z6270,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u64 (R u46 Z2470 46) 64),(R Z7357 u108 108),(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,Z3591⟩,⟨⟨(R u4 Z563 4),(R (R Z5208 u87 87) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1793,(R Z6654 u108 108),Z1793,Z1793⟩,⟨(R u117 Z2739 117),(R Z7749 u108 108),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3875⟩,⟨⟨Z723,(R Z5474 u91 91),Z723,Z723⟩,⟨Z2012,(R Z6908 u95 95),Z2012,Z2012⟩,Z2946,Z4528⟩,⟨⟨(R u53 Z1032 53),Z5867,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2266 u42 42),(R Z7119 u95 95),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u64 Z3265 64),(R Z4797 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4804 u78 78) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z5962,Z1093,Z1093⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z7128 u95 95),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨Z301,(R Z4965 u91 91),Z301,Z301⟩,⟨Z1481,Z6298,Z1481,Z1481⟩,⟨Z2489,(R Z7367 u95 95),Z2489,Z2489⟩,Z3613⟩,⟨⟨(R u68 Z580 68),(R (R Z5217 u87 87) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1808,Z6713,Z1808,Z1808⟩,⟨(R u117 Z2744 117),(R Z7761 u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3884⟩,⟨⟨Z732,(R Z5501 u91 91),Z732,Z732⟩,⟨Z2024,Z6921,Z2024,Z2024⟩,(R u57 Z2953 57),Z4620⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4844 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨Z2406,Z7192,Z2406,Z2406⟩,Z3382⟩,⟨⟨(R u1 Z392 1),Z5041,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1519,Z6370,Z1519,Z1519⟩,⟨Z2576,(R Z7448 u108 108),Z2576,Z2576⟩,Z3690⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5266 u87 87),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u68 Z1848 68),Z6749,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2784 117),(R Z4041 u78 78)⟩,⟨⟨Z759,Z5584,Z759,Z759⟩,⟨(R u120 Z2070 120),(R Z6983 u95 95),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u57 Z3010 57),(R (R Z4734 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4886 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1335,(R Z6136 u95 95),Z1335,Z1335⟩,⟨Z2435,(R Z7248 u95 95),Z2435,Z2435⟩,Z3462⟩,⟨⟨(R u106 Z470 106),(R (R Z5093 u86 86) u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1573,Z6496,Z1573,Z1573⟩,⟨Z2660,Z7549,Z2660,Z2660⟩,Z3739⟩,⟨⟨Z664,(R Z5326 u91 91),Z664,Z664⟩,⟨(R u46 Z1939 46),(R Z6784 u95 95),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u120 (R u88 Z2892 88) 120),(R Z4230 u87 87)⟩,⟨⟨(R u65 Z843 65),Z5718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z7044 u95 95),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,Z3072,(R (R Z4757 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4920 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1398,Z6226,Z1398,Z1398⟩,⟨(R u64 (R u46 Z2457 46) 64),Z7304,(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,Z3543⟩,⟨⟨(R Z543 u91 91),(R Z5177 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u106 Z1749 106),(R Z6549 u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2709 120),(R Z7699 u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3806⟩,⟨⟨Z712,(R Z5420 u91 91),Z712,Z712⟩,⟨Z1982,(R Z6854 u95 95),Z1982,Z1982⟩,(R u121 Z2935 121),(R Z4368 u91 91)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5815,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2235,Z7076,Z2235,Z2235⟩,(R (R Z3205 u110 110) u128 128),(R (R Z4781 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4811 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1151 u24 24),Z5978,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u46 (R u45 Z2356 45) 46),(R Z7142 u95 95),(R u46 (R u45 Z2356 45) 46),(R u46 (R u45 Z2356 45) 46)⟩,Z3331⟩,⟨⟨(R (R Z328 u72 72) u87 87),Z4978,(R (R Z328 u72 72) u87 87),(R (R Z328 u72 72) u87 87)⟩,⟨(R Z1497 u95 95),Z6312,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7406 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3635⟩,⟨⟨(R Z595 u108 108),(R Z5223 u87 87),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1816,(R Z6722 u95 95),Z1816,Z1816⟩,⟨(R u117 Z2749 117),(R (R Z7788 u95 95) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3970⟩,⟨⟨Z738,Z5525,Z738,Z738⟩,⟨Z2028,Z6929,Z2028,Z2028⟩,(R u121 (R u106 Z2975 106) 121),Z4664⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4850 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1300,Z6061,Z1300,Z1300⟩,⟨(R u45 Z2413 45),Z7199,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3412⟩,⟨⟨(R u65 Z421 65),Z5055,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1533,Z6394,Z1533,Z1533⟩,⟨Z2598,(R (R Z7456 u95 95) u108 108),Z2598,Z2598⟩,Z3719⟩,⟨⟨(R Z651 u109 109),(R Z5293 u87 87),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u68 Z1860 68),Z6761,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53),(R Z4048 u78 78)⟩,⟨⟨Z780,Z5661,Z780,Z780⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6992 u95 95),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3014 57),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4892 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1339,Z6170,Z1339,Z1339⟩,⟨Z2445,(R Z7259 u95 95),Z2445,Z2445⟩,Z3471⟩,⟨⟨Z493,(R Z5108 u86 86),Z493,Z493⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6514 u108 108),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2666,(R Z7579 u95 95),Z2666,Z2666⟩,Z3775⟩,⟨⟨(R u46 Z668 46),Z5339,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1957,Z6791,Z1957,Z1957⟩,(R u120 (R u88 Z2904 88) 120),Z4260⟩,⟨⟨Z864,Z5736,Z864,Z864⟩,⟨Z2196,Z7055,Z2196,Z2196⟩,(R Z3100 u128 128),(R (R Z4765 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4930 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1432 96),Z6242,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2463,(R Z7323 u95 95),Z2463,Z2463⟩,Z3574⟩,⟨⟨(R u4 Z548 4),(R Z5190 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,Z6558,Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7718 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩,⟨⟨Z716,(R Z5429 u91 91),Z716,Z716⟩,⟨Z1998,Z6890,Z1998,Z1998⟩,(R u121 Z2939 121),Z4404⟩,⟨⟨(R u4 Z973 4),Z5842,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2239 u108 108),Z7082,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3221 64),(R Z4785 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4819 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),(R Z5994 u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2363 46),Z7175,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3352⟩,⟨⟨(R u4 Z335 4),Z5010,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1505,Z6326,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7434,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3644⟩,⟨⟨(R u45 Z603 45),(R Z5229 u87 87),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u4 Z1825 4),Z6735,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2758 53),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z746,Z5540,Z746,Z746⟩,⟨Z2052,Z6940,Z2052,Z2052⟩,(R u121 Z2979 121),Z4688⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4858 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1311,Z6074,Z1311,Z1311⟩,⟨(R u45 Z2417 45),(R Z7218 u95 95),(R u45 Z2417 45),(R u45 Z2417 45)⟩,Z3418⟩,⟨⟨(R u65 Z428 65),(R (R Z5071 u86 86) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,Z6412,Z1565,Z1565⟩,⟨Z2608,(R Z7469 u108 108),Z2608,Z2608⟩,Z3726⟩,⟨⟨(R u46 Z656 46),(R Z5302 u87 87),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6769,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u53 Z2821 53),(R Z4128 u86 86)⟩,⟨⟨(R Z784 u32 32),Z5691,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u121 Z2125 121),(R Z7006 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3028 121),(R Z4748 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4897 u78 78),Z175,Z175⟩,⟨Z1347,Z6193,Z1347,Z1347⟩,⟨(R Z2449 u109 109),Z7275,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3489⟩,⟨⟨Z514,(R Z5136 u86 86),Z514,Z514⟩,⟨(R u65 Z1692 65),Z6537,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,(R Z7598 u95 95),Z2690,Z2690⟩,Z3786⟩,⟨⟨(R u46 Z672 46),Z5400,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1969,(R Z6830 u95 95),Z1969,Z1969⟩,(R u57 Z2927 57),Z4296⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5750,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2212,Z7062,Z2212,Z2212⟩,(R (R Z3104 u108 108) u128 128),(R (R (R Z4769 u78 78) u87 87) u91 91)⟩⟩,⟨⟨⟨Z248,Z4938,Z248,Z248⟩,⟨Z1447,Z6256,Z1447,Z1447⟩,⟨(R u46 Z2467 46),(R Z7348 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3583⟩,⟨⟨(R u4 Z557 4),(R Z5201 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1789,(R Z6634 u108 108),Z1789,Z1789⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7736 u95 95) u108 108),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3861⟩,⟨⟨Z720,(R Z5453 u91 91),Z720,Z720⟩,⟨Z2008,Z6904,Z2008,Z2008⟩,(R u121 Z2943 121),Z4508⟩,⟨⟨(R u4 Z986 4),Z5851,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2263 u42 42),(R Z7098 u95 95),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R (R Z3260 u95 95) u128 128),(R Z4792 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4825 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1270 121),Z6018,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u45 Z2402 45),Z7185,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3372⟩,⟨⟨(R u4 Z347 4),Z5028,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1509,Z6350,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7441,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3683⟩,⟨⟨(R u45 Z619 45),(R Z5251 u87 87),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u4 Z1834 4),Z6742,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2763 53),(R Z4024 u78 78)⟩,⟨⟨(R Z755 u95 95),Z5570,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u120 Z2059 120),Z6956,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3000 57),Z4706⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4874 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1322,Z6094,Z1322,Z1322⟩,⟨Z2421,(R Z7239 u95 95),Z2421,Z2421⟩,Z3425⟩,⟨⟨(R Z462 u42 42),(R Z5081 u86 86),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1569,(R Z6430 u108 108),Z1569,Z1569⟩,⟨Z2635,(R Z7492 u95 95),Z2635,Z2635⟩,Z3732⟩,⟨⟨Z660,(R Z5312 u87 87),Z660,Z660⟩,⟨(R u117 Z1907 117),Z6777,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4184 u86 86)⟩,⟨⟨(R u96 Z803 96),Z5701,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z7039,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,Z3052,(R (R Z4752 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4905 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1363,Z6210,Z1363,Z1363⟩,⟨(R Z2453 u109 109),Z7297,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3530⟩,⟨⟨Z526,(R Z5160 u86 86),Z526,Z526⟩,⟨(R Z1736 u42 42),Z6544,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2697 120),(R Z7603 u95 95),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3793⟩,⟨⟨Z708,Z5415,Z708,Z708⟩,⟨(R Z1974 u110 110),(R Z6843 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2931 121),(R Z4336 u91 91)⟩,⟨⟨Z917,Z5801,Z917,Z917⟩,⟨Z2230,Z7069,Z2230,Z2230⟩,Z3158,(R (R Z4775 u78 78) u87 87)⟩⟩,⟨⟨⟨(R (R Z277 u72 72) u86 86),(R Z4959 u91 91),(R (R Z277 u72 72) u86 86),(R (R Z277 u72 72) u86 86)⟩,⟨(R Z1471 u61 61),(R Z6274 u108 108),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u64 Z2471 64),Z7359,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3593⟩,⟨⟨(R u4 Z564 4),(R (R Z5210 u87 87) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1796,Z6662,Z1796,Z1796⟩,⟨(R u117 Z2740 117),Z7751,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3880⟩,⟨⟨Z724,(R Z5479 u91 91),Z724,Z724⟩,⟨Z2014,Z6911,Z2014,Z2014⟩,(R u57 Z2947 57),Z4548⟩,⟨⟨(R u53 Z1038 53),Z5868,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2267,Z7122,Z2267,Z2267⟩,(R u64 Z3267 64),(R Z4798 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4806 u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u24 24),Z5966,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u46 (R u45 Z2350 45) 46),(R Z7132 u108 108),(R u46 (R u45 Z2350 45) 46),(R u46 (R u45 Z2350 45) 46)⟩,Z3317⟩,⟨⟨Z303,Z4972,Z303,Z303⟩,⟨Z1490,Z6306,Z1490,Z1490⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7368 u95 95),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3620⟩,⟨⟨(R u68 Z583 68),(R (R Z5219 u87 87) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1813,Z6716,Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R Z7779 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3885⟩,⟨⟨Z733,(R Z5506 u91 91),Z733,Z733⟩,⟨Z2025,(R Z6923 u95 95),Z2025,Z2025⟩,(R u57 Z2955 57),Z4650⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4846 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1293,Z6046,Z1293,Z1293⟩,⟨Z2408,(R Z7193 u95 95),Z2408,Z2408⟩,Z3384⟩,⟨⟨(R u1 Z398 1),Z5046,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1520,Z6374,Z1520,Z1520⟩,⟨Z2581,Z7450,Z2581,Z2581⟩,Z3691⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5278 u87 87),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1851 68),Z6751,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2785 117),(R Z4042 u78 78)⟩,⟨⟨Z760,Z5585,Z760,Z760⟩,⟨(R u120 Z2073 120),Z6985,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z3011 57),(R (R Z4736 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4887 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1336,Z6142,Z1336,Z1336⟩,⟨Z2436,Z7250,Z2436,Z2436⟩,Z3465⟩,⟨⟨(R u106 Z476 106),(R (R Z5100 u86 86) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6498 u95 95),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2661,Z7554,Z2661,Z2661⟩,Z3741⟩,⟨⟨(R u46 Z665 46),Z5333,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u46 Z1942 46),Z6787,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u120 (R u88 Z2895 88) 120),(R Z4232 u87 87)⟩,⟨⟨(R u65 Z845 65),Z5720,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2189,Z7047,Z2189,Z2189⟩,Z3087,(R (R Z4759 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4921 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1415 u32 32),Z6234,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2459,Z7305,Z2459,Z2459⟩,Z3563⟩,⟨⟨(R Z544 u91 91),(R Z5182 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u106 Z1752 106),(R Z6550 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2716 u84 84),(R (R Z7700 u95 95) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3809⟩,⟨⟨Z713,(R Z5422 u91 91),Z713,Z713⟩,⟨Z1984,(R Z6869 u108 108),Z1984,Z1984⟩,(R u121 Z2936 121),Z4388⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5816,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2236 u108 108),(R Z7077 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3206 u128 128),(R (R Z4782 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4812 u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),Z5986,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u46 (R u45 Z2357 45) 46),(R Z7158 u108 108),(R u46 (R u45 Z2357 45) 46),(R u46 (R u45 Z2357 45) 46)⟩,Z3335⟩,⟨⟨(R Z329 u72 72),Z4995,(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1498,(R Z6314 u95 95),Z1498,Z1498⟩,⟨(R (R Z2505 u108 108) u128 128),Z7412,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3639⟩,⟨⟨Z599,(R Z5224 u87 87),Z599,Z599⟩,⟨Z1817,Z6725,Z1817,Z1817⟩,⟨(R u117 Z2750 117),(R (R Z7789 u95 95) u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z3976 u78 78)⟩,⟨⟨Z740,Z5530,Z740,Z740⟩,⟨Z2029,Z6935,Z2029,Z2029⟩,(R u121 Z2976 121),Z4668⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4852 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1302,Z6062,Z1302,Z1302⟩,⟨(R u45 Z2414 45),Z7205,(R u45 Z2414 45),(R u45 Z2414 45)⟩,Z3413⟩,⟨⟨(R u65 Z422 65),Z5056,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1539 96),Z6406,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2601,(R Z7458 u95 95),Z2601,Z2601⟩,Z3721⟩,⟨⟨Z653,(R Z5296 u87 87),Z653,Z653⟩,⟨(R u68 Z1863 68),Z6764,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2818 53),Z4080⟩,⟨⟨(R Z781 u32 32),Z5673,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6998,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3015 57),(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4893 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1340,Z6174,Z1340,Z1340⟩,⟨Z2446,(R (R Z7260 u95 95) u108 108),Z2446,Z2446⟩,Z3472⟩,⟨⟨Z506,(R Z5112 u86 86),Z506,Z506⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6526,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2668,Z7582,Z2668,Z2668⟩,Z3776⟩,⟨⟨Z669,Z5360,Z669,Z669⟩,⟨Z1962,(R Z6809 u95 95),Z1962,Z1962⟩,(R (R u120 Z2906 120) u128 128),Z4288⟩,⟨⟨Z882,Z5737,Z882,Z882⟩,⟨Z2198,Z7057,Z2198,Z2198⟩,(R (R Z3101 u108 108) u128 128),(R (R Z4766 u78 78) u86 86)⟩⟩,⟨⟨⟨Z225,(R Z4935 u87 87),Z225,Z225⟩,⟨(R u96 Z1433 96),Z6250,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u64 Z2464 64),(R Z7327 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3575⟩,⟨⟨(R u4 Z551 4),(R Z5191 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1782,Z6561,Z1782,Z1782⟩,⟨(R u53 Z2731 53),(R Z7733 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩,⟨⟨Z717,(R Z5430 u91 91),Z717,Z717⟩,⟨Z2003,(R Z6892 u95 95),Z2003,Z2003⟩,(R u121 Z2940 121),Z4416⟩,⟨⟨(R u4 Z978 4),Z5845,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2240 u108 108),(R Z7086 u95 95),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3237 u61 61),(R Z4787 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4821 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2364 46),(R Z7179 u95 95),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3353⟩,⟨⟨(R u4 Z339 4),Z5011,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1506,(R Z6330 u108 108),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7435 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3645⟩,⟨⟨(R u45 Z609 45),(R Z5232 u87 87),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1827 4),Z6737,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2760 53),(R Z4004 u78 78)⟩,⟨⟨Z749,Z5552,Z749,Z749⟩,⟨(R Z2055 u56 56),(R Z6941 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 (R u106 Z2980 106) 121),Z4690⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4869 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1314,Z6078,Z1314,Z1314⟩,⟨Z2418,Z7221,Z2418,Z2418⟩,Z3420⟩,⟨⟨(R u65 Z431 65),(R (R Z5072 u86 86) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,(R Z6414 u95 95),Z1566,Z1566⟩,⟨Z2611,(R Z7474 u108 108),Z2611,Z2611⟩,Z3727⟩,⟨⟨Z657,(R Z5306 u87 87),Z657,Z657⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z6770 u95 95),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u53 Z2822 53),(R Z4136 u86 86)⟩,⟨⟨(R u96 Z790 96),Z5692,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u106 Z2171 106),Z7019,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z3036 121),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4901 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1349,Z6196,Z1349,Z1349⟩,⟨(R Z2450 u109 109),(R Z7284 u108 108),(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3493⟩,⟨⟨Z515,(R Z5139 u86 86),Z515,Z515⟩,⟨(R u65 Z1698 65),Z6538,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u56 56),(R Z7599 u95 95),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3787⟩,⟨⟨Z705,Z5401,Z705,Z705⟩,⟨(R Z1971 u110 110),(R Z6834 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2928 57),Z4310⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5752,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2215,(R Z7063 u108 108),Z2215,Z2215⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4770 u78 78) u87 87)⟩⟩,⟨⟨⟨Z249,Z4950,Z249,Z249⟩,⟨Z1450,(R Z6260 u95 95),Z1450,Z1450⟩,⟨(R u64 (R u46 Z2468 46) 64),Z7351,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,Z3585⟩,⟨⟨(R u4 Z560 4),(R Z5206 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1790,Z6642,Z1790,Z1790⟩,⟨(R u117 Z2737 117),(R Z7738 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩,⟨⟨Z721,(R Z5461 u91 91),Z721,Z721⟩,⟨Z2009,Z6906,Z2009,Z2009⟩,(R u121 Z2944 121),Z4512⟩,⟨⟨(R u4 Z990 4),Z5852,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2264 u42 42),Z7104,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3261 u95 95) u128 128),(R Z4794 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4840 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1271 121),Z6022,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u45 Z2403 45),Z7186,(R u45 Z2403 45),(R u45 Z2403 45)⟩,Z3373⟩,⟨⟨(R u4 Z352 4),Z5037,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1510,Z6358,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3684⟩,⟨⟨Z637,(R Z5256 u87 87),Z637,Z637⟩,⟨(R u4 Z1836 4),(R Z6743 u108 108),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 (R u117 Z2780 117) 120),(R Z4028 u78 78)⟩,⟨⟨(R Z756 u95 95),Z5571,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u120 Z2062 120),Z6961,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3001 57),Z4708⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4875 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1326,Z6109,Z1326,Z1326⟩,⟨Z2432,Z7242,Z2432,Z2432⟩,Z3427⟩,⟨⟨(R Z464 u42 42),(R Z5086 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1570,Z6442,Z1570,Z1570⟩,⟨Z2639,(R Z7513 u95 95),Z2639,Z2639⟩,Z3735⟩,⟨⟨(R u46 Z661 46),(R Z5313 u91 91),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1919 u109 109),Z6780,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2843 117),(R Z4200 u87 87)⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z5705,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z7040,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,(R u64 Z3069 64),(R (R (R Z4753 u78 78) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4907 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1364,(R Z6214 u108 108),Z1364,Z1364⟩,⟨Z2454,(R Z7298 u95 95),Z2454,Z2454⟩,Z3531⟩,⟨⟨Z532,(R Z5163 u86 86),Z532,Z532⟩,⟨(R Z1738 u42 42),Z6545,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2698 120),(R Z7688 u95 95),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3797⟩,⟨⟨Z709,Z5416,Z709,Z709⟩,⟨(R Z1975 u110 110),Z6845,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2932 121),(R Z4344 u91 91)⟩,⟨⟨Z926,Z5808,Z926,Z926⟩,⟨Z2232,Z7071,Z2232,Z2232⟩,(R u64 (R u46 Z3170 46) 64),(R (R Z4777 u78 78) u87 87)⟩⟩,⟨⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),(R Z4960 u91 91),(R (R (R Z280 u72 72) u78 78) u86 86),(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨(R Z1472 u61 61),Z6282,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2472,(R Z7363 u95 95),Z2472,Z2472⟩,Z3594⟩,⟨⟨(R u4 Z566 4),(R (R Z5211 u87 87) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1797,Z6666,Z1797,Z1797⟩,⟨(R u117 Z2741 117),(R Z7754 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3881⟩,⟨⟨Z725,(R Z5488 u91 91),Z725,Z725⟩,⟨Z2016,(R Z6912 u108 108),Z2016,Z2016⟩,(R u57 Z2948 57),Z4552⟩,⟨⟨(R u117 Z1067 117),Z5914,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2268 u42 42),(R Z7123 u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u64 Z3270 64),(R (R Z4799 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4808 u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u24 24),Z5970,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u46 (R u45 Z2351 45) 46),Z7134,(R u46 (R u45 Z2351 45) 46),(R u46 (R u45 Z2351 45) 46)⟩,Z3319⟩,⟨⟨Z304,Z4976,Z304,Z304⟩,⟨(R Z1495 u95 95),Z6309,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7383 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3632⟩,⟨⟨(R u68 Z586 68),(R (R Z5220 u87 87) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1814,Z6718,Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R (R Z7782 u95 95) u108 108),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3886⟩,⟨⟨Z735,(R Z5507 u91 91),Z735,Z735⟩,⟨Z2026,Z6926,Z2026,Z2026⟩,(R u121 Z2973 121),Z4652⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4847 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1296,Z6050,Z1296,Z1296⟩,⟨Z2411,Z7196,Z2411,Z2411⟩,Z3385⟩,⟨⟨(R u65 Z415 65),Z5049,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1527 96),Z6378,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2582,Z7451,Z2582,Z2582⟩,Z3692⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5283 u87 87),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u68 Z1854 68),(R Z6755 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2787 117),(R Z4043 u78 78)⟩,⟨⟨Z762,Z5586,Z762,Z762⟩,⟨(R Z2078 u72 72),Z6989,(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R u57 Z3012 57),(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4888 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1337,(R Z6150 u108 108),Z1337,Z1337⟩,⟨Z2437,(R Z7252 u108 108),Z2437,Z2437⟩,Z3469⟩,⟨⟨(R u106 Z482 106),(R (R Z5101 u86 86) u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1644 96),Z6506,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2662,(R Z7558 u108 108),Z2662,Z2662⟩,Z3756⟩,⟨⟨Z666,Z5337,Z666,Z666⟩,⟨Z1951,(R Z6788 u108 108),Z1951,Z1951⟩,(R u120 (R u88 Z2898 88) 120),(R Z4248 u87 87)⟩,⟨⟨(R u65 Z849 65),Z5723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2193,(R Z7048 u108 108),Z2193,Z2193⟩,Z3093,(R (R Z4761 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4922 u87 87) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1419 u32 32),Z6236,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u64 Z2460 64),(R Z7311 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3566⟩,⟨⟨(R Z545 u91 91),(R Z5185 u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u106 Z1755 106),(R Z6552 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2726 53),(R Z7703 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3823⟩,⟨⟨Z714,(R Z5424 u91 91),Z714,Z714⟩,⟨Z1986,Z6884,Z1986,Z1986⟩,(R u121 Z2937 121),Z4398⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5838,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R Z2237 u108 108),Z7079,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3207 u110 110) u128 128),(R (R Z4783 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4815 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5989,Z1155,Z1155⟩,⟨(R u46 (R u45 Z2358 45) 46),(R Z7165 u108 108),(R u46 (R u45 Z2358 45) 46),(R u46 (R u45 Z2358 45) 46)⟩,Z3337⟩,⟨⟨(R (R Z330 u72 72) u87 87),Z5000,(R (R Z330 u72 72) u87 87),(R (R Z330 u72 72) u87 87)⟩,⟨(R Z1499 u95 95),(R Z6316 u95 95),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7414 u95 95),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3641⟩,⟨⟨Z600,(R Z5226 u87 87),Z600,Z600⟩,⟨Z1818,Z6732,Z1818,Z1818⟩,(R u117 Z2751 117),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z742,Z5535,Z742,Z742⟩,⟨Z2030,Z6936,Z2030,Z2030⟩,(R u121 Z2977 121),Z4672⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4856 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1305,Z6064,Z1305,Z1305⟩,⟨(R u45 Z2415 45),(R Z7206 u95 95),(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3415⟩,⟨⟨(R u65 Z424 65),(R (R Z5057 u86 86) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6409,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2602,(R Z7459 u95 95),Z2602,Z2602⟩,Z3722⟩,⟨⟨Z654,(R Z5297 u87 87),Z654,Z654⟩,⟨(R Z1865 u108 108),Z6766,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u53 Z2819 53),Z4096⟩,⟨⟨(R Z782 u32 32),Z5678,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7003 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3026 121),(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4895 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1343,Z6182,Z1343,Z1343⟩,⟨Z2447,(R Z7262 u95 95),Z2447,Z2447⟩,Z3473⟩,⟨⟨Z509,(R Z5113 u86 86),Z509,Z509⟩,⟨(R u1 Z1663 1),(R Z6533 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z7588 u95 95),Z2670,Z2670⟩,Z3778⟩,⟨⟨(R u46 Z670 46),Z5371,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1963,(R Z6813 u108 108),Z1963,Z1963⟩,(R u57 Z2921 57),Z4290⟩,⟨⟨Z885,Z5744,Z885,Z885⟩,⟨Z2207,Z7058,Z2207,Z2207⟩,(R Z3102 u108 108),(R (R Z4767 u78 78) u86 86)⟩⟩,⟨⟨⟨Z230,(R Z4936 u87 87),Z230,Z230⟩,⟨(R u96 Z1439 96),Z6253,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2465 46),Z7343,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3577⟩,⟨⟨(R u4 Z554 4),(R Z5192 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1787,(R (R Z6582 u95 95) u108 108),Z1787,Z1787⟩,⟨(R u53 Z2732 53),(R Z7734 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3840⟩,⟨⟨Z718,(R Z5451 u91 91),Z718,Z718⟩,⟨Z2004,Z6901,Z2004,Z2004⟩,(R u121 Z2941 121),Z4420⟩,⟨⟨(R u4 Z980 4),Z5846,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2241,Z7096,Z2241,Z2241⟩,(R Z3258 u128 128),(R Z4788 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4823 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2368 46),Z7182,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3355⟩,⟨⟨(R u4 Z341 4),Z5022,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1507,Z6338,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7438,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3647⟩,⟨⟨(R u45 Z615 45),(R Z5233 u87 87),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u4 Z1828 4),Z6738,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2761 53),(R Z4008 u78 78)⟩,⟨⟨(R Z752 u95 95),Z5557,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R Z2056 u56 56),Z6943,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 (R u106 Z2982 106) 121),Z4692⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4871 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1317,(R Z6082 u108 108),Z1317,Z1317⟩,⟨Z2419,Z7224,Z2419,Z2419⟩,Z3422⟩,⟨⟨Z440,(R (R Z5073 u86 86) u91 91),Z440,Z440⟩,⟨Z1567,(R Z6416 u95 95),Z1567,Z1567⟩,⟨Z2623,Z7476,Z2623,Z2623⟩,Z3729⟩,⟨⟨Z658,(R Z5310 u87 87),Z658,Z658⟩,⟨(R u117 Z1900 117),Z6773,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4164 u86 86)⟩,⟨⟨Z791,Z5696,Z791,Z791⟩,⟨(R u106 Z2182 106),(R Z7028 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z3037 121),(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4902 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1355,(R Z6197 u95 95),Z1355,Z1355⟩,⟨(R Z2451 u109 109),Z7294,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3495⟩,⟨⟨Z518,(R Z5146 u86 86),Z518,Z518⟩,⟨Z1706,Z6541,Z1706,Z1706⟩,⟨(R u120 Z2693 120),(R (R Z7600 u95 95) u108 108),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3789⟩,⟨⟨Z706,Z5402,Z706,Z706⟩,⟨(R Z1972 u110 110),Z6837,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R u57 Z2929 57) u61 61),(R Z4316 u91 91)⟩,⟨⟨(R Z915 u86 86),Z5797,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2226,Z7065,Z2226,Z2226⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4772 u78 78) u87 87)⟩⟩,⟨⟨⟨Z250,Z4951,Z250,Z250⟩,⟨(R Z1469 u61 61),Z6266,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u46 Z2469 46),(R Z7353 u95 95),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3586⟩,⟨⟨(R u4 Z561 4),(R Z5207 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1791,Z6646,Z1791,Z1791⟩,⟨(R u117 Z2738 117),(R Z7739 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩,⟨⟨Z722,(R Z5462 u91 91),Z722,Z722⟩,⟨Z2010,Z6907,Z2010,Z2010⟩,(R u121 Z2945 121),Z4520⟩,⟨⟨(R u53 Z1027 53),Z5866,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2265 u42 42),Z7118,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R Z3263 u95 95),(R Z4796 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4842 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1279 121),Z6034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u45 Z2404 45),Z7189,(R u45 Z2404 45),(R u45 Z2404 45)⟩,Z3375⟩,⟨⟨Z387,Z5039,Z387,Z387⟩,⟨Z1517,Z6361,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7444 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3686⟩,⟨⟨Z639,(R Z5261 u87 87),Z639,Z639⟩,⟨(R u4 Z1837 4),Z6745,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2781 117) 120),(R Z4032 u78 78)⟩,⟨⟨(R Z757 u95 95),Z5576,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u120 Z2064 120),(R Z6962 u95 95),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z3002 57),Z4724⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4883 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1328,Z6118,Z1328,Z1328⟩,⟨Z2433,Z7245,Z2433,Z2433⟩,Z3428⟩,⟨⟨(R Z465 u42 42),(R Z5087 u86 86),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1571,Z6493,Z1571,Z1571⟩,⟨Z2645,(R Z7522 u95 95),Z2645,Z2645⟩,Z3737⟩,⟨⟨(R u46 Z662 46),(R Z5320 u91 91),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1924,Z6782,Z1924,Z1924⟩,(R u117 Z2844 117),(R Z4220 u87 87)⟩,⟨⟨(R u1 Z814 1),Z5706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u106 Z2186 106) u108 108),Z7042,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u64 Z3070 64),(R (R Z4754 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4912 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1367,Z6221,Z1367,Z1367⟩,⟨(R u46 Z2455 46),Z7301,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3538⟩,⟨⟨(R Z540 u91 91),(R Z5175 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1739,Z6546,Z1739,Z1739⟩,⟨(R u120 Z2703 120),(R Z7692 u108 108),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3799⟩,⟨⟨Z710,Z5417,Z710,Z710⟩,⟨(R Z1976 u110 110),Z6846,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2933 121),(R Z4352 u91 91)⟩,⟨⟨Z935,Z5809,Z935,Z935⟩,⟨Z2233,Z7072,Z2233,Z2233⟩,(R u64 (R u46 Z3172 46) 64),(R (R Z4778 u78 78) u87 87)⟩⟩,⟨⟨⟨Z281,(R Z4963 u91 91),Z281,Z281⟩,⟨(R Z1473 u61 61),Z6286,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u64 Z2473 64),(R Z7364 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3595⟩,⟨⟨(R u68 Z574 68),(R (R Z5213 u87 87) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1799,(R Z6678 u108 108),Z1799,Z1799⟩,⟨(R u117 Z2742 117),Z7756,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3882⟩,⟨⟨Z728,(R Z5492 u91 91),Z728,Z728⟩,⟨Z2021,Z6914,Z2021,Z2021⟩,(R u57 Z2950 57),Z4596⟩,⟨⟨(R u117 Z1069 117),Z5954,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 (R u45 Z2299 45) 46),Z7125,(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,(R u64 Z3276 64),(R (R Z4801 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21141 ok21141)
