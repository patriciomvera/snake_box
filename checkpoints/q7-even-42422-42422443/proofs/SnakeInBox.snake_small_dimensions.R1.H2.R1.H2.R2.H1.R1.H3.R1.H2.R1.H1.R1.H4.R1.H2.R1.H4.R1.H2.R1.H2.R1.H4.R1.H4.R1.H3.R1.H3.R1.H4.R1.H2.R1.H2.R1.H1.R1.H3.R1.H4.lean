import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36943 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293461) (lf 7010510426915794632724) (lf 90119)) (node (lf 52228882915343) (lf 119855827861558) (lf 8117504248913009967172) (lf 52228882915343)) (node (lf 12953559225) (lf 864793395116589108) (lf 12953559225) (lf 12953559225)) (node (lf 122610379350171) (lf 1022407286104293408) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1646761) (lf 3350935) (lf 7010609507207108591638) (lf 1646761)) (node (lf 810740302977712260) (lf 963886877550231636) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 1035947767908483126) (lf 14027399365) (lf 14027399365)) (node (lf 6241853473) (lf 1022421581634715708) (lf 6241853473) (lf 6241853473))) (node (node (lf 1812127763) (lf 3260777) (lf 7010591498306157215776) (lf 1812127763)) (node (lf 61027123585063) (lf 954868684722700318) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 8043744298613848326220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056431) (lf 5903633720499123699724) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707987) (lf 981879285692973100) (lf 7231970444888118886438) (lf 50031738707987)) (node (lf 106115288703145) (lf 8043708252224643252268) (lf 106115288703145) (lf 106115288703145)) (node (lf 121510330785941) (lf 846754801915494414) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 8117288046444081840142) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3178785) (lf 7674701299961603538964) (lf 1335435)) (node (lf 105014166282383) (lf 963872583899070522) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 1022438072430329888) (lf 6241869901) (lf 6241869901))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 8191291199919214952470) (lf 7453250302387237781643)) (node (lf 1384489) (lf 1035947769988956250) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 8043708259921224646714) (lf 13893198019) (lf 13893198019)) (node (lf 1859747) (lf 999902478013808700) (lf 1859747) (lf 1859747))) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 7969849211738563002400) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 8043744273325080887326) (lf 3959873587) (lf 3959873587)) (node (lf 8191291231262545068174) (lf 981901273710936148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941709) (lf 7674593209172499939340) (lf 1941709) (lf 1941709))) (node (node (lf 120407194820755) (lf 12886007854) (lf 8117423177522647384120) (lf 120407194820755)) (node (lf 105016045559987) (lf 927840484519739438) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232775721043) (lf 1022407285298987028) (lf 52232775721043) (lf 52232775721043)) (node (lf 15571026104) (lf 7305793436785970806798) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 188423) (lf 3326247) (lf 6789095455934860443670) (lf 188423)) (node (lf 8191210140627843104910) (lf 116561118134277) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 1035926877187637300) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 1130517866685792292) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863667727) (lf 3490135) (lf 8191102050933888303130) (lf 43433863667727)) (node (lf 15637881001) (lf 7527046288075924013086) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 954875284074168396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143297191) (lf 1044959921273897028) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118207768879251) (lf 86870478667806) (lf 8117540257918819696672) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 864790096044785708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 941365585509941392) (lf 1022395190134030348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906709713) (lf 8191345237617185357836) (lf 15906709713) (lf 15906709713))) (node (node (lf 14832607387) (lf 17046757422) (lf 7674728343549600366652) (lf 14832607387)) (node (lf 4094074925) (lf 102261292744750) (lf 4094074925) (lf 4094074925)) (node (lf 122610110881991) (lf 1022405086409916438) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3473719) (lf 8117288050842128351254) (lf 598057)) (node (lf 11208532131) (lf 17047224453) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 126456722931766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1004422578034032798) (lf 1022438072832983078) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 5435957261) (lf 3514795) (lf 8191345245313766752282) (lf 5435957261)) (node (lf 11068532865973856059428) (lf 8486313008707584557086) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898132676) (lf 981902379396579414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893027) (lf 1130524467245318232) (lf 893027) (lf 893027))) (node (node (lf 3825475609) (lf 139648581017630) (lf 7674692301558441803812) (lf 3825475609)) (node (lf 65425170178103) (lf 7822257251347178405932) (lf 65425170178103) (lf 65425170178103)) (node (lf 8043744303020015894674) (lf 1130517865075179532) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 8191029986742780477454) (lf 2056437) (lf 2056437))) (node (node (lf 990895282853150860) (lf 98964972798004) (lf 8117450202418946539582) (lf 990895282853150860)) (node (lf 106115691405471) (lf 981901273039798318) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564384921) (lf 1022439171270885398) (lf 14564384921) (lf 14564384921)) (node (lf 3522827) (lf 6936696429023057936404) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 7231952420594004721684) (lf 155659)) (node (lf 52231030431767) (lf 126452763508790) (lf 8117504250012521594950) (lf 52231030431767)) (node (lf 869299194305118368) (lf 7896044232040197341236) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610245001371) (lf 1130504672277626912) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1812045835) (lf 3195205) (lf 8117414151631694954518) (lf 1812045835)) (node (lf 30239724216359) (lf 1035944471454072916) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 139653412601910) (lf 15638077641) (lf 15638077641)) (node (lf 729169) (lf 1130511271226540092) (lf 729169) (lf 729169))) (node (node (lf 12013707411) (lf 3391851) (lf 7969822190140798730272) (lf 12013707411)) (node (lf 91277957943849737030778894) (lf 1035933478015516702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945543) (lf 1144034165810479180) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859755) (lf 8191029985643268849676) (lf 1859755) (lf 1859755))) (node (node (lf 10404369013426501148690) (lf 1035922479140667397) (lf 7674701309857208188966) (lf 10404369013426501148690)) (node (lf 12953526441) (lf 8486457131592242069548) (lf 12953526441) (lf 12953526441)) (node (lf 121510599237781) (lf 1022425976594284558) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443416757) (lf 7305658328797149446158) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597603) (lf 3359011) (lf 8560145015501272629268) (lf 1597603)) (node (lf 105014032031895) (lf 102263641899066) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681079912863791333380) (lf 8486430114392524308532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820749) (lf 1044959918857977888) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 8191345243114743496726) (lf 9887797105876965343236)) (node (lf 3825541157) (lf 126452763508836) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 8486457139288823463994) (lf 14698504331) (lf 14698504331)) (node (lf 107598678076773038304280644) (lf 1022424880303865918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14295408787) (lf 3375485) (lf 7305793446681575456800) (lf 14295408787)) (node (lf 12148170915) (lf 139648580747294) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092016033906830) (lf 139652204626004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 8117396131735627300876) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 116557158711342) (lf 7969930289725995352120) (lf 120409073868947)) (node (lf 105015911276715) (lf 139650056749102) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106488855) (lf 1022420479438716948) (lf 48934106488855) (lf 48934106488855)) (node (lf 958573) (lf 8117459183229922230286) (lf 958573) (lf 958573)))) (node (node (node (lf 1237127) (lf 3522861) (lf 7674539171474529533974) (lf 1237127)) (node (lf 2214846481) (lf 117660630163542) (lf 2214846481) (lf 2214846481)) (node (lf 98531217821732469624815622) (lf 927843783054671926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 52232641437727) (lf 1044959919126413348) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 113810124972175) (lf 3227993) (lf 8191201130125690634266) (lf 113810124972175)) (node (lf 3959808043) (lf 810734797835321374) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 1035940077366984780) (lf 121509793849541) (lf 121509793849541)) (node (lf 1071983720075411622) (lf 1130522267014070342) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7895918115861830975622) (lf 86870478733342) (lf 8560289137286418513952) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 7896017206044386557996) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1022405085738827788) (lf 6107619411) (lf 6107619411)) (node (lf 130857723298000) (lf 7010429358823966933006) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12684894349) (lf 837768490630152199) (lf 8117459208518689669180) (lf 12684894349)) (node (lf 12953559227) (lf 113262583201838) (lf 12953559227) (lf 12953559227)) (node (lf 122609976631447) (lf 846759199962005526) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326211) (lf 7305586274501646270484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253511) (lf 3227961) (lf 8191093041535610290198) (lf 1253511)) (node (lf 12013854883) (lf 981896877879017548) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1035940071326974006) (lf 5973286983) (lf 5973286983)) (node (lf 6376104025) (lf 1022420481854636088) (lf 6376104025) (lf 6376104025))) (node (node (lf 1187983) (lf 3457381) (lf 7010501426313609642016) (lf 1187983)) (node (lf 12684992683) (lf 918821190502891550) (lf 12684992683) (lf 12684992683)) (node (lf 8707854107422429315212) (lf 119859653148762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909387) (lf 1044959922884509788) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 810742499852582956) (lf 8117423166527531106340) (lf 10805780631)) (node (lf 30239992635415) (lf 8486340038001930223660) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076821) (lf 1044959917515800588) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056419) (lf 7010456380421731205134) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121435) (lf 139650057412660) (lf 8117459209618201296958) (lf 34636831121435)) (node (lf 105565935583390) (lf 126450683117614) (lf 105565935583390) (lf 105565935583390)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7969714097152671875092) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 8117396136133673811988) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 105565598990341) (lf 8191327260602071187536) (lf 86441664369572064459407374)) (node (lf 97322144410151951708749891) (lf 918839889180065844) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9224362949183415074970) (lf 1022421579755667488) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 10403029131) (lf 3342661) (lf 8117423158830949711894) (lf 10403029131)) (node (lf 88859811084653856798556166) (lf 139652204494855) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 963875885856505914) (lf 5302231115) (lf 5302231115)) (node (lf 12986931216839938277408) (lf 936852083230507068) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 14161207443) (lf 3285391) (lf 7010609512704666730528) (lf 14161207443)) (node (lf 1581229) (lf 918821192113684510) (lf 1581229) (lf 1581229)) (node (lf 131405666967695) (lf 1144030867409764430) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023323630321834) (lf 7010483400919983849484) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550660251) (lf 139649520558124) (lf 8191237165519779430438) (lf 12550660251)) (node (lf 34638710399003) (lf 981879283478380588) (lf 34638710399003) (lf 34638710399003)) (node (lf 134704470204565) (lf 990869989991612430) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580633) (lf 7674692289463813898254) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 303109) (lf 3227941) (lf 7969930269934786052116) (lf 303109)) (node (lf 122608365592731) (lf 139650459451399) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111478853827) (lf 954862083760619572) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832804045) (lf 1022420480512458788) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835723) (lf 3342673) (lf 6936696432321592819738) (lf 112711552835723)) (node (lf 1384615) (lf 139653412601861) (lf 1384615) (lf 1384615)) (node (lf 42336231399437) (lf 8486466146488078221370) (lf 42336231399437) (lf 42336231399437)) (node (lf 65428391796839) (lf 1130517868430622782) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7822230218758660702340) (lf 3473789) (lf 8191237162221244547104) (lf 7822230218758660702340)) (node (lf 837768498751226002) (lf 837764092583591980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12396576851988690042896) (lf 1035945568885309526) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089199) (lf 8560145011103226118156) (lf 2089199) (lf 2089199))) (node (node (lf 10805797005) (lf 119855693643822) (lf 8560280143281303289912) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 119852807667758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038939215151174) (lf 1022425976996937748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 761917) (lf 8117504219226196017166) (lf 761917) (lf 761917)))) (node (node (node (lf 139271) (lf 3457327) (lf 6125039690877872898070) (lf 139271)) (node (lf 12953329823) (lf 119859653435482) (lf 12953329823) (lf 12953329823)) (node (lf 127007486189767) (lf 1035930175722176566) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699612367) (lf 1130506871703568422) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 927820697673220230) (lf 3473755) (lf 8191210137324945391642) (lf 927820697673220230)) (node (lf 12550774955) (lf 927828389891784734) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 981897981350068302) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353597059530792) (lf 1022435876628267088) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1253401) (lf 918821194462494750) (lf 7969741127546529169444) (lf 1253401)) (node (lf 9002857885867424759972) (lf 105564659433516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 1022418279878557708) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 6124994650483552600078) (lf 958515) (lf 958515))) (node (node (lf 14832279693) (lf 105565196967988) (lf 8191291220809935880252) (lf 14832279693)) (node (lf 12953559213) (lf 126456722931758) (lf 12953559213) (lf 12953559213)) (node (lf 972895731106496662) (lf 1022421579084578838) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3391803) (lf 7674593214670058078230) (lf 1253509)) (node (lf 55528894275619) (lf 112159246549068) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028805) (lf 1035941170838618166) (lf 7047028805) (lf 7047028805)) (node (lf 6376071249) (lf 1022424879901212728) (lf 6376071249) (lf 6376071249))) (node (node (lf 14026940557) (lf 3408231) (lf 6936723457217891975200) (lf 14026940557)) (node (lf 11611185293) (lf 139648580370462) (lf 11611185293) (lf 11611185293)) (node (lf 52232238784583) (lf 17047224420) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 6936615359831718608908) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 94567060127788) (lf 8117504231320823922724) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 954868685662224428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327672045589) (lf 1022401787338113038) (lf 64327672045589) (lf 64327672045589)) (node (lf 1859763) (lf 8191048001141289992206) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165847) (lf 102263641554998) (lf 8191291221909447508030) (lf 52229017165847)) (node (lf 139650863194270) (lf 105565196304436) (lf 139650863194270) (lf 139650863194270)) (node (lf 52232909840411) (lf 1022420479841370138) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 6789140490831622602772) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 8117414150532183326740) (lf 1204359)) (node (lf 122606352326811) (lf 918836587625283642) (lf 8560289170271767347292) (lf 122606352326811)) (node (lf 13624729795) (lf 981890283963367476) (lf 13624729795) (lf 13624729795)) (node (lf 6241869901) (lf 1022431475360464928) (lf 6241869901) (lf 6241869901))) (node (node (lf 11476787339) (lf 3260743) (lf 8191237156723686408214) (lf 11476787339)) (node (lf 1035920284480454790) (lf 1035945571099918422) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 139650863153210) (lf 13893214411) (lf 13893214411)) (node (lf 811075) (lf 1022435875286089788) (lf 811075) (lf 811075))) (node (node (lf 1220629) (lf 3424627) (lf 8191201133424225517600) (lf 1220629)) (node (lf 105564660367504) (lf 1144027565653606430) (lf 105564660367504) (lf 105564660367504)) (node (lf 122609439662223) (lf 139651801972814) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 8117288045344570212364) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627467) (lf 9060139054) (lf 8191327237512327004198) (lf 12550627467)) (node (lf 11584834534455804051482) (lf 98959670804526) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9002984002601856041108) (lf 1022399588717477908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16376463576) (lf 7305766415188206534670) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 1351813) (lf 3162407) (lf 8560280123490093989908) (lf 1351813)) (node (lf 122608365592719) (lf 112163072041036) (lf 122608365592719) (lf 122608365592719)) (node (lf 954873085387358340) (lf 1144031965176578100) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6376087631) (lf 1022424878559035428) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 7969714100451206758426) (lf 7527046280383705464964)) (node (lf 12416524453) (lf 6641602572536254922782) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 1035930175722520634) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798918) (lf 1022431477776384068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84023517438318590189256710) (lf 12886007813) (lf 8191246169420499304480) (lf 84023517438318590189256710)) (node (lf 33538930286613) (lf 94564711252012) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448521) (lf 139652607279194) (lf 14027448521) (lf 14027448521)) (node (lf 17114718415) (lf 8191246158425383026700) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684845205) (lf 126452763508782) (lf 7969849227131725791292) (lf 12684845205)) (node (lf 1548349) (lf 927843783054671918) (lf 1548349) (lf 1548349)) (node (lf 103367511432038389123694614) (lf 1022438071625023508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204511707326) (lf 8191345238716696985614) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 335889) (lf 3473717) (lf 7231844335302459260950) (lf 335889)) (node (lf 864779649745617040) (lf 126456722931717) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7896134315035445444742) (lf 116561118134326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 122609976598687) (lf 1022425978204897318) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1140973581) (lf 3375457) (lf 8117504225823265783834) (lf 1140973581)) (node (lf 837764100167843978) (lf 864790095105261598) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 963886881375436884) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 1022439175163199568) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972893719) (lf 981871589245796382) (lf 6936804524210208047140) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 139649519894572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 1022424876948422668) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 7231799294908138962958) (lf 811091) (lf 811091))) (node (node (lf 990879889287708812) (lf 954862086109429812) (lf 8191345264005464424508) (lf 990879889287708812)) (node (lf 34638576148527) (lf 139651667558446) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973401685) (lf 1022431474689376278) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384593) (lf 3522875) (lf 6936804516513626652694) (lf 1384593)) (node (lf 88255274414891845003001860) (lf 954876379760590926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1035944469373550646) (lf 13490512069) (lf 13490512069)) (node (lf 6376005665) (lf 1130517868027969592) (lf 6376005665) (lf 6376005665))) (node (node (lf 1204243) (lf 3539303) (lf 8117315077937450762272) (lf 1204243)) (node (lf 15906218125) (lf 8486340030305348829214) (lf 15906218125) (lf 15906218125)) (node (lf 52232104501263) (lf 1144027568740614220) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056429) (lf 5534689831825006821388) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 927836090164428844) (lf 7674674288259443916838) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 139650863038508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510599237843) (lf 1022408384407977998) (lf 121510599237843) (lf 121510599237843)) (node (lf 958565) (lf 7010483402019495477262) (lf 958565) (lf 958565))) (node (node (lf 17044242358287) (lf 112159246352438) (lf 8191345265104976052286) (lf 17044242358287)) (node (lf 106115691421857) (lf 963869282075590708) (lf 106115691421857) (lf 106115691421857)) (node (lf 12765561280206010400794) (lf 1022431474957811738) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178773) (lf 8191093040436098662420) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 8191102047635353419796) (lf 155655)) (node (lf 52231030431771) (lf 8926298166) (lf 8191291225207982391364) (lf 52231030431771)) (node (lf 106115557171361) (lf 7527109350565335220276) (lf 106115557171361) (lf 106115557171361)) (node (lf 121510733439131) (lf 1130493677161185312) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 7379454317793767374980) (lf 3547567) (lf 7305757412386998288406) (lf 7379454317793767374980)) (node (lf 810742502000967812) (lf 981901276059746388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270277) (lf 139652607197238) (lf 14564270277) (lf 14564270277)) (node (lf 761937) (lf 1130507972691607612) (lf 761937) (lf 761937))) (node (node (lf 5570224147) (lf 3309929) (lf 7231952427191074488352) (lf 5570224147)) (node (lf 11142328850567594852390) (lf 963875883977457694) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912858300615) (lf 963882477154910284) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958091) (lf 7010438364923710062604) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707979) (lf 981879285827190828) (lf 7674692302657953431590) (lf 50031738707979)) (node (lf 12953526453) (lf 927836087949836332) (lf 12953526453) (lf 12953526453)) (node (lf 117112149942421) (lf 1022420479036063758) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 8191075022739054264334) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3211553) (lf 7969849205141493235732) (lf 1597579)) (node (lf 122606352326799) (lf 981886982408585274) (lf 122606352326799) (lf 122606352326799)) (node (lf 55530505150531) (lf 7896125296833490157620) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241820749) (lf 1130524463487221792) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3490125) (lf 8560226081394077073430) (lf 1155085)) (node (lf 2751782949) (lf 1035947770123173978) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 927843784531230778) (lf 14698537163) (lf 14698537163)) (node (lf 59930430971973) (lf 1044938474623098940) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10182981059645284720644) (lf 3449251) (lf 8117423164328507850784) (lf 10182981059645284720644)) (node (lf 3959840803) (lf 1144031963700183070) (lf 3959840803) (lf 3959840803)) (node (lf 8781587041621250719886) (lf 8486484175180238897236) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941677) (lf 8117315066942334484492) (lf 1941677) (lf 1941677))) (node (node (lf 102815008776331) (lf 112159112134702) (lf 8191210153817619808312) (lf 102815008776331)) (node (lf 105016045559979) (lf 954862082686615598) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232775721031) (lf 1022408384810631188) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 7969876223440722624526) (lf 2089211) (lf 2089211)))) (node (node (node (lf 319495) (lf 3375405) (lf 6936669408524805292054) (lf 319495)) (node (lf 8191210140627843072142) (lf 116561118535764) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630687948871) (lf 139650057142324) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232909938767) (lf 1022435873675477028) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81604190059559036492267526) (lf 3539287) (lf 8191183115727181119514) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 7822194193255813709854) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 963882483328925772) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071984270166999238) (lf 1022431477910601798) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 118208171548823) (lf 810734803271188510) (lf 8191327234213792120864) (lf 118208171548823)) (node (lf 103916265447603) (lf 7527082324569524437036) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 1022398488668962828) (lf 1728595) (lf 1728595)) (node (lf 1941737) (lf 5534689832924518449166) (lf 1941737) (lf 1941737))) (node (node (lf 10805747853) (lf 98964972421172) (lf 8191237177614407335996) (lf 10805747853)) (node (lf 1423171021246464044) (lf 1035930175722176558) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610110881943) (lf 1130491477466808342) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 6936651393026784149524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3506487) (lf 8191075027137100775446) (lf 79791760605869320014184452)) (node (lf 11476967587) (lf 17047224455) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 17047224374) (lf 1646665) (lf 1646665)) (node (lf 1144036915530088606) (lf 1022439172344627238) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 5436088337) (lf 3375461) (lf 6125057710773940551712) (lf 5436088337)) (node (lf 11068532865973856059404) (lf 1144013272002232350) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117504253868195217548) (lf 117660629893206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893003) (lf 1022439175700070488) (lf 893003) (lf 893003))) (node (node (lf 5972959257) (lf 139648581034014) (lf 8117414159328276348964) (lf 5972959257)) (node (lf 31339772698647) (lf 7896044227642150830124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1022435872064864268) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 5903651735997144842254) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 98965107015732) (lf 8191237178713918963774) (lf 1302559)) (node (lf 140200686117051) (lf 139652204494894) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564368585) (lf 1130525562327777302) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 7010483405318030360596) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 7305739396888977145876) (lf 286739)) (node (lf 52231030431759) (lf 17046741046) (lf 8117540278809540624454) (lf 52231030431759)) (node (lf 1597507) (lf 8043618184630142189620) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029675210) (lf 846764697520144416) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1812062219) (lf 3227973) (lf 8191201127926667378710) (lf 1812062219)) (node (lf 30239724199971) (lf 1035944471588290644) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638143177) (lf 918839889582719034) (lf 15638143177) (lf 15638143177)) (node (lf 5973352481) (lf 891816086956720188) (lf 5973352481) (lf 5973352481))) (node (node (lf 14161191059) (lf 3457387) (lf 8117396142730743578656) (lf 14161191059)) (node (lf 12953428137) (lf 139650862923806) (lf 12953428137) (lf 12953428137)) (node (lf 114912858267791) (lf 139651667755084) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056395) (lf 7674539165976971395084) (lf 2056395) (lf 2056395))) (node (node (lf 10404369013426501148682) (lf 1035922481221517356) (lf 8117423167627042734118) (lf 10404369013426501148682)) (node (lf 12953526425) (lf 1144030865128063020) (lf 12953526425) (lf 12953526425)) (node (lf 119311307415701) (lf 1022431474152505358) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 7674593210272011567118) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3457315) (lf 8117450179329202356244) (lf 7158066364012550996100)) (node (lf 122606218076311) (lf 1035930177802911802) (lf 122606218076311) (lf 122606218076311)) (node (lf 97926681115941660810297348) (lf 1144027567130001460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 121510733455565) (lf 1022408385884373028) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 9887797121270329483268) (lf 3490127) (lf 8560280124589605617686) (lf 9887797121270329483268)) (node (lf 7046766629) (lf 126452897726564) (lf 7046766629) (lf 7046766629)) (node (lf 8043708269824413548682) (lf 1144030866067587130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 107598678076773038304280612) (lf 1022425979815510078) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12147957909) (lf 3391869) (lf 7674728328156437577760) (lf 12147957909)) (node (lf 12148170899) (lf 1144040759793336350) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1144040763417215060) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 7674701295563557027852) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 116557292929070) (lf 8117504242315940200504) (lf 120409073868939)) (node (lf 105015911276699) (lf 102258474139694) (lf 105015911276699) (lf 105015911276699)) (node (lf 47834326425623) (lf 1130507970007253012) (lf 47834326425623) (lf 47834326425623)) (node (lf 958525) (lf 8191246159524894654478) (lf 958525) (lf 958525)))) (node (node (node (lf 1368199) (lf 3359023) (lf 7969687076654419230742) (lf 1368199)) (node (lf 1297054836638023696) (lf 117660630179926) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 98531217821735768226848774) (lf 954865381221548086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 1022418281623388198) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 113810124955787) (lf 3359067) (lf 7674701303260138422298) (lf 113810124955787)) (node (lf 3959775267) (lf 86865042849822) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 139651668508748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 1022438074980466758) (lf 1908841) (lf 1908841))) (node (node (lf 963853893275631750) (lf 837756401169678366) (lf 6936723459416915230756) (lf 963853893275631750)) (node (lf 101716973625493) (lf 8043591158634331406380) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 1022407284762116108) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 8191020979543525720078) (lf 974965) (lf 974965))) (node (node (lf 14832377997) (lf 837768495797583924) (lf 8191246184813662093372) (lf 14832377997)) (node (lf 12685107381) (lf 116561118134318) (lf 12685107381) (lf 12685107381)) (node (lf 122609976533143) (lf 1022420479572934678) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 7674521155976508391444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3277113) (lf 6936723451720333836310) (lf 1384583)) (node (lf 12013887651) (lf 981896878013235276) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 139651667558454) (lf 7047028807) (lf 7047028807)) (node (lf 6376104017) (lf 1130506872911527992) (lf 6376104017) (lf 6376104017))) (node (node (lf 14026940559) (lf 3506533) (lf 8117306070738196004896) (lf 14026940559)) (node (lf 11611234445) (lf 927828389891850270) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898083468) (lf 1035947773948379226) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909355) (lf 1044959923018727518) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 810742494416699399) (lf 8191210142822503530532) (lf 12416393367)) (node (lf 34638307581975) (lf 1144016571476688940) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1022398488803180558) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 7231817309306648477710) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165851) (lf 139650056749063) (lf 8191246185913173721150) (lf 52229017165851)) (node (lf 139650863194298) (lf 17046470702) (lf 139650863194298) (lf 139650863194298)) (node (lf 52233044189267) (lf 1022408385213284378) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293453) (lf 8117288049742616723476) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 8191183112428646236180) (lf 1204357)) (node (lf 88521357615255) (lf 105565599604794) (lf 8191345275000580702288) (lf 88521357615255)) (node (lf 13356277955) (lf 927847088434823220) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956382669815962) (lf 1022424878290599968) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 11476770955) (lf 3162439) (lf 8191210135125922136086) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 139652204912724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 981890284366020666) (lf 6107537483) (lf 6107537483)) (node (lf 1859683) (lf 1022431477239513148) (lf 1859683) (lf 1859683))) (node (node (lf 12013756563) (lf 3482023) (lf 7674692299359418548256) (lf 12013756563)) (node (lf 1417361) (lf 8486421095098641645598) (lf 1417361) (lf 1417361)) (node (lf 122609439695047) (lf 1144031966921408590) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 7231844329804901122060) (lf 1941613) (lf 1941613))) (node (node (lf 14698143899) (lf 98964972404782) (lf 8191246172719034187814) (lf 14698143899)) (node (lf 33539064487963) (lf 1035922479141126188) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003002018649834406084) (lf 1022438071222370318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580601) (lf 7969840194643703595022) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 565253) (lf 3260709) (lf 8117504222524730900500) (lf 565253)) (node (lf 105014031999119) (lf 139650460082234) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747289283) (lf 8486457135990288580660) (lf 117111747289283) (lf 117111747289283)) (node (lf 121510666338508) (lf 1130506871569350692) (lf 121510666338508) (lf 121510666338508))) (node (node (lf 11611021453) (lf 3391829) (lf 7010483408616565243930) (lf 11611021453)) (node (lf 12416524455) (lf 139653412855910) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 1144031965579231290) (lf 51132458688525) (lf 51132458688525)) (node (lf 61029942616103) (lf 1130525565012131902) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1237015) (lf 3506557) (lf 7674737335355692335136) (lf 1237015)) (node (lf 1482805) (lf 105564659367980) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 139652338843734) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958095) (lf 7969876222341210996748) (lf 1958095) (lf 1958095))) (node (node (lf 12684894363) (lf 119855827861550) (lf 7231979464182001549372) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 17046093870) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038939215151126) (lf 1022431474555158548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711431637323710524) (lf 8191291195521168441358) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 204807) (lf 3522863) (lf 6789122477532624715798) (lf 204807)) (node (lf 106113677910169) (lf 12885721093) (lf 106113677910169) (lf 106113677910169)) (node (lf 118211393151171) (lf 139650459451446) (lf 118211393151171) (lf 118211393151171)) (node (lf 122610245034143) (lf 1022421580158320678) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 927828394321764486) (lf 3490139) (lf 7969876230037792391194) (lf 927828394321764486)) (node (lf 11611234443) (lf 139648580304926) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 113262583382094) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353596925313064) (lf 1130522267685158992) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1677910037) (lf 954849991481524254) (lf 8117315080136474017828) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 954857684640120876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 846753702403866636) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 6789077437138304417806) (lf 974947) (lf 974947))) (node (node (lf 14832607381) (lf 918833288956182580) (lf 8560226102284798001212) (lf 14832607381)) (node (lf 12685058221) (lf 17047224366) (lf 12685058221) (lf 12685058221)) (node (lf 999917878962077846) (lf 1022424877619511318) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3383707) (lf 8559964871516177481748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 3440955) (lf 7969741119849947774998) (lf 1384581)) (node (lf 55528894341157) (lf 1035940073541779532) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 139651801792566) (lf 5973352521) (lf 5973352521)) (node (lf 778329) (lf 1022425979412856888) (lf 778329) (lf 778329))) (node (node (lf 1319057) (lf 3424615) (lf 7010510433512864399392) (lf 1319057)) (node (lf 15906218149) (lf 864793393640194078) (lf 15906218149) (lf 15906218149)) (node (lf 44535523106831) (lf 139653413339238) (lf 44535523106831) (lf 44535523106831)) (node (lf 13355938164704931299370) (lf 7010402336126691033100) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 8191345250811324891172) (lf 14563877013)) (node (lf 1515577) (lf 981890283426496556) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 1022405085873045518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 6125039686479826386958) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 12885991478) (lf 8560226103384309628990) (lf 34636831121423)) (node (lf 139650796044446) (lf 918833285130797108) (lf 139650796044446) (lf 139650796044446)) (node (lf 12765570287955625001034) (lf 1130507970409906202) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 7010501419716539875348) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 8191201126827155750932) (lf 1335431)) (node (lf 88521357582479) (lf 927843786880041018) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161600707) (lf 105565196681268) (lf 14161600707) (lf 14161600707)) (node (lf 761947) (lf 1130517866417356832) (lf 761947) (lf 761947))) (node (node (lf 13624270987) (lf 3293511) (lf 8117459187627968741398) (lf 13624270987)) (node (lf 1035920284480454790) (lf 139652339130454) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 7896125300132025040954) (lf 13758980291) (lf 13758980291)) (node (lf 811043) (lf 1130522266342981692) (lf 811043) (lf 811043))) (node (node (lf 10182836929063844724740) (lf 3473779) (lf 7231979448788838760480) (lf 10182836929063844724740)) (node (lf 1466419) (lf 8043735266125826129950) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 8043744303011894837332) (lf 131405532684431) (lf 131405532684431)) (node (lf 893005) (lf 8191075021639542636556) (lf 893005) (lf 893005))) (node (node (lf 14698111115) (lf 102263507337262) (lf 7010609525898806263864) (lf 14698111115)) (node (lf 11584834534455803985946) (lf 837768490630152238) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9003002017000365523092) (lf 1022401787740766228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16376463544) (lf 7674701296663068655630) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1613957) (lf 3211559) (lf 8560289130689348747284) (lf 1613957)) (node (lf 7010483411371519295630) (lf 113262583201797) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 954875284410613892) (lf 981883681524891700) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6376087583) (lf 1130511269615927332) (lf 6376087583) (lf 6376087583))) (node (node (lf 1171471) (lf 3408215) (lf 8117288053041151606810) (lf 1171471)) (node (lf 15637749925) (lf 774706000950558750) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 139650459795514) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798886) (lf 1022435875822960708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84023517546404981246148614) (lf 774706006252159006) (lf 7969930276531855818784) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 139649519829036) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 1144040763819868250) (lf 14027448465) (lf 14027448465)) (node (lf 16040927441) (lf 7969930265536739541004) (lf 16040927441) (lf 16040927441))) (node (node (lf 14832328853) (lf 126452897726510) (lf 8117423179721670639676) (lf 14832328853)) (node (lf 33539064504365) (lf 954865381221548078) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610110882003) (lf 1022439171136667668) (lf 122610110882003) (lf 122610110882003)) (node (lf 140204511576254) (lf 5903633724897170210836) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 598033) (lf 3522869) (lf 7305631311597431685142) (lf 598033)) (node (lf 1335331) (lf 126456723185766) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 117660629778486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140202699579551) (lf 1130512369261789222) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731791) (lf 3408225) (lf 8191291202118238208026) (lf 2214731791)) (node (lf 1417261) (lf 7600869293167915466782) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 981901279884951636) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257833) (lf 1130525566220091472) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214797333) (lf 86870479110174) (lf 7010591500505180471332) (lf 2214797333)) (node (lf 31339772796951) (lf 864793394579718188) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 7674521152677973508110) (lf 811059) (lf 811059))) (node (node (lf 990895282853200020) (lf 963869285364187188) (lf 8560289152679581302844) (lf 990895282853200020)) (node (lf 34638576148511) (lf 963883575726948398) (lf 34638576148511) (lf 34638576148511)) (node (lf 12691760790363645214744) (lf 1130517865746268182) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646737) (lf 3244349) (lf 7674674279463350894614) (lf 1646737)) (node (lf 88255274414894044227608580) (lf 113258758176846) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 139652204494902) (lf 14027399367) (lf 14027399367)) (node (lf 778273) (lf 1022438074040942648) (lf 778273) (lf 778273))) (node (node (lf 1543675923) (lf 3178857) (lf 8191102054232423186464) (lf 1543675923)) (node (lf 103915460010125) (lf 1144016570537164830) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 7896161338824648720460) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941707) (lf 7231790286609372577804) (lf 1941707) (lf 1941707))) (node (node (lf 7969822190145161576596) (lf 954857687928700972) (lf 8117396146029278461990) (lf 7969822190145161576596)) (node (lf 1405154423445291032) (lf 7822338316140471222316) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311307530437) (lf 1130494775464869902) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 7231844330904412749838) (lf 958549) (lf 958549))) (node (node (lf 34636696870935) (lf 113258757996598) (lf 7674737355146901635140) (lf 34636696870935)) (node (lf 12953575609) (lf 981883680853508148) (lf 12953575609) (lf 12953575609)) (node (lf 12765570287405265141786) (lf 1022438072027676698) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 8560027921910960783380) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286727) (lf 3162391) (lf 6936804515414115024916) (lf 286727)) (node (lf 34636696838159) (lf 9060515894) (lf 8191345268403510935620) (lf 34636696838159)) (node (lf 12953559201) (lf 7600896326860307644468) (lf 12953559201) (lf 12953559201)) (node (lf 122610245066955) (lf 1022408385615937568) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1138699) (lf 3359043) (lf 7674692293861860409366) (lf 1138699)) (node (lf 810742502202318980) (lf 116557158842452) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012101) (lf 126450683117622) (lf 15638012101) (lf 15638012101)) (node (lf 6241787937) (lf 882808887701962812) (lf 6241787937) (lf 6241787937))) (node (node (lf 10134659219) (lf 3342697) (lf 7305739403486046912544) (lf 10134659219)) (node (lf 11142328850567594852366) (lf 981890282486972446) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 122609573945547) (lf 8486466156383682871372) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958059) (lf 7674521151578461880332) (lf 1958059) (lf 1958059))) (node (node (lf 10404224882845061103626) (lf 94564711235589) (lf 8191201136722760400934) (lf 10404224882845061103626)) (node (lf 12416622761) (lf 8486430109994477797420) (lf 12416622761) (lf 12416622761)) (node (lf 121510599237829) (lf 1130506870092955662) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 6125057700878335901710) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1335443) (lf 3244321) (lf 8117423157731438084116) (lf 1335443)) (node (lf 122608365609119) (lf 102261292744709) (lf 122608365609119) (lf 122608365609119)) (node (lf 55531042086981) (lf 1144026467618357300) (lf 55531042086981) (lf 55531042086981)) (node (lf 761941) (lf 1022439171941974048) (lf 761941) (lf 761941))) (node (node (lf 42334217707533) (lf 3408207) (lf 8117540252421261557782) (lf 42334217707533)) (node (lf 3825541159) (lf 139652607565914) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 8486430117691059191866) (lf 13893197963) (lf 13893197963)) (node (lf 59930430971941) (lf 1044959920737026108) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10268876947) (lf 3187075) (lf 8191210140623480274976) (lf 10268876947)) (node (lf 3959840787) (lf 1144034162723471390) (lf 3959840787) (lf 3959840787)) (node (lf 8781650092566125297806) (lf 1144034166347350100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 8191102043237306908684) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407194820747) (lf 112159246352430) (lf 8560145035292481929272) (lf 120407194820747)) (node (lf 105016045559963) (lf 963869282075574318) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427317923927) (lf 1022418280415428628) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056411) (lf 8191237152325639897102) (lf 2056411) (lf 2056411)))) (node (node (node (lf 581639) (lf 3440941) (lf 7010456384819777716246) (lf 581639)) (node (lf 8191210140077751713934) (lf 116561118552148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 1144040761269731380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 52232909938719) (lf 1022438072698765348) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81605370651179753903570950) (lf 3178841) (lf 7010609509406131847194) (lf 81605370651179753903570950)) (node (lf 3154485291) (lf 774706004037566494) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 981896881838440524) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071984270166999206) (lf 1130517868967493702) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 118208171532435) (lf 810734803405406238) (lf 8191345248612301635616) (lf 118208171532435)) (node (lf 101716973740197) (lf 7600869300864496861228) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1022399588180606988) (lf 5839167571) (lf 5839167571)) (node (lf 1941713) (lf 5903624714399380570126) (lf 1941713) (lf 1941713))) (node (node (lf 12684894357) (lf 98965106638900) (lf 7674737350748855124028) (lf 12684894357)) (node (lf 106115557187765) (lf 139650459451438) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 7010438369321756573716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1106053) (lf 3522871) (lf 6125057705276382412822) (lf 1106053)) (node (lf 12013838499) (lf 954875280114745420) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 963882476215304246) (lf 4899528773) (lf 4899528773)) (node (lf 1144036915530023070) (lf 1044959919260631078) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 9731956877) (lf 3391845) (lf 6789140497428692369440) (lf 9731956877)) (node (lf 90673421238057828838834188) (lf 837756396002263070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1035945574925123670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971))) (node (node (lf 5973155865) (lf 94566925844524) (lf 8191201135623248773156) (lf 5973155865)) (node (lf 65424767508519) (lf 8043618180232095678508) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369429) (lf 1022438071088152588) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 6789095451536813932558) (lf 2007251) (lf 2007251))) (node (node (lf 18144022454295) (lf 1035926879268028468) (lf 7674737351848366751806) (lf 18144022454295)) (node (lf 140200686117023) (lf 117654455762990) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564368537) (lf 1044959918186889238) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 7674674278363839266836) (lf 548899)) (node (lf 86441664369572614550798358) (lf 17046093831) (lf 8191345269503022563398) (lf 86441664369572614550798358)) (node (lf 4765294659) (lf 8486340042399976734772) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675162) (lf 1022420480244023328) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 80396297311661228071944203) (lf 3260741) (lf 7674701301061115166742) (lf 80396297311661228071944203)) (node (lf 56628540203047) (lf 139652204494853) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560262142083443769540) (lf 927847088837476410) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 729121) (lf 1022425979681292348) (lf 729121) (lf 729121))) (node (node (lf 10403111059) (lf 3506539) (lf 8191183119025716002848) (lf 10403111059)) (node (lf 1417385) (lf 7822338308443889827870) (lf 1417385) (lf 1417385)) (node (lf 131406606508239) (lf 1144040762880344140) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056363) (lf 6125039685380314759180) (lf 2056363) (lf 2056363))) (node (node (lf 10671579283) (lf 1035922481355735084) (lf 8191210143922015158310) (lf 10671579283)) (node (lf 864792845361676440) (lf 963864884968865836) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 134704738771093) (lf 1130517865209397262) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 8191183109130111352846) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 106501) (lf 3178789) (lf 8191237155624174780436) (lf 106501)) (node (lf 105014032031887) (lf 1035930177937129530) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943860034904068) (lf 7896161325630509187124) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832853205) (lf 1022418281489170468) (lf 14832853205) (lf 14832853205))) (node (node (lf 11610988683) (lf 3178833) (lf 8560289131788860375062) (lf 11610988683)) (node (lf 7046897705) (lf 17046741092) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 8043744288718243676218) (lf 1679437) (lf 1679437)) (node (lf 107598678076771388835266596) (lf 1130512370872401982) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14295441557) (lf 3416479) (lf 7969876233336327274528) (lf 14295441557)) (node (lf 12550824099) (lf 810742494416715820) (lf 12550824099) (lf 12550824099)) (node (lf 5436465229) (lf 8486484176279750525014) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 8117423153333391573004) (lf 7449731119) (lf 7449731119))) (node (node (lf 8043618172539877081226) (lf 117656670355502) (lf 8191291218610912624696) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 12885344302) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317907527) (lf 1022424877485293588) (lf 65427317907527) (lf 65427317907527)) (node (lf 893021) (lf 8560181040999756775438) (lf 893021) (lf 893021)))) (node (node (node (lf 1630343) (lf 3408175) (lf 8117261029244364079126) (lf 1630343)) (node (lf 10805829785) (lf 119859653066757) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768159698950) (lf 963872580610506806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612375) (lf 846767996055027750) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 711647915559436422) (lf 3391835) (lf 7969849208440028119066) (lf 711647915559436422)) (node (lf 3959775243) (lf 837756396002197534) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 954876383585796174) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273498665) (lf 1022439174492110918) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 963857191877664902) (lf 105563719712773) (lf 7010510435711887654948) (lf 963857191877664902)) (node (lf 134702591025301) (lf 1144013272941756460) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 1130493675819008012) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 5682272792713718054926) (lf 958563) (lf 958563))) (node (node (lf 14832607393) (lf 105565196288005) (lf 7969930291925018607676) (lf 14832607393)) (node (lf 12685107373) (lf 117660629778478) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176198) (lf 1130506870629826582) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3482023) (lf 7969669061156398088212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646727) (lf 3309881) (lf 7010510428015306260502) (lf 1646727)) (node (lf 8338730055520019054755) (lf 112159112331340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 963883575726948406) (lf 5436416069) (lf 5436416069)) (node (lf 778333) (lf 1022421581366280248) (lf 778333) (lf 778333))) (node (node (lf 10805715085) (lf 3539301) (lf 8191093047033168429088) (lf 10805715085)) (node (lf 95119232770189) (lf 954849988058726430) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 139652608032858) (lf 1695823) (lf 1695823)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 810742499986800684) (lf 8117450188125295378468) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 918839888643194924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610133) (lf 1022399588314824718) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056371) (lf 7674539167076483022862) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 139650057429044) (lf 7969930293024530235454) (lf 18144022421519)) (node (lf 1144019871287689374) (lf 139653412601902) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 52233044189211) (lf 1022418280818081818) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 8191075026037589147668) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 8560117993903508357140) (lf 1335429)) (node (lf 88521357615247) (lf 105565599621178) (lf 8191345279398627213400) (lf 88521357615247)) (node (lf 13624713411) (lf 954868686199095348) (lf 13624713411) (lf 13624713411)) (node (lf 1810525) (lf 1022425977802244128) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3211591) (lf 8560145016600784257046) (lf 13624254603)) (node (lf 88859811120685952419553286) (lf 981902375571374166) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107553867) (lf 105565599334458) (lf 6107553867) (lf 6107553867)) (node (lf 827491) (lf 1130517868296405052) (lf 827491) (lf 827491))) (node (node (lf 14161240211) (lf 3359091) (lf 7969840204539308245024) (lf 14161240211)) (node (lf 1581225) (lf 1144026466141962270) (lf 1581225) (lf 1581225)) (node (lf 113813078204559) (lf 8486484171881704013902) (lf 113813078204559) (lf 113813078204559)) (node (lf 893029) (lf 7674566187574735667212) (lf 893029) (lf 893029))) (node (node (lf 12550627475) (lf 98965106622510) (lf 8191291208715307974694) (lf 12550627475)) (node (lf 34638576115739) (lf 139649520271404) (lf 34638576115739) (lf 34638576115739)) (node (lf 8117540287063797563540) (lf 1022439170734014478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443449529) (lf 8117414147233648443406) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1155205) (lf 3309861) (lf 8191291198819703324692) (lf 1155205)) (node (lf 122606218043535) (lf 112163071557637) (lf 122606218043535) (lf 122606218043535)) (node (lf 7822338331541218279556) (lf 1144030865664933940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 1022421580024102948) (lf 1826911) (lf 1826911))) (node (node (lf 13758505101) (lf 3424597) (lf 7231844337501482516506) (lf 13758505101)) (node (lf 15637749927) (lf 139653412872294) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 8486484160886587736122) (lf 51132727140421) (lf 51132727140421)) (node (lf 65427989127239) (lf 1130531062570352702) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 47832447049751) (lf 3539325) (lf 7969885240535582031904) (lf 47832447049751)) (node (lf 33538661834789) (lf 963864884029014060) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 1144040763551432790) (lf 14027448525) (lf 14027448525)) (node (lf 17114718439) (lf 8191237151226128269324) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832378011) (lf 8926298158) (lf 7305766440476973973564) (lf 14832378011)) (node (lf 9224218816401005428890) (lf 105565598990382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103367511405016791359471638) (lf 1130517865612050452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203773386943) (lf 8117540248023215046670) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 204805) (lf 3375413) (lf 6936696430122569564182) (lf 204805)) (node (lf 12953329817) (lf 12885991524) (lf 12953329817) (lf 12953329817)) (node (lf 127007486173379) (lf 112163071557686) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699612319) (lf 1130507971215212582) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 927828394254614662) (lf 3539291) (lf 8191246166121964421146) (lf 927828394254614662)) (node (lf 12550758563) (lf 810734797969588254) (lf 12550758563) (lf 12550758563)) (node (lf 130306960662733) (lf 1035941176878612558) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908967) (lf 1022438075651555408) (lf 1908967) (lf 1908967))) (node (node (lf 2214797335) (lf 963857187447488519) (lf 8191102056431446442020) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 981879282806997036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1022420478901846028) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 6936651389728249266190) (lf 974931) (lf 974931))) (node (node (lf 14832607373) (lf 918833289090400308) (lf 8117540273311982485564) (lf 14832607373)) (node (lf 864795044787683500) (lf 954875276826345518) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 999917328870719638) (lf 1022425977131155478) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646725) (lf 3473723) (lf 8117315072439892623382) (lf 1646725)) (node (lf 88253503491431971867082756) (lf 139651668025420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 981901273039798326) (lf 7047094345) (lf 7047094345)) (node (lf 6376071201) (lf 1130512370469748792) (lf 6376071201) (lf 6376071201))) (node (node (lf 14027071633) (lf 3457383) (lf 7231871362397781671968) (lf 14027071633)) (node (lf 12684992653) (lf 7527109338470707314718) (lf 12684992653) (lf 12684992653)) (node (lf 52232238784527) (lf 7822347340931912024140) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 7674485122781442850828) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 837764097751072812) (lf 8560280132286187012132) (lf 12416458905)) (node (lf 31339772813353) (lf 105564659810348) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 1130491476929937422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126034062429536434) (lf 6789122473134578204686) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 52229017165839) (lf 12886007862) (lf 8117540274411494113342) (lf 52229017165839)) (node (lf 106115691421881) (lf 927840484519755828) (lf 106115691421881) (lf 106115691421881)) (node (lf 12765570287955625000986) (lf 1022424877887946778) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 7231862348601457147924) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 7231979442191768993812) (lf 1597575)) (node (lf 105014166282391) (lf 954865384510095418) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161633475) (lf 1035933479491911732) (lf 14161633475) (lf 14161633475)) (node (lf 51133398294605) (lf 1022435873407041568) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 11476885643) (lf 3342663) (lf 8191246163922941165590) (lf 11476885643)) (node (lf 126455112851590) (lf 119855693725786) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698520779) (lf 8486421110491804434490) (lf 14698520779) (lf 14698520779)) (node (lf 1892579) (lf 990895278759051324) (lf 1892579) (lf 1892579))) (node (node (lf 10182981044251920580612) (lf 3506547) (lf 7305766425083811184672) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 954849989132714014) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491791) (lf 963886875201421396) (lf 131406606491791) (lf 131406606491791)) (node (lf 892973) (lf 7231862344203410636812) (lf 892973) (lf 892973))) (node (node (lf 14698373275) (lf 102263641554990) (lf 7674692312553558081592) (lf 14698373275)) (node (lf 11584825526706189451290) (lf 105565196288046) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9003002018649834291348) (lf 1022405086275698708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16376332472) (lf 8117423154432903200782) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 1105927) (lf 3260711) (lf 5903651740395191353366) (lf 1105927)) (node (lf 8191075032088930599054) (lf 113262583652430) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954875284611965060) (lf 8486484157588052852788) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376054863) (lf 1022425978070679588) (lf 6376054863) (lf 6376054863))) (node (node (lf 25840603766799) (lf 3424599) (lf 8191075029336124031002) (lf 25840603766799)) (node (lf 1515689) (lf 6862963501421172195358) (lf 1515689) (lf 1515689)) (node (lf 100344827939109294114947140) (lf 1144040761672384570) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563297027211302) (lf 1022438074846249028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 84023517546408279848181766) (lf 774706006386376734) (lf 8117504229121800667168) (lf 84023517546408279848181766)) (node (lf 33538661720085) (lf 810742494550982700) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 139653412601956) (lf 14027432137) (lf 14027432137)) (node (lf 1958121) (lf 8117504218126684389388) (lf 1958121) (lf 1958121))) (node (node (lf 12684845197) (lf 17046741038) (lf 8191210156016643063868) (lf 12684845197)) (node (lf 4094124085) (lf 963872580610506798) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 1044959918052671508) (lf 119311441748167) (lf 119311441748167)) (node (lf 1148555359906676926) (lf 6051207677487115059220) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 335897) (lf 3408183) (lf 7674566193072293806102) (lf 335897)) (node (lf 2617548835) (lf 126456723202150) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 119859653066806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140202699514015) (lf 1022431475763118118) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5435957263) (lf 3473761) (lf 8117540254620284813338) (lf 5435957263)) (node (lf 33538124898341) (lf 7896017198347805163550) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 116561118265428) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908937) (lf 1044959922079203408) (lf 1908937) (lf 1908937))) (node (node (lf 3825410069) (lf 1035914782559158277) (lf 8117396144929766834212) (lf 3825410069)) (node (lf 34638441930791) (lf 7527109346167288709164) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569923) (lf 1022425976460066828) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 7969669057857863204878) (lf 679987) (lf 679987))) (node (node (lf 990895282853200012) (lf 981883683873701940) (lf 7305793463174249873470) (lf 990895282853200012)) (node (lf 34638576082975) (lf 1035941170838618158) (lf 34638576082975) (lf 34638576082975)) (node (lf 14564384981) (lf 1022435872735952918) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 6125039689778361270292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384601) (lf 3277117) (lf 8117396137233185439766) (lf 1384601)) (node (lf 99517413499043) (lf 1035941173053407310) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 139652338729014) (lf 14564270279) (lf 14564270279)) (node (lf 6241853521) (lf 1022439173552586808) (lf 6241853521) (lf 6241853521))) (node (node (lf 1812111379) (lf 3211625) (lf 8560036935707285307424) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 918839887703670814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 8043735291414593568844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941675) (lf 8117234002149041668108) (lf 1941675) (lf 1941675))) (node (node (lf 1269787) (lf 963864887183458348) (lf 8191183122324250886182) (lf 1269787)) (node (lf 1405154423445192728) (lf 8043699245025388494892) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 119311307530389) (lf 1022418280012775438) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 7674566188674247294990) (lf 958517) (lf 958517))) (node (node (lf 52228882915351) (lf 116557292929078) (lf 8117459212916736180292) (lf 52228882915351)) (node (lf 106115691389089) (lf 1035926877187260468) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610379350227) (lf 1022439171539320858) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227925) (lf 6789149498030877360148) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548871) (lf 3211543) (lf 7010591491709087449108) (lf 548871)) (node (lf 52228882882575) (lf 126450682740741) (lf 8560280149878373056580) (lf 52228882882575)) (node (lf 12953526433) (lf 7822257255745224917044) (lf 12953526433) (lf 12953526433)) (node (lf 122610245066907) (lf 1022418281220735008) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1006739467) (lf 3178821) (lf 7969840199041750106134) (lf 1006739467)) (node (lf 1368103) (lf 116557293060180) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 17046470710) (lf 14564335817) (lf 14564335817)) (node (lf 761889) (lf 1022424880169648188) (lf 761889) (lf 761889))) (node (node (lf 10403094675) (lf 3359083) (lf 7674674284960909033504) (lf 10403094675)) (node (lf 11142328850567594819598) (lf 105563720286238) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858300559) (lf 1144031966787190860) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 8117243009348296425484) (lf 1859787) (lf 1859787))) (node (node (lf 10404368998033136959498) (lf 94566926286892) (lf 8560136018197622521894) (lf 10404368998033136959498)) (node (lf 12416622745) (lf 1144027566593130540) (lf 12416622745) (lf 12416622745)) (node (lf 134705007239381) (lf 1022424877082640398) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007221) (lf 7010510423617259749390) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597587) (lf 3277089) (lf 8191210134026410508308) (lf 1597587)) (node (lf 87421577519247) (lf 102263507681338) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926090784102505085681668) (lf 7896134304032744914996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761933) (lf 1130525562998865952) (lf 761933) (lf 761933))) (node (node (lf 9887652990688889487364) (lf 3440975) (lf 8191327228716233981974) (lf 9887652990688889487364)) (node (lf 7046766631) (lf 126450683117573) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1144027567532654650) (lf 14698504387) (lf 14698504387)) (node (lf 57731139018789) (lf 1130531062436134972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12147925139) (lf 3219847) (lf 8560145022098342395936) (lf 12147925139)) (node (lf 12550840499) (lf 1035914782559731742) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125265038) (lf 1035944469373681748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 7674674273965792755724) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 113258757996590) (lf 8117450199120411656248) (lf 120409073901723)) (node (lf 103916399648939) (lf 98962757812270) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232775720983) (lf 846758100450377748) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 8560172033800502018062) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1171591) (lf 3457325) (lf 7231817313704694988822) (lf 1171591)) (node (lf 1318945) (lf 117660629778437) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 918836583665713206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 52232909873183) (lf 1022439172210409508) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81605370723245044522893318) (lf 3211609) (lf 8117414153830718210074) (lf 81605370723245044522893318)) (node (lf 3959791659) (lf 1144008873955655710) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 112163071754316) (lf 114912724082829) (lf 114912724082829)) (node (lf 1044962122311188646) (lf 1022435875957178438) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 711652314142883974) (lf 86865042718727) (lf 8560280130087163756576) (lf 711652314142883974)) (node (lf 101716973740181) (lf 7822230229749414133804) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 1022401787203895308) (lf 6107603027) (lf 6107603027)) (node (lf 1908945) (lf 6789068429939049660430) (lf 1908945) (lf 1908945))) (node (node (lf 14832378005) (lf 837768495663366196) (lf 7969885255928744820796) (lf 14832378005)) (node (lf 106115557187757) (lf 112163071557678) (lf 106115557187757) (lf 106115557187757)) (node (lf 122609976631495) (lf 1022408384944848918) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 7231799298206673846292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187975) (lf 3211577) (lf 6936714444521079078934) (lf 1187975)) (node (lf 11476983971) (lf 954875280248963148) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 981896874993221686) (lf 5436416071) (lf 5436416071)) (node (lf 1144036915261587614) (lf 846777891659677752) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10805715087) (lf 3424613) (lf 6936714450018637217824) (lf 10805715087)) (node (lf 11611234469) (lf 105563719909406) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132620) (lf 139652339597398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909411) (lf 1022439175968505948) (lf 909411) (lf 909411))) (node (node (lf 10268893333) (lf 94567060062252) (lf 7674701308757696561188) (lf 10268893333)) (node (lf 65424767508503) (lf 837764095402262572) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133264076869) (lf 1022439170599796748) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 6936669404126758780942) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 1035926879402246196) (lf 7969885257028256448574) (lf 18144022454287)) (node (lf 140200551866527) (lf 139652607197230) (lf 140200551866527) (lf 140200551866527)) (node (lf 977398781112287384) (lf 1022405086678351898) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 7674566191972782178324) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 7969822183543728963604) (lf 77978150488493595035746308)) (node (lf 86441664369572614550765582) (lf 17046757430) (lf 8117540284307098763344) (lf 86441664369572614550765582)) (node (lf 5570617411) (lf 1144016572013559860) (lf 5570617411) (lf 5570617411)) (node (lf 9224371956933029609626) (lf 1130506871300915232) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 9597722763) (lf 3293509) (lf 7969849206241004863510) (lf 9597722763)) (node (lf 88858040197222780681601030) (lf 139652204896340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 954868686601748538) (lf 1663051) (lf 1663051)) (node (lf 663585) (lf 1130512370738184252) (lf 663585) (lf 663585))) (node (node (lf 12013723795) (lf 3539307) (lf 8560118000500578123808) (lf 12013723795)) (node (lf 12953428113) (lf 7896125284738862252062) (lf 12953428113) (lf 12953428113)) (node (lf 122609573945487) (lf 8486457150283939741774) (lf 122609573945487) (lf 122609573945487)) (node (lf 1663147) (lf 6789122472035066576908) (lf 1663147) (lf 1663147))) (node (node (lf 10671579275) (lf 139649520541740) (lf 8117450189224807006246) (lf 10671579275)) (node (lf 1531963) (lf 1144031964639707180) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 1022435872199081998) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 7010609502809062080526) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 172037) (lf 3195173) (lf 8191246162823429537812) (lf 172037)) (node (lf 122606218076303) (lf 139650460065850) (lf 122606218076303) (lf 122606218076303)) (node (lf 112713432342723) (lf 8043735278220454035508) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853197) (lf 846766896543399972) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472331) (lf 3244369) (lf 6789122479731647971354) (lf 13758472331)) (node (lf 11342766245) (lf 17046757476) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688581) (lf 963872581550260282) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892455) (lf 1022431477373730878) (lf 1892455) (lf 1892455))) (node (node (lf 14295670933) (lf 3441021) (lf 8117450185926272122912) (lf 14295670933)) (node (lf 12550824083) (lf 94561624244268) (lf 12550824083) (lf 12550824083)) (node (lf 5436448785) (lf 1144034166481567830) (lf 5436448785) (lf 5436448785)) (node (lf 1958119) (lf 8191210129628363997196) (lf 1958119) (lf 1958119))) (node (node (lf 10805797013) (lf 117656804573230) (lf 8191345261806441168952) (lf 10805797013)) (node (lf 9224227824150620029098) (lf 113254932594734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232641372183) (lf 1130511268542185492) (lf 52232641372183) (lf 52232641372183)) (node (lf 892989) (lf 7969930266636251168782) (lf 892989) (lf 892989)))) (node (node (node (lf 57349) (lf 3440943) (lf 8191048005539336503318) (lf 57349)) (node (lf 10805829777) (lf 119859653419098) (lf 10805829777) (lf 10805829777)) (node (lf 118211393167559) (lf 102261292744758) (lf 118211393167559) (lf 118211393167559)) (node (lf 122610245099679) (lf 1022420480646676518) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7600770206283894702214) (lf 3440987) (lf 8117423161029972967450) (lf 7600770206283894702214)) (node (lf 11611234467) (lf 918821190502826014) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 963883582840553550) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 1044959921408114758) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 963857191810515078) (lf 105563720572958) (lf 7674593222366639472676) (lf 963857191810515078)) (node (lf 6936804533563976614036) (lf 837764092583657516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1022408384273760268) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 5903633721598635327502) (lf 958547) (lf 958547))) (node (node (lf 12684796045) (lf 105565196951604) (lf 8117504244514963456060) (lf 12684796045)) (node (lf 12953559221) (lf 119859653066798) (lf 12953559221) (lf 12953559221)) (node (lf 999917878962176150) (lf 855766399216762902) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3514795) (lf 8117243013746342936596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3359035) (lf 7305658333195195957270) (lf 1187973)) (node (lf 1351717) (lf 112156897542151) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 981897974504865846) (lf 5973286981) (lf 5973286981)) (node (lf 6376103969) (lf 1130507972423172152) (lf 6376103969) (lf 6376103969))) (node (node (lf 1187981) (lf 3359079) (lf 6789149504627947126816) (lf 1187981)) (node (lf 12684992677) (lf 86868129923102) (lf 12684992677) (lf 12684992677)) (node (lf 44535523139655) (lf 126456722931812) (lf 44535523139655) (lf 44535523139655)) (node (lf 811051) (lf 6124958620587021942796) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 94566925910060) (lf 8191246171619522560036) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 927847087897952300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 1130485979371716622) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 8117261024846317568014) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121431) (lf 102263507337270) (lf 8117504245614475083838) (lf 34636831121431)) (node (lf 1144019871287689374) (lf 837768490630168628) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 52232909905947) (lf 846761398985261082) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 6125057704176870785044) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 7010609506107596963860) (lf 1138823)) (node (lf 105014166282395) (lf 918836587491065914) (lf 8560280160873489334360) (lf 105014166282395)) (node (lf 14161584323) (lf 963875885453852724) (lf 14161584323) (lf 14161584323)) (node (lf 6241869909) (lf 1130512368859136032) (lf 6241869909) (lf 6241869909))) (node (node (lf 10403045515) (lf 3227975) (lf 7969876227838769135638) (lf 10403045515)) (node (lf 92370185240710) (lf 117656804687958) (lf 92370185240710) (lf 92370185240710)) (node (lf 6107521035) (lf 1035933479894564922) (lf 6107521035) (lf 6107521035)) (node (lf 843875) (lf 972880880249536572) (lf 843875) (lf 843875))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 8117414157129253093408) (lf 7748434236364146507923)) (node (lf 1581201) (lf 8486430102297896402974) (lf 1581201) (lf 1581201)) (node (lf 122609439694991) (lf 1144034165944696910) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693645) (lf 7969714092754625363980) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698111123) (lf 8925921326) (lf 8117540261217354580006) (lf 14698111123)) (node (lf 11584834534455804051498) (lf 1144040760732860460) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9003002018649834406036) (lf 1044959917650018318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15638143161) (lf 8191201123528620867598) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1220741) (lf 3326245) (lf 8191345242015231868948) (lf 1220741)) (node (lf 122608365592727) (lf 112163072024652) (lf 122608365592727) (lf 122608365592727)) (node (lf 918844288368394372) (lf 8043744285419708792884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6376087639) (lf 1130507971080994852) (lf 6376087639) (lf 6376087639))) (node (node (lf 13758734477) (lf 3473749) (lf 7674566195271317061658) (lf 13758734477)) (node (lf 1384613) (lf 774706000413687838) (lf 1384613) (lf 1384613)) (node (lf 44535388872717) (lf 1144034164602519610) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 8117459193125526880288) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 981879282806931500) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 1035947767908565082) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 7674737324360576057356) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094669) (lf 9060515886) (lf 7674701321951836094524) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 918836583665713198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215052822) (lf 1022435872601735188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204511707358) (lf 8191327224318187470862) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 204817) (lf 3424565) (lf 7010483406417541988374) (lf 204817)) (node (lf 12953329809) (lf 12886007908) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 113262583201846) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699579599) (lf 1022424878693253158) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1187857) (lf 3318163) (lf 7969930273233320935450) (lf 1187857)) (node (lf 12550758539) (lf 6862999530218191224862) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 139651802726478) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 1130524466708447312) (lf 15638257865) (lf 15638257865))) (node (node (lf 3825410071) (lf 981871586225405959) (lf 8560036937906308562980) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 94564711317548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1022421578413490188) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7010438366023221690382) (lf 974899) (lf 974899))) (node (node (lf 846764701211852940) (lf 927840488345157684) (lf 8191327249606954909756) (lf 846764701211852940)) (node (lf 1564735) (lf 963882476215304238) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 1130512368188047382) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 6789095454835348815892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3506491) (lf 8191102048734865047574) (lf 1253521)) (node (lf 88255274378863047984037892) (lf 139651668041804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 116554944118838) (lf 7047159881) (lf 7047159881)) (node (lf 778321) (lf 1022431476971077688) (lf 778321) (lf 778321))) (node (node (lf 1712273) (lf 3506535) (lf 7674593220167616217120) (lf 1712273)) (node (lf 15906349229) (lf 837756398820868126) (lf 15906349229) (lf 15906349229)) (node (lf 43435743043599) (lf 7896134317226884448332) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941731) (lf 8190993956846249820172) (lf 1941731) (lf 1941731))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 6936804525309719674918) (lf 14563942553)) (node (lf 31339772813337) (lf 1035933478955040812) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 1022407284896333838) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 6936696425724523053070) (lf 2007157) (lf 2007157))) (node (node (lf 52231030448159) (lf 112159112134710) (lf 8191327250706466537534) (lf 52231030448159)) (node (lf 12953575613) (lf 954862082686631988) (lf 12953575613) (lf 12953575613)) (node (lf 12765570287955624935450) (lf 1022425977399590938) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326223) (lf 8117306064141126238228) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 7305766418486741418004) (lf 1204363)) (node (lf 122606352326807) (lf 954865384644313146) (lf 122606352326807) (lf 122606352326807)) (node (lf 8338874188302428700867) (lf 139650863104052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869909) (lf 1130522264463933472) (lf 6241869909) (lf 6241869909))) (node (node (lf 13624369291) (lf 3375437) (lf 7969930271034297679894) (lf 13624369291)) (node (lf 126455045701766) (lf 119855827943514) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980235) (lf 1144026468021010490) (lf 13758980235) (lf 13758980235)) (node (lf 1859779) (lf 1022438074309378108) (lf 1859779) (lf 1859779))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 7674701306558673305632) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 1144030864188538910) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 1144031967324061780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 8117306059743079727116) (lf 7315497005) (lf 7315497005))) (node (node (lf 102815008776339) (lf 12885991470) (lf 7674701319752812838968) (lf 102815008776339)) (node (lf 11584834533905444192282) (lf 918833285130780718) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1761367) (lf 1130491477332590612) (lf 1761367) (lf 1761367)) (node (lf 134155989614776) (lf 8191210130727875624974) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 122887) (lf 3309863) (lf 6125012669280108625942) (lf 122887)) (node (lf 8191210140627843104918) (lf 113262583668814) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 1144034164199866420) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1022431475628900388) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863553039) (lf 3473751) (lf 8191093043734633545754) (lf 43433863553039)) (node (lf 1908905) (lf 864785697058684958) (lf 1908905) (lf 1908905)) (node (lf 100344827939109294114947084) (lf 927853686309896268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 1022439174357893188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 87421443301523) (lf 86864505847815) (lf 8191291205416773091360) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 6862999537914772619308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 138001326563388) (lf 14027432081) (lf 14027432081)) (node (lf 1958097) (lf 8191291194421656813580) (lf 1958097) (lf 1958097))) (node (node (lf 14832328845) (lf 17046028295) (lf 8560145037491505184828) (lf 14832328845)) (node (lf 4094124077) (lf 981886979388424238) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748119) (lf 1022401787874983958) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 6124994653782087483412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598041) (lf 3424567) (lf 7969714098252183502870) (lf 598041)) (node (lf 87650737709102135901454371) (lf 17047224325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489772093574) (lf 12885721142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144036915530088654) (lf 1130517866820010022) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 2214731789) (lf 3490145) (lf 8191327230915257237530) (lf 2214731789)) (node (lf 33538124849165) (lf 810734801056595998) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 139652205379668) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908905) (lf 1022438076188426328) (lf 1908905) (lf 1908905))) (node (node (lf 5972893717) (lf 1035914784774340638) (lf 7010609514903689986084) (lf 5972893717)) (node (lf 34638441930775) (lf 7600896322462261133356) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569875) (lf 1022431474018287628) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 8117243010447808053262) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 990895282450497676) (lf 98962757812229) (lf 7969876249829001691198) (lf 990895282450497676)) (node (lf 34638307647519) (lf 139651801792558) (lf 34638307647519) (lf 34638307647519)) (node (lf 14564384969) (lf 1022438071759241238) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 6789122476433113088020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646745) (lf 3309885) (lf 8191183113528157863958) (lf 1646745)) (node (lf 774711505958748292) (lf 139651802259534) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012103) (lf 119853479051318) (lf 15638012103) (lf 15638012103)) (node (lf 761945) (lf 855787289937690684) (lf 761945) (lf 761945))) (node (node (lf 5570207763) (lf 3228009) (lf 6936804522011184791584) (lf 5570207763)) (node (lf 34637770711055) (lf 927847086958428190) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 1144030867275546700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958115) (lf 8191020978444014092300) (lf 1958115) (lf 1958115))) (node (node (lf 50031738740763) (lf 963864887317676076) (lf 7010609516003201613862) (lf 50031738740763)) (node (lf 1405154423310975000) (lf 1144026467081486380) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510330785989) (lf 1130504671069667342) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564565) (lf 7969714093854136991758) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870927) (lf 117656804573238) (lf 8560181070686570725444) (lf 34636696870927)) (node (lf 12953575585) (lf 139650056765492) (lf 12953575585) (lf 12953575585)) (node (lf 122610379350219) (lf 1044959918455324698) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277077) (lf 6936723450620822208532) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p36943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24943f7533191ea21d245fc78b0b6222fc35c5273924e1f92756c0e901053a9e1b192989d1305dc72ac0f3010538ce994932d0e021d243b0879b0f463954530840106223ab401c803b1d4e38cc3538e889d6b0efc1de89689d5b1e8c3d3898f077e28ba72ac0f70ec21e6c15e93310f461da438087a7010649cc02686c5267e0fec55a8e55141e28cc1ec89c09cab3ad472a86b71d594cfe15e808326731e8c5315329a65a4ce415e9328a65b1c043b086dd0e92121c3cc5329a65a4ca299ec0f501054ce6996876126714cc63b0879902f21e6a996d32d0f464cc499e838b19e14cf63d187610f3a05dc0b9933d062233c299ec7a30eda1d841a98c430f4e4cf41de83c116cd4cf6707868f1d294cc63b0933102f24cee3a3879aa6631d84997c7470f314cb63b0932f0f364cb499d87470ec21e740bb816d1b8638243cd86d50f46386c69e868326620d7c643533b8ec24cbc99cc79b0dba1b7c994c7a326420c5c99453378bba197a99ac76d0e161c043d3876100ce0c5c07483130a460f5422e8355005209fa999c041100e04e2996c761265e1e6c994868f0e8e4cb2998c7a70f4632ec1dc85e10bca34cc69485450f161dec9288321190d4cb63d387a319760fdc9968eb0953f2a7c54e8082a65f1e8c2008cf0a65b321c995c3d917d54ca63d18cf0a64f1e8c3d383eb053a3952992d23710b922be3ec8921115d4c8e1898082906324844185321955a2abc041531f81d6020a98ed2cb26054c6e18b831501054c6616383bf073516762ab841b08b116562ca87650b394c5e97e86110e22157c2ae82d3059e00aa918c41b0826164a45ec19110f30f34918481d83660704891481b865e0cb496245b7864205fc91e85f509ff21e444188d4841f207427f86890d1e16dc10788bd1246206a40ec8a71152248c48988bd103a16dc346820ea62b1e8c39a87b8a5f71e3c97d531381e60962988c923117922ae47088aaa61f03dc041530d910621e2985c86111eb244c47a52af8de64abc43a43058e5a0304182530986420f6c1cb530788ae1b0a982d24512514c0e2a486370be54c060bf863b0bed4bfe9618710a5671a5c95952fd8e0e1dbc30852fb826a0dc297cc4430d714bde219802aa5eb14d4291490989321382483c485010523364668909120d4bce24e85510c561842912c7a724420ed4912832d065e4b22978c821102324944084827904e1f6e3ed8062a4431e9c38782d505ae4882977c82510d3248443452ed921224b4452486d91ae21b2975c5490b654ba639087489217242c37952e78e621eda972c723258f128c96a492b8f4e1dcc196832f258e184a3e5c7cb1255232e49b88caa5c71e9c16b81ab07694b86399874891bf1ccc93b47cf8f9e237a96fc10d029d4b762ec85b28aab154c2aa802aa5b71e9c1f387bca5b3032418c52d7857e0c6296ac7330e214b4e25284a100554b4634b86bca57b126495e42998d3a1a8414c49078be61d6437947d38fa6241c37952cf8de60c0c484892d1099234e3e788d2a59b02dc17e52cb925a2332964c4a9258f129c01552c5893e126c01552c38d3e1a8401552c18aae193c30948a19226228295fc2ad0556456a95ec72524ed21c62a3861d0be5214e134829e8f9b02ec29144f78d2e21c443a87cb0f9a2134478890b06121af427b86f28fa31f4442952bb8d764ae642792b7924623ca95ac2c9060548be91786f2a567110c35e48bf91ea244c45f52b18de62344957c91312154ab61648321073d4aae2a285b0a55317cc25f92a7919624dc44f52a5912623ea951c8cb126e24a2950c91310a14a7e06a80d3003e01dc0a4529d820a04c294dc04b052d4a661be806310d61f6e48887daa52f104c22d43598076025426580b8869f0d3c3b38358a52b012c1588296a5271fec948c9271045062e2ab860c8313062c0048188a51f037c125528d821604243ba528b8002000c0c25289864e0eba943c5bb0ee944ce899913508ce44ea899c46908e644ca942c03702e2020a936c6bf08fe49b2360c69d0d821c42941c26104fd4a063c38352a4ff013420c849908b149f62828540a4f749dc38887a5035944a6894846708ca44aa894d13308da44a290ed21d24f2117c22e85090826138293cc47908f6138290ec513243949de3d382d10e2149d60bc848b24e549b6025926ca4e7012c1598082a4e31824388526f893a1c42936c29b00521172935c5c70ee949a6026847f0105499e34e92658f461dd2931c38d24c31e1c1ab525f838607241ab525d925a23c2417c927105d496e02582b10539224e4928892a4b30e7c1088871125a206292bc86f10ee1f4c3e7892911a617d42fb874f0dc61eca92ac3890716020a929c4890105494692787b312521f4c4378915072e1bbc3af524f8dc21b943af83971232248c439524d80ee179a925c5450bb216c2924c5df0b99491e0d081a50055491649b886ea43f487c30952338d2a1e0438c9232a4871e9424e8610a48304bc0ed523f87060d4a91ec17f073d48ee3d285570c96128c30552398f4a155c32584a30c2548de4968870a46b0c7c1cb523384e61ab2918c2d1076548be4968908a45b151c30f85f2a457104c23c8785087148a60bf839aa44f0e0c0978352a44b18443b983b4a447188c2b952218c22487e2ae855f0055487620c8460a43718f4248844309f5) (ReplayFast.packedGroup 6 0x4403780cd00e6005414b8039137a27a45568a0b12c2263c55983c104e60a344e749f38d3a38ea4e7d14b20ca3e141fc81ed21c5210e42182e0933f456483383632295233642c88479226211a35ec03700721af43b1869d0ee235344668a55133e284c52d8a37139e1c543bc835706aa27cc1dc837307b20c84146878d0f660db49a3892e946f1c1c3b78763006e00d401d861509d2166c51b8629148528f624a922c919b1af434e8a5b133e0194039829900e200dc01c833313e60e341468e4b1b460cec71546bd8e023944032801500e60a5c71d8ddb14aa267c5308a1313e6296c34a871525ce2a3c164872b0f1a0a3431a83e911e6197432a8a49147a293c22184950c36233492e86bc9bb700dc01c89cf0f0e376a72ac811030939460328073002a0a5c71d87011a9a29849738a8f07ae0fa432e8a55133e284c4f98a5b147a1c541de82c91c821cac3c6828d09ed390616492349a9b01cc0378d4d063138ee36a8a749c670ba43884e23850e0c0a70fc2310359386e70d91be9153244c4544e1b8d4e46ca70bc601035916f62de87748ff700dc01c87fa9c1f0cc43ba4e0985920f641cb4d4d806a00e46a64e03806e00e46eb4ddb864e0f2c1ab4dd787060f3c1a74dcd87a60c626e1c2e11b6b239c49188449b5f1aec99883969b3f447c34491209b1b4a8443a43078e561e3414692bb060d212e49b884a9b0b0ccc1c64d7b854639926b0d35700c5356e03193570155353616883cd05f92a3e39887b894eb1cbc36248f38cb64b9a477c5510c5a166a474c8f31246229a380ce330e8e1c023fdc38306a91fbe2ee85cc8e17244c47447018e0200dc01a8039007638cc36593290f461db43b5870b0ec213943f783110ff62a3c2cc879706aa29d401a803900761e8c4f4898f04e6390471d84b71a991fee3d18a750ef21c5401b8035007200ec34a876d0ec2109431486a91ab636bc71d88e7124624bc3d983b905be0cf41ab89688fdf1e8c53047019c661b7c994932d0ec24d8c4778d8d1af61c041888317263649540a8879d1c1205b40b98dc31b3e375c01780fb0ff6380a380d3630ec24cb471986df265223bc6c68d7b1c36358436a87010fde1e746c280830626386c3d187a70d0619dc7118cd719322de471383bf0cb2383c0e993349b0b01dc0b98d9f1c121db43b083191b0a0d4c17783549b0b1e8c3d38c99183e0ef419d8e0f05de380a3f7c7971b991f3601f89250fde0312380cd7b1ac238cc36f9363265223bc3b0932d1b1a386c3d287a30e161c0433b868919ae389c70f86631b0a17043e64d7b9ac24ca4719936311de1c0436f8695265a1e943d1870b1b6a35ec70b868f1bb6078c33d8cd71db6198c2f085c1010603a42914ddb8f462c2c2eb86d50d961e943d1870b0e021a1c33d8cf319da335c76d865919ce1e2c2a48ddb0a4610fc45f85b10dd24c7445d4ddb8f4608e411a8eb11bb60d7c6314d7ba6c61a3c6bd47d992421f6403148af915e018a70bc7971c2d36d69948e3326c623bc36f932d0ec20c4418b931b24aa05443ce816d02e6375c6da8e178d1e39e26ebc76d0ec20a141e783529b6b1a3c6ed8db51c8203ec01787fb86760aa41bf8867124e1fec08d4d7f91ce248c4974d7582d6020a6b0c4ed0ec24cb471986df26c64ca44778d8d0daa358422f8d751c3635fc2e0867b1db535fe3b08d8d1afd35ee3468ed29aeb4cb471986df26c64ca44778d6109da1b5422f868f1aea35ea6c6ce891ade1e726bac76b0ec218d427a8d850f3a173c6b7816b1ae9361674485e11aeb3ab46ba4d7b8ec235ec3ce8e890b82389a6bdc7971ade37326b0d3291c664d8c47786df265a1d846bd8d610f3a35bc6c28d8d1b9b1a2470f48c5918a201649288049b1b1d843ce868f1b0b35bc6bfced30d1a386a6b0c6df0f2e3a246c285e10bba020c06b80ef01d235fc6b084f30d1e35d26b0c4ed0f4a1e8c70d8d611b1a0584016808709f21a1c76d8ed70cca18cc0f184ad2695361627687a50f46361432f93511db5361674484ed0f4a1e8c278868f0cbe389a6bdd3291c664d8c47786df265a3b146bd8e890d1e385a6bdd3631d8a1a247644d6f82ea3952477c7010ef21c5436a86cb0d2a1e8c3b5870b0ec20124023804d0a4636141dc8d6f0f2e17446bd8ab50e522a6c2218ec51d921e2c97c88ef126e238c49486a90f66108430a84b50ace13842c98a66922f24b448b875e9af71e8c53f4d6f8e16011c380804d0a4601243d18a0f1af6376c6b78dd709e629fa6bdc70b008e1c0402685230f4629fc6e6804b008e35fc1b18e5f09e635ea6bfce7909e635fa6e6c04d009639d41b18e5a9b0b1c2c0238701009a148c02580490dbe3a6c99c8e951cd636147288e8f1b9a0d8c27989faa673006c3b687a70ec24ce4188827f06a24d8274dc79726721dac024804d0ba20e0c188935d26ca4d7c74d8e8f0b5237329b2c7a30f4e28ca9b1c7471c654d869af89750782272a9afc3bd077e25b29aec7a315352d6e9ae8b5b077a2d029aec3bf078230029adc9270ff53b86770868d1c454d665a683bd16d54d5e93987d6a6ab03ec09c53518f464d449a9c6370c72344a9a8c7a50f464d3e697863d1a2d4d360b68146a69702a4948c24b0fcb4a443f2534988ba14a29a3c92310bd4d163c09343924624643af48c9924223229a0c821267f)) (q (ReplayFast.packedGroup 6 0x10c148429380860a4a147c043051d048e0178122885b00cc216427b806209ea14ac043052904860178120823b00bc08e4447808a111a224c045089111160228444889b0114226444b808a112a35dc6970d7522ce49688b291cb24b447247e1926e1f82208c93708211f7649b87dc8f8b24443e2488d9222223241ec911107920ce48888328fd324443f448e1922224023fac9110fe9226648888988f8724843e14897924223fa445c9211115202649088088ffb24843fe48839242225a046c88301192196441886490b7220c42d48499106212240fc883103d230647088c09173238445c48a391c2228a473c9131215097e489825e90af248c42b48b5924622d2448c92311cd2206440889091af220448248b1910222c244ec8811139222646b890290ff235c43f483f91ae20fa41ac8d710691f0649387c0910b249c4444813924e204a3dfc9250f7d20e649288388ebf247c3af482b923a1d7a414c91b0ebd1f8648a875e8de7243c37947df921a1bca208c8850821097e415825e8fbb20a412f408d8fc20232031c7df00c51f5e3ee80628fab1f5c03147c98faa018a007c7c9001d1f163e2800e8f8f1f1c00747c38f86003a3e0c7c1001d4bb621287170efe130405182fd04de1ab2355c6950d551ab634a86ac9da701347694503809a140a762c0471d8936be34f8daea5cf01249a64a8f8f462a3a53ac69d14e9295629a8a548b3b01342ce48798f4e21e245ec7a711794b7e3d192e690a7012c42942af855e4a6a94ec03725394a5e0269296a583012496f52bb8f4a4b020c5c7a503154a263d39288a5070abc941526d856a49b214dc04b05350a7e025829e88bb013422e4461809a118222dc04d08b51166026845888bf013422f47bb8f461eea3dcc7a30f711ede3d187b68f7b1e8c3de429d80960a7213fc03904fd183e3d2860e8c1b1e9430643b78f4e0eda309c7a50c25182e3d2860a8c231e94308426d8d4209b220fc69f083d034602380d081ab011c06a46c98d3a1b220a4c0490291052e024814a829f01240a7414d80920532069c04701a5033602380cc819f011c06740b9806a02e2098c0370261051e02481468d8f1a7436346c58d3a1b12361c69d0d850a1601c8284850300e4140428380720a0a21bc03b086d10d601d8434887700ec21d4439807610e221ec03b08790ebe3d383ae87631e9c1d843b38f4e0eca1dac7a7076949f63d292f293df00e44f7525d8f4a4bf214cc04b053148ae01d922aa46b0efc8df5229a5da1bca8dfc17f24ae48a23dfc7bf001d46ce6c68308a2b3033404c915581361c428a9c45d0d3e106c3ba514f8eea045c7c250b58e120b5c16a87750ab715642ad802aa0cb4194889868922294196347868d23993e16384870701424b0a76dc027003e12aa76bc1e103b6024405c45038a063b4e20c845a9d931d8c3cc4ec58136033a758c71904e60b82756c7330d3a1b549834e5b9cb601342e94e9b892214b427e4e958f0a17943ce4e8fa43245cc35392049cf3173c73ac7650f3939ae3c285dd0f39399689786a721d5397e01184a52691396e2e985cf0836116a728c54f0b3138ee3c9879102f5376e25280cb0141375e2ad8aac9b5f11f4241841e9a9b05b40b5879c955b17842e84a5b8f321e6c0bc838c94ab1ccc24c8524949f1e142a88774949343b47f6833b221927be035801b050127967cf91f109e647aa4e7cf7b20b207e485a4979a17641840fc8f8092331e142f1879890df1ccc36e85390e911af61c1834e80cb1af401b80391bae019242fc3d914151fee4b7896507b225ca27bc6970e561e3442f4297931625bc4b289730d2e1cac3c6828d059236ba032c70109ee2a3c4f4870109ee2a3c55687010d7a1fec27b886f151e019400a807312f20a5c4de891913e609cc01c914d13270a34559497989ee1c045478a0a92330f64517486f951e292227bc6bd0e021fec4f78065002a01cc1eb89cf052e27cc27b8993138e2794164832112320e5a27bc06500e6005438086bd0ff627bc4e7829713e60f5c27b886f136a289c55482c51c822466146872b10a321d44898851060521be38086bd0ff627bc4e784f70e3a0c743be806500e6005414b89f307ae00dc01d869504e625e44cd89b9058e0e5c3c6886f10e624dc491892910aa24643d989a90ebe18543c285430b3525e638086bd0ff627bc4e784f704e6005400882db05b21c740328073052e0f5c1628979108639024bcc27313e61af44f780390e0228ac146914b07f2438c01c8e2b00de01d4343868f0cf628bc8a9914f22aa1cc4388893b898a49f227bc4f70622261a27bc4f70622259227bc4f71491217e14686ba89ef01940398015052e27cc3fd92e707ca1c5418e83d7149e0b2472088731246217c188898b12760a343c6872b09ee4bec4bc865712f9293e188897293df0c4475a89c7078225ca4e7c7fb139e270c38e83d713de280c4cb82c91c8209cc421c86f126e210a524c311131d284e3b285bf0f39273e188896e8ff7273c3c383270ff5273e0328073002a0a5c4f98311139e2a3c5058a13131e0f044f44a1380ca01cc00a8297131e00e44de89e9155a2acc1398a12939f01cc00a806506220a5c4f983e307c2273a51bc3730f3521563bc87150d2a238c42a89290d5a0d042b787b294270a341e4914a939f004c0388065028e) (q (ReplayFast.packedGroup 6 0x17140a4411f81f6047a271c6f50e06139226fc4eb0df6138a266c4df099a1c42a59c32d05aa0ed2a58c11b06f2521e4368800884f1194206811d290e109a148c6b7052152be4028137295b078c06654ab805a03843e454a981be00b402080fb294f51bc3ea54a582ea039c48354a38e821cec38854a1869604c2a4fc89d101d149e2b5840d084d14862908526a13b0114020909ca93b1cd43de547fa8fe20b2a4dc427293322043f654978912121c040807f071a1e1c3cc54958f0a1e6aa49d487023952462a8862d291f064c306548d88fe117a315c49d0c55522e37a870309cd52263188596a90f220440147cd81161f32a42c46b0fb1136626384d90e21520e0af80fb0b5204eaa40c50b01a120a647a8828a8ff20e4148544b81ca512aa3ec1130ee951ee07d811c8013046c00480a6a8f317140a554778fce029aa3ac0fd023951ce4869471900e51be9ad811ca8db20d4400546b86c609741495469882610e2a2ec08728b9519e93987f0a8cb189c6655463823650ac09c546180ee1502a2ec0c528ba1fc2a2fc101030e04e44048814a8bb49cc054545b8112029c0c388110fc5516604780e5019d515e25186530c255156168936d079a0c9c19682fd28a70adc14047898f1204bca28c35306ae0ae413f544f81e650faa26c1ed02aa510408087f3101204e2483c03b120d512e04780b8a893189430d8d22a88f155c2e751cda3ae473433c9114a88b1de49285443820204daa20c08b01893fd6017803300623fd2a1fc17504b150f63eb88890da524de23c8936a877097413a543985e209faa1bc0e9063150d608c923ea86715142ba543182d20532a17c0e701a550b608d942ba6b6201aa14c7370e21509e0fc8f78a84b0c749ef53eb8ef64faa9abc77b26ad501e38b9406a8471fa43ff48c5918a176aa10c10d0291507e18e836ea83b0b441e683aea8370fa43dc54198d1212f2a0bc7890ee9505639b84570d85504e13987810d5550461e484089c830ef472043c7878e4eb2a07c3dd059248f2a06c0df0155502e0bf839ca813151c2fa5407884a1ab2a02c3f127bb0f2c9ee5403864e42d49444501892a1cb4280540189264c029ffc28d25f54ff69698710a7f71f4437953f9877a495a9fbd0b50769489e3c283c9064e489a9cfc737273d4fd637685f2a7c31df438e93e0a7e70f8c3dd53f1811e00aa9f7c0c1060d4fb618e877d27bd4fae38d87b2a7d31c6c9ae53e78f0e0e0c3ce53e58e0a4e729f1c167028d4c2e3c6828d09ee4c2c1b653e187821eca9efc6970f1a4d0a9eec32707614dce03a9372949f1cb452753db8f1204bc2cc53d7a7ae4ce29ecc2d707654f5e9b285b289b7136c3885309858e0efc98453d583ca07a484753d381c6209e413824aa7a30c8497d53cf81821cb474d53cd826a1e3c96ec54525b94bae09a92eaa47f1e1c91f53cb826a1e3c97553c9892a030439684fca78f0c841cc5257a4ae0e629e2c16d02994f0e24c8660a7830acc14e52ff851a45fa0d5c1ab03520eb497f53bf8f1204bc2cb53bd886e16529ddc54f0b2d4ee61938352a6db0f349b653b7a14e07b47db53b582d2051a9d9c56526854ec624e9396a75f06749d553ad85a20eba9d5c49d0c5e18429d4c3270ee922be4578530a74f026406a53a585aa4e8e16b8554a74305d4041539f88ae147a9cec3c525114e6e20b8434a7331cd43db53978e4a02dc2735395825e179a9c9c19d24494e460ce8610a71f104c22c52f7825e0ca497b859aa71b1c5c2ec877f0a8a188c9c5c4250ae612f445088b6a7133e043478fb0a70f153c2c953858db21b0a9c1c2b525354e060b8838ca6ff109c4408062a6fb248429153738bbe020403f807b0f0a153c48c9269090a4dca9bdc3350d554de6469882aa46b109491a5377812e03329bac7850bc61e729b9c5990ba204140a35371821a4dbe0b58146a6db0b441da536b87960ed29b4c2bd07194d9e2d89365a622233a9b1c2a70fb14d869ae85f6a2b31c5c8ac52358c3a48d4438535da5461eca9abc71d0f654d561e483aea44710942ec85450efe488a9a8c7c10fe14d3609d88050f914d2e04b80d4a693025c06753398c32124c981462b8c564cd62a8860aa65b1aa4994c573117223aa489c52d12254c7607580d2a5e71254979922ca62f22a446853078a924bf631092f9892617ca979c8d1115213f2966c2b705094ab62a3929f892a17ca187c30f0616020a91ac573243f22d4467521d821a051a90dc5570c15456621286a89cbf1c543d94dd785920e7a6b7c7390f6d229e45393110b61356e07480d2949f0b1447345218e06148249bc41308b924b6365879a90e3124c43842978ff60a5a107c641041d249e0168d5a924b1e9498b4923858e48d2490c04722b1247e00b8e5e917f1a5c45f45b787b616da48ec7a5243d0c1e34b830692371e2c97c4915809a4872489c729243524460a08dd6921f1e94527490d80824d52479c7a311e5242e15e8d6e920b05ac1c6490380924a7a480c725259923fe1ec92ac8d531a54354411b805e046a35cc6970d7109de018827684f300c413c4275806209d2214c0330851109e0198426885700cc21540a7805a029a054c02d015102ae01680aa8277010409d4139808204e209ec041027904de0208136823f00bc08f40c3807e030a062c03f0189031e01f80c68523) (ReplayFast.packedGroup 6 0x4db493b96538332065496156518e422954b27c0e91241593624884bc9427174c50985ccac971a7c34e876f0b9a592623d845a8c9319245918b190c862c92324c6491a26191c69746498c92191468b56478c1e18442ab8666ac8b1b543d056438d3e10e2b20c0e7269158fe2ab864d0c1502c605882d3014158f63b28798ac77184410c860aa437193c90d5639830e20443fc547181f651c2af4c46d081a13c4af4547b82a651ea68ec6a71a3958de26980b8ac6b55d409b5633810e036405455fd89e257f2b18c01f019958be12e828eac5b00cc23687daac5700640098173090e020ab14c47d0105589e04595c0ac4b1e54946562384360332b10c1ff2b81587e28c822328b1587644e8062a90303aca40561b81d6033aa43d48706fd586619d837ea8fb0454a3e4435899e10d2b0bd49f089156de0bb95b6ac2b0cac9405613889256cc21546bf8d7e0a6ab08c4850871583e23f845caa9305e4b03546faa92092a463c5db28de231ab06c11b2526092ab05c41308f210d2b04c4d30a81581e24185e6ac0b038425b80a8ac07087c0a65601811202a2affc6572b6157f62338444abf70b0404155f98c5a57de2a88610abeb039caf9c50f01a555d6436880ca8e3054ca389574abe318dc0c355ef810e036406255eda96e0522977c24b25de0df2af5c47d08b157a62d78444abcf04141198148abcb0aec93455e3820a052aaf0c5510c1925864b18961010552160229484abbf1e1c1939286abbb004c00c8082abb7004400b8082ab9308acae44009a4e60022aecc4bb0151575e02081e5104d575624380f50a81574e20a8436aba3121c28485c108b14dfe022840d26fd0d161a28280869b04c41a3834d0ee9573e39b86c485db03c426984370046105405c82ed294557360ad9474ab97024c04a8710ab93170ca1055c7890e05b42e185e6ab8b13d40fa80c4ab870bfc06155c189e60312adfc1f92881529e01794a6ab7b00bc0af8473294d56ee20686b7088d56e61169376a84305b4a1055b7806a03b404155b58a0e144438855b3910a2252ad8c7390f7956be32b8d6eab5b105c21d4cfd8c3618943138cfcab57194c30555a98a2a146c38855a78b5204e2263c0f1098e025405c55a581fa0cec08d55a380ee01fc3908540aae70a94ab955a1808611ac35b87d7107e0a4aacfc029004a10e403f8130ab3b0434973559b88be118403d959980460342926c07b2499565e151825d04f156562a785dd0f0a1662a39c15301f607f4a3955938a82564639084e8ab1f0264068525381ee494aac6c03308de1f6aac5c481099e163c21a55898116030aac3c239124156166d186b71b61560e04b92c2a89b036ca26557b8e1255eaac0c049021a4b0c0c78146aaff557c7168e69067a3692abec0db1b1555eeab282fcaaf30ce40ae811aaaef054cabac0fb026d55ce1ae8378aabb556c760846d1db935eeaae8d7b1c9150ee19e943aaae31ffc08e556f81ca55b604780ccaad721ac1bf556981be559e04480a6aacb1a84a295563867a30c2ab0c36317ed557eaaf8da9066e3682aafc339067638c2aaec2ab054e38aaaadc47508e23ae243dc7fd10f5555eaab87d4aab3037c0718d5e80134d6c0045557a6b6048aaaac34b2a39554e021803f1af1554604780d0aa5f11f4a97554faa9e3b4433a8ed8aa9f1a2c33c8ee2aa9b36c42d48d98aa9717b46ef55499042201409b551d8d425472aa3c6a71c2555160aa8138aa8701140208dd4aa831dbc34e869f0ba2173c284845aaa7f15bc618553d81921492a9dd53b0d161a1476f553b9daa1a047685531aa5a54c2a9cc6f10bf154de35082bb05014cb638b8425265954d631b85490be954ce34f8585087154c670c86891c3954be34e869f0b821172a96c68d0d1e3b42a95c4cf2a53120421b552786c63702a8bc0372a2d54962408438aa47018c440842caa4305e415e8082aa3f03c42a041a58dba1d220d0c1a503424b0aa8ec2b9050152a60ad82a72951546e7668ee30b523782a8cc2c10719545e0838091258554560cd8197005551e60b69478aa270acc14d529d82ce4a72a88c2b1057e1b1aa87c32d05aa0eba9c1c6c927061b0aa86c72505f9542e07780f709c910be390853d085e1392a84c19d0c5e4892a83c0e726ed54163a2873f0e21540e0248047048953fe0d3892b29fd5406a7e83b4a9ff069ca7e83b692571dcc49554fd8e1e0b5416b891ca9bf1094a6f54fb893a182aa7cc2b9050953de0128280a9c727cca7a82b129c553d639786d50e9153ce1188664a9e3166426e85968feb1fd440b54178a9e505a9f4d3070c424fa248dc697123553be1f187b8a9db04d483154eb82d60532a74c077028d24ae30984a91255539e3039224a9cb0adc18c54e381ee0c62a70c70b11a1537e35484bd29bb228c47554db85760a12a6cc4850879535e2a98799090a10da3a7c8a909f51d2e3a8874b0e9e1ddc9a3931106de16cc1b985d70f3922fe22188bea9ab0b1c1cb53a38ee652cc9d183b4a9a704d42219082a9a305dca67c0f504b153362a8862d277d532e0ce927ca9930674a63c5572755500e3d3940290cb13dc14688f910ca0dc2a62c11125cd530e36f806501050446087811129831e443ba54bf83f25172a5ec33b04e952ee0b587952973052ca5bc111021e1dd2a5ac4450fef22743fb44eb82da)))) (q (q (ReplayFast.packedGroup 6 0x6a41d857878092011c11d436d851a21cc9a3836ca7eb24bc494934311964fd2bc2c53525d15e0ea5b814ea66323fc99884f6af035164b3a84e6aee70b24bb95539aa720e7ab6ec2c709225b72bbfc2b505391bbe1ed832102fe1bbabbecdb51d615dee18f8340aef35544270521f8aea487c2f95777a48a238abbac1f51f1d5dce39684910fa55dc61398854a6330efc98c9356aedf2344b86c4952e195db691d81b5247153ee31794faaed7066c2548612ae630f24b98563f893a58fab52c62f2d49502e922940aaed3039c0675767833a4db2bb0c1932ec15d76381975caecb193496f57638946194c30757618c9e062a98cd30526315d7e30581c10c255d762ab864d0c255d6eb1f87032e915d6601c803706ad05260b38148a59f1a5c395828d259d4b4614692d0aeaf090c11f809701a15d5623f85d2aea71d942ea5751816e0772ba7c2b106315d363288d6eae97196c3dd57498c9a1eda96dc65b25b55d1e32a974583265a2ab74c7210a6a5ba2ba1c0b5015e033429157419f3a42440f69122ae7f14d4b9ec49909c9595629a8499272d09f61e9832705a25954480827d2d1d5cee240843cae4f1094b93542d81f6054ca165739adde13a2b9bc17704b15cae30b972aae6b1cd43615733890610f2999c7c102a64ccab98c19107615cbe1f393dcae5b0f9c45e572b8c724ab291ac54724695ca624e84e6ae4f24bc45a8572ae4b06741e581dcae471a5c394849511cd5c86a2581d6ae3f06441f853dd83224f72684c6290c3e3422b8ec7070ee95c6e3c38327216a4daa964c32925915c66b2f8774ae2f1decb7ac5452de95c56251860e8b4b16949a157138c3e5022b5ac61f2d694dae193936aae231094b26570f8ece1e7ab86c72d11cd5c2e025804d0d915c1e30f9706ae13020414d57078c8e4ab225fc493097d5c1607e811aa85b50b409b5703805e00cc2bb56f58d2e5bd2707c0270052383ab80c0a303ad5bfe2b988b910555bf62ab8774adf710e426f56f9a8960762b7bc8730bf21bb49a156f58f164d0a95cc30325721aeab51c3292d455bce39a86c4ade3041c0984d8d9b1a0c12377c8cf11aa4d0c98686ef073d5b1e30e96c6ad470b3cb5156ef8df61c3c17e56ed8d2a4de2b57d6af03595bae05a80af01995ba624c84e6adcf009c0d656e5a8fa06b2937c72124dd5b1630e96c4adc701f403b8318adc3124426056df81de02e2b6ec71f11cd5b6e15e83189ef73dec1039058adb3417c1038f7eadaf3ddc82a82072231105620a84aaadab3e04830820722895b4eb69908b03ea3d52b69c1f103da3e5a7c6cf8d221a414c1038f749f1b3e3483f81f51ea55b467dd8fed040e3d12b67cf1b1dda081c78056cd8a8e191c24a85faad9753f449583b4ad9315bc81156878d2e1e341469686ad8b1dfc21296c52d8f151cb6352ed8e16228497656c7892617e2b62d4e10d595b0e37a870309c15b062418438ad7f07840778ed6ad7b3e5488b81ed21115aee0f096b982e604c2b5bd2b10bf14df638287090e1e4df2b5ac5470bf15ace024804704855ac620e8560ad5f008c2b056ad85920c8414696ab86da0c0c9508860aa03069ca804149820a0522b54c7150ef21aaa964c77306564b24309455fad4e5454306860f0abe12a401556a78aba129c30556a5893a02dc39284e8ad4709f413656a187e20facb4fc1912d3b0c9c9b6569b892a4fec18256999c4627ca46fc7230946237aa86d4532a194d86249862126c15a5e0c98612abaf3ac44248934a9ab0c7c1dd94d4ab430554aeb54c38dba530a9fbc7a727ed06ae3d381aa85db121c17648c782be231a9bfc46526fd535e15395a0869b05c41a6457b8af6535ab4ac47b0bcd52c60ae94b0a9771a74a5d50b58f4e42d28a9c04d22a54aa624992a8ace311dcb3855df8f4e577ab10c0dd2c4152fe06c94be90cb1e3443254e78bfa539ab49c4810a8148d63bf9234ad0711a4b41533d80924cf2ad2c15d2b49589e06e9626ab830374ae055c581ba5712addc4712b75569e0ac95a6a8770a8ca1d569182b60472a2ec0d928b9529616094a48a4f11a42934291854e0a42a5ec2a9297951a62429468a79f19049e744118d32104212fc69b04bd1f7634d87dcacff143cb3f40b1893e02c21a2c2b90689579e0b395e68d7f0ad435f55ab894656aa217c49b085d55ee37b957aa94305c4a50491b8e52246aa1cc2b7287124360a9890cab1f03a4ac7555188f251a2a99c0e52aa14e3e24195328e0311e49c7450388f6140a37cc6f90e014a5e23c9296a50700e49414f8d83da07c47c6565f8656597ab47d2c5103606541da53c98c8e4f22b46c24f049a020ab45c49d0c5e183ab44c437004602e2b43c91710ba0db2b42c47b0a12117ab41c5a309e21112b40c08100f60bc4a1c8021017159fe11a931cacfb01040ac87d8acf7020403d8318acf30a9c353967784ba09da8aac0e901a2563c8aa567581d6143c1179348ace71bec2925671855a05943ec566f81d24ddab36c7050e1e14a2b35d2732c6559a6287931caccf007421b566582ee03d4483566381d60342b1bc0f12c6d494e15f92528b23027c04e87108b0716442c18774acc3133c2c2960aacbf0ca4015565d81ee1502157c261055d562e209958aacb7143cb2cc0eb0a81595e39984990e421c4299ec16926794ea63d393a8acab) (ReplayFast.packedGroup 6 0x60de23d845cb06b0c7c3be9304a5671e2c95957198f0e1e9438384a92e315c763d2971d0c251d6e30387b686db1e341b646478c8e17da3a9c0af09d11d363ac874d0ea61d6c92844bf8e36188425f583392621c2ca09485187b23824146885085770aec13f5831865a0b541db582f84e638d2959c729256560b6048802aadfb1e94b7e582b83261842c14c787007200dc1aa536b83224daac13c7fd0f86014c08d57cb89325f2a974c73125d15ce63929738b04360842fd58258c8e05fc24a938910ea2344c12940eb0471904c1152298d2a1c5c9148e9ab0470f740bf849524b221d44689822b04b1d742fd525987ba0b2492c58238bf61d746eb54fd875a53f2c10c8d5103e0842c0fc3bf16f1607623f845aae1b1a54b864ca9893a1c84654560d8e2e4564311960cb03313840ea84e4b02f13143a4580bacba1d22c01c6cb2f095dbe074974eac830854b204d178c82345aba1c7330a3d5c3638c8a4eae0f114c28f56ebaf0a5ba4b2a80ef25ad5836a6e964ca8671764a195435837e138290dc49d0c5e486a9d5c63b28314e26164970ca6e728f430f935ca4b34a841824e5587c62a3a70dc53509321ccc52a851f2dd632f6aa8973e994b15146524cb583264eaa658ce1b22bd32a631784e0994b17642b94c9daede5c1a64bc13524b131463229306981b0c849ef4bc38c5245646bf87b296d3056cb064af988aa4e0a48bc4a30c2522ee3a187109167114c2ea47cb9caa1fe22d9d6e3262515d63c2879c87eb32e465e83f51952327465a85470e2a2a3c96f87cb0c6a1a542d98615192e31445e18575196256bc652929f092a23445278b688aeb325c1fa8ca90a8e16cc30a877b30162be42ec878f279622ec4598917300e15d418d9435181932762d997430c5e32723e5c3f7192d16ce64b83f519521decc058af90c4a4dcc6289389196215142ec81350f1e16cc45d88b30f9615d408c8cb90d2a1c5448b98070f660c6c60683b9247d4e2665e8a8f25be2f0c9b983f519521894c058af92b5e19346528cb50e5a0304979852b0a5a327439083ff27115e3606092f2ae870fd465487312e9a5d246528cb1271b14b4248938ca83321c446888a10926109438b94192469507e43894e1280d4dcec058af90c8218fc652980319614bae317923a945b11f422e4a2b8946194430543f5992e1e141fa443388665a921faccbd145628b41fa8cb525d6327493e819b032e4b0c2a887a50e620c4493782d904d61dd2975cbc3197a1c6c1fa8cb530162be496f8651194a32e49e784910e5a1a5445587df058a2da61888b68922b164c0e3859887eb32f464b8a8f07ae1e141fa8c9d30162be431d8c51122a32c41fd8e6a922b602c57c93070f1e04d4467934726224bac2eb93e70f3a30341b9941e87eb17a4c058a2b145a186c65e8c9725be1c8454787310f0a18c4c0b978d02fa2454735937324aa0fd405a81dc922b1c84330891509325ba429a9742af1b1e1437c872130321a34347978d21ba43642ee981b8a6a1982bc6c7850df21c84b7287071dbe54bcbc685dd0cc1606685d8e212dcb1644b72581784aa095c1fe94c30f3557ee24495fab02b195496f58138cba35bac08d24d2f9d602ec058cbcb01f064ca2b580d832649f2c05cc9730130f945475807863a1e0c48b580582ee020c23e84870a41600ead78cbcb003153c2ee85ceafff196c3db57fd8562099c94d57fb810e030abfcc5e32c4a04c2bfbc0e92c9e1ccc06957f5890600ec02380e92a415fce34691f6afe30cbc1db57ef893214d427057ed851a33cabf5d3390a924de2bf4c13103ad5e4e9f083c104e65e4c497541da83a5c7c9b657e7833a48e2bf2c5490c864a7aad5c5512b555f8e6b09568afc34a4c09157df81f6529abeecb7904e6307abedc3bd183d51fe151947ea4df1e9493755f5844657d2b10c08b2c414ec631793b0a80f1dfca03573187c25cc2b9fc7212e7d45663bf9158a8271c64a0954a5808e52921a2c26506894bde3b392f6afb322a49e757d7aeae03a412157d58e2e59321b6c32106da3822957c2c9255e3822be9c3111dad2b4e1ed8ad291871f4446157d1915621dabe7c4870a811b862a3861f27ea1ecc37086e32686233c91657cd87b60f645694d8d8592363470457cb8a6a147a9c4d79d01aa4e22bcac71d2f295f2660c974715b116d602280410b695936212852d2c995f1e1ec8ba8a453124491457b781165edabe2d4b7028d5f0e465972a8ddf0f6c3774e0986423822be0c1930479518e07d9462af7f0b241cb575183265d42bdec2cf25355eee2098436af731ff4a3d57b783f2517abdac7330a452df630d862716f94ff639993fcaf6718b4af057b184a2064c0ed57af8906166a252d44b2dbe129429257ad8842166abd5d2970ba15ea63169760af4f167ca2f547f84ba51fc13c57858e665e12bd2c17303b50bce17382f30e215e8e08396b890531a5c41484f6adff1a5421296feaf43049c0c6979f828a045abcec0af093e139abaed75d2e915e6e1688318835718240d557998946182abcbc2c926095e4634e96fcadef1cccb28553980325e42377c32102fe1bbcb7b9538a6cb4d949755305a60a0e5abcac3bf26124c1698287b2af27215c19f57518c5e5d42bc8c06902615e3e34b872b25615e3629a966f0a455e2e15e9284af13114c20f41a9865e)) (q (ReplayFast.packedGroup 6 0x1a7c04b8107005537b60bf863b0c36495a622c2c7260921465f582731675030e1e388511bda030c7404377983e61fc67840c3919a39a462287710ec64e746e5837730520d4c9f1810503c6087411992c31c1a360c042816101b6392c061437786ee2ea29cec8cd1cd21a74350876306c6393c14d9247856a1e6a1bbc69d0d420ddc14f8e4e86ef2334734837706661a841b18dcb273a491c03e81670502557a9cec333119a39a43508763020a557ca9b82811d4a020435b8e8d31261e7a923c14703c608a410e82331be238346c180db2b12392e99f882104953116024804b188937b66f683c70e121dc45d483bd178a628c1da4ded878e37b45e94dc79b8e379435b8dd49bdb23343b1877106a21a8418882bb119a618a6f5cdeb1b7e0d8c6f64bedaa4e3812428c69d17da0f1e34e86a1053e0f1c42883eb316e394a428c3c70e121dc442883b530da1a74350829f19e25fb471583cb26da5f72428c3c70d3a1a8414f8a6314c25fb4c5c83f11ca50f1e428869d1c9662f41468ab3078e0fdcc4f4e4b8d3a1a8414f87090ee2394c1f083f707fe0ed4b378d791c0a393c4668e4b0ee21d8c3ce959d0622371cc5681ed06a26214715485190a21a74350829f119a1dc43b198b11ca60fdc7278311315a0d449ac4c459b960d8c72743c78d3a34f438487710d424e741e38c45172e0a0cc174851b1860b24190869d0d420a7c42883b92f7e21d447a84f71a7a1de438a9305248e394c1fc86871c09491e34e8ab31a7a2ad446687630f3a0b24190838f0e0e1dbc350869f0ef21c5498286152eee182c92e92472b920fcc6e883631cd95dde34e988690a31d8c46698c305920e3c3b88311315a0d44bbb872b26b22142bbbc69d1a7a2e5cbbb8c44b18723343b1892cb1830f64c58c3f5051a2f12c53cb9716b20a3459d48cdb1b62332b56c78d0e560f64b5648cd857a630c0bc877131b21c24c6083fb075e1bdcc5883730dfe1d24188831700ca121c98d93211322629c46658db87066302c6cc4013181635e3468ebab1ab01fc040838cab0b56146de58d1b1a23b0ac66d8cd1c29634e23584691dc954ae34f952ab1a33b7435b8e5cb19f1a7c316862f0875633670286b71c51632e23884771d7560e60b89838b1931a743509512b18f3adc3538e3cb18b35646b1856b1a856306c618a633181630ec588ec8b18362c437b86ff0e92525c07b98bf80ca5482c5eca0f156a0a344e058bb8ec6296aaa3d5471c5162e60cf81a3258562debf68bd297871dfc5e1589f8e121dc4c4f57c7af8e303abf6d7ed18c562d6110943eb16732641ec8c62b16362d4c58879731660e1c37b80f314c6530ac5ad8b10f2e0b041c6817531671d1ca9858b18f2e1d1c2039530b15f21241725777a8265ddca6a48cd93da233451958ad8d4261aac55ce3f1a9612dc71c58a99ab212e475c5359a6b2629e1e083bf181d62966aa8e87096e3a4a5e1c7151785628e4de89c12ca535c66df8d7103da379a14cc2b105316286039806f0631627eb2983b4b13b05a4c34589b8d1e3a4a323c4950c8d62663b1879cb12f134c21b58959d961a1476153238d4200e415b932304fd624e34e869f0b8a1172c48c0f330d1623e71586a71cad6236312862719fd622e2c59874aa8f551c7005889838606bc7c247538e0e1bdc3a958878c3634eac42c33715c561de350869f30ed620e18f83bd067d620603a806d0ede1dc43b48763038e06d48a7587f84e62de2c3ec1cb09c161ee15a8298b0f31dbc3b887690ec6087410b914eb03b1a7434f981cb0ef545492e58758906590ac39c63719d961c631b8d38b0df06e409481cf1f0961b635082ef30d70adc13f5869843a0962466c31f0f020b1c1398eb1119a0cfac33c7070ede1bdc34f87630902120c273859708755f8e7098d591bea037c0ad97e2b0cb13b40695583821a560ac31c7630f355d6619c833b22c5483ebac868f0d1a483abacd1410d1244f2a01c7872eb2500ac30c0df30bf056c125585d81e65b6a98fc487263d59ce37a9672b0b717743cc583986920e3248dc91311d2246a9fdc6dd0dbe020a9b2d2131f7213cc90652f5946613bc96f4a1b8aae613a4a5c4a3307113be9fd8a230bae13bc50d92f31432124c30d8635009628a451992f50bba27cc32e8a2107ea252c4f893030f164d929fdc4ef1436194451952f589de286c31a806900da175c2f38a1f0c9648d451152f38e660134023849925e913be277852b0c6a012c0238049146628544f9980907ea27c44a5899d0e5203041468f51026a288432685dd14464bcc50f44ef94521c5434a804d0096011c4f983f50e5228cc54783d7142a602418889f1129626744ba80c1051a0b147c58f89061213bc9fd58598e6a5c2ac2bc7330df614143a4585588fa121c28f5853a2921adc89c48f78daa1b0a460c54911e223dc96588c12fca19fc2d855e580725792c28c47d28f217140138458b09f012402685d4a6a34d440625791809a155c3d287752f221a7c961807508b5290e5218a45010561362e1814ab0970d8c14953e3820a4f8ab14c04d2c5161263e892b4b08f126426984130a455f5631197d4adff1dfc31196fe992f0c8464b584584525672c21c63103c161063958850b07f232c3ac929ea7a30f6c9e8583d819a4ddc9ec583b83ce3e7a515c5510c5a28aac1cc7390a51) (q (ReplayFast.packedGroup 6 0x547471c833d1d0e100c716c17526d10a3e6fa80fd001202f49ad815b1c9e046c7438333051d38ae6fa8e2d1c55394e3a38ec09c9f03f405e935b02360ccc19e951d1c7138b6004803501fa02f49ad82bd1c5a046c0af81531d76374c243933c9c5b1a84a1c8e39067a39b2715c0091bea03f405e935b1c26056c08d83332a3a38e419e8e87051f0af43a384013175002605e882f3192395c14892730012361c1478d59010e38b470980a705b662b47158e389c5b00246c3828f1ab2021c05e882f3192395c14880432a4e3ae4939802f02b638b471c963305461f643f98e5303e6393c7544e538a5a0312727c1e3289e079c6e993711be90a3e15e80ef051e100417a8318851f1a84a1c8e39057a632472b80bd105e4d6c08c87710ec63a1c1ab833d28760b6c14780911bea03f408d815b02a6384c6e9840712090a3e38386f72dbe13840df81cb1bea384c07e8e4e801302f441798c91cae0a449ad8047001238e41478e1302b6394c01a808f258603e49ce8e87292f0cf408d539d8e0e1bdc17a81d509c2512a729c02f3192395c05e882f0522002471c82a32a4e010c1478e1324e635647298e8708024e7416d97e3281a62a4a41c1c11d794e7607496da8013011c15e80bd24e61a8401c951d04fe50e419982db1ab20024ab381531bea560c6e9428f817a20bcc648e571c720a3c6ac8e2b9c563a1c729c2df287538ae6ac80bd105e632472b829124e606cc0e68df51d7a62a4b00428f8392394c1478e8685233ae435080dd01c2038c6c38d591c260724a1c8e531d0e38e4147c2db287502f6c648807023200bc72b8043292e374c0a9955b1c561f5405e8eb901c2520c6ac40bd851e395ca4b8dd302a6556c0178043100e38ac3ea80fb273a035c4038895090e11ec2448ebb1d6e3b04ad385a90d6e078c05e844b30ca361a147ce57292e374c0a9955b005e010c4038e2b0faa04641478d5929060a4475c54838ee21a840718e13057a50e40e48175080e498a148c807292e38ac6e98e57107622549ce848708f6122475d8eb71d8216a414886b7001a11229cece57292e374c40380fb0ee21da434e87632d3a3aecaa091531d6e520c9ce95a6ad3b395ca4b8dd32ab6201c71588fd0ee21da434e87630f2e3b04b4e859f22a63adc35b86d0ad3b03ec0a9890d02764e761b5939c9c57374c34e869f08c6549c71587971d8211ac75b845b08ba1424285859f1d7e361c103890c9c57118c3b887690d3a1d8c7158eba851f395ca4b8dd302a6556c021802f0ee21da434e87632d3a0a3c03f817902ea3aec70980df0faa549c715c4692a8238aab4ec7f101ae1f54a9380eb01ea361c70981ed2ff5549ec348eb8851f525c6e987f1051e361c06c97fb040a4e76a278ea8851f525c6e980fb02a6201c1478ea9289e5a7409c82392f8e3afa147ce57292e374c0a9955b008620ec403802f06d60a3cabb825d03f6082471c8df51d7e00e49ce96752a4e1f52b4ec2bd07f60e34a1b83e92b725a72c34c4732aba1e5c75d5497b05e3aa41fd80c3292e1bfc3db584d84360962c17c3d730531bfc3dc80c2a92f0af40b58e57008623f4017838d292e3ae4c14982f1d76057c239955b0fa960bea9787971d6e3b04aae86b7054e1b42a4bc16b057a1d1ca4b80f71d925774c2658298ee21a843b180e301c2384c6ac943924bd5fb61139376aab70a9c76087472ab55f1e2cf869d0d3e169c2d78ebb145a3adaa27c1e307f6513c6c380e92b7237d40f2943f1c25513e0f181ed289e384aaafc043054e1f52aadceb90f2e557a9cec6a1057209fcaad8ec10e8e0c4c75c95e52739556ec65955b08d603dcb148eb6aeef05a41ff9868ab1305dc3cf555f8d123aeaa9bc0f30dee530aa93c0e11d714e762338eb6a6ab624c75b532b8ee21d8cc3683532ac938460d781051c2139b60e48e869ca71c1c37b987d2895393e0ad811a9c5b62b416d80a69c57454c75b4e1180923e126e8c2a506c60a3a559c18f25851ef63de80c294c31a7435082ff053e395a466cce904e62dca428c03731110f1e9ce81e503ce35b2061c6a11ba24cac14183c701861a7414f88cd1c5629841c783d910a25f1a466c6a11ba24cac14183c7018623341ae8e2d1c221a74c5e8e53078e030c1eb87090ee2630414683b7156662e2530ce4f0d3a1a8414f8dd126560a0c53083c7018638ac1e497c71cda09cc5b54e4f8d3a1a8414f932b1ba20f1c06183d70e121dc41d793593162393a995c31114c139b69958cba9ca7030c1e38e531cda5f3457d4e6d81860f1c72983db07be2f12729ca6101860f5c384877126a938464288ba894c32f4c1e380c307ae1c243b883d907be2c2c64c8a6314c2394a6e8c3c701860f5c46687090ee260a46e88e1107b20f7c5858c9914c6394ec5c83b69c232f4c6e8cdd1062262b26e8c8cd0ee21d8c1e78350925b1d8c3cd879d02e64fea1e3cc63078e24b41e78bfe925b2ecc631831116b20b141e383b9190e23343b182731d622114448892d2d51030e0618c6301860f1c20283f71c2223343b1879b0e8e1a3c75743c79416283c46687710d421d8c3cd879d057e1b741888317010609fc0b983512afe2ffa061c29901860f1c4668763138226f45e983f71cda394c3cd83630dba4c6c6a68dd097db2fb4703539d9b8207e46b952578b12179a740c0370d42) (ReplayFast.packedGroup 6 0x35ea6b0ce571d323a9415595bc96bf350c6d48da105be394c1de8b5e97031dc405d8e2b036a1c240e683b5319e071c9c786a10d3e12b431896432c2201ec03f8081310237a413f8d611b36350c6d48da128ba0b7c5c0817f16bd37a625687710ec655ec1a984072626078c10f945d1ba53586017803f0d4209fc6f48df11aaa3a647528e31011602a40af82ab1ac137a63b1877106ae1c241da8e532afe0cf46f48d4b28ba078c0ff825907fa38d2738c7070e121dc435087630362072c0e481c3076a3a7c6dc8e4f272e514435082831c8a395e19e8e53980a0efc5a24e4f8ede1a7c3b1843b086e120c2cb4e2b8e0e1bdc34f84e7087610dc036986710a304a44284e138f6238326fac5c30cc1374e6b18d5f0ce2359a3e6c7cd1159374634f8481312d36b67738ecb0b5e377a6c3ced909e63b326acd51b1ab2168c2d38dd49ab33b1c2d78ddc90d30124086951c89df4f8c2e8409789ea13e4761400bacd6208a004c0091b5a025c75d800b038e1a34709400b801236b443481050016025c6ac80370ede1d8c75e859330ee13ba434cdd3012e3aec6c38ebd001236b40058d591ba21d8c3b78593127a21a26acc76f16fb012402685d085f7040409c409796fa384c00582fb0b86374c6c3809696fb002c17d85c31ba6361c75e80091b5a1c1c3b781af0c22177449ec7070dee37d2277c03725861d4c67e400b89de00246d68173001513be0048dad09de05246e98d871d7a3aec5be925d035e21a63408e12801700246d684ef0292374c6c380371c5661dc92e806d037206dc0d785e71d0e3564709812f001621a4abd893c9c570beca978eb70532395c0048dad09de05246e98d871d7a1bfc383869d0cc2393c71580470a4639b435b8e529cdb186c5514e4f8e0e1bdc2f3848709c233f2715c0091b5a04a40048dad09de05246e98d871d7a0bec34386831c263ae4afa885096fb00246d684ef0292374c6c38ebd0e0e1dbc37b87630b262df47098df5838613a467e4b7d801236b427781491ba6361c5be8eba9b0f00246d681bb1b0d37460048dad006e1a8434f98772a2a361e0e38df51c2621a46e844ef801236b42778a6182ce578a277cdd314c213bc6fa4b7d8d023af2530c2fb001236b401b81070522063c11892c31b0e3aa40258e5714c20dac4cc44ef96fa0bec0048dad006e1c1c3b787090ee21bdc3b1817d1c56071c0e181c50446089475e84e91d0e0ed47548cfd072204a448a84ef1f0938e602393f09c57384c0f180971ba305540048dad03a607447438d5901be002c948956896fb078c0048dad0bd2064c6fa925d0202074c0e381d11d0e384c6ac80df0016516a434c0091b5a07940f68df50522361a41ec1052585100e0ab83631ba20df441e886a85f71c1c37b82fb10d213a46ac8ebf1d7a1dbc30580091b5a1a8467e812f08060a0c71c866f1c26071474382df16f9100e17d80091b5a04bc75e88691d7e55ec0e2840290d33afc17d8ebd001236b40e184038cde384a17dcebf001236b40e3867b1c250a460238e80851f1a7434f983680170b6c16f98ad1c71002600580091ce204641548402801721a40048e7102ba002c6e980fb1c56356417d811b0ffe0a3c419829085f7002473886a106660cec19c8e391d0e0bec1414e2b8016374c07d88691d720024738815d023203841478e2b02350a3e07d80411d720024738815d005e1a7434f87f90ffe20143ed84632aba119c75b845d0b3e04ec1b1987b1cad002e4348eb9001239c40ae802f0092393c76087ff289e39b46c3803f0faa49cc417828f1c720cecad2811b1bea03e400582752a3a3564b1982df3152520c743551d8d421a7c01a982c9cdb3b043ff8049001239c40ae8119265638e419d95a5023637d407c8e6d2b05513e06b80dd01c2038c6c38d591c264d5604796229d8321a44198ec105230a44a274ec190d23ae472780091ce2057401787630fb6011475b8ec108fa11fc3cf4ec1805e21a475c8e4f001239c40ae87db007e361c0228eb70d3a1a7c22d98930a323aec3388ebe9c9f118c239846726aa3aea434c00910d237d407e8e7102ba3b0408d880110da393c1bf544f8532395a760c0091ce20464715c33b080521a60048e7110d2384c715833903663a1a715c8691c26002408c87070ede1dc437b86a10d3e1d8c7608d59051e38e41aa8e2b1d0e55ec16f896d12d206d4a8a8ebd0b3613a45a58b470c3a2d0a715c8691c553b0643481b11c2521a60048e7102ba046443480df01b635646c3932b006a06f402396752b0655fc75f8dd32f8e07c4a314e4f855a394a434c0091ce20574434824b03c659bc6c381f503da3afc6e995c931ad21a60048e7102320854201d32b1c710a3e0048119265508564128869017b05741549618812f1a1c75e4009851e02f49ad86a10012356401a8091287206f471c8e87067a06c4709815b023603e407d92c30092374a004ce4f017a49cc04b8d87010e029c16d800901ee0af4c568e3905be3a1c2008318812f100c14780bd26b6011c04b82151c26056c08d80f901f64b0c6e98e6d80e2089c0a34e4f851e037c06c8e131b0e08560ba8407042a4c4a715c1b31c25100e199951d1c720cf4743840100120af43a398ba851f100c1478e13017a49cc6fa8e2b1ab2101c07e935b0236015cab382db30b9100e1478e130666))))) (q (q (q (ReplayFast.packedGroup 6 0x622c727870709ce54cc6c586831b25031e3b7869f0ec6031cb2184371d921e74a528c292911031e2428ec88143070c2734097801202840638009012e1a7cb0898751d91025e00480bb06a630a434e84ed252e025c6c380bb0ede1a7c3b18b810b2e18c4c6781cb086e620403d807f043e09643328b858dfe0ffc3dc4b818d3a13b494b80971b0e1dbc37b869f090610dc383938f09ce06c430880ed02ee4cdc33e825912ff0ffc547467d844a2a3a1a9c0090e0e1dbc3b1952b01ea0d4c2cb81770cfa58ec4ed82588cfb19f431a88508cfb1dbca9587630b2e19f424080f509da05dc6e8869d252e1bfc4bf89db04b22e0474081de970301ac3508b8105020f4c13f4b818ede1d8c2cb80f502ee096402584ed0ac62d7c3cb8d7b170208942ee8a8f0cbd2e0601f8de10d9a3b346dd8eeb01b211ac6f44b5f8ec64cea559c15328c5276e1ff982892ff1dbc3b1859702ee02ec01d87710ed2453c98d88ac915f0d8ca5848ad8576096233ec1772a5600ecac087070ede1844276867d10a34b7c06146cd9aba13e46b3467d843e37d21a9c0091ba202ec01d8e110012622c34e84ed252e3744a9583531ab21c1c3b7860b0ba202ec3508851038a04bc0358a95152e55ec14089db0c7225fc1398e4686a7622c34e92970ede1744a9586ff0e0e06bc308865f0cc208943dc40c78d3a13b494b8e1509e613e470c8e250d3e120421b84ad1ba23524b1987e70ffa590c2b1952b0ede1d8c0638d9d0b2e0764a3d95c91b81031e4648dd10902590c2b1803b3116387423480c71b8216a40ac85da818f04a409680bb009256047c240a180121a7434f80a1018e385494b8479086e12b41a9952b1ba214247108d491c4a51741038dc1312619a470e43538d3e11e421b95510d3a24dc94b80bb0dfe1c1c70c85252a5e172c70e8dc106a6137433e8e2086a712b42b187070dee352427396330b1e1f9cbdc8d9c818f002434f80c709023744b218437095a0d4c6ae96330fce1ff4a2e81e30ac603d405d86cd1baa01240b488511b6260bc12c8eab07fa0fe47398e8d02ba0ce409146cdac661f9c3fe94bf28f637dc0d78db086a71204b218dd12a5602ec01d869d126e0d4c026876f0ee21da43b18f850252165cc49914e86a71dbc3b181af0bba165a15dc18d1565031e05d80090dfe1c1c3b7869d0d3e1d8c06384852c2210dc15d929718522f7429242bb8012031c05d87070dfe148c34f8485086e1c243b886a10ec60d4c61493971c5636c415d81b1039238f492f8e8d076a395a063c0bb1852031c05d86ff0e0e1dbc38487710d3a343c2918ecf1b622d7c0e58e4f095a06c405b81c90c2237dc74683b5115a1b341fa83bf170922b65c183bf19451b36017847501ba00fc3668531115e22b40a9815f267e3754763944103c608046fa8ecc96bf02ec6878db11d9e1c1c37f8523018e037401f803b0d3e35740438b81086e393c036808109063b1c0af81b5039a3e146fb989f01f210ec2b1947516be1ffc16d87e9014d2e0606384750e0e1bfc05d852301ba2e02687c6ff0e0e1dbc34e869f0ec64a5c23c95510a4a10dc5eed52f2911031e05d86ff0e0e1dbc34e869f0ec63b0c94b8479126e554429284370ac654bc2e584ad1bb230a46d994f128f6357c3ff87e92c65028605d8009014235846e980c717ba30a60e181c71c552f766e980c70e0e10fc37f80bb0a461a746148eaf0532634472e82ff17b930a66d987070dfe02ec29187710d3a1a843b18e07053e63446878e77265638fc1aa833b1851343e34e8a7d01e636cc01d890b09063b4475b8d0f0ad239c47544eb78ede1d8c2cb81cb1d5361e4a1f4e078ec60ff43cd40c78ede1a7c3b184812a5603d4b218437095a031ca2e81e31d52165c0bb8e0704b13aa6c458ec89be305a40868213028d37a60a997de818f37446b484812c86158c05d803b1be2351c0458e35018e015c06287f30ffa20246f48d4500923e1448581051aa205746a140c79ba254ac6b280f50076031c14c8d4f0d6e0bfc6ab83ff313a0ffc6a38e35011602ec3b787710ed21a743b18d451d0e359c112895f262605bc8a74e878bda16bca2f4df18dfe37c4740c219042e1ef2063c4812c86158c6e880bb0076351c71a808b018e1fcc3fe88091bd235140248f8501f2041408e8d429c6b03d40ff81f91aae5ddc6a24df1aa561204b2180f50ec637c4703c4070f3537c63b7876304b206bc0bb85969bd351ec0808d432b4e37a26e9c43f0176374a6f4d88b1ac5374e34f8485086e1bfc38387090ee21a843b1874706a638ac9cb81b10392070c2919439076a0d5c7498db31cae38fa6b0c69f1c321204a958dd12c8610dc6a484ad005a021c06c80a928ba1f9c0f187470ffa220c2b1803f1c5211ac6b08e1d31163674a3d8dc11ba6381c0ae82ad0fb1374ec648e2908d610fcc66844b0b3e53aa6b0c46b007e1dbc3b185d72ce2165c70395551c020aacb3e93e31b810286004852b0d060284710938f2a610d4e34f84852c2218c421b40a18d060024383843f0dfe02ec295852308ce037401f803b0e121dc4350869f0ec639c4715938f036a07340e380a1076a2e0421d843700da01fc0408485310200ac07c8b5f05b655ec1a984072626078c10f8dd3010e029ca3395c096bf158c3b8869d0d4209fc3c48b5f1ac2390cade8d9b8536) (ReplayFast.packedGroup 6 0x634a8e4097812e10b62858cb8812f11140de8763037e002421080472a2e1dbc2cd87072cea182c434817d006a023c96180f905321d1c350943901b6015c34e85d51ac213b404b8d0f085a36646dd8da11b4636c435386b70b5e34c2687cddf1dce07c4687442d80ae016c004856f023a1fe43ff8893111a36fc6908621085936fe0048421318e56ecc4740979bca392404b8dbd1d4a3b3c0f885af1b5b0cf4a314d61808e00d404792c3031a0352222c08f01ae11140684cb98d3a1a7cb244445888a023c3a380d70dfe143c65c8d611bc932e604784450a1e035c65c86ff1b7e35866ee87bc99731a84a1c8747011e011c01a92c301f21114276850f0a1632e43b887630ede5c7414c80d71b5a35846eec233019936b6004876f0ee21a7408b8dc51b8e0744353954b1a6d35862878d598dfe1ef265cc7710ec61dbcb8e829900a2035c00480330e121a747318e471bfa37847668eeb04ba52b420686a70d6e56ec5938d37112a08cc3e083b7030632e2222c44503c607940f894590a1e37f2222c08f008e00d4961876f0ee204cc08b80f903a2358414c805700b6035c00480d109da143c28584451cc6396420685af185330a409c44458ede1dc4099811701f2015c06b84452a8a04dc6ac83632c560af473e85af1ce5111602d880b113211143378ecc888b002420684452b7616bc3a38eea9b0f10342224d6181ae37ec0f280d11a1f04cc02b805b001213b4287850b1b5a3b2c09c840d1853202c44c84449703074408b40979bfe365cb3a8eea801330a40048d0f271e622c72784ad30ea158c04b8d611bba359406f8b811d9637d46c38dfa97030024687938f1852359437b988b1c9e1c1c27384ad09061a7494b8b812a5e624c2768d931dce377c103945c9beb025c0048d0f271e30a46ee8d6501be1bdcc458e4f0e0e139c3a38ee91ac2056c01784ad08d637d46c996330fce49cca42955f055a3984c648e7a9beb0024687938f0dee622c72787071852139c3a38ddd1dd235946b098750ac6025c01d80470532560c73094a91bbd377634380969b0f5734a1196009ac30024687938f3116025c3438db898530024687938f3116025c6e88ddd185206f40048dd11a1e61d42b1938f012e361c70386850cf2364c6fd8ee72b9a54bc3fc9895267e35826c3c09702b630a40de80ef0012374468798750ac64e3c241988b00761dbc3b88047011e0a6496180f9022e05b4c4980831b0e625415082bf1bea529c233846b1db937d604b815b0012343cc3a8563008e00ec04792c301f20474400886d2fea1a84a1c8dd101c637dc71f833b1ced30a607786a1287200246e88d0f090600ec6fa8c292fea548438386ff009a148c025803d0092025c651815b0012343cc4587630ee20d5c9c7869d312a384471f8e931b16376419e81ed28c6279c22189d69c23002468798750ac64e3c04b868508ce39146ef8e61054637a2614c0971bea056c0048d0f31161a84a1c8c2930ea158c9c7957f02461ffc400886d1bee381c34286791c8a39ec77382a92a5e3b2c02284670fb5381e04b80091a1e37449c786871da937de07780091ba2343c9c7809700b2038c6518ed51cee023c14c83790cde39741ae8ed91d5e54bc1a94df58012343cc458dd1271e025c6eecdb90d0a36ca6eac0e92b71343e0048d0f2a5654b404b4dd3b192361a6cdc7e5015520f6024883c9ac3079cb134d0f812e00246878dd12a75343e687869f0012121421b87070dee1d1c2734d0f801200ec3b787631ac212046e896430b2e04b40948d0f0d3e1a84024802b2b02051c0a58f85019608d4b254d0f8012358424096430ede1d8c2cb93bf0d3e10dc6e8803b0e121a846e980bb1a1e0a0c4f7986f2a19343e04b869d00121204aa089371bba3754aa18dd11bea00246e88d0f012e036c34f8481086e12b434e86a12c661f9c3ec82a11b35374e0048d610902590c3b787630b2e04a4096809700123744240869d2a8224dc6ee8df51ba6025c06f802d0d3a00242409541126e550c34f8437095a374401d86a1008e03ac0158083010a0a846ea87d524e602a46facd630d0235926eed8d31d8e11dc7674dd582c605546ee4dd39b1e1a046c94d87808a010c72c4d61aa76025a687c031005a352a651c0e32af930a601780311b410d4e37f87072a660334050c2390a3d025e04b8009014235cc1a987470ec630a4bfa879a98530d4ca958e210cfe38724edc2c125090d4e70c9531271e1a0c71040c79bb64b0a050c00900761a740508483271e61d406383530bba24dc4ed4b818a164a5a1a9c0c70dee4e3cc458e4f0e0e139c076817730ea120c01d86ff0d3a1d8c2ee879b06a624dc291851f008e088c92a8258818f4e3cc458e4f30ea1bfc38386f70d3a031c1a984e70bba03b449b85230a3e023c4fdc2230199031e3cb938f3116393c07a8177018e1bdc29a94c30092011c0258d6d1afa35e41b189fa8143002476480a12a566264a528ca281431214383876f0dee1a7c3b19643086e522431880a0818f2e0476480c72a562e046148ca39b1e19fc6c94c29890203d4b21876f2a561d8c2cb816f0dee011ca614b81818e1204a95869d09da4a5c01d874713b705dc07a87070ede1d8c4ed82592c762e045eed5210f352e0634e8047009636246cb8d931af21adc73640c789da031c1a9c6f7271e)) (q (ReplayFast.packedGroup 6 0x108438387710dee1d8ca3d87f9100a04e43518d47036a13a46b28cfd032e066c91d97908d47035c0fc8d410a32034a1a9c2911aba351402d876f0d3a1a7c31a83530b9e11f422d8d6f01850d4e6a180fb001210843b887690d3a1d8c8a9847d318a358c2d388c685233514004876f087e10341488d4301f60d4c31a85af0baa1a8c36687bd1a82081c27c88688f7b025ca838d488d9b1a8c2d78635001210343b787710ec6351cb8e81fd10d218e459046a38b5e18d4004840d087e025c6a486ff03c621a43668d4106f308843de43538522351404b8d491ace0d4c6a082230532353c1bc8d431a8a0024210876f0ee21d8c0ba817726563544c6285991a960d5419d956086f3350c07d80971a92016406b8259080e10149958d512afe22ba1a9c2911a8600242068d45012e352402d80d708421c1c3b786f70ec603746af87471ad20d4c35183790b3613a46b288170d4e352c995986d080e096467e819303bd205e004856f08562204401947a8d471d1c3b181752b110de604b8d4901ba357c6a18057036a07346a38d551c6a518c199833d2aca352a1a9c0dd1abe1d1c6b480971a92350c07d8009081a015c02d84210ede1d8c2cf85a90b56358c0bb84870bce158c2cd8615036a351c71a808b28f6109c3fc87ff102222340c3842b0d464aa2148cd45012e352402d805901ae0024210870702de0d4c2cf85af0b52359c6b182911a8203746af84870e8e179c14c8d690b12353c35b959309da56ec95286d08523167c04b8d4902de035c383876f0522088c0e382590c222e14331435386a6357c04b8d49038e1a0c6b24353812e3524004840d1a8a015c02d83531a821d1c6b481af1a8e040471a81391016226422486b70532353a1a9c0971a920024206843f1a8a035c3b787710ec60a446a3810106a621a427683791ace1754b8e81c700121084383876f0dee1d8c2748d652baa17b46b185930ace346a1bcc047006e002421087070ede088c0e3959330ee121c2e8866086a70a446a381e303fa57cc6b3409780b6035c00480df01b6025caac8d410e8e0a646b48d4f085a357420686b706a635144168d47020207941bc88170892527caa24817885a357400484210e0e167c2d785a91ace358c287848702e6495cac94379812e037c1a98d4500b6556406d8d410532353c3a38d69085a357435b882d1a8e07941bc8009081a011c06b87710d3a1d8c6a188170b52358c2439521265635441aa8d4b06760d8c5fe482d801210b46ae840d052259d46a18d6703e216bc40bd61712190d4e06f80972ab21d1c6b480db1a820a646a7842d1aba1adc1bc80472b060d4a1bcc0090d3a00e440b8aa886a7025c06f80db1a820a646a795590e8e35a42168d5d0d6e011c004876f0e121dc434e8d4706a600dc0b383791aaa0ed41fa83911aae08ccaf3967f0b9a359c98f81eb056e2c9c40bc6a71a950de604b80df01b6350414c8d4f2ab21d1c6b4842d1aba1adc004869d30da352c353837907ee33ba1bccd470dfe1a7440b435381be025c6a380db1a820a646a795590e8e35a42168d5d0d6e035c00486ff0d3a0d4cc368d4b0d4e0de46ee88179aae07a459382350f790de604b80df01b6350414c8d4f1a96097400495590e8e35a43538d4301fa10b46ae86b7081a014402d80330d3a007c04283791aae07a400787c5164e227440b82352b7611240c386431acd0de600487471ad2352c3538d430ee21d8c119967f26de359c6a8835503d60cec56f4353848e075a04bc0e300ae035c00484210e121dc43508763006a50e404b8ca3273a38fc023808f05323a4c9618e5d01f20d4c3538edd105a2e9c6fc83b510a220f46ee837906ae36cc7578801067a0e440f4886d15ae55cc11a8e770f2e553a5d3c6a1287238fc00484210e0e1bdca8b8db328760b6ca1a80b890a3038c04b80090d4250e471f83530d4e3b7415f8ca3008e00d404792c301ae1dbc3b88117024a0744041848b2a7520b6071809700121a84a1c8e3f19460a6472e8047006a023c96180f908424e7402b80d70e121dc441688330ffe0de46ec94af10a20d8c7578e7707f656e406680d130260ed41f543799d2600d45d3435381c61a84a1c80971c7e328c14c8e5d008e00d404792c301f20024210939d1d26015c1a98eaf06f220b441987ff10a237645d3c83d292e36ca428c05701ae0daca57437984ba0164acb83c104ed0d4e1bc82bd01c61a84a1c80971c7e328c14c8e5d04ba011c01a808f258603e402b805901ae1dbc3b88ddd07f650dcadc80cd06a6376408b82db03c608e494282771db211f44168ed1100a169c09c4379812e038c65182991cba0024210939d1d261a84a1c8e3f00ae01643b8869d0ec639dc1a883371882565c417886706f20a345d34097812e11163a38ec8812f036c04b84451b1200243a38d970d4250e46bb86a7006a035c34e848710a235b414c8d790d6e2aaca908d7d06c63212428c4870012036c04b84451b1210343a38d970d4250e46bb86a7006a016c06b804902da020c1588d790d6e2bbc447842b0ac6571c4284aef80b6016444486ce90d3015c02d8c28888b00243a380db012e365c35094391aee1a9c06b804d051e11ec65c8509088a036c04b847b197214246ca98930cea363a222cd95006a091c3b78d6d0b9e07c4a908d7d053235e41b18aef047a) (q (ReplayFast.packedGroup 6 0x3d3a537c4b72c6524f6872833d21fd22be859942720ad22b631f94ec913306740eb488d838248e23a5c1350e9521a61af8fcc90a339948a3482d8f16176422192aa90531c74622481783264aea3dec77f26591b3622d85d48d47504c1dd977c84cf53dc0984007800e1c8484e82670f7a428402190770d9a001c94190690d463c2425b8a6f0d4e1d0c85647bd8e8a001a366c723000d1a8e0038723213a00fc7b095330a164284072956d000e1bf437a804320ee378c6f0944b099a42a4342906304a25dba133d099009f11e4bdd4007807e3d84074803f1ec2010c83b909d1bc6378404c95a904ce1a8c94d4005809e001c00280030002014419e982728ed1a8e02182b120ed026606880230042026404d86c12e12116a216c0eb08f6142cacc845a884f52f41bcd46d2b490d5e06e962c853307940aa946e85231e3441440358e2e537a008c097001210843b787710d421d8c00880351b82072c0e181b10392377c6cc859b022e372c2b783791ada0a446f294391b8a497c3539562852300d406e87471bb1031e7098e20806b025c00880350386073c70681d10f62388201ac011012e0024210876f0ec600d40d881bd037e3674710859b0ade025c7068d9d0022002421087710d421d8ca1c842d1c020d5c3518d72806b031c008809700ae0024210876f0ee21a8408b8379052236746b98de701f603741e38e19090e50e43a382991c02551c702803503aa383419e811b28da565a01ac0d7002200d414c80971b3a0024210876f0ec638842cd856f150e51c4a908bec85231dbc3b88117018e004401a80570012108438386a10ec605dc0e581c90b36184436680dd0522121c2f3859f28721d1c14c925f084e36e46fd8e9f1c8a07e46d64427801210843b1876f0b361a74a248cfd095a1d4c961804d2b0a013400480fb0ade109c4ec8e8d067a38f2366c7710e1207241da876f0e0e072c308800908421d8c2cd83790d4235aca1c800906f2072c6c9856f0392360c01a87710d421a7c3b1925f102e35da063c011006a002421087070ede1c243b886a10d3e1d8c2cc9439085a1b3408b87bd0396072492f8611076a031c6c78d6b1b26360c6bb856b102f0cf44ec8c07185e00ac1df8621015a02bc5bd40c78ee2004421686cd0f7a07243b781cb0ec61a84a1c925f001210842cc80dd05221d1c0638ee51b6e390c74c8edf0d4e0cf4a9f42918ede1c1c308800908421bdc2708cfd1da9031e350801128721dbc00484210ec61664148828f0e8e031c6dc8da12a9a36f42b38d1c818f0024210856b018e3b3c7468e3d318e558a063c0fb018d1ef604b8057001238746ce8d731bce15ac07d80dd078e047470c87f905220a3c40295a71c291b3635094390ede002421087630b32025c3b881b1037a38746ce8e011ae638341ab856b0d470cf406e8c311c321d1caa3442d802200d406b876f0ee2011c1bc811705764dda063c5a9018d0de601a86a10d3e38e2063c05b001215ac4634011818e0044222435387fe4c4a148c76f06f21742063c011018e0364070809701ae38646c59899053239747688dd90ede05d420398b504b23abc111836b1db2173c2d38c5a8023031c06c80e1012e035c3b882911c32362c0bb804700220d4c23e842d057a101ca90928504b200e493192d90bdb0f4c1c6442d8ec6031c070829101b2362c02380971c3205dca9b879a86a7004406380d901c20a446c58047012e38640bb86ff0e0e147c1119313080e54dc06380e105323b74c68835280230a4406380e101b2362c14c8e5d008e025c70c81771bb2035c37f876f0ee21a743b1801100ea122c23e8edd31a20d4c20398b504b222b475782232e3a0dac76c85d50f6e4d4c6404353818e038414c8e5d1bb2002421087070dee139434e8e7706c6321463486a7084a62ac63c9565025e4caa008c2991cba011c0bb8dd900121a7434f845b002254840418e77056e0afc1b18e3f1dba63443538c848023004406842918522121c06380d901ae1d8c3a38353009a0a3c2168d6d0f36167c0bb805701ae0af4203928504b235ac0f18d8528c50d4e2f68b5f05321d1c24383531b2e362435b8d788bdb2d7c3a3848702ee101c34e83531b2e29742f6467d8cfa1eda2f6c0090d3a54849918aa90d4e35da1a9c6f7008e62fa148c487018e036404b80d70012108434e8d73008e10b43a38299319a618ca9080392a8e2aa2063c2911aba025c6a48353018e54bc1118d4101ba357c147837988f65502063c35303c60a446ae804d1a8a025c6a480d700121bfc383876f0d3a1a8434f85ed0b3e173c063847d1a86116c486880d106a0de429287471ad23564c3c83ff053e01cc01c8d4f1a9659e416d831886f3025c6a486ff06f117b66b387710ed21a743b1828f22a6357c23e86711ac5031e04b8d49001210843b787710ec6031c0d7971d038e24f46b240c78d3a0a446ae869f0ede173c23e845b012e35241a9804d006e1c240d78129018d0d4e1488d5d009a351404b8d4900ae002421087070ede1a7434f876306a600dc0e381af1aca18446a3893d0b2604a4a97847d2586359c22e80850bda07f4bd343538522357434e869f06a6359c351828f0d9a1182351c76f001210843b182911aba0d4c6b3952f0b3263146a186a31a891b3628c8d5f01ba3502351c59f01f6025c6a480570012) (ReplayFast.packedGroup 6 0x4c243930e9b07055c09b4d7d810235e6269843c992f0f6c64b4d7787be4ffa14cc101053100ee18f803a88070a942014d75864e500a6b9c3bd306935b638b97109ad7185c9d54d698c2e50626b3c77b26e52a863868aa092e7622c4b94357807e0d5a6b1c77d310535861ff98908c8b19149e5436d87b20db26aec7172d8915ee2bd95ac950b054c5424d5981fa55e24cdc175133525de07589769aaf11946c3407588fa01d2002c2df00093556151962e9aa3101cc2e4d4f8ab25e224a5c6511295352e06c97fa9a8f1e1c9dc4d458f0e4ea21a8c78706a1001e02080069973193450d4bdd82e205cc3d04aa9845e5e02550c6fd26f90bb66e882ec953b00cc9bf457b8eca15ea544c01309160afc7444a8581f6046a536c4b710b129a657983bf157d2996585864119ad28be39b970a944f079c7af49e98a9e27a250ec61b0c4a2a0a504c54f0bba25924e1ca090e66270a504c047009a270c29086350a4612642518663154a29dc30c804d009228242e8854f152650645574a0994ee175c2ee8a93246a2aba4e9c6f50df6148a4e1ca7f138629dc2968963008e189c7d880c11381270e53f89630c82274c00e806d093a591c50489c30cce181c4f4872108721382504c62514122a4a50bc623084a4802505c1f3040a4172504c55129f627a43334a038eca17424fbcf19227a12dc89749e9809a01242ee85d093c307cc0f78f6093a719945528a7f0c72186c4e149c78d0e1a0c89f49c3809a011c9b249bd90e253848ac49b9a6724c5c48949b5af0a14d439084990e661a7c34e80092c1e1084291973f2a1655b24d8c0132f0a0afc29a87330932295428f965101d249a43b1876f0bc235342e749adaf0a0afc29a87210e661264b7484e101de108400492bd063126a608694e926ed109e12e84268a2f147428b871086ab1e1c1aa49a38b864f124cdc4072625265e0b597c49327356c28e964e80cb1c8447b89f30d3a1be4a7a80652ffa49fca82498f8c722c924c5c0132bf5261e0f281389303057410a928e92fb1034232842a8faf00b407087d685730ae41a594f7294125ee01680d90f9125de28580ce92e7162c0b984830bce58941a685590871140e28195048fdf153c3f746b98d7223a427d496980261e6473a82c1274125963c2859690b3037cb00437d88da11d48ff413d854a0d8c1be95750279210e3c2985a8d4734a416386a307760b1c18f8d2904e61c6442c896510860e7242cc71907760b1c139896910b1259638c83bb058e0c7c139878131060d04156815d01fa0474400886d10860eec4b2837c92df0eec16395d692d3211c17049659c122f8a4a1c2c70d4524160b588ef920a1e1cbe2485f84524dc23fdc15902711b5e00980832a420afc3cd46bd802603dc9298bdc895f441c7ba84f322090a5e00980491ae901d62e29479004e1172039c77b0c3e4d74b5a4071a7924c5cb66406f8046127cbce952509d10196390872f0a7a1b5c3a440158dea1c1417e40138026380c00a403b8efa0ef4bcb40398e1e139201bc7390f71004e009801580ca1c8cc50401380de004c038803b006e56543c2806507720f244778073002a4a6c4f987210e261df414b8039136a266c4cb89b9134626b44d88695063e01d201cc2c5095e280c504803913ed12be16284af142e29a41ec861b306912be16287fb095e1cac1fa86bd15411fee5138a9d0d7b0f643109834852f01cc00a929b0e4625bc4c5897712fa260418e869700eb1e34bf5407180ca1c8c037801307720f24038896512de1fec4bd8973063a29b2038c073002a4a6c4f980650e461c840388a1d13522a245428a65197200e2038c071151e0f5c03287230e421c4c03a8cb9306a18a418f8a6d134501d65138c79142d01c64de8a0b145e0c7442f8a6c80df27a44e1873129de01944f09809138e1c8439187791286274c037896880270c4403286f50e42004c4f4896913c2274ca778779138660244e3894300df189cbca401380ca1bd418880130d7a0f044b994ef131d004e032872106220054039929b13e6004c4cb896f140627dc50482c500731cac2574013863a01cc00a929b13e6019437a803b00720c44009898f12ca262c4c394ef051a0a5c8a586a72301004e03980152536019437a807100de01d40099321155226d4a778d1b144d004e0398015253627cc01c82732296004c4c989bc802700e40398015253609cc3be831d00e2004c5479809028e267c1b983fd2f261a1c8734d4387823506139899e9a6334c4344868d1fcd34c6818868f1fd134862e085e69a3b1cb406092289a370b24c204d0f87d22a3a65cc2c9058e2592424d7d5254e5caa259c28d256512c6c0b980a895f0f0438d869504e612cc91984af27c224c442384b111cd12be25784bb315e1bca259c3c10e36238c47688910fa6212449782e509664f82258c4b105c923de39788f694db0b243bd80650e261c8439186bd2f7e4c14922862912ee32e4bb88a6c8d7b00dc01c83b90d7a3ad265cc0650e42380c4e949778e421c8c4bb4aa993e62aa2651c31d1709320630f877b0e364d744384c79884a18a4634d3e11afe48ca622c77927d123be01b803b11dd31060208de898531b543cc4beda5964bf24c5c9f313152e9e020934c970b1a549a24b7b8aa21e142cd4b5f8e364d82593c20103f2418a590cf8303fa)))) (q (q (ReplayFast.packedGroup 6 0x151c2498425280e507c12488eb0ce2228c25e4249884a4ca4a03400d8d6e1b4447d88931072111c00682928423084475c85810ee6150c3188615049231ac6658c9f06de3adc612436f86421df41de925107b22f62124c2111a6a3ae4316854304920dbc65b8c5326720c744678b8519750dbe3168d3504921df438d8eb90a86185418f83bd0f6624bc4948b8511964ce469c4249842234d475c862d0a861d941248c6319da326419086372672233c988898519e633c43bc93de8493084469a8eb90c5a16043b98eb7187e2ffc6078c4306421a543bc97ea842334d42a787730c6218b4108804900962a9453b8a0f14c618dc99c973111a2258c33188a9026a270483b93cf317a28bc53f42119a6a153c3b986310c5a18546fc821119da332c99c88cf11a64c44499824906de2c2c0c8936b26da307c293d3e116f10dbe6768c6303c6198c6c38ebe849307340da8df6842337e469a8eb90c5a15e42bf854f0b021dcc2a187650c621854b9883c90cc6361c6fb83af02fa06d40df83d706de18dc12485f518d62c5446788d5026a4c4440f8fd1214e3c2484c85b90422149ca4c963286df320c5928135115a18fc34690a684934ce4467824915e2489c571831d170a2ca2124d339119e4c449a38637000e0f247608ec7026a22b432292fb1fa2422c84c836f02b60924152958d067255aa763d22717fe2e146434ec1a672234c49988cf26222344385871b0ea21ecc75f92270f322ffc365937b190d3afe456868d0c8934d62a78c7d0c5a153c69786311a0e15e42c086151a6a30e42a787731d6e339a69ac4930e36153c54d85430eca1df418e8c291a6a4f7c467892f0bf21ecc0be83b9077a37dc6594eb98af2153c3b28eb918fa1e346148d349d7b0904122824d02953aee1ec803a9d7315e43b287990f161e3c36a8c8898172d2c1df8c0a9d6f0f3c91f4eb5887e23da757d7af0b2d3aae2428ea5882e10e2746c23727c5379eafb8611021604c214cc0df0531229e07982ef114d2a9e1a883292535297e07d957894b70384b004a59876a52cc3b8832f1c8d294eb0284b72935293608081f9030d291e0b9858b2c0d29062e1821f02910d4e1128352947704042d38986946b0fac11f4a25856e0d42508c47b0a1659624efc7870f35273636c8918930b23dc36a843f0f32175c2d8495d8daa22e452d494d809e56b4b9985cc9273093c11e48ed8a7654f2471d5cb017122e615f82b114e9216e24c950b01d224dc291481b8936107a277c3e327ca53ba12bc25704aa39921cfc1ab07720f241e783d1131226144c489df13124f844978857144a1df452c41ab92ba06ac52384ef10b6206c1cf862f1469206e52681ab1036291a42dc1ab148e216c526881b873e28d452f92df14a63a3431a88e311961e8c49c86970066002439087312b5e23cc51d894d14a61ca4b958495253e4c0438a87d31482150c50882c30f0a1dd440d8710873f0e7c529485b8356291cbad8a5e89df185430d8625149a29042ab923b0f0a177450497a90b264a5c27741ab94a606ac7468627146a185449c8033001223b442d87790c3618945268a4124fa1544a6581970336284452c89cd1bce243a0d5ca53035628d41cfc7171d1a23ac4518a5f154e3a9475541ab8f161a5c75789390066002401787791d1a238c4758891248a22e44978a5f2866363c39092df151e1cc4520863507ae3ad4526927d121e49bc0be81ab06360b0c1cf8a109d6b232c2a485f52fca1f841c98a3b135a2842757c02f0ef23a3447588b9286618c45204eab949a5d3451d4aa78e362a9a746c03100661c5474649898e2a26246c74ea987ae3902749d28d2d7135fe2a3937914792ac61b987a0954f00b401984930c42130252cc031005e0ef4bbd4a07a9ba48ca4c4cd7f1d25257652c8ab10e622a3c50394ef154e0f941fa87151d262574471924526120c444c44ea5805a00ccb704e93806200cc746c7790d593a2664583bd18213a0608081fb030939f61b1942c91df05ac1fe821d11dd229e1ff94e489f71e2c22187290c8612542a488a709f5004e009986e925b004c49642bb80260aea41ec013107939ce00996529ce3004cc4f4e6d802661da732c01327f5398e00997189cbf004cb464e5d802658a272cc0132725395e00994fc9c9f004cc024e4980265f4a723c01327f9390e00994fe9c73004cb6541ab802606aa71ac0132e3509f6009827c9c57004cb5f455f8026157a70ec0132591385600995009c27004c99e4e1180265a3a703c0132cbd381600995089c07004ca8a4dff8026494a0d0c013034137f600995209bf3004c9d24df780264e8a495c013125537d600994e69bd3004c9fb455b8026156a6f3c01325ed379600990b49bc7004c76b4de18026453a187c013061d37760098e889217004c485481b8026206a6ecc0132441249600989249ba3004c98d4dcb802648926e2c01325a5370600992c48aab004c2aa4dbf80264b0a48ec013123936f600992749b77004c934402b802600aa041c013010536de00992549b5b03cc1ff8787042e36b4a1f879a9b5b004c3c38dad27f60e1c6d8c1770f3936b610b83ff1b4301a412c4d9d818260826cbc0292c1d027e04f84aa9b2b1dbcbd680089b1f1de472f4d8b80261db4197832d05a24ff26c4c29d27820ad43d04d878ede1dac3b297829b0b) (ReplayFast.packedGroup 6 0x119c1be515da2ba0aa415691749b2b1d8c6ca5179a0f6467c8468363231141ee8bc907b06ba41c28bcc35f06d645e2877c35f06d645ea757c35f06d643ba457ceaf115d4d3e16c934d804a06b2707ce0f08b54c6e08b8dbe9c1f1a7c707504780824c6a7b5cf6b03da411a9a2c1f51e994d06134802a94173d6c505908ca353149429084a108b941be020906e915f22bc8d48f63040a40f299ec35d20a14cde0f281ef03e2434297ec15b25f94cb694793412bdd16462c8802aa6573b4414186a10ee94ca6011845ca4eb0aa419d9274a64b0ce493a53218832116298fc0310d4e11c4a914c858d6e3212837c045008641ba98dc043007e3d428aed15d055646c25c8cb9121d1439e02582b1010524f649e83390676439a7fdcffb202a0aac7f84ffb85520ab47fd506786720cec8334eb98cf63ae28a8c2ab054e4542866c02f2aad412e82581ef21994c5e04395c4a21f05740ad815320a543f688790fca36711b42154edd808e3b727a2d5db01713bd60fc8f449d5f46a48d981f303de3d32569cad317653a1e2cd8eaf2cce020a3cfc1fd1d0d0e163c383850f3d3bb677a8eed262d4c269848f7c9ddb038406e8eeca62f3c5406c8f7c9deb037c07180db1de94c3e8a98522a613282c88f52fd82c205547e052a582b65f841254f49a54a3d247a152f7856e0af41aa52d3895a58ca968c35f28594b2639c981328354b16026847901054b0e00f814aa55707b482452a7870a020a7e8c01f0171392e0fa81ed1fa1031672580c4a54b07b40f98fc4a54704340a54f4983de3d22114c22925814a462e5814ea50705a4073984ca4eb0574a438122a4d31c84bf74c41808200bc62087c90ac620142f3859f1219498e486942b28f50e061c08a24a4bf12b42b1960a9a2f18ec68b498f931e2c6292bc7a30f4a198a92ac6f70e0e1392929c4f32c4e1fdc6ab52518d0619dc81b524785e25b7a887c2a7055a43ba87ed0fd054a443a91fcf0d054a3c3a529c08714a5456e19c833d22b50f0e19c83c2a467136405c52298e221824b7252258b92361a910c5a92b4e527c2255211900a569a900d7050722200443fc87f078547fe9ec802aa1633ddc85881f920a946ce82290b303da3da28d4d1a903fe07a40fd8f4ea35322bc0f381e51ead2c9e5908b2703ca07ac7b04b21a3522c9c59051a99ec640f410390bca30302240438f62827b055c09e4db1a87e36c412c514f8c325002884c8f707e922fe39488bea20b0e0c20450e58a924d9cbf250d78f1e152431086eea16b05d407a898aa15b187cb8992a326ad429e3b387730b25427638386ff0a45105e2c086330ac25ac40e8841709c941a627996210fee111a81dc0f1090258222a9c5530b3140d62d480fb118d40c60bb85e6964f079c5934fff8eea3fa676b87109b6b09cc7588db5280d22b64568b6a9edf04cc4bc81e503da3dba7f3d12b09763c527e6c68f20693e1618f832117fd3c7632f8b9323e122ae34b872d058e1c7c24896dd0fbe21d445594d51c12244c5fc4f199cea1662784d0d70d1e42e25f9cbf30642300a775cf3b0d1e3c5a772c3d918d532de6598637196d094e129817a9dbb03a404140378cc600dc3304ed99db2442434491069db31a3c34691a89daf09ac16c801f06610ad602582b501050a4618e829087130a14a6d83890f413b4613282829d9b312481d4ec98cc608c42044ec78462198a503d7d5084a281a760d595009e1fba61fcc3f0c6e30e275fc77f0f06310a75cc68f0d1a4842626c78f2fd5312616f86a70419311e6268c491236311a351cc3517161a8c6554d2f9d7218fc31d8d2e9d732c9431b8b229d6f5d543cc4eb5806600c40168f1c9cc7398c8e8867b2225398e33b868f2231390e6298df787b20f74578400b801661826cfc67b0ce64482558c6cb156134e607e80fb208934d6320863f1a252e5658c863d16452e4e9a9934e9723449c353911a971b40a4353901c970b1614b994b83a20243a419d8fe296eb008c01482d896cf367c346868f23d92d5e82781ed1ee12ce6040807d0bcd2b16627828d178126d635389b188e250f2460cc53063a303a456cb5907b22cea39ac9b1136a5bda280d15f23360cec80b420f865209fa106cb9516722d5c96f88c116ae2b141ef92df0e6a2e4c1068b912e9a19345c18b8d0e5a03043c781351d6a083a106c73517262b1410695af17061cb406088ad16ae0f7c5b3850105920c8491e8287236508362f48b5707be2e345ba8e55041a2d9a39acb57158a0f7c96f878d051a1cd45c68135170a2e0c3288b9116ea39545b382c9064248f499293d0970b1cac0608443041d1cd65628b5725be56bc3268b831722030439a8b67115b39545ba4735851a1cac1ef82c9064246cc91e450196ce2e145628b5706420f6416492df0c6a1cd4364843f115a2e34ad7864d17062e44060923d2fa21402456cb5707b24b7c2cf878f026a34d45c1865117220836456817f0d0e083269ac72d0182083a5c2cb5725be230631a865b0caa19745c68b91170623045c9931507ca2dd2460c78f051a110c46092b2945f129c73148eb8eea164c21080089033194c721420d826a152431f820d10324b2c30d85f4915b2e345c88549167218fc16485b716ad228e03b838c833f0cbc0cf83b0903f1cac96845b9a02e40141ae8ffe8aff4a6c159924686df)) (q (ReplayFast.packedGroup 6 0x532e2ee8d6ca407258c0c885e10bba177c90194971ede4e743b383b72b1e5e1431994f0a407258c1d183cd03221e9c90181d901de4bac39986592cae1294a0dc74511c54bae2f085df12c60f342ee8c0d1adb0ee46b6520392c60e8c2ef85dd0bc230341e687a7077218ccb2b8d6d99be480c66b4c0d877210141fb831130123744bc396b302fa18d45528a93215a264255bd7bf072e0b1c55b496392c62a3c39897ff07ee0fa2554d235160d258e60685e10bba177c4b192eb155235b2975c311062e374418a896125ea2a4c4c88a0f0c4a506a4b1c96319be0ee44b18b0b14c633b464c863b29be05fc8568b7892c710141fb83171ba20c549be8049008e22bc4b14c0d8bc2177ca658c0d0c9e286ca6f92ea981b532c2ee8cdf299617842ef8c0c86570ca419582d91c8d30365318ced193230341ea94df861a0c4c04154cb8bc217742ef83b9080a0fdc18b8dd12d66439c97a86590c9e27cc50e8a7f13822a94557937f2a114bae2ab83d5145e53826b6c5dd19bd2aa62ee83b9161618943bd9517155222346658cd70e3614b43d98931114235b46784aa98e46537c975862f298e12742e18aa92995545e64c8b792f2a318aa65c3ef294a532aa7ecc6319da307c6658cf319e20c742a3878d2dfd480e676920329fa2de2a8ac7211cca14fc05a849aaa13363c38a938912614d5e2298d60981b151c3bd862507720f4c5bc9357125e24a4465972b19ae3ab46318c0d19e5541e3bf93deaa0320a498294ff8e2a0832446c88d247553f638e8d66a633189498c449b8936139a7b7c0471edd127e24f80d0a9e34dccb7c54cba9963e72a76c1772625126e24d96faa9d31a3c89354e7a47218caa70c5572ebd44f633b913ca9bf155c24e975ea9bb178435e54a9adaa52a485481ed1f71532e84881ed10394d161008f789de7037c06d8ef2a3bb11c423591dca0d360643194fe988ce41a25abd8b317a52c9e206846508912c865938b2116ae07c49a2488d911a18ca4c3c101130d1db63b68fe8a913155c9214d8b8ee2362a037c0af00dd51deb6996d69f0b4f04a3b4b2782fa2c9a460cf85118123b639988ec9477058c51d498782aa261a4bdc03f12f5271e33689c6a8d70a8ca35411f82a6047a84ed09d29113f7e23a8fdea97f0a8cb3b4d618e665f2a4d4c2271351353e0b48d60894312846a746bd890e1af2a58c07f2ff152be396969a8d731ca435c427d8e4a09f2708c70f1c2152b684890cf03fa47e2a54c1f103ea3d7a58dc6250c362c6a366c6650d99345e68b898e84d309a42bf54a79fc6057488054a597a60f7464c4be18c4a186c5f0549b8116517aa4cd39b2c161752a4bc23b0b860902a44c7070dfe1492a43c6590a41514666b92038c7233b27eec3631fb929360458a4c9f4f0d7c1ae90749f433e9c2358fa09fcf1c3c1368dc49e83198c33384a32bed3cd679a92131e8212dc9024f3fb0e234ca4fbcfe713ed3cd69018f35096a3cfa901c4b90976480a7f3d4511fcd3ece07180db1f6552160b0815520f9520e0c8819d0cc53bc606d80df1de151de157829f06520d42a37c3ab07d951761d583f2a2e30adc8b85341809a573c22a9340a2e3083c1425033a2e240ca904c0eb26ed2c4ea2e920895832b045748acf16262bd41df8d1aa8db512c48f80b8a1c70aa415290e2a8cf05e42f35463899e0782a2ec4f91f61516e24384dea8b349340665451897212d4789544f9c0e4982a1dc483009e574c291542795b22afc1e09426a86f06741f45435837a10228d5c6072d5d45c68d5927522e1509e5808b051ace2bfaa11c61b19b54f0e24e93c295732ae41df8ad68dc31dec370433187520cc26f0c58b09bd35c63b187710ede37821e3c3c71ae13db67b681daa55702d412781dc9edb076405b83d49eb70e0c1a84a27944e3d6c0f392aa9eb73db40f28f5aa30f0a948c3541f8f364a341a650a38f6a1c42838c0ef0dad0a6601680df0532209c85182a720e13dae3c383490f35273e4e78f6b03ce07947ac53a381ce5cda7b7c0e90dad289e82e8f7d03f242da4bcd3a31ede289c4bc46db8db6020aa0dc77b2f29506683082051f01500e88f905d03f642daa00c4a3093218ca048c091017100e637e803889b761d426d53ffb0ea4fda9fec1cb09c54fee30086329d8b3b1430952c3848208fc068816d25854fde37b870709c14fc637b870709d1083e1079280a3ff543c0cf91fe841f083c1a7531b8ee21dbc98d53e5859e24729e5ce0725014ee6313862519814eae03680690bcd4ea60bb821904b14e96022804120b54e8e7b7904ca7435a9c9a94e3382da4a8a17bc2f71c654e7615f8edc9b37366c9475393a0c2448c0fd90baa13b54bc84e52fd8dee1c2417e510f85d60be43885015a5fa443a7e9cfd306be4052990c47d08bd1b063d196f32e6a4c84360538f813603529bfc6950d2e34f29bed5dd2bb606b29bdc3c116d947066e28522a2ef0f045a85079a0f2466c1b59176a2c345848e986a723814de61de8abc9fc3056c41345558056155420f4fdf88e211ac8fd4fdb82b60584806493d927a3f6c7ef83371fc14dce0ec82f503b54bbe0b092ee9f130114021803f1f114d36010934c9df700bc019802d1df54d9e0f781ed1f35443e8878fbb02ae3f7a9b0c65b0c9a06b29aec043008241429a9c0232dcd46261d5877486fb) (q (ReplayFast.packedGroup 6 0x2f12972c0f1012130c63bd87790efa30c2601cf8125ca0e1429f853d18054bae1df83c1180d4b961c292e503b607744158f8101e24bac53085410cce12243d0953307f608ea98fc71d29fd4bae0ee80f10f4a1ccca0d873309461c8c49252e5870a064c4158f810cce4a9e29c853b180736dc9194b0d8c4a189c5864b5d8c4e2d0c60183c116b92d0e1de83bf168549e618883849f3b3e7467e438581860e1274cce991d3e1a047064853a706214a8a0d061226e16a48a051d5a24a47dc34091f8a14f07b47d74f81a726483a415d0a71f01167693c859c870b0e1472c882aa1770e1c9534385a176475485d8f8121760e149074431829225e21c2c82b08622d6c3c383850cce064c0ee81db01e204ac90bce650f310e1629a85390a76378c09580830dbe0e1285dc82b1cb242ec85351518a7e14f404150bba22a4e4c218882b16b653349dc85352176199a86ec07f28c142ee0c981dd03b654cc9754fb584c661aa218c82b0862372c46f81a70cce3e04415843111be372c0d38667214d10c697284311f034c7c339867b228110c6415933509461274218860925ca483c41581dd2a3e118c244847b03ba54cc17881db03c617a43d08a6111ee06ac9e08fb5228242ec8308f81226e05642d4949a9f6b1a3486e8fb5214a485c8a880db2b4126d615589b4a66b20ac218819303ba076c05986110eca39d43cc830d0dba4a12218c43125ca0fbc99a868d265647d2167c2cf00554cd61f791412246529458085d9160510c6415855108624cd4381872312ca1e142c9812d29be12040d24431905615443c285931e8225943d286670c123e84167812d1c0610c4a6f532ba94a2c2a7a0c5511e821832972d2e526560fbc9d686870cfe44829d6d4a50c4e2bf29c9c6830d0e19fc89d532b9056064c0ed90a70ca64b943d293b92bee1c0c391915525d729841f5823aa5cb429c41587a525ca5d4433352e5acae0bacb7452338e8e1e82853c66d246526b63d292e4905726b4975882b0f4e4e4c907931f0cc6197c286932b0a7214eca418de303ba4d4c05c86fd0e82007c9b583b52d122f748538130a72718d46978b93032207740ed8a61047a512c3918d8b26d94d4e07888e2a6571e9c16887231b16296411893ac935b4bac41589ad1726197c98fd2150d1a4512975c7b122294b5660c83c116e548ce33f86872285445633f8687222920ae64c921f105647568ea868d222d20ae90f83bf19da339c5bc85490f56318c67883210f1e1a5441597eb11a6332cbf2965519ad487e30d8ceca27b1b74a8a504da04e468c19d916aa0833e0c10290629f5b03acbe74fa18e464b52342c68523f138f6004931f153a38f2453c7330a6a229a772c67b2279357e5ec8ee5193d12ee00484bb096a357a7cec009084202dc9f84f659f4211c42328fac9ebf03c491945918c36189c662410da69a4d4c08685909ce71894a114e61a0823d940f690ae9437286c9c94d6d9882506440e4c41988207bc0f68f9c988342440f98f5e9437286c0f781e5219d286e82681e92121281e6b0944b0d9b1ccc29445bb8906516a1d3c00908e2119476741a18e0e068495d42a3874e303450383a70ede16ec1e687690ec60f2c9958a1b001217842ee85df243e1b340248047009601340338a1d2a720044b9b8e451cc2364c7108ddf1d9636e4151815503da119462046cd943616ec50383a7079a1d8c1e585df0bba178473986cd25be56bc31a85c31ede53b41e38d6c8d9b16ec1d38e731436281c90f83cb0ede1a7434f87630bc217742ef8f6f29da5374838909d03b24a74366521f879a177c2ee83a72c861c1c37b863320d2487c29f806b06314b6e03580670631281e1d385bb0dfe4b6c06145bba5d6286c1d38a0725be170c2dd8047002e006403381ad2e6e509a2ddd48b25d6286c1d3876329da53742dd94cb9daa1a3c710548b940e4b7c2e192eb14360e9c0e681c1243e011ca13c3c7129d4bae4798a06a43f177c2ee83a72c861c1c37b876329ba41a2606d7650185286e50383f7151d281e06183a692c7180450d48a7ac9e148a446c047009a14822ddc5e10bba177c50e8cfd29be0f543c394dd20e21c84a4595150e910e9e1d385dd12c6532444685bb0792193466f83cd0aae35146788b7919ae307c5038cca8b77258c0ce85570f4e177c50d818b29c224ac37d8703298212c21d3c8a712c61e9c2ee85df07920f341e594ed074e1cc454792df2b5e0e841d283a31ab618d42dd85c32982303490f8d6d284625e290fcd6d0c4a25e2901c547243d35b655f871d284d30363d386330e4212c438843a792c60f241e585dd0bae30347568d6d0b7653c43d396572f0a0e9ca604d6d981a3ab44b183cb0792229c3d385dd0bae5bdca784c0d92c60f242ee8d6c914f258c453873125b5229e4b185df0bba178460683cb26d2064490180f3039207340e288a725d61964b7495032e663994250879b30621d943b383b705ae5e7c01548a7a40608742ee85e106a6258c45383cd01e6177c606831900d60e8487383a304da08844f987a7038a064436b87652ea6045c2818d6d0e6637142924d6d879a35b2901c963079606443d385dd24063a4c94e87672996525c11f83b70cb2563aa65c9630796177490196b9004a177c2f08c0d07464a544f983cd07961e9c2ee85d72996595ca78d4fd19bd) (ReplayFast.packedGroup 6 0x19841f3865eaa47172c0a65521846e0fcaa8ec23729d538a61e3823b0575380650a83bd13a135267008e0d1a92312471454e585e25392a8dc31107d50d5653083548a2f1cc4390938f274e145a9c7c7332c9d4b1e2e48d44a4af176427d48bb8e7a22ea7a9d2571ea5455e15682a50552455a8e9c47323a549c63d29270a1471994a448666a0a71e9c1d690a28a2f1c4428b938e9ea7198c96386669cc339847a98f7503f2414a7a9c1e703ca3d4a784d51b220138867108f08aa370d8c8794e478042005c00f82d31c8d545e4bc89cf096a289a7b3d04303da3d9aa8ad24321b9542626b951eaa073e3c84081f9218953fe3909728a8531a743d284a3285153f628788aea3ff5cfc24c8937114d173e2e994ad0b9e013475b89688fdf600442187ef08fe0a5a0d1d1ff034600aaa78c143047541e642186d50a9e56542ee97aa9b77134cb0544cb899641e4840836322fd284e5098dbb0f4146de73a85d0a30f46f433b91b6a2cf0cec8b34e0f8b8e383a877c2ad230d41f62e8804f0b25132e83c835f06ba41aa20ac4cb08293e9e8778fa720f950ae7e08ffd06d6401a8e8c54f0ba147368e6942b23a153761978116a9b3540c8ff83b308a659b2459c02b0ab622caa56c7650b9d4cf60a1838c96272c4c27884f51f5144b6896913b08de44aa896c47308da44b224fd297093e139403d8ed2893f5cf424f84e4a3f7034416c95a8a3a711a423791faa38b00bc019902c8db717842ef80828db31b6436d5161a67a414a642d161238a460c64291d2a2b7456c7f98337200d383e23f8e0ea85719d43389112823f047ca159576a94b0f9c54751d7a3ae16a484548a380f2228a2d2c169297116862d085a4a7eb516c46742e584e61c6417251d98cbe47628e8d1d10d1644623a7c4952fca439446886890e9d48c69909230a10f335c2218cf29a77152431b93f49907122c94745a38b4616bc84346cd808e01343664be797ce34ec1468c82a93715242a38cd8a9174b5c3a45483aa321e62a30c78b0f1e3222a2dc78f194548c69188460a84f0b141704a4f8e3a293a70ac71b16d9069e0d3892b1c29508e49b91eaa70b1cdc2289384a837090c9518240a8331e1c85d879ca38f05aca5c44ff89fe23fa841d1cb238e169c84154038d2a54229f2c32126154f56b9f89371ac1370e38c82732f0a1b2c6e19412a563125495897e496bf1df45af53bd8efe00d235cc4430d712ac65589686a7371e3c1909342a727056c4da5379893a56429a7c2d5065a09b2987d1a3261e424a1dbc773076d4cbe01495eaa61f0d8c8c652e58df61c0c3a451d997264762947c7650f354a166e28554a4f3615cbda4af3a92a2ce2286c50d15e644927d7cedf2166082481e42a78d1e3eba006c2a70019495617b83189bf300242109254876f37e41db51ab825a04bc1c650eba2163fac19d90ea822b04548d54da180ce368204ec09d269d300e6019402a42332441de8c16a2432afc1e08ad88a6714cc85c912103f6417a75cceb924f13b8690890e103f63d82710c68d1c413ae675c8ee0a4f33ae48a186772275491e240939aa48352cc1d482d7022e00aa908c1ff21c1477e3b2932e95731ccc36a930e85770aec55c4fab808a00fc7d549158f0a2452286caf30a1943867cf90d103f2424a865c59509024ef285bd0e1215207eca56504b8e0249fcac85049a6ee14827dbc48505693df6312862714cd390e1ef8e429eab05640af8fc49e973edc0f390de9def005c00d80b705b21362773cee703d260ea773d0d103e63dc2579caf3266e413c0fb90449dc71e4c3ba4ee18d1219cc89f4edf83fa080c82b4ec98d12417274cc0fd2c725c12712c6891ef9388634490b69b7f491c1788021050530fe3d285ff0ca6563c3884c03980607a40f2908c9807432c0f790488ec31cfc3b04af383d207948494a4d83ce07947aa48eb81b21fd652687f52b7d238e3d284a327ca3e8241ecce70c7a335a3a9c0ef221e238a299d3d520950e1656c83bd15e50aee1e09378851f392c7a5418d81be036c77b40c5831a39c4764800908420e1474c8ee103c60aec0ed81dd051e03143a98dbf024e30fc712800908424fdc3b1865f0a661e72062c1e30ee21d8c3b7876911d633f4a258e211dbe37ec6018d93012e058c32f808b09da0312147c7710ec61dbc3b488eb1f3a02b47108edf1b7e20f404b953b02c6092c07c8ddf051e20849088eca9dc334bc3318e259dce38943408ee29d9339b40c64ec79f3e424c0f691249883574c9474c0394c208f25aecc4128325d023b5d4d90f410c3eb6491de831b0c3c0c68a6103b50c3e187882a8a1b42f40fd9062861f063460186630cbe0c3c11d850f1f010c3e7c08c030cbe14d4601865f0a1a1414331838507c206340ee830f1dc21d863a2831126a50c3e0ee81db19fa4454920812d16ba0c3c17582f909021c443b0876b0b2506364158c03031a3e0432f8ec7070a14cc204418d905649e4601818d1f01366e0aa824a831b198c0c6838525ca07846cd93931d91366e07b812d1bfe506c15e8919250932de06f8d9a987f30fc1de8cb6a8370e14764cec910554cd624095d2a51f013c36647e5a51e1f94ab445338a6e14cc6db51d5a66a47524b2c55112c94e4e0b89392a75b189401d5393870604c299ad3350cea19a48915335a3ea19bc8904ad395a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c061803d012e011c024806d038606c46ca925d206228742cf8e9f1bf6377c6c98db903f22acc199833d13de3912063c0c3007a025c009800908424fdc1e38445035e497406385630a52186c25d8a6a8a53025c0268ec3007a011c0048ecb1b263b546b2840d14a5031e01e925d0342025c0268047009201b40098009206228740634445807a068404b80670032005c03680130dfe1dbc6ca81df2062613c9d48219138653bc9b043c7807a002421093f70342025c033804d002e011c024806d0026070c0d880b91b2a49747ce9031018f37ec7658ddf1b263b542cf81f924a5030e0d082a3007a025c03680c7002500f600981a1012e071c30a87090ee200f40da81cb076a4bd4061928113de55ecabf89e3138a25b44ca832107b20e9e3bc8393877e20a2061c0c30025068600987630f3a030e37f899b0cfa030a04bc01303421d8c04b81770d79068604b80131512549a063c1c51b2a40c204bc7630f3a004c3b180f302ea485a01ec1cd002700f400987710d421d8c3cd8747012e031c9408351287237e40d0812f1efa532a0d0c0130d4200f43b880c706a250e43b1879b0e8e37e49408097088a16249d58c0d0c65031e3b1803d0f361d1c04b84450032031cb5c85891c31031eab28763007a1e6c3a38445012e011c84e801300121084abf89e313ae031c4ea93f70012108438386f709ca1a74abf89e7138a1e344f18779008e42744eb804b00921c243b886930c6218bc0df89d913ba0ed46f586391afe0e4c97a40c78ec600f43cd8747001214b42128e771b6649d471f40978ec600f43cd8747088a122c00981a1012e0e9c0b994df1ba239c45ad80c6874f002421093f71b2a54ba0d0c77125020d440b99322812f1d8c01e879b0e8e1bdc222800908421c1c04b950b09ca24b4a61816d03410e4e1c980c6834302bc0df931a812f1d8c01e879b0e8e004c22286a10d3e025c2f2817302da18cc3b48e711c064c6c056808f078e031c5ad8e2905760f9406140c7b136383204bd5650ec600f43cd8747088a122c009800908421a747328f6f29be374483880d7213a61ecc0e95531d86025c2c481bb1ce2179c319929d078e2d6c0d098a51581025e3b4957f0ac639c45ad8e0d1b5239a47188d710552433201ec013088a002401984210ec605e43cb82bd012e5554294952b090e03dcc6486bd1cba0a5c6bd803d074e031c008896302aa1f6c3e4880b1126290c09793ab0b3e261c54e93f1036e497450e8dfa953b5f3c27680092756167c7be8d571d95290e00984450f2e14a404b955502f254ac24398c90ec60af407b80c70d7a0a5c4b181551af654e452184ad1539290e22281792a56025c15e80f70f2e555424380130a52031caed8e3d06225b7c3438c4892c71a1c6ef4529812e55540098763088a0af40bc85892a5603dc35e953903a20e0c97e8318835b539cbe7409780261dc4350809724c250e40f086a100261dc404b926128720e0c37b8763088a0af43cb81790012108438381ad2a16139435e86310012108438386f709ca121c14b852b02f239743b794670baa18d4521862f03ae29440be971301862344bc288f3115228fc4d093c9129d06b635080970d3a544c1c18333057a11143cb8179001210843b1952b090e03dc35e82971cba06b400885632b2a27d452e8a4b134263346e3828d026a4a946d141ad802611143508771012e4984a1c81ad12c6519a0d6c013088a01b42f18768812f004c37b8445057a1e5c00484210e0e025c0d6950b27ee121c14b80c700220af40bc8e5d1ba655943439392835b025c0098e6d1c55025eab282bd088a1e5c0bc8013001200cc21087070e121dc437b80972a1639746e983a72a56121c26b98c92bba0a5caed8d491af6004471e83fb075e18bc0eb8d991b4a06b204bd565057a11143cb81790026002401984210dfe1c1c34e869f0ec639b476795950bc628b47b78dd3074e3ba46a4952b012e03dcc6497cf052e35ec2948e3d07f618b401b81e31b32209a774c0ef1e893b3e7368445057a05e4a95848701ee519c7a289629cdb0c442228e3d82f24da254ec01100121a7434f85630bba2a745168ecf2a8638f2624cc491d3d258e31980130ed2258c0eb4c4980123ba47228c491ac91da6350869f0c66380c0eb4013801210843b48e6d2a5a39b422281730ec6004c3a38f6a802739b422281730ec6004c7b5c79b1ed610049b44013888a0a8c3b48e6d039e05cc245939d0bce532c25d81b90026497430d8a6a9d870024232846d1d8539b63b4844505461d8c6ca8e6d27fe1d1c3cd848728cd39b63b48d95088a0a8c3b193ab2a621e6c0bc86bd1cda33f499d55318ed2365422282a327561d1ca97ce6d19fa532a6ccc15b02aa36629c9c009006639146dc93931dd154b60e793f0a6771da4a654e19a9961a1c3418e189b9b4cfcb13476983a61d8c6e6933b0ed141a6317865e8ed337343b187690f3536960f188269ae3056c0b08da48ed307043b483f730511da60ea84450d3a0a8c24583b90dfe1da43b180c30f6e1ee483485e50c5a3dbc84e86612a4a08dc6b892f514ba27d468d89a0a0d3002421087070dee4934834952d0ca21954069552d8ed2179c9d5816d1ae1373622281792a5603dc15e84011b9a4da2a95c4450f2e549e37f86f70e91352697e8d49001111162229530aa4b) (ReplayFast.packedGroup 6 0xfdc1f283ff07ae252419089a70592346c704895f10ea51dc950830514fa19446f68aa2934f0c84c2c804d008e01244a089bb1bda26cc65c894b135e534c4d3494987ca252402483ff07ee011ca3b87b530b20fec1f187a307ae005c00d80470092252418882d928ee26641648975138a1e1c3cd87430e8e61ac5028da9144e3d6c3bc8683063654024bac01b06660a0c661804b009233dc4ba89f11a8628a267bc2c9077a390443a884719ee3ac45028d1b155533de4b88d1b1319330e025804912ce26744cc89b707763502654ce9526ea3742605d2df0c6a1e8c1998bab16620c743c683c117824b3437082731776267c73587851d2a371a360c7a30d861b14915847b0a120abcbde92950e221b04014802112765ffc25583e9016e0f34b9c4331a9ea1cc44378a8f25be1e8c289845d22a61c44013802906612d9660583c1077a2d9264dc0fb0ade0472181c40907ae0c0a2e9d60b2932177c2e94c6594b2053a43cc3f110f1308e29a8721093a53d439a88a71952192c49b4bd7ad1618bc8514b0f8aae28bc95d44ef87e20eca01bc3e3006e4fca183cd07060e2c3cc048cc2860f341c6618c6517ae0f7c1838c23063a39546818c9b0e2a390416483bd007621d46f686252542340467d8a2b060a33da183ccc30f0e341c7be8b0f070613bc5eb879b19361b2c1ee86d518ca3414190933110ca07e41834f7d99860f3c1f2825122093b2e9d38ecb01a93dae0ee81db2ade4f8c4bc4f638f0a153c3ba4f5f8bbe17846e8437b82ae58d41bd4aa7855e2a9a219c1932bc10b3e93e819708660b3a169c78707064f9c3cd85e11cc90b3e16982ce89a3134426187109927324c1df8b729c2b1c7470a4f5db03e32627a9c3c116f13c6639985249def37542044ad38ef25e52321cad31bee190c57d46938f221d22286c733235107fe28681ff0d253ba622181a093ab1c8c4ea42918a8a0a424b4c96915b53b9e6e2970700551d8e3b18c9e9dcb5f6c64c4ee38ed24a02770d1f723c615ac8134b47a5d62d841de8b4698f333145b98c1918f233a276fc7670f313b561e58d4695630c74558829080e705fc3bd831f077a1ecc03989290de2502a767c55b192d3b2e04d87109d8732fcad78cc28fbf1a5c39587de9d6f1514a2d45a3a106168c8eb4e9f98ba0a345e746b98f161ae2749d79b153939ee07593489cef0fec20083ae8dff210c73582c10dfd002600492709ce300249c74e6d80124b1a734c00920a5391e0048e469177002445d4e45801247fa721c0091ea5145e00485169c7f00247ff45bd801216f2718c00923f5169600485a49c5300248e3475380121d4a70cc0091ded238e00488e29c1b002492a4dfb80123b8a61fc009187d1d860048760914f00244534df98012443a6f5c00926a526b600489ac9bbf00247d0432b80120caa086c0090219374e0048f5e9b8f0024af6476d80121db217bc00905ed36e6004941e9b670024a5c4da9801248a2477c00911dd36960048e92920b002448249978012265a4c9c0091325140e004850285e700241794da3801249926ccc0092df9365600494b09b270024be24d8b80125fda6bfc0092dc935ee00492bc9ae30024b274d65801249ba46fc00911bd160e00485829a9300248aa4d458012595a64bc0091a89312600495de98830024ae54c0d801256d256ec00928f92b2600495a8869b00241a64ac18012589254ec0092a0929ae004941694b30024a5b4a538012561a088c0090221290e00494c493df0024a5144cd801213324f3c0092981136600484d892430024490490f8012243a4f1c00925192776004926a93af002494349d5801249da4dac00924f51c4600487108eeb00243ba4995863a0f04370496d81820b2464b496995ba2b8456a84b31591258e39094f4925b1034224485b8dfa1c143a44829804600a4253891c901704d4146906a878b0f146a347ef80121e8c8c441a3aa1e068a3edcd2917165c345f147939e02417425b9058851f0a3cb6847718ee25b640fa81f11eb91dc69db91428edf356c51346938a1a1a4c7d79337208907fe0fb8fae83d707ac0ff820303ee082c7b141ff83d63b9c85e81ff1f0507ae3b781eb268a42ca0f5c1eb03ea3da23b7cee722491da63b3879c8ec732ec5e18caa8e13363c58e470780121e4c4cb46ff8fde39aa37bd2790a411a86b74904a8d3f05f4770469d94aa310226dc4c909b50dbe30b836e8d2707ac76f464383c6390a2c2c66d1dc900f62ef803c8a6f18fc9e644178e46362a20ac09508290b9e1738fb48217042c20b44b18df612c226dc58509b514a601889b489d314dc42d44bb8f4e2962222c77b1afd0dbe3bf836e878f1d944b4424988d248820d0c64321c9031e3c28f18812f11a481a403da95a3ada009c77f04910036235800c802303dc2438dfc801300f404b80130012108438386f7078e13a422281af24ba0044061c61b0c4e29aa008c3c701861114008812f2af6025c0d087090ee2004c0d783b525ea00f49af8e9e802300f40098445035e4974383809700ce002421081a1018e01b41e3959309da1bdc2748049002201340238a9d143a220c6fd8ddf1b261fccadf44458e0e025c0048421018e1bdc01e806700da068400983c72b261b3427480c3009a01246ca81df153a4ea47be8895080e3a7c6ef8db926b6297c73d43c78342)) (q (ReplayFast.packedGroup 6 0x1eca45cc97916ba0eb49be48778f1a065a42eca7715262a944de8aae9017295c5288a45137a28e2384c73d1bf11b0607794e48d770e4474043e587ca4b7c31a97650e6256bc04e83d70d761b5461488b90f42228cb6d87230d821d2235dcb010d760c7456c46bb960a151c35d8ad1162e2b6c3c18ab08d77151c94f88cf0d762b7ca838ae08d77151c3c193df16110276188809c87cb217458d41978e560a3495c409d92da1aec0cb809d12920a441fd83f707ca0f8c1eb873106420c5c18a880b05762adc43a930d108e23d449a870916362c34ba680651aca25a416188771d62189456148778c4a2c72384c7091b1e21dc106496d832e0a441fd83f707ca0f8c1ff8317062a202c36d82bb2466419243bc77b0725213e427868f221a418c1b190fa909f42848d6836323291ed615d8e628edf00a422c46bb85220fec654419785220fec654819685e71a3c82f41978d76065c179860125bd14de3478f7285e714dc9f386bb032e0e641ff8291134e0fec1fb83e52eba213c3da82f28a6f1aec0cb97650c5e065c1ff83e30d760e6430a974d134e02744a483f707ca1e8c1eb92df0f6a18043b793e30a6e37e40eb476f8f4621dc4c68135060e1c6c4b68d731d760b0c5ed8a9d0a5a1dba4b6cba51b1a309a43bc3bf077a0c445a18e53041a2d1c9c68b48909f2c846c3861287331c0c2ff87b6832f0ffc14886bb2e9a269c04e894907ee0f941eb975b109e065c9e186090c0a28bc1cc86250c4e308467a887717a90e661ff83f707ca3daa0cbc3ff07ca0fdc35d89a7109e1ed431a975b07c60a44ba6809d12920fec3d183990f5a26ec4bc96bd02fa0bcc4b681971bf25aea179d24d16721e8c3c3879b0916179c0b9834f05e6202a3d6c8c30f410e661ff83f70f6244544a4809d06420f5c1ff83e307ca0fdc1fd86bb134e0a443d8974d2eb6213c4f8817d073221d442381150f5a1ed459c924d032e267c3d1831110165ae4724872125d21e4471f499f8f461d1c54e8d8506220b0c1738bdd1016078405182e3133e1a1c49e49f18c224a3c73a848b2f4a179a427d75b0f6e1c0c30792c1109d1aee4a4809d05220fec1fb83e507c60ffc1eb86ba90ef0ef46c646bb86220c5c18a92df101618d435d89c50c360c84a07887711a621d49508847059205fc98094090dd24ad4143828d13e630cc6938b89077a3ac24e2c17f06422f8449193f916591aee1888317062a202c35d8be1166e30c4bca46bb86220c5c18a880b16ca4b7c3988d1b1c12363443989c52b5e27c44d18a1f13e61aec94a934d00ca28863198cfd12f1287e61e8d231a5a3adc69b49f1a54e41924e2c6611a2a1b6cb2249bba78a6114bae49a787ca5d346ad499f968a3634596496d877a0efc4b88e5312da2d224c6d043149a41524b8c3bd077e2cb24afca5925cd02764b8894905220fec1fb83e507c60ffc1eb899f06220c5c18a92df1952202c330931f131a4b341df809d270a1b7429c925b0f425e14241847d0c6633f4642868f222d0276188931f131a0efc16392df0cc21e8c6e8809d20ca05cc4af97851a8a126428b87911dae2ae24afc6331c550276188931f2cd24a9c28295c70a6a05cc54e863319fa1d844af9019013a25e486391171ae63bc40c08b68933f252414883fb07ee0ffc1eb8e6b06220c5c18a82d30db64c7c919899e92e325c496f499f931a0efc832497187ca19446ad894905220fec1fb83ff07ae0c4418b8315101632a498f898d12e22b2c56a93ad15d9263659e8b2f275a2d4a4b8c2c7077e25c44c694d51ae621d431288471d6231da4c6cb9901822fd24b8c3bf1eee1a3c343868d1f223e547c9862f2f9d257e5d88c7f18ea2d545fd8c6705920eec6da494985220fec1fb83e306062eac1888317062a2d3c16289490c2a2d3c4058c4f17de4f841e095d692930c445a78315062e32a46278c4b0c4a202c5f792cd04e60f048b148c38e8e3e0242ec6152eb50c0e14883fb07ee0c4418b83150606202e3c393e7041e1e6c0b98e6486070c4414892cd07c60ffc1f283f707f6257c1fa925b19520c5418b87a306061e8436e885d27c625c440595af236e3b4c4a4845a9017202c5cd8c09180e0a3409a85d920e5217618b829107f61e84732879d07fe38ec1fd87a10d960f8c1ff83e507ee0a444af83f524b60c4439887a307ae04cc29b95af2eca230c42e8ad691870c744328c0b177d21765cd93ef180914de960814f03ae076c012801f2dbe0b6426643038db64f144b8880b1736302459f8c07051a1cac162853711860c0a405c80b07820c743c6869716622d8c5b08d770a8a601c42e480b933e26341398b3110162d8a4c6cac5195e04d48354971957a2bdc56b82bb1a81257e96f8315062e0c4439886d50d8a23dcb22929508fa397436d8173005200840328459017219449a681d692932dd445d484fa9521ec4a3b484d85622a9a35dcd5b01d2033428c802127050a461fd83e30d7626744f892f530b20fd402680490f3a1e848db93e70eee1e143658a2113960a4450f46bb87f60fdc1f283ff07ae252435d83bf062225c235dc3bf0d760c444b346bb877e0ef419080470592257c3c696ad051a1cac181884f109a4d1c95b923706e21aec6eb81570d960ab41bf879b292a219c3c3935b128a54e4b8281e51de9257ec2c831113192526c2c80470092) (q (ReplayFast.packedGroup 6 0xf7664684911c022d6c161870f124a2ed40c9934b0e5a0e149e780c1114a364491742cf9dca0c141de873116b61c8c70087a50c5e5d1cb1f80b727620f746b2853d070a3b2c90886a1176a323416780c1191e18947d4844322110c1660083052fb50f763179654860b0c14046974d18310c1660f873118262d6c391808d18321e944e88305182218bcba3963f2d4a5f246b28ecb182e1c045ce82cf018230543128fa911ee110c60e43059826307c0468c1918024b7c60d86350caa0e145ce82c91a3902360468c13092e0e146008c1330462e72046c5e918022d6c04683dd070a186c60f83050f461ce4ad7872306261e146328d7f1b6239c44bc4497892a300430d87ab183e23cc5f88c1718360c843c785492dda4c0a1eed813183d023660a861b0bd230045ad8c1f1ade2a3cc098635070a306c0bf8d69011a30421edc7850b1204b4a41857486634c84a46879886471c843c292df0f4619849e185350662229a182c615060a0c8c61d8bfb0ef25e541888b4a86473064182c3db064618540bf864711a24a841828b9c86470f6c1918c1287b718ec191861507b62e841ee892306222d121edc17f0c8e234446a930d24b22e641ed93c707370c444b8430585920f741824323ab5e1854191839b0c6230bc616817f2a6a23549868ba311fe2fda1cdd5af073605fc3198497060e2e945fc84ff229d125e0bf87390f720f5c6b786350c2a54d44678497173e2e643a590d6892f18540bf953511aa4c344698785071e1e8c164940f11fe0c6c5f9877509261c6c2bc87df18522ff21cdc73907361ee2191c7390f720c8c0bf839b813a3062191c5630e721ee41eb8d6f0c6a1854319808d0646502446a930d07360c9447f89c4864b0efc59e4323a6322d2a046c49907ae18d4ad787390f460b6c39280b70e220b0c2db8ab10bb215142569409119e235446588b526224c3446c923d0ea21d5c19283232e063294a19924b25ba16d4210840d150a5cf43fc87ff0a561efc3f48691092e50340f6808c8b6f30dc2a385b717f12ac61888c1887370e6c9e382c716792a9e2a38493271529f68988fa503da4262505d30926ce282a52cc9971cd528be0ed81df01da096250fd3bb1d1a153c83e49b594b24ed24d3c6f90cc6308c333498f8cc24b7a49dc6151cb22c6a480c47d1a4123260b88631026112262448077127627ba271c10509c6052a458c2251b4121fe1528363174d21f639f8e0c90f74b94ba1486580864d8a3f6d4b528811faea4f89868f3f15f43ba45db8546179a2e3c36302aa510a2c3c0890f3d138e2df834c89a3122415a44c98a121c021f2d1031e1e12dc88343e38b0e15e43f74265815a5152130c2610c62138c6bd83cd134e52cc0c8950f1c0a02dc13283e307fe0f9433281e11bc220aa132c261079a269ca598725032200843d384e305a2240413289bb136a50743db8f6327850f96130863109c60f341688901056e02dc3d384d107ca1654096915087cb18c42dd8d8502e63774c2143c38d064282130c9a700420b441e694b3032226ec39284e3136a123c6bd950f07ae05f470280b7143e0984099936f1a9e078426283c30c6a1994ae483e307c911fe18e886487cb3b648328d31067221ec56c43c3934e008416883cd296606444dd872509c626d405b8a1f2a1e09846a781e1098a353c0c88357ab3a3ae2130c3cd134e543ca5981910e4a00843d3966f09c635ec13080b705a224044dd89b5143e0f941e181b510fa054403f84c906ae099425682db096211fc9e1859f0bc205ec6fd85c71dda176c0558f150d123c5a2edd12d0fce1fb446488b10fd61a2489585db0ad634c23f5d13b1efe44d4279853088ff02dc1e689a729660644b378eed095a0b6c1c796cf28ee5b4423f80ab1f1a1fac19c887e90fb537c1e689a705a2543ca5981910e4a008427189bb136a287c1f287250349126eb548c1a87cb02dc1e683e484c30f344d384e300420b44a59819113761c944da8a1f2a1e02dc13083e5898a1d1c0f0899b07fe53443d04261879a269ca5981910e4a287ca8780b704c20f0e0f0849b07fe01fc989426186ae1c941e689a72966064401082d11202098470284e3137626d450f82b7036a0f946bd83c30cca263c7f6910d1cc6418c427833928590f0e3db83c327850f9639283cd134e52cc0c88021036a0b444dd84e3136a3814a87890104ca0b4473b8d7b07c90d5e1e68e05134e138c6bd802105a252cc0c889bb0e4a26d450f950f1202099405b824703c213141ab8e7710fa0f9671e8eb90cca4f0c1f28ae690fb0b441e68901134e099473b94b3032259bcc6a88a31bfa1a3434790a7213d11fe16883cd1202269c1328e7725be50721abc3cd134e138c01082d1296606444dd8725136a287c12380b703c21324b3784c51202098415b82db071e0d5c23f93c290f7304c60c8c15173a151c6ce447f848e0f0e1e1817b0f4246dc23f94de87870c4c36d43578cf6091c80a8fcd1cc628a443d83c320ee3d84850909910fa0a941ab4a298d1e46b243dc3c310f6297a50fc3cd296602dc4dd81bb026205c4acf96b92466137a4f8c0df01b23e0a271c703079a269ca5981910052381405b873f272e138c31881b52d821cc439986651d7126ee197819526d9269e05b83cd05a254324cfc62927d526364bc83a52d7925b638d89699862) (ReplayFast.packedGroup 6 0x141431a8a8f009a23dcc0986f90f0a27a438b86950bd214ac0348047009201ac3cc874113de005c4588a5d129e292c45c85490f165fac9f487df25520c6c1dc80a30eea16040eb4017802e006c72a831105b106f638b8aa68033065c033804d008e01b420186cd003215040de95af129635bc31a93ab009a23dc1488a8115162a0c5338a87148a152499c877927ce233c4fe942513b10a4602688f705222a8c5398d6915550a463bd8a1d2756013447b8335052201a4033804b009201ac0368a9f14e22a5c2ec878b2fd6465c852836914090a4650e93ab009a012c26c829124160e4c8fe44d9a31e465c1c9c4250bb20c1a148ca8f0d6e0a4440541bd832e019c036854109da01340258a9314ee62343648aaf084a47f48c786b70e8e481a00cc6cd0806065c02680191526189447b8535156a298c5578a7f072606f4ac89379091e2a941888639147a13644c841bd8c4a02dc4c881bd154a18e451e849509b32344b8689c0837b02dc4c8806900ce011c024806b00da486ca6394c912c206f40d88a33077e5af21c9ca93009a2a6c9d584430bb2482a00cc1970f46616439892df0a6a18d400c84d9016e21fc1618a3f0726294465c93ab14ba01345258a4508861764312920a8727125452e931f2e4623449168a448033065c29a92df151e14acac89379091e0e4c00c83e714a228fc96f863509fa229452292cb147913f6c2c8a5d25be18d4394892309f900664588019002e239c4468e1f03b122363d18019002e01aca9c87870f3a0d34c1c888d2d61239e0348019002e01b42f382a3111b4d840ee4393a6f22874ac8848f30b20cd496f8635151e0f5c0348067003601ac03698091caa0c449be827f111a0464a9c93e7079e3d6c2eb92f506364c7c1c98a791506254cc1289aa87271dec9018393130522360ec83f903bd21fe3d1819729de3862366c01d00da10e2201c197003a01b421a81970a5601a4033804d00d601b443f8a9311ee100c5318ab5155e23644b089c10d9a35ac31d872b14ee14d4bc68a7e880721fc5198a930c2a065c0348067009a012c024806b00da298c47b8ab5155e0cd438a888d12c21b342f4863b02fe01cc319937d281227b429a88d1070629fc33297232712413c86190c10596100a366ca93032e019c023804900da2a94317854114ee13b425186cd084a4fec32589cf15364eac0e585d9212e434c7d188eb1e652236531819700ce011c024806d04a2223455281930c5e08f43298540911b2a4c0cb85e90c6614d453f8639147a23449c489c090ff065c295985910fe223447388f3301228fc52e8a4b24ae2912473c87f151e0a440cb80670bd218cc26284d50f461cc4388806b2f36343a3efce690fbd22362f4888c90ff0134023887f12962236979863290ff065c033806d0a822a3c317829114a121761488a8e8a6f055c43f4197832e2a3c29b478393fe26bc1468a988a6f14dc0cb8047009a29fcbda89c109462a949798a770e361c3c247888d0c6a1bdc36588f70d920cd4557885d0e561de44f48a9b0f164fa42a493070772234446788e726860b2418d83af146514de0cb8537151e298c276806900ce0134024806b00da25844e088ff04a22364bab8aa506225e1c51987830c6a12544c8817d059223dc2fb871d2f1e2ad229bc197151e0134025804711ee27040608537317a3e1a29bc9c107be283a19ac6950d2e2aaa0cbc197052226840cb9859066a0a4452e92df11620f5c0258047124a28541f389f512460a3429b8f8a924b1cc452b87150e521a5c16492db0e461d24365892514724ec4528861b295e4ac44a788f314952496b06891b148a27a45254521934a259c4db899d133225043138ad2832f298c02688f7156a0cd41eb89c106220fec290899114ee1c741628a0f0f1a4b3c0cb84950d962a94947862f196a270a290c71b09220f5c1888991058a4b3c5074335866a148453f48e3a5be1984c048a3e8a43027451f43358a420cd44468047009a5ed425192f311c608c4a43806906a60074036843713a623dc1eb806700d6298c18883fb07ee23647a2897503ae077408594010b124f6c832935f13950cd6023804d2f6a128c37b86cb25e6223437c88f700d2195cc09809d06a6249451c8a51066a175c4a78a4b260e233c988864513e90cd67c0878514ba295c52586970f161de498393e92fd623441dc831b0e161dd4b54858104de0cd493089d0924b01a403686330bce3e02290c04d008e18d4290863525be29fa491c94f018226823c1c0c3143a27a43c148ff84a2064cbc348e39386198c4f4863291b3011c024825107c2064411d481f8a9e2df23efc019002e385a3c1c63125e6270cc06865e8d9301340258a7f156a1cdc36447578946182c0da89168e4b18e494f46a18f1a207a323cb1326c919060ee97a303c116de7bd81f503e23d622dad33909260b14bc7422da896088411681d689ff1e1c7038774892f1e3c30d8d3a88671e0cb7a44318e6235921eec7230f4a391c47143858946064c329891c860b194cba242cf8c5a10c2004cee52e9a0b3c744871b1dca0c141de873116b61c8c646852d070a189c647862d07ba0024218c65508650e1618283bd1dca32341678e892eca32549c69210801332343988b5b0e460ee41c28641191a1e945da8ecb01823ec47dc90dd0c9a002451794cf0861)))) (q (q (ReplayFast.packedGroup 6 0x2a3c96f89c330122ed24e1c7850cc2153c2ee88431cd630a44cb83e90ba24f9c7074949b02a343c4a48a8e93830f5c54747378e6e2be24dbc9672672347a2fbd4090bee124c4c149b38c762c7c58a8d5d165126be6b48673037926ae4f18add03ad2696514910c934305a4989499da1ba533a4ccc6630cca172cbda499183220b4425d498f82d2533a4c5c3cb0f9d260e67f8a8f013a33024bac8f70daa1e1c614879b0b822ce492683871cb9259e4b38cda92e31cc44ea49679a4a2586398809d0f71256e38286fd01d624824acc317101513fe0b6888c802f005c27f43dd802e0f721c2c017070924ee00b893a84c3005c1304953802e2c3a4a8c0171ebd0b4e00b82d2929f005c773494b802e3b3a414c0171051068e00b81a28023005c0084945802e50624a0c017216924ae00b91c08db3005c36c46db802e1b6a459c0171165069e00b81a6924b005c9424923802e49021dbc017076d247600b978a9217005c90b4907802e42ea47fc017254d031600b80c491d7005c8a8432b802e0caa086c0170219239e00b913c91c7005ca6f48d9802e3f9a45cc017279522c600b9070914b005ca274555802e155240cc0171031095e00b82568977005c25d43c7802e0f1a20bc017082d223600b8d8490ff005cadb4863802e2a2236bc0170dad1af600b86bc90bb005c4c5481f802e276a405c0171cc91f7e00b8e5e8f9f005c72c4789802e395a3c1c0171c9d1d0600b8e388ddf005c71a427d802e09f22afc0170abd1b3600b8e1c8d93005cb3246b7802e384231fc0171c0d18ae00b8dfc8b03005c701455b802e37fa290c0171ae913f600b892a89f7005c6fa4403802e241a1c9c0171bd10da600b855a866b005c6f242f3802e3772153c01712150a4600b8dd8840b005c6e84197802e4c9a061c0171b95020e00b8dc480db005c6e0406b802e2472015c017005501a600b808280cf005c6db404d86c60dac8d1404b80963abc784404ba2c2415a023c3cb002e0c9c3c383330e4212b439887a3008e167c47992df151e39b45358da31bd227746b889d7013a09f4b719313242e1e648ef8eab016a44f40dd8d31009203ec54287ff0fd2012c8e988c70ad61a3471296331e25012e7759633054e3dfa024c0490d1a3b22024c2f3213d011e00b83270f0e1c8454783e725be019464b93c31f0a37d43d192df13e619844379153114d00de2a4803715fa4c1c4678b0728b62b9a01bc77d0a92167c2f48047260e4fa446783bd0e6200dca2d94ef15c900de01b8af6808f167c5748731008e1e3c4398ca31621011e01b87b915ea3aa4567401d840a413a00dc1f11ef100663988710802f01a402680490032006c2eb80170cfe19cc346836913d223dc5318ab515361a5c3c58a0f003a4bcc53b80472fd62a9431694cd12ca128c8a081af1bcd011e190831d1466489c4f6401d95361e2c53f84fb08861ca43a78aa4802f175c346867f008e00743b281970bd2012c97992df0a0a1e8c3cc89ef002e28e452b8779052100760cb85d7008e17a433f868d00964bcc00e952927b601a43c287990aea2174a8c404ba5be1cc440f9859032e019c026804b009201b42a086610c6219f487c91410f05011e0cb806700da011c2a08631072618ac167867f0805011ec2c85d700960124ad7981314562a544ac8aa314a21a344d98a010f0a2a3c3ce8135051a0ff4828401b8032065c033806d0036011c03585411456030a035c0190036011c30d81970a6a0e4c0cb80190036011c29a862b19721a1cc2c885d14ba292c167804d00922a3c42e88b1147e253c221905b026a27d2023c01b0032065c02386190669011e00c8aa513d2189c27d92f314ed006e00c806900ce0134035806d0036011c55289e911ee2ad43168a9b09f656ac4b084fd032e0134025804920ea426c35b8747215513f609a8a0e89f7065c033806d0a821366c0686670c55011ec2c81970a5601a4033804b008e0124035806d09b21504ad7981314562a544ac8aa314a218fc4d98a01006e0a3409a8a2326fa4f447a8903f10c6079c3e7869089b3065c29a863107265d1c315840399726164026804700922a3c42e88b1147e29744a78a4b08863ea484d81ed226d0e4e528980913d2263a00dc01b00320da43bc81970726100c53843698ef22aba00dc01900362abc0cb8369080712b4033806d0a82604cad78a9709264c0c467931112b619145024369832e14ac033806d07261504ad78369060d0e4ec2c81970a5614d45558a7b09f627a454b401b8032065c00d83350bd2065c1c989e9060e292c96f980930350e4e0cb852b06d315242cf98590bd20da4979981314e6254451c80370f16286437789f886d34b7c2cf98590bd2238c33084fb3012297219ac52b009a29dc29a89e911ee2ad453f84fb1535006e34a8019032e01a4033806b00da12b42a084ed13d2006c3648a9b14c61e2c99c97eb119e4c4450786450642258446c8a328037019c0cb806d095a15046b785050c6a2a3c02688f730261be43c289e90e2e1a54034801b00d60a441b4879b0726297452583350f165fac9f48ddf06360ee43c4838c87272a3c1eb8e5506220e0c97a852126be0b246b991bf12890da63a38196866b17a40348067008e0124035806d116229744a78a4b11721e2cbf5857906361dd2148c067032e01b425685411ade) (ReplayFast.packedGroup 6 0x3b9212fcb4d26b21c940c882cb119d060624a93e104be060446841198a8e24a4465825f02320b1c5c38261194e1c546398ebb17bd0b1ebe189288233151c49488cb04be0f0408c425f8e4a30aa08cc92911965cac38a8ebf125e24c44238c2b04e6097c08c82cd194e0b1c17042cd83222f7c1628cd705ca09441e4970084bf215c1a0831d18e501c603986170a8e00d42f48d1700e2097c6158b1902fe329c1308b8707824f844988929108e232c2f986f11d61097e039861700e205f42f48d170a8e3afc01a8695092a4ab446888cf11a624cc12f87151ace06041888b4d05970ee49ac94b3252a2d644f99425172d06061e082dc80e301cc01a81810bd2345ca0488d10d2a0b2c5718c2b092a0b3403882dd949e2ea2166cc0f30462ea2165c5e91a2e5024469893304be3afc38a87b327c201c4138c31126b101c62f486651a2e09845638b8726962cec03880c10d1e3ee40da8f8284bf307c0decd8f1dca0984293418180e600d40c0826106223b940de41818bd2345c3328181037a0ee49ac94b305065f7485f41bd8bd2345c0c1d40911a624cc6c741818bd2345ca0488d3126619940c090c90792029a0c0c69507724d64a599295050627cc86090bf314e1c6413982dd15c630ac64e8ba8814f4d646c7407380e62f8c6558c350e2a31ec30d8eba80e730d403980351716029c36597851a22125430d93e10fb624c2053c61b11d101ce1308035806a0eec1888cde806b06f43c080a70c3a151c2128035077601cc0c185730bae1b2c0c096c702fa3b7c9b64183879a0b4430e8493116e1c8c9764073877601cc1888c98830310943c088d1119e234c38588b51266501c2bb833d12d9029e48983ba80e700d40de87810bd2097c35280731252029c67f8d09077a1eca053c073125218640de4073806a097c35381bd04e21a9401883bb05b6232c039849305962a441668621077a18645af92f9126206040c1854b014d0b361658a91037a00d41dd825f00e6491435382710d4a00c418f82db0f021a5419f83010fc2152c2a685ef0bd6124c18f83bd0c320e7449882cd014f22843e184bd09821f9c07080a686032a4424988cb0eaa188430c85f9126206040c188a1097a130423a80e10602559a19fc2cb152206f401a83bb04be01cc24988cb0d4e09c43528031063e0b6c3c086950a921f8431086190b5a17e449884110302060c45087c3097a13043f380e12acd0c063f388830f86104427886b508950b2e0de803504be01cc3c0861d135d01ce18f87810d2a33fc2a392450d4e1a942f48d09077a01cc3d98b15125e22d42b982cb0de212541ce8cf90be2329467f8d091a0e19644a6863324090b2e18f85470bd234241de87b3125e232c365922d0b42341c63594251a1a505431c8cf884bf097c1648bd9072e232c12f82cb059a1bc437281bd063e1e041b78a91151a18841de8619126224bc38588570d5a0d0419f842302ba0a5407f80fd0bf10a563e2957084bf06f412f854713060a544948618852b097c2a389830e2e124c5468a910a9a152c0de831f006a1e0434a92450fa618841de8d730f660e74497818310ae358c1a082ad02ba04743fc88390f7e1f74359835d06020a5212fc1bd063e1e0434a839704be1f821cbc1bd12520e5c30cc621077a25b21cbccff063e0ef442a425f837a0c7c3c085e9248a097c67f83bd0e2a34241cb87b318d624bc1b088571ac5097e01a869509261c5c3e986b10e2e1a5424987d30e4e06f4465831f006a1b2c3c08621077a25b42fc8989126224bc0c081830e16215ca0386ad06820cfc5488d2b0846057408e86c50ff20a1c12f87be877706f430c86a30c3e2dfc64f83bb058e3ac41dd831f04e61c643c08845108e224442b89310d5a0d042b793e08c3f186435181bd0f0227044de4619837a1e042f4861f12920f2430c8633137a09cc1e0916305063b44a59973102fa26cc5af49c184e61c5c1b749bd8c322e2c4d7c9af0cee35a230fc1bd19fe2dfc1398ccb0782187c1e485e90c66458c1418ed129665cc40be89b32159252666f8717037a2de4139836e928b185c9814035837a00d44c18cdf0c4223a41888b8a806b00d430b81bd11d22dfc489c311199523a6c1993e0806b151c0de8781092618744de87bd0ce200d20decc3511d2309475f861d246a19dc0de48e98ce630d46b48c24905b091411f80e701a11d2e24c87210e211ce62ab976b002d15ee2cb857b0b2919162ec8c8e8a2f14ec48343db928a01fc485432b825e0f6a181c8e9122502765e28303177256bc4a48bbf06062ee45de92df0cba2b3404e878506565e143cc8bb70bae4ce446793110c8a2eaa195c09d178225245df8bbd0a920c0c5dc86cb0daa0fd43c5832b176e4ce446785171736516c5d5451792922efc99c88d10e162f0431b85170ef24fa4b5483b904de3d6c5da451786062ee44a48bbf2672233c5e0869525be1974566863713820c6cbf5874b17550cae36e86d50f0a4b7c32e87390f461c8424c85350646145c7228ab9015e37e4195409d97820c0c5dc92df0cba2a3c4a48bbf177a18dc39c87a31776176491a8bb70e42126445385352f0a51a44b184e9013a0afcb9f8df906310c0e4168a8f17560c0c1f4482d92922efc4e18bbb178221245db92df2e56233c98886390cb601945de882d07e9270e27689490f46)) (q (ReplayFast.packedGroup 6 0x11bc06d808b125a225444188850fe610acae185631c9a4a741a6884c82b719ec70541279c164f8c6d380311d0a1a5c0938e9708de19d42b581a31d42221c440889310065734b488def01f24b04948859f125a3a2a093c9a30cf63a82088c08b0f7d00c634d86970062120407b81111cce056c70581691c26156c87382a1056e3a8c7268e2f024e3a5c0de88fb11fa20e4417829304f20d746d38e7f043a4f8a093ce13056e38bc0938a612062369c2b1927482b700c40888e6702b629846d3868d1d2e13fc71982a1056e37bc1718e2e82b700c4093868d1d2d049e0b684ff0ab60a8415b8ea3024e38ba088c2bd05b900c61708e0b1d2200c43458e9680630b8470581651cce3a4469f816d090600c475182bf273a100c6c080ef1aa6056c088814a82b71a642cf85c30b8a3a8474593170fee57f2018c16d01c6015434d8699055a11d40188e2f056e01a476e80ef1b02354c01f802d2956021c0ad87bf01f2052a018c2ad0062056c7198a611bde369c171c37904f10b860b28e670d2e1a541708e970906218c17981611d4643bc15b8e4d1c5e049c9e28a61043a086c6d38e7f1b020cec17f947e824f00c434b8695024e056c577889a85c303cc0b481651cce3a4402a847305c2439c0348e4d05420afc15b80431d4638bc0de803111ae222403187d701ba354c9aa8d8085c311cc0b486990d2e121423c8ea31d1606f447d889308925a0c2cf96031d4105967488d3f0d321a5c0b582bd02ca0a5c96284831d160b8470584071be223bc6f78e7f120a3fa410d8d8085c30b8474b41659d2203cc0748e0b1b020b8c0b28e9685c705ac69f86990d2e19e475089a32b92170c11b8def029639fc7f480271d1652ec51642e18d163a4216ec48101ee0a5a166c46f034509e634d8695067609e2165c6811c1506f634b8695055a11dc36741a38d321a542b5842a82cb3a44079868b1c15058e24385e682c30ac4179415b8b8a3a2c0228055024e11acb0e415581c63a44158888c82a71a3c74841278d321a5c2cf85c51d1611ac224405f82da1a6434a842b236611c47488ea301ea202a02ac0551c1605546e4815b1b4e04140b08e6702c63a5c02f81511a7e1a6434b869514c2138ca3c859f0ac6162c74596131d09015602a8df11b92054c0d78da680ab015c02f86991bde0154733816502ba055c74b8da71b9229049f18a611d42078c10d859f0b8a3604745805d89f21fb202acdef024e369c0a98dc902be3a5c07e805500a61a6c34c81bd1aa603b402e88fb0f7e022c6c0821b034501763cb8ea300be017434b86950d9d06f66f781271b4e057c74b87971d4603f402a805300be017434d86990d2e1a5404487c111fa1b3a093c05700aa014c0a88d3f0d361a640e381c31d3a354c0448127037a37240ac81011d2e1efc3f195d912e63a120ded3e304a24da2093c05700ba0d1c09381bd10621f9c16541bd8d361a54199834b03790b2e69f81c703863a746a980890152576425684b91d0a3a442c1924706990b1e0e18d5284d706bc6f741bd84f238ba0d1c0cd003e4b9a0c1c61b160906067a48fe282ff0384b34911e814f4384051c0a3040207f47ab40a39ed2081c82240738f0a2962038d387252e474201dc56928f500e67e083371f7900d60c18311006a01c42f48039007601cc30b9359014e24c4494870b108e232c05186350df21cd2051c5470bea17cc37881a308425cfc051818102fe2b8c1728ac68303060460741a38a8e17cc3718ebf30061aa20c1c5e9006a01c401c803b0a6a126403986170e42060c31a8d612aa22424b9f981903963b94731418396163b9464c817f030500ee24c87210f4e386c33188a70f4e351416b82d506d214d4390955108a6172c484973f005607440df94dc807300d40388535093201cc30b8721007209840c8803b03465ba4b9e84212aa23584bda8223047206f41e4819f03ae232420441bd8a8e3afc60f81bd0ae617646348b8e837b22d449781bc834700d403880390076098424c8535016a068c26e95511ac25ed4111823904d60f2408c426b8322076c062819f2d71068e01a80b500e200e413087210a6a24240e582c704d600e401a80710a6a1264390981900761e9c6a281910ece1dcc19783a90346206c28c82cb04750b1e01c803500e200ec3d38d4503220b1c3b383a9047e0b2e6a68db2858f01c401a803904c209aeb98811884bf3d4c60f41198a6a1ccc390948a80771e9c6a282d505ae064429a87330e4219641b48d61129e5544197814512122e04b9f4039806a01c429a873309321c8401d8271023219649ab88ed0a4a358437c80392d82032c564973f016e38c413586930b79046601a807100e6185c75f811918721c543d98931125e24a442388b5119632944a284210de25cfc05180b705c62d3208cc03500e201cc30b8ebf023232cc38a87b3126224bc4948847116a232c652894508421bc4b9f80a3016e06061728b6a823300d4038807300763afc18f83110e2a185c3d9892f0a6a1ccc39094f50e921b2c4748b8f08662e5a01dc0730c2e307c64c8bd30e2a2d5c01d40398a6a1ccc24c87210a4a358437c8ac92aa200e4484981903964732038c07100e6185c75f80350232060461593e10e2a1ecc5c383bd04c2329a0c0c03500e6185c03881190a8e3afc34a87150f66060412f82610622) (q (ReplayFast.packedGroup 6 0x10402a869b0d3205dc0b28def020200c46a9802d01c202243e087bf0ff21f8c0768d8101ce01a4150805f0faa369c233960128ea497c74540ed801e372408081f902a9017e34c869b001e37240b28def020200c46a9802d008202243e0883b1d22038402e8e8502b63a5c241805500f20a843ea805f08ea3a8a018c0310386369a018c1cb1d3a003c6e481651bde0404748804100aa1a6c34c802f03da158c08e82950ff202140458d81035a03b401880cc8433003c6e4804100aa1a6c080802f0d320a540458d81023a1fe444980850d2e498ca3981e31d425da4b0f81ef89da113474541ed80ba3a140ad8e972e660174742815b1d2e072c74e848310fe059434b81ed206252242e09511289107b674881ad8cd63a820b2c1b51d221a0c74e415b8d123a420aac0dd00ba3a140078dc90082015434d86990f82038c40384ed09e604e4745859f0e01038e34d869926a1036e34c86970b52112202ec6990d2a017406d8e9708de0b342148da702b6036c74b86950d320174237842b0ace3a741668da7001e372434b81bb1bde04040e38e0b00c605540718e8a82ab569ca4f816481c7038c02e80db1d2e1a6434a846f085212b4093c47b2cb9038e02e80db1d2e0b346d386990d2a11bc21484ad0856159c74e81c71c16018c0078dc9037637bc080869709da09247458a110a12360475085a72899036e02e86990d2a038c6d381551d22121c06d8e0b02ee03d40938429085612b42b1856f0bce3a740da81ac824f0554748848701b6382c0bb80f500d20a840718da708e211940938ea31d1620ec4a095e5105e399c13c8e2e81b7055474880db00c7003c0318dc881b7055474880db037b004473340db81c6369c02e800f1b921a6434a80db1d3a15bc215897d28e2498c2388e8b06c6167c751926d1c99036e06d8d5301be055474880e31b4e00cc0de40db81c6369c0aa8e91090e00cc26b950901b606f60de847103d906f60de82ad03db1d1c75140db8e6634fc06d8d810e8a141c3a941bd801e37240208fe082ab038c6d3805d0d321a5423691b3085215bc25b8e9d1aa6072c3478e0a81c7017434c869501c63a8c238842902aa399c008815a82ab1a6434a805d01c63a8c238842902e6003c6e48697055a0554748848701ee223487382b71c9a38bca3586cf0223235c42040e382e6044407141a3837637ba088c6950d32017408881550851056e7488155896e12d46a981d11d3904460b9846d01c7156c748406383ca07b40f88def1b0259d4750405f801e372434d869702e6207c15a8e673096393202ec05d08e23a8c23687471d21017602e8e0b110e20140078dc900be3a5c0d181bd1b4e05cc03180e302aa04447488e4d1bde00442e38e6680c7003c6e4804100aa220401980630542017c74b81bd1b4e05cc442888d1d22056c6c08edd09163a8caaf82ab0431056e02f8e97037a369c0b9888b0fce221c449803303de3a2c0ad80ef14de354a0f7c6990d2e0b1a0dec05d1c16017c74b8885104607bc0de42c789e6111a10cce2f055e39320f7c05d1c162204401888f106a003c6e4805500b2037c0718d531d2200445428c9b1cce0ccc74e827909ae36fc71741bdb0be068e0078dc903ca07b40f78def1b02375473f405f80ba382c4408803001e372402f8da701f615acb4841658b522c9a088c0df036e354a02fc033110e0174705805f1bde017470581bb01cb1a0474e405f900a003c6e480410d361a644c38101147616a43df8ea11d16021404580891b02354c28c80e501a10176443803300be044474b856b00ba369a088c0f302223a440bb888f107e049c44388930066003c6e486990d2e056c74595e9088e3a8427684f3006250bc6c0415b9102223c0078dc90082015434b869508fa3974150806301ba36049ce8aef1d4504460bb888f107e049c02f8563110e224c444800f1b921a5c34a80f5090e01a481882a10b3e1b3c5938ea31d16250415a8110824f003c6e4869708de11b423884651d2e3a447518e8b02ee03d4268894102235794082ce4d1cce51ac717405f9102200c0078dc900be51ec6d3405f910e00cc02ec00f1b92010434d8699038606bc6a98def007f022408087be8063003c6e480410d361a6410c82231bde36040808110801f049c0ad8ea1001e369c08280311d1651e474b8669038e3a72018c127001e369c9f1821b1b0229842cf81e302b63a846f88def00623a1434c846500ba0364163400f824e37c46f7816900623a14019869b0d3203f40b281e30436360401f808b0f7e1f0444387f1059a3a5c02f8563001e40c40b1847d1d22589c745400f80623a1434c8033024e37c46f780fd02ca086c6c0803f0d36022c3df8887059a3a5c007889d0d2e167c2e28b271d1505960938df11bde03f40188e8500aa1a5ca18859f02ca22545938e8b0b8a3a5c2b59493059905960938df11bde03f40188e8500661a6c34c8885059a3a5c2e2805f1d1615bc0228e9d0f8202240e58d5282b7049c0b480311d0a1a5c10f952327c650c44d18e8b1b4e167c74b8469125a56cc0d1412780623a14019869b0d32382c09381e302ca369c0ad8ea1046a08ac6c08def007e036c04580fd0f7e2084c2f4165824e078c70580311d0a34fc34c86970d2a0414530859f02b63a842e18235046e08ac2e485cb1d2e360473f8def1d16) (ReplayFast.packedGroup 6 0x9449da810f0762007c0828407010a16e4079835d1fae0e44066813b0139056e1ff80391be2101412893b5021e0ec4012840701ca041404285b91faa3ff41c8809d07be2b5c19b82811fdd04ee1ae82ff1e8d041620383ff010a10142dc803904a20ffc6f88405276a043c1d89431080e03940b4810520461e842ad86892041041607983ff0b861b6c3dd830b26b1021601c8251276a009494a4039880e0ffc082815b080a04ec15781a3007221a48074039820a0ac41798177111a218c241847d08c605947fd8fd3010a3ef401c8fc71f921a9c20686d311fa20bc442827b08520b7c25a8ef903963f3a042c0f306be3fc4804900b0d4e19dc369901311f606b499f88111fae588435d8f47010a27ea0d6c683036a40420d1c40707fe04140ad85d70d1205943d082550ab50596806835f1f95056ebfe82b1080a101c1ff90071f8a36ac0ab82af01da3fcc154837f10d623840ad90230f421a2433f86732042409481384890ab5056e17988630906118c8148b8d0da5054e2028407109904ee802901706be3f0a082d42b020a40041b18fc4820b0d7c1ae8fbe819f3e9c06740eda2b61402072d3e32c2a4ed2071cafb16522b1c4a18ae281b7195c3d1807320f1033e8c58fa721220d8c8d0408786be0dea031cc0d2a6501860ec834903b9017eab781d680bb0474949985e80ab2b04a50403f8f2a257a01dc481086900b6020802d0d361a6401f4031890e40c2007c03101b6369c0308e9701ca038c0318e0b00ba3a742b4800f1aa606c410c8dee801f018474b80db1b4e017474e85690062038c0318e0b01ea03b4072800f1b9203ec02f804100aa1a6c34c869700760a543fc8085010e224c6c0897703de033a02ec03100ba3a1424080e300c6382c26780f50a8213b40308e9701ca003c6e480db1b4e03ec02f80410d361a6434b81cb1aa60414745844d112a1f0404481b51bdd04160188509020a3a82076c1e301c71a6434d800f1b92036c6d380fb00be01040308e9701ca1fec40387c100ba3a14018869701c613b41248e8b082614242858ea11b0204140458d531bde134c6dd81bf2195038e34c869b001e372406d8da701f6017c02087c126b6018474b805d1d0a00c4240903b1aa600ec0438e9d1b02133cb2c406181b600c409d80e300c23604076805d1d0a518c7d6413b81c601846c0813b1d1603b46a9805d1d0a00c40078dc900aa5754b20931d099e37bc1118e9d0b0e3a82071c03100c2360409d8e8b01da354c0078dc901b6369c07d805f00821a6c34c869709da143c75085af089a225444e87c1101e02244868def03c64822030c13b1d1603b46a9800f1b92036c6d380fb00be00c402e8e8500821a6c34c869701b2021c3e387c1107e22540ad84ed01c611340a9844700c604d475180611c160a4c0bb80f51f6e39320adc6990d36003c6e480db1b4e03ec02f804101da354c04387c1100e1fc43df813b1d1600c402a815b02ca2434abb8d4b088225ec1448e4d055e38bc15481bc82cb00c40078dc900be036c6d380fb01da354c02086990d36021c3e187e700c6382c96995d482b71a6434d800f1b92036c6d380fb00be01040768d53010e1f0444a80d902763a2c018805d1d0a038c0a980631d46382c36f86c8827703b46a9800f1b92036c6d380fb00be00c402e8e8500821a6c34c84132ba23a8408295eb0b3e04ec6c08087040e4cca09dc15b00ba3a1420980ed1aa600c4ae88ea1020a57ac2cf96611d3a003c6e480eb2d2612b409d81e303fa39ec6f7415b81da354c018805d1d0a104cae88ea1020a34fc06b80d92d2636042618155ab1e2a7209dc0db1b4e003c6e4890d100e19bc9398e0b2c0259046f74105801e372406d8da701f6017c018804109da142c6c080d9010e081c07140ed801e372406d8da701f6017474280310902015426980f101da158c81d84ed2d1202b408e81050ff23a8c449813b02a71a6434b846b088d04ee0278e8a81db00c402e80ed1d090416018805d1d0a58dc16d80f101b6369c0078dc91a7e0bb4717810510661ffc542833b1cce05e442e410581b6369c34d8695297e52f47268dbd1ccd036e02e8e850062120406d858b020a35e46a9410580ba3a1406d858b02e600c4240800f1b92015434a8153002203dc2ad888d21ce0adc0828e671d463934717883b107e11ac1b1882f101a3a2cacb96950666167c09880f90275054e0a98839020b036c0b9805d1d0a00c4240800f1b921a5c00880f7111a439c15b810482a7054c06d805f001e372402080550d2e1a5447d87c901be382c43186cf1d45054e06d817300620a8444640db80620174742800f1b923a5c07281531aa6055474e958b1d1611a406d81c7113a382c40789870345054e0a980e500620174742800f1b9236ec0e181b71d16382c6f784690fd6036a0aac68102aa382a0a9c05d1d0a163c74e82cb02a6354c0aac26b01ca017c018800f1b92010434d8699020202243e088070ff6078c0fe81f91d4259a46c0415380ba3a142c78e9d0d02070c70540e58b3e00c402e8e85001e05546e4405f80620174742802f005a369c6a981c31c16017c74b81530b1e03920aac5a70b523a842648e8a82a701747428031005a354c076c4d32e75017e078848102e6162c6be8068806300c40a98e0a80630174742815b1d2e120c748800f1b92))))) (q (q (q (ReplayFast.packedGroup 6 0x96c34390f31ef2449c88e8f1100960364a6b410f8d06282a082c08301ca03e400781d91c660f3c1fb8317062a02f4188820512b200e472e85e3090616ec94792e511ee496c96680ff19fa60ac0cd860b019a043a07fc0cf18d627dc3479033142e321a07cc3f701ca003c18b8315017a020c5308173148e08144ac80391cba118c2f1928f25ca23dc0dc81cf2b22184492d8cfd20de033c6358a1b019e27dca42868f1e7a0a6486c40e5801e1eb405ec31700ce1b7405e885b25ca0e2c1fd840101ca543c1d783b30ece1dcc089890b1b5e066401540e5862e019c36e8919017a0c5c03386dd07160e0c1fd840101060c4400780e501fe041404880b92896007c0a5823b115e1ed407c8901021f1bdc33341058dba216c97286f91a8a1c84a9981050f2a120c6d984e1037e08ec45786670f69041608280c481cb019c36e885b25ca0e2c1c186f902622b040138025003e041c94a89f3021e3514068846101c9043e0628633087601ac24684610ca603e207fc401001e078418b80670dba02f442d92e507160e0c1fd840101061be4188800f01fe351439084e5090604168348eb881ff18cc07181d70c065dac9518193019a1ed43218a0b0cee3b1a05ec31700ce1b741c5838307f6100404186f9062a0c44007888d0a721d1439f88eb08f603146a48deb017a246407280e303ae506c90e93590b4651dc59140e5818a06ec530823b115e199c15d85a3164502f648c863303520674bf440838df20c541888317001e0b4c36d80830802019c1c586dd121658f442180bd0e8a1cfc475847b1bd64924501929d01c7075c9fd81e0817b0c5c18a86db01060e2c485876700ce1b741fd840106220b4c007885b075e4d648324083862a0c5c36d800f0f421d1c04180bd081207047c040bd81060c5418b86db0f421d0c405873d0d960b4c37c8311001e02f40728e79028624840f580e281cb003c041840906220c5c16980bd062a1b6cb2287a12efe1d0c3a3880b0e7a1da41c486f901ca3524a7880f98c862d9a072c659124203940bd81d31f0103963258659028223644cc40bd801e5044041c317062a1b6c3d08747001e3ae418a83170db659143d0977f10161da473a831105a60e2437c80bd155a2444a9080e5075a067445d826d010653ca072c317062a1b6c3d0880b1cea02f45569521046e24443a186f90e7a294c1fb87470ed239ac1da94b30e1e0b5c4cc802b083e4ebc3b540bd862a0c5c36d87a10e861be439e8a5310160544b22977f0dba1d1c3b48e6b06220b4c1c4859f001e55442e5817b017a116c7698023005222ec16c9731075a199414885e903a23bb475a80e51cc2289c4e7846d144e3884024868f020207e429b8f7281cb388476c80492f6e04f4a2f80891ddd02f6aa886590a2612841f988bb05aa0b5c092802a810b346498f87b312524dfc65d8d0b2ee62faa007c407062a056c1ff8a8f06220214007840504aa094412b820500721e8442d8483075e02f49668c870c8632c205ec0bd07820ef45a740bd864a2fba026c9590f41003e1ff840701e6094400793e3038e05bc202804d019e2134072404d817a0c5402640bd817a03cc007816f01cb439c92d9295004a273409840bd880a101c05e884d009b003c12893e302de101c1ff804c817b1014203815b0701013634191790073156c44687a0801f0944203815b001e101c01c840507fe543c1d782d700561c3c12a8257040a1e849478dae80730ffc202832f032a0ec2007c3ff151e013420383ff001e10148cd8311010a4d62007c105009a00e4202840707fe02f407280ff06425efc68d8873268e043c0078287055e496c0768ae325f630e44a89644801f03cc265917f02d237c4a1893b506ca43142cf801f01f203347c7800f2372218c2e185c5237a08043638b2a801f003c08d856d2765046e93a88c722be118c15b8068821f3a0c007815d005e4c5492d84cb22fe05a46f89431276a26d4021836505164314aff87bb003e03e43bb97690b86548c9a18f8f237246d42b2808b081e0a5207fc0ff262a496c97f83f481ff03cc60780ed056e0abc265917f02d250c414683f50db61b643d040bd80720ffc05e808506722a3c60740bd810a00e419c815d009a0ffc07f93b5004a03e494a811b100221b40ae837f017a0a841528281229903fe04283ff01fe496c98a827081ff041401c804d07fe03fc1b18a5f100221b405e914d080a101c188917081ff0c8419c815d1b9e41b4152836506fe219c9ad8d590236048c6eb904501fe4c340da875f0ae24242082c105010a0e6c04e4105809a101420383ff01ca041407682b7055e132ca7b93b4810b101c4ef886327cd013620283ff009a37c49da810f07620212026c13b07fe10140a9808501e660f44bf8315080e03cc1ff825504ae1e8436d8e5d111a41ec37b86770cce45f4026907e82a74a5492d950f262a190a072c405080e0ffc07281530995056e3b4876710c61e6a09dc35d06be00e4202840707fe04ec19983390676056c83382af0995056e20293b5004a4a54a29914a8277101c1ff8085078a04141ef8a8f15c504165478ba8810b0ffc0428a8f2f9902161ff809d07be2a3c57d4039880a101c1ff80391be202142dc810504a24ed4072810f076204ec7ea8ffd02b60e4415b8fef013a0cdc1ef8ad682770ffc01c8df1080a) (ReplayFast.packedGroup 6 0xfdc0ea80290dea1bec3898743050a10f494787a11fea603c309816d0c6a08ec05d80d10046008422c929b0d8604dc4568c310f6624c4454804b22f204fc63580850dd61a8c6da8bfe809741bc7fa804a805300bc0078315017a009c0dc808703aa0fdc1e483b90c66064c0f18151009a185404183110df253d414e839f0052094c11f823b01b218d432985ff0176566cac78c3f20de22ec3938285026e4c7c61887b3126222a409f804b86fa1a3c6af90fd07ca012c2979298827f45e46358e9b18e504de83780c71fbe4afc099882727a6037c7954133a20243cc7f18b831cfa415a063d4e923e500a6a7a81b9010e0fdc00780bd005e009c1e483b90c66064c30a808306221be4099816d027e1e8473a86cb0e7a603c6a48ebd0c6a3b645b380c7263e30c43d98931125e1c2c9888028818f0d84a308c7c8053357c351915925ba34ca013c07f009a020c0078317062a02f418886f9012a031c3d0876902f610dcae98023004e00a445d82d92e62053a026c317062a02f40c48137012a01320c4c74717ba00e209bc1b9005e003c18a80bd03a6021c04181bb0c6604b41f987410cce13b4a59929b071e17a40e88a610df204243a18959031a05440b98eed00923b6471081010fea07940c488151026202441181371b360d8c7b941e59c42012451381bd83ca1a247bf410997ba216c0988109076906e61e78315017a0c4410781b90f4204ac4ac41b9862a02f4188820f0f0e05cc4ac879a836f1e1c1ed41ad879a26420d4c76704d1068e3d28738823710b408d410f8746043a0c6c51d1ae106060f285c682cb00a439b4153801e26820a1c70d12b5050600794ec827b003c989413b84fa0982096c00f0811049631c874e82471964a6c411baa66127a089c6db1425043e1d6892281f71c0c2584087817a003c20483e1005e0c5c18a80830622021c11b823901f6194c0828633012a1e84405812d02f5041637c80650e4214d46a2849910de5ed45ba845c81f7021c01780830cbe18bc18b80bd01f65f3c91940fb817a003c2048087046e0f841eb80830622041483280fb24b6043c6358c8917662d6462988ab18e5043e087868f233a460c1b19084821f43fc82a836321e1041600780bd08120f8413840fb93e6039647b932f2529021e05e800f08120f8404382711cc5021e04180bd001e0c5c18a802f0622033c043840907c21be43a3888d090e1d1439f950909fe5f3c0a884b11a921c4414284cf2ffa411c3178b9326b244648ed91c322ca06342944087862e0c5404a800f08121ccca00985500d205cc04387470a6a4a3cc078632810f50041f083111e3208b404380b8819f48cc75c404d825a013205cc06527a9021e39986f906220c5c04389f30172133405797851ac2365c16c40b98e660c443b084a4805f003c18b8315017a020c18880e5012a00bc20480cf0c8202e472481db1dee03ec1f097b1046229545c9935923b21a1c88c40fb817a003c01780e5019e0c5c18a80950c8202e4188917101f503fe4278af081f7003c18b8315017a020c01780e5019e025432080b903b610241f98ef71c92269c1d6945d04520c4404386f904da1adc54e80fb138e52a207dc1db033a34bc49d89a5206e5d644278bfe81730c5c18a8095062205ccb5c80b91fa1033e05e802f062e0c5407280950df20c443c3820f02e625649478db88127024c34386832225024e88b868f239d00be07280bd01060c4418b802f012605b405c8fd10295024e04983170622020c017808713e602f400783f7286a0c540728095019e286c07d944b01fd03ee50d80fb24d254cc07fc23b15e103ee50d84d306b224dc07c95330476199c3238aea81f31c841e783c90df21cccbc2876d1d56279a049c317062200bc05e800f07ee50d41e783c901f20c5407280950df2024c05c816d01f61ccc93497850e961e447558ed70ee903eea99823b115e2f5c58d40b98e420c541028039014b120cb6181a4812b178c2f2806881271be405c8093012a22ec947861119fa1e142f28e86810f4a5492d802100ca02e2017c0f907ee03940078317017a020c0ec8e33020a01fc2f2802f055e4a5492d97fd00521abc47b80650daa10f422c808719fa064ca149377161a1d140874087a02a076408980a5010e03fc40e910b21d64b4483040879e5a3c1c78f8f2901f60cec04340ffa2ba618407f91b1042a45d207fc825112e1b4423891a7042a45b2052cfcf1fd63bf47fb902b2072010406f8528805f039408285e501f202f4007808303b238cc80a817d079e0f241fb83b9062e0c444f9802f019e0e7c089811b0326048cb7480d918d64b3407f852b0e8e457409288ad12da24c4450813d014a0504977813b202105069ae9147225e21444d8413d9e4612fc5f3413b814a618497788252362469c8bd847110c904968d0912322d23cb44c0902482372b945658abb15da37dc98c411383c64ddc6b6402f81ca04142f2808301f2003c0ec8e3307920fdc18b802f2dd2048c08d864326ee044a091d7d70326197a08dc721017a020c58d89a729f65ca43a3928e8227078c4d3866d1d8d00be4f980e5020a179403f80f9017a003c04181d91c660f241fb831719fa064c0cd80cd161a190c017932108ba043c28493a081b31794b99402f801e06040178cfd202a1be4188810f0e8e43742518a9d05b2)) (q (ReplayFast.packedGroup 6 0x1e620c1c5210f0e0c9cb8f839282ff0c9c97187870f4e0ed4a59870f00d61dd20bdc06b0215050e193928124c2050c1738e7682870c9c0a187312502030c042817b0632241c39181a482f7050c398832702f64a040bf92890f0e1edc3f7875b0a86011c0429261055e27cc42f8dd507ce0f5c0be86c104de0dcc3d3807b0626078430a93fb0a9e0f8c084879915721b2c2478037031a06e40c1818919c906e60c48bcc831b31845d68b5118ba385434b872b058a5ada0c1c87709ee4c2c0c186e511e21d4410688e50d55062609a804883070b1443b417f875a2a3a0bdc32724c20b9c1da4143864e49840a186c103ad050e19392612e3e0b9c944413f81d600e209bc505013d02160428133870e04ac6a34125b0e6339a042c0850f0e03dc485410f89f61dd2084c65f2a4a2a3a042c327010a004494040f18e1e0b5c16a8554810b021409780f102e6002c0b18c49020b4b7c1f840f182e6121c944950f05ae252c9ca4085890e0c9c0c88105010a03c412781d6820b05cc09786ef0bcd030e15e8a24810b241c9404037961604140618b05010a060c3c292df0aea1e646148b070c6a0b043658b090d2a1de40388afd0926042458193e9260600dc3c583b911a22b64bf5870b025e0c6cb54826f24c1042696f91ab01b501c63d187850aea265c61481090c6256bc0384109a5be198439087310f0a0c8c61484e9036d04160618b05010a178c2ee85e516162c0c96f8637160e19843bc81050a7614d44058037292a241c56c410581862c1404285dd160618dc37c85e50bc61e1447181411162041457e872112c63912082c0c3160a021425693e9077244845348c970af215f471540c39616343c5858a8f020a02142a89391010a0424082860901860e844874109a5be2c2a082c62d010b04140428b052e9a2c2a042cb0102122c0c2ec808515fa18dc5544109820a56bc5854105810a2bf45808aff16162c1c424938d160a5d9458140859616021424e81090e420064317819d052102160428b0b020a2c040848b0b160a185cb9588d312661cc40238ad927c204ec55f408596060424087808515fd043e3d384990e6635144ea82c3157e2c2c0238ad92242370c58341099a1e2c2a082d5af15fd03fe27a84f11f31028e05182090416080c7a640f983220772072c1bb0332252c06240d9ad7216343cf40cfada2392c7a181f1051d029639080a4818f1c8427240198f46006205ec72305f902ee072925a81731d243918d50810f4a3c309408589da167c33092df010e2c6c58f8085165623dc21f8b250bb202f40d040878b3e13b433092df0c7a021c2a480bb0c3602e4bf28b2b119e23dc988843f0b6202f63c78af08177175c04387850b3e13b433092df017230a459540b98c361ca4221878b0249021e2cf84ed0cc24b7c59240858f16110c58d8b1f0bb20684592406b8bfa01aa041cf051e7616a479b404d960a317409a8ce08097188cb26403981a61ccc490402f883e00aa014c02923e219cc8f640298d1219dc8fb40238aba107a005c961001e0c5c37c80bd010600bc01184ad0072012c4d383f30e6a04b406981d50382074c317802903d634bc8928f9f204e002c797404b8072008c39081b9005e020c00780bd06221be404383f703aa07040e9862f00961e844ac873d02f6013432f8d490481013605c82350209012e188800f004606e404383f7005e0704317863103aa020c18b804b093203e4b9f404b8cbe4b0a01cc1b900720f240434039862a020c0118065053a06e4017800f062e02f437c89a70e6a00e402583f7009a02140698e63019e4f1405d862f0c9102ee7c6828f109e0ce45ff4085819e4f143178b9301fd013602583f700720c5c0118083001e0c5405e89a7037200bc067809502e606ec4ac8108809702f41e4812c80731be40118083062a02f44d3873500ca00bc3a388eb099e131429e8189251e1e840138a9d08be05b416a82d7103600ac0878117038204b2011c1b9005e020c0078317062a02f418886f9009a008c3a3876100724a3c3d0815121ba02540b680d909da500431992cd153a603cbfe8143005227cc02583f711320fca025d0471df604b40e0975f115e5a14099804b1de6209c8ee8f65265a3cc2025d2bf22ae4692011c04d037200bc30a8083001e0c5c18a80bd06221be4011820512b2118c94792e50f42216c6d780951cba120c31988f7053a0a14013826d0b02184c04283b907920fdc0ea804b301e02ec98f8c310f6623046af86a3126224bc45088b5018e5c5c9118d3c818f34ccbea8d128177078c7fa80c7257e02ec11a8eed1f1204dca53868f1fb504de4138b91287902ee7fa9015026d012e18a8311050a003c18b8029029a405405d804a810b06e405e812d010e0ed41f940278ece1e6a011c04d005e020c0078315062201fc0138633004602141fb83f3033a52cc0eb87412536512cb6f85ff0cce27cc99497b4810b0c440dc92cd010a003c18b80bd005e009c09681c103aa008c014815100fe020c37c843d01772d9c9e288af180607fc069851d124214643478743274a3c4489390e902fe14a488d4085801e0c5405e8311004600a402681b9050a012e5718b830d1e40848b3919e80530f5c09683c90c85008e0078317062a02f401780270c66054403f804d03721854041831103c6021c0c983b90792) (q (ReplayFast.packedGroup 6 0x24ac330426d8b6e29f2135c5390a2d09a61e5874084bb064c03041078f4a5c9408383490306181c0ec4257884a50f2129c8a331aa1502124c64519210906120824923c215a480e42498ad6159c8124241861e47d211ac32f005508a647182d884330894a1f421583d607fc0f181a1a7c6017a08ac78f0341041e0ee81e1022a041a107c98d16b9081624a93e1126224a4c1f8a4e84070da440d802b0c7e5e8208cc7210e6613a408c420186861da20fec19d265507c68438ce683df14cc45786890a1e300a0f6c64b288d07965ab83eb1b3e5fcc89241b982da36ca0aac6651a2e47e207fc9e501fe3e6c27c91e4827339ac42182c12355040e3e79767033a17fc27e408d82aa0e3c046800b151e4b241eb83e911e6040c30d813903da315c669878f0a920c84a2241398e9a1cb4a01849518be338c95783210f1e15243d4924e8207055496f800b071e2a3c1f4865511e60f5c964808d059231746708cd119d20c8470487150ef221d498288f50b2212cc0328cea811b002c3d887ab02aa0e3c04686e70e5a07c40f288cf151e0fa4c0981ed18ae15249cd408d811a1f440818155059204e434a8cef262a0f5cb4c4139811a4c343e881030f621ebc0aa82c9071e04e419083d90372503c01b88f330265a6466a92b119c906e671181ee811b040c3d887ab0f5e0554164838f11aa07c40dc808d027106e61c7869503fa2a3c0dc8ce883fb1bb43ac9301260617cc01b863511e64e6467241f1871e1ba439681e526024c0c01b81ed91e6604c66741e5951e4b7c96483e90caa3342046c321077a1cc43d182c9071e1bcc24781f10ebe07b41b9808d03ca07bc39197fd0e2102362a1808d092a1e1c9648cd50daa009c93341f18f1e4b7c54783e911e6604c32a8ccf092a33820f6c38f03da0a1c0f78495259227cc66a41ef951e27cc1f4981519d507b61ec832105925aaa0f2cc93039f2a3c0dcd81507d1040e1de87ab02aa0b241c786970e5604e4190828d0f1a06e447c875f09ee1a84b5682ad020506e61ec984882731ec43d78a8f25be4b241f486550cb6315c62e92b118b5040e1c7810303c6343a081c3d90642040c1b8886125424ad2081c1570b56040c1bf9575027105560aa800b18c63824986893503721cbc4f997fd19e2363c30d94651aca33b20aac00b071e0ee41df8ee516f21e1c391815519e627cc61494f5002221320aac00b071e3b943c38c6302aa1b2c51b96ac8373346c679415587b20b2443b411180162d42070c1932bf102fec098cbe814f4d04361408f806a33c2031d4f929b64a3a02dc78b1dd101660e281cd0b2d015e07396411d89007634f80a7003a3dc2006c05901c200340dc944b05f2023c06b80d100ae4b8202cc00d0372038404780d701a2015cbc2400d801a43ec07080572292016c02c8e2705621cfc03182db05e20bd405b8df921da446405f86d311fa20bc13d827703da096c471829b08f623da05fc6a7266a44c2031c7450e7e3104bfe8dd2801b038402b914900b6016406b8e2703de43b43a2873f1882003489280632c6e44c435386d311fa20bcacb81cf07f65b6a031c06300ae452471380e103de43b412e805b00b20b6c17582f511c644640f68275106e235c36886af0a06614a031c0572292038471387450e7e31040f790ed00b6016423d853d0902614cb6f91310da20b6c0aa88fc801b038471380631f06003402b81ef21da0a1c8a480d705fe079423d848130a61b1c89886a717d100360318f83022202fc14380e100ae4524713800d227207c41758a750a0507c602b914901c2389c3a2873f188207bc876963722621a9c07241ef85e2131c7da8a9c8223038471387450e7e044426993350ea5044602b914901c2389c39f87451882016c02c9131022243b4178943904c6374a088c6a71aaa044436941e586ba079488682bd00d1018e03180e12a66141c04794811c4e37e45034155905e59e2031c0e11c4e1bd4382806281c33c6c070913f13e2035c0aa809b0a0e03420aacf1b01c244fc4f88e2703de14d40aa41ef9e36038489f89f11c4e284454e81ef2ffa43ea0f7c05722923c6c070913f13e2389c54e958f09da44e402d805930a61b4447d88932b76111c898840b2a51015e3a38056839f43b488683371492073c88c41e586d60d74831816b2219015e15f80d700ae002c18c4057a27e038478d82eb227e038478d8e27037207bc17a82f105b654cc1888d45135a07c4886911921da0cdc0dc913f01c23c6c06b956f00ae0164405837f03ca219c831859126b6297c8a281d11fd907c63cb8eb883df54cc6a2944a83db0cf419b8fed02e244320f2d11900ae035c11997ed02d6059c89290bd127a48047f641b99f6644fc06e8f82831b0f4c1e7831883071e1c1a18774820f041c1a6417b8efe26ba0a1c0cb116503960058c5e81b74b7c54785dd0f0a196c06d832b143d011e0a1812f0286002c0238327018602143d380e5076a52cc37e870f05ae5e6c42d80ef05ce0d446fd817b03b903960a1800b064e06440c1818d07e24a24a8782e706a21e5c072418d83060644005808510b60fc49444189a4261a3c8a241838322050c0058047033a041c04287870f4e1cc43db8a8f2cde1fbc1d68561083a1c4420d89d30211011e19387870f4e36643ba8335072615640c1804725be56bc04f89d71176) (ReplayFast.packedGroup 6 0x17c7cb81f3237901e68888f770416446203ac54927ad017e0fb977480bb190431780e280a7554493f84e480a306fcb9e8632808b5dfc9e080b88087135409f40078c625c82002c06508bd000e00180e93079000e001966f2ade085400290931e5e434489291bd01be02240808d9b1042208c4089273030a0efcab440058f76190a001d3e31352017a000c001000603a406880212529000e00080070006086ca174003808643ec001800700024c74481804321f6001c02282a92325000e02180012a663c940229193000e014402981e3044e08cc860918d000a092c1c7882324e6216425682e1293a284494b919514da4642000c0430006001c000816521f50006021800300ba463416f90c1000207a4002807530260b8203ac93f07b2251a02ec0030086001c11980452326146c00087b707e5000e003807900060abcc09805d0002000c06480cd0196001c10d804505c247ac892850b23e2051c03a868b23ed051e22a84570c7e0d52066c007008a0acc9e0829705c211448f5405d80060324003805d05664f049c2829680bb000c003821b03c6000416f8053008a017417091eb21a23acc8d1916b224a146c285851523e203348de82b5066e3cbc6fc896b077e2722066c1d30d09017600082e1209a27aa001c001008a03348f5821905be435400195ff05c1000e022800727c640bc001805100a650c489c81e9000a25544ab805d128e0e441ca878f0dc1033600380cd29d649b49e287a0819b14542858007273e171406680250d7e544c3d040cd8a2a142c9cf8007028e01f414e40018002001c0d08079043e0fe49414079846601e40668021003e0a7c756814e80f301e403b929b004a0a1a10fc1a1008601148c9850b01d2010c8ca90fb000e08cc0229193019a007c275825883430e3c16f8007008605940d0918d2182001487d41a185be60c494a400580a2014c0f4800482cb039c10d8164800b4a2c978824a80030b7c02180452966000428585112326472c00288530761001602280432326001c119956f27c60abc79c902f000a45ba000c00703424a0c00041a1800e000412880e702cb58c49da400185be52cc3d3838f000e0004029804303420ec41d982150ece0cbc38282d7129e00ac5308e291b66059403e829b200643048be9185067209d20d0c0070466068210cc21f04310b7e4d480068553171412c919484330b7c3d285e9000e0004029804314c208640f182271032515c15487651c520b8481390d1231a0abc8268e9885c328344df83d914610b7e0038233043e086212cc68b2331087e00389a9247108669608d87122d023e0478cec81430284bda42178ece36943b441df8f9a14c20c4c2a30f41044e2c2818881e7412400a40b995e60a7200acd351729004e00881410026177c153401384a21e5c00986f50171004e3ca80f30c56120c2f186f904b20b7c10c85d7034a21bcb3d8ccb0226077c30a81cd0396005413783450eea150c678801319bd077e3cb8193043222f40798177057a397497280f13056183c3b9821f044617b42f481df05e2498400493b9239e472486390891f2a037410b41139726197c3198f35039206c405681131059096639080f30c560694241825885bf08645474259a7fa5b0a10cc2df07fa05dc079825905c20fac1fe80f304324b7a170d69f1aa10b7e1fe817726d10b763c381b70f36121c483421396ae46f2089c21d042605a4127880b10b60ecc10f81130f762d5c8c3411382d2202c16e81130f0e06dc3cd85df0c55044e9b48b5b061a044a16ec7bb0df216943c38ee485b3002c687425b912a096c3e042d596ee0f0460e42d3a16229347b342b1a49a0ac2166c0e70b9d06264e38188807700ec26788290c650b2e3168f4080e3036c2ee807085930674a02417f93160f2c0bf42c7864e507215fc6250c36259a09cc13914110aee0eb84d703b504de0ce863282631cc43d190dd01ee1504be787b925be020423d83e71d2604c42ff86330cc23b6c0a391d0826303dc2a08081063226ec3d180f70a82020474987310f720f9c96f90dd06a60c6423d97cf028e0a541e6813102064dcc3308137083a174215cc00f0b6504c64dd82610a0a040c2a090dd0cc211ec8e88130856b0b7c3f242b196720c62155c6d90f350aa632895b0854b4dc4bf8936e85334b5c42d42958796011a149c71f0b690a2e18192b2840f002c64541c5a5be2e4a078c0f301e106be9bd8c1081e303c4547828b206200c400781af2e6e03c41038293038a2984122429388fa122c37b41c5838a0a2c818848b0062003c0e397370cbe4a3c972963a840f0714145800f038e291c0e181af2e6e088c818847d091600c426f8ccb040e21ec147cb931e69071614590310916003c0e180311672071442d82b9017a0c62146d17717e10a2e0b7858d0bc61b5a133c7cf001103c60e2800b051603c40978b392d420c6210bc4f30fe903c6145816f00165cdc10b8221044a291c133974f13e60a340408b39057a163409483eb01e21af428640f1a64203c40ad83b4851b002c18c826790c605bc0e188e3061a0a3405e85e304cd0a36243885a8517002cb9b822525bd081ebd9860d190640c200dc20700350a263d38191037208f2143c233028d09f60b9888c84f71b7c3ef427990164da43d042778f3a25043cc427581fa1f2cb8242718ba2)))) (q (q (ReplayFast.packedGroup 6 0x5e1424c81190e12059200ec00b039e067400e92df0caa002c02e865100521da404c8d5b00650266bb382b880bb002c96f86550ca2073c0bf88a3287e034c019ca8f25be195401b865100520174019862f006e025c09883e8812f01245138e2103f206f202ed2df0ca219543268029244a053402e95151f01017696f864d0caa05341cc8a8f0e620fa44ea96e28077228c129806f24b5006e00d8170805300a439887a32e922ce4926800b25be6054b9b803b0862127404b92e904fa051c18c82dd05d6017204bc03b08622a3c96f87a30f2200741d183a9021d00ee01487312e925d3492697cf00de00ea03cccd9060e1094671406f93e653d439181a0807700a43989749249a5d34be797332642008c01487312e92002cc0a924d151e4b7c59c87a306321c8c3a483e913aa12a4302821b13cd00ce4bc868712f219fc03c8f7f03f242e2014c02906224b7c019803b00de19540ce8d0e805300a4019803b0c5a01bc04b819b01320784b1b800b0466024a04cc029006600ec037819d00160f52044c00b01120f547154097806618b45bd408985ee37e40f0406f8c5a49f4afc84a900af07649b996de80774b7c32a80330c5a05044b2403380162a3c01982cf286d00ce1678037145600cc01487a32bf25ecc254864d0292002c119805700760b4c48783a107d1015e01b80d5115d00ee37d8992806705bc167813c806306cc7ee40298aa2325c00ec7310f6e2a3c32a800b07d10056018801504225ecc2b181ff0396071c0198029172634bc122824d049e0074847902303661e1448a85af185224dc8f3401d90160072014c563212647dc8138785122a025c6149422803b078c7aa801d208a3c0c7e29095011251d469c84770ff2231c40895f0803b078c2d381b31fb219c4080902100de142c80f4015802a00740188029007607fc07a81cd013218cc3a081c7212647dc81391bd1dc2002404b86cd2502241c23d91ea802b07fc01480f5003a005401b824d048a00c404c8633101658f404d8612802b07fc0f18014803b00c401480990c6607fc1288037003a015c3b28276813307fc04c8037003a003c1044099806218bc018863103fe091407381e3095a00cc01881cb01962e4c75980ed013247aa076c0331726424c868810103fe00c40e58f2f038e47dcad3806f100e3b84939803b14b63c72065ccbd1ac10266390811b013227ca020c1f5006d00ce0ff803300260a8c065803700820072065c03103fe00cc2ef87df03c6071c15180130b3e032c80b908115660adc07640cb83fe093c01985df04a20a8c00981771016009c4ef83b111c62d6a020c12d274500ce0ff8275008100c60ff8271006e00cc8fc803104a2062cc008e72806307fc138803323f2032c018868323e100c607890270026424c01884870ac651c40b0930e819700cc8fc867f23ed01be0ac95a708d216a44624041806e0b341224033852260040ff8271006e09142cf806f2122433c14e84ed01960a7c0f491e100663cb40e181c9204a46ec9318ab304820ce400991a0806700cc84881010082167c04482a923de28448f485d51aae103412d8368853b0a440ff8271006e09440c5829d28a10aa604486712c0a47d43f38013101246840ab82fa80df09c401b8291048a60040c58cfd03fe039c14f872100de034214fcd6124d24d5c2278438853b5d2c01b4291951e07fc138803704a20494b8a883c84eb007416681fe84e307fc00781e303eb07fc0fa801c841307d40ff41fb926e147c6b095d283eb039c0fa94d1287e48ca00ad43f0b9e00520fad3a303ea00dc014820903f6436c34490de83eb2a3c07381f5039a60f499590930cee42320fac03703ea0f0c85b41f5951e039cb9b943f1cf239d40fa4057922e015a0fbc3ed03fd005631a8e751a5e1d5c00a41f58c6a34bcbcc801481470f545ad91bc803707dc00d8f5703ea415a00ec0a3003909ae01b8d2f0cc605c60b88ec68137026c283966284cb1c8c01c422d82060f3439182d109764db43b994b3062626ec9da9737133a09c420c8265043500e63d380388417078c00a866701f205c64f0904081f3078c33380151d8d019e29c853b00ce09ac29c82a70a6a09d401b8291035a064411e944b0a6a09d401b8291035a064411e80cb29f2142c47b93c1269e0e143d3981301f218cc105878502e208b414dc3a10ee905c62c78129124903e613a8037052214e40c887a701f207641d0882b02e21e543cf85da852309d401b981307d509d629d853900ce09d2143c7a7075a27ba13ac1e31ade0fc2134c0d903c107fe0ff823f006d082e108863283ef006c0fb820b1e9d00de005803684cf067443c4261833a1e943178bd70522351212cc4a32bf108d66668cd92936305462c8cdd27ea5f92119c3b90c5a099a113c00b294a2f4a10fd69f26d60a54127829884370cb411a405983220edc02c421983324f6210ac2c704c103a624c80e883e7002ca71401b8412006a06dc00b01b5029624380a480d7180c03541ad8e4606b20f4d8010ba506fe0ce826882670f2c0994103879a040a0d9c1e324c50686005974e8047129c011400180023eaa0c2c1e31ed505963908e44828f002c43e413f8f0a15ea074c721114d037e0ce82ca819b18b409c40c98c6204e205cd1bd038206cc15191d480f3418433f905e808b01146c4405f80f2) (q (ReplayFast.packedGroup 6 0x1e5c451951904a64e040a88f811c4234c4024863301fa158c08e92630ffe1fa418c82db010202b46fc84150aa612aa040ceed2ace01ce7758689010501c60388785292a24643cc88a30c5501c6319806f0f42094c7c0406fb0222ce492687490e460c6201dc10913e61b54021872307aa2d6c4ae8785007618cc3d098110125010e36a88f729ea11ecc054019821e529439887a3003201b4097804280db075c0ed82bb016a0a6426640438e421cc4095806d2556239c021406d8f0e00ac15881b680571e8c4f18721003a14fc926810b069a1e7200cc7210f0e1e8c05b80b12d46075c4d5806d025600ac00c842f0451010e16e874880730f4c09781d7016606dc2f285e311c500a60468bce804f001c00782b8801b06d41f88040800f009c739802900064b7c00680c50c6600e401b816107e20354003820a80731e9c39a400d804e39cc0068029804e00dc001800f0f4e19843318a8f005218cc14a8f812cd2141429d803907720e8c10789ef2a3a1e8201cc1851bc60a1c5ee96f0801b009c73992df1a5e000c01c868d001a451431981c103a6075425690bd1fda3c6c0af96010fce1ff4a3a85d919cd00e696f8d2f006e1e9c8a192150c6607047a580431d71001e01b8903000d009e00780030f0a1e7414a88a32db5001e96081ea8007003c0398007151e009c03885e50bc64f143318d2f008204f413592090f4e1cd4a258033013e3cd40e08002804f001c00787a7032200e43b381b905621d9c2f285e3003e3dbc11d401f849e004c0374007803e5294039800f010a017400386350102003c12f4007801e007c039805d010a52940138191024a02041dc859129660a0c04891730c6616240038785051102460078376810300cc0078081183e33c40488273022102060198227001e0204048cc1f063a33c43c0869519da3134673408182221c7c0408847284d02064688ced260e31f2013c01f044e0644a5281e300e61ccc2eb800f048e09341278225043a004c078822110163b5452a8783006602041508b390ac61e14155928f004e1a74a36850d123e045c2cd852b0c2a0734a598283124a10fc092869111ba236c47a92cb017e02442498cec817f406c8168eff1d9a3fe2048c09121164c9483f4091a8e2498c350930319d5007e01b8073001e53b400f85390a7614d4082965b278a02443c285e50d7902462f38a2102e60e9404880e2803f007c082409f8e66013c47b81fa803f53b4039800f0cc600a400f809f0c661e142f285e31161027e399944b287600cc9e280372a2e0664b6f401f80e6198c0148033278a53b414a87a7013e007c0ca83ab074a09a200fc0370f4e07740ec83a1148e0364a8b801f0252516204fc7a70c6616242bc83e30f0a0a6c0eb4073809a04240828071021201349e285e5006e01cc09e801a80e701349e2810926960102038c00f056101be4058026809b042400781910f4e5b8c15887850bc61b5c7b78db3127100e600781910f4e0ac43c283b70ee9003e16883cd06261c8c00792df2e5a25c43988a8f0c6a00e409d83d7026201bc0d2874911c6574c365813300e208b40a981b12e6e0f1c48a817d013e02f4137804d017e526c0a54071801e4b7c398813b12e21e9c098972d137601c49b6815b25ce4b04039816482b701c49b6817d001e4b7c398813b12e20c4c3d381310e46069447181330e921b2c547806f24b60f5cb9689bb013e549446c826f009a056c3ba89e70f0a05963198f8082b7123c96f86350a8617ec0a5c8d1119e1c2c24d96a90efa0394a128cee813f195c769809f083a2ab2038c00f25be1cc409d8971062604c439181a511c65cb401c8037151e1d9c20b83ab1a9a04240388a20801f05dca0e969f0296003c0ad414b82ee06b40c88723283a5a7ca2a9533035227cc3b98767042a0b443d3814b047a04240b287690f321744c6a8ed31175052e18989bb1a9a052c48581658bba18cc0b2417785a20c4c01b941d0ece105c332817710f251bc9a487691b620a9400d4177862626ec9739737006e0c4c132817187e2006a0b7c4a30c9653820b2c191079a26ecb4f96b903b502fe67e85f6806705c40b28033006e02fc0b88165003a1644662816f006600dca5282071d12331ca018bc682e305940199809006d05be0b28033006e6024019803702ca5cbc0b88206806700cc0b78207011a2f620b8c08d178d05be01981e305b100ce019800b19960074662403382e205bc0058ccb16da1cc44b8872325be2a3c62a83d702621d24a7a86cb006633249f78cbe82631414098417197b239545e3416f8c76078c0b28e5518aa331c0b78133027a0a520b7c77905b6186c0d78c111b1e0c7410284971d8505960058cca810b087c1e5808482c3066416b84ee82b32e741e08b3282931c842628710828f044462d8c6105263172096c72109cd04662408598821f1cc433e40dd81ba077a043d2e5010d03d615184ee81db1e1c3d283831c5228d2073c70f0dfa5de4550400f801e38b2069c037029206ec0e38b20819718c4b75409b8796148204cc4250c5212f202ec72103e60462026cc5d179e3064675804d08fd00ce964802912e2496c20b8033003a331401492df0cae0c1c4b898570d961c8c31a848f0a920f34a2a96ef02fa09bc2fd88d10e165aa4663403385e226ec46c4029a5be197432b87a300ca) (ReplayFast.packedGroup 6 0x58f2030c1932ec2523c30787650df61c0c03081a5022609ec9724061b02209dc41540578952127402b404b8032189c9f08929119624c4450870b0e3a078c66b8cf10096504c66f896f0d96326442180df19ce3144676405f80322de202dc7850bba3944760804f046e174202ac1930ca60f7201cc1c10c0206d402f40318e4621bc471401d879600b42904019801600c400e80db003100c600e86310272006200ec00b003a4b7c32b8018803b0074005801911e6343a00ec00b003223cc01b8a8f07ae4b7c31a801d057e003c0168c310062015439081f3007233546098cd116de315c3c6899480734c7c01c931f0e5a030402d92d5183233ac5b98ce918ba233418e8e9f058a2154425830880b7151c24a8a3d1ace2344467828d05aa1a5ca128a4f168101560198c7910e232046b588d102b25f646694039979e05646b34031999a259c60a8b71040a2f2a016c2951b5a1bba015c037003650840f540238df2008c39a4029a9fa07fa011c0190046198a013c4990a6a1c8459c8733004e358452a985525b202dc02940279672493424c8535004e554472e80c7016e5b8a013cb39093214d400180190e66005c47b80a12f6a088c11782b116ae0b6c05b80c7148e075c17b82ef1cde38dc6f98dab084e065a011c5350e421ccc3d2862f29fe362c93498472d81005e0bc800b26d21e5c016817902c6552492694670016006497280310c660af472e80230072216c01586f90f2a004c00b8029004d005e301819b002d012666f871b19e21decb938968807305e400581d103aa5a0401c80ad114a4da201cc00b2db500c600580c7016e59ea016c0110f2e4b94016812d0066216c00586f92a920064018946700f611f401580390092183c0798f34809300e4008812d0026041c7218d950dea022201cc01304ba064c6ca81d88063552437c80110f2e4b94016885b02f2179c0058019002204b4019807b0062377cb6d40318cbe0a3a016c02d005705e4009802a805b004400980ef057a05e403480a50066002c00c8cdf0c4600b4a8d8b5722461a3c8f7402d801603bcb6d402b80160a549b44029871a38a40c185fd01da07da013d24d00161be400981d700aa02f4b6d4019951e4b7c0148787004e043c11b8239046200ac00c812f0bca178c01680330c6222c40ec402db026006408794a503c600743d1803900621e1c2f1802d007701142bf876f11ed00b601c85d725be18d400e87a313e600b401d802d003a012466a8cd116de0a4c5e440498d0e012404083f48093016c74f828a807727cc99085e5025e158c3c38333009200ec030811f1fca110c63040618d7a4172024c12f0ac6175c199878f009201d481e8fbb1e9e03f4090808b2c7101262f185e5025e1e1c02486d70d7a03bc883809303b215e40c1404986e60d8ca4a874721ed00c625685e30bca04bc2b187870a561a3c29680bb0dae03bc4f9809303b215e45c281830f260f94018803b06c643d425b8f0c807704446388baf052631ba018c03118d9006608798130e62493400c84ad00de1b7440580832dc5006696f8975008a493459c8033031a0062016cc91011a2f32015d2df004e08c411b810f3026078c0148787066600740db8c290f321e7403d807701ae0cc4016803b095a14fc05a88e71c4201240158d31150a2acc3ff87e92c0201ca01dc6331f02547c030402d80521e1c3ce83730f321b2c61481b725be009c118810f3026529431a83d7007600b40368071010302345e8407187ae4b7c31a8027294a604c014878718521e64365879d06e6043c0db803b046200b4036812f027e185401c8033003a01c45d6832101022cd41d38be4810326e45e44071a7ca051a036c033013a0fd4623930b09ee1d745f688f0805b06dc01d80330f0e1e643658c2925be18d400e802d19420fd465684910a5a1ae201dc53f0c623e02016c7870f3a0dcc614801d0072324c5e78c5d06da33aa014c0293026009e00e802707d100a696f8731003a1e8c0848661021e08c401d802925d203dc29e806d0f42247401696da80db0044a4a8b39056209f4016cf6d05760ba40a4402980764b7c00e86610462043c08486dd0e8e00a47b68f8102e6291c3c888b109bd00a696f801d0cc208dc11c823100761d1c08781e3021218d439887a3005a18c430a8065291a1b7c02284ad035601c4014402d83aa02dc0e8806c8053012471081ab291a3bb40148157005a092c411927310b21a34775402d82ae0dcc7768101208e44cc040918101521f9c3f188090fb220440168d83030e0dd41b3835b046a111460940299dda3884a468ed9114654649c096db02a2075c16d83b900523bac0558cb70fc644d47bf8dcd227501c63189047095a1e443cb8da50562405416d80b71dda075c17482ef09b601c40488cb70d1e3c9a048d129095e441c7ba80dd215d01c680a8071225202048718926810348fc7868ea71e0101c61258cb7104220143478f211e1606047824029849200a411a85d918b633941b68bcc80774b7c00e8661021e1cc4038803b0f0a1e4431988c28077007439892df0cc2043c01d8071291a1b7c36e823101021e743a380908127075c19581dc81234b7c00e8661021e042404183d516b6024c319832b012a03bc0eb4083803a238c0b985e50c664dca040c6df25be08c411c8237021e078c398801d0f46))) (q (ReplayFast.packedGroup 6 0x48c0004005836a07341d987050762067c10c824d049e202ca5981cb048a20b4053814300064f5400286328037002c3cb82c10dba00047c087df01150056040808d00dd003600a98012f66000c0064015849a14ec405800500ce1e82002c24d10161e1400a802b00b24f741d893692e1d00060028049010a000405d801b004318c4003401b80920014042801b00423ae412992328177001402480850036008475c852b00021854ba294910066094c73a87a12d2e1b2c24780bf277a00fa024c01b004202ea00cc019009102fe00c8cde817b006426c40bb8032079200ac019002902e600c8266816b006413040b380323d72058c019059102be00c8cec815b006499540ab8032049201ac019006902a600c89b6814b006477240a380321d8a050c0190189027e00c988c813b0064460409b803234ba04ac0190d45024e00c8210812300649ac408f80323cfa045c0190ccd022600c8c7a810f006467940838032318a040c01917a501ee00c8cb280f300641f840758032197a039c0190cc501c600c866480df006464c406d8032339a034c01919ad019600c8c1e80c3006465d404d80323462023c01917d5010600c8c42807f0064678403d803230d201dc0191a5100be00c8caa805b006468f402580322f8a010c025005e1e142f18021007627ca010c019004200940018b93005900be00c8021004a000c5c980010c660194016d32100320fac5ab81f123d500962ef85e111c6006400d82a3004a011c3c38021000217743198721000a1be41f58b5703e600b43ba8329005e614401e9497031e080c26780ff19ad00f601287870bc2177c7b7402f8baa046c121402d8b7e5f5a012c0210002177431987210bc20a8c2ef801b000a238c0128191296607cc35b802d0eca1dcc1c9402d805a0514c28929d03ae02bc26e802e805b08f408d85d4804b177c2f088e316b6006401082a328a20fac10940218036001400086f90326524401088170bbe0a8c4a9855701f61d0400489e70f2e398c10b950903ad008600c800529225d140c980330bae006c0008615249a005cc0880870d961b74405879102da5f0401d80d12ed6150c41e8019109e337c3de80e48037006400081cd000a0934127880b004a004c4ef81b50036008442d83b300563b948c3402b80322d5a012c005049a093c40587a1036e4da2010c019000a0934127880b00d200040da81c7004a006c3d081cd00da0ec401580210a8211ec924949109022d5c0168ee119bd00b600c883c805714f4153402580320014126824f1016000400995d513be5d14318808e804318cc2a087850231006e00c801b000206d40e6874107d5006e00c8005049a093c405800d001e02146a887a1009a1774047400d80320faa003c019011d001600c8001000a0034003401180320fb2003c005003200dc6ad8170800b0064002803700021be4008862f02a63ae4521885b1ab60d5c0f583ef01ea001a008c153000a000475c80110c6617749e24011800a3ae437c816d007e290c90e8086800b00040028011090e5344151950900364f8cace81d680370064008931d29a205c401b4011800a006c01e80108037006c86e80050df2364c3b281270b99006e00280010c5e18c429f853d002201846a6890a802352b46148e5a800b00640008011001a006c008800500020084267931d0049008600d8011000a000431980210eca5dacb9d961b004b006401b80d30ee209b4067856b19bd008600c801b000243740088005006e0084590820b026e0fb2010c0eb1215006e00c8011006e0004318862d133a001c1f6801b1cf60102008c019131e001401b80010df24c740a6816b2b4643743d0862f0e76001c08683f103d5001600c94d1263a00ac0008011302218bc0024011803253443168005800e0fb2000c0190002299400080050abe008401280d5005a053c0378019006e037c00883ed265603e2016c019031607f4016406f8032337c01b814f0c4a42a4673813518c500b600c96a70316068c0ce800907da02e2002c001000a006409c8e73005a0554995809b011d00b600c83ed005a023a030c01900e500463c2899b02821e72002c0050022007e00c921e802300643c280610e0248c44f986d519e20abc74740058032337c002843f1ce6339c6768cd718c6176408a40058032337c31280608003000403780a5002217840028070802301bc00f80130022044a00fc0190002007c47397450f3601ce3c3808e80e3006400097451726007c739806080df007c000882b049a239c3d082a70a7a4b949cb967a80db1d9c485401f8f0a007c415824d049e242a00fc01900025d142ee85e5014a000c0e2806d11d60fac5ab91f90d0e449400f80f111c64bdc051406d803217942ee8113003e03c403887de80030064000949100da044c126824f0dfe202c5c9806900de007c04a800301e201c618692f707d62d5c051406fa77e09e2036c0010f0a597436e85e3090258f42c94061803223dc0f8920c80030184000965d003233f436e847b090e1204b1e92491726481490a8cdf0bb201e2000c113049a093c40580010f420a9c0db98d480030064089824d049e202c030801f0026000436d81890186023a000c0190226004c67e8033038a179c0789213243246bc66f846308fa120c92891c50a5e0ab40ae800104ae4812034d28f0026) (q (ReplayFast.packedGroup 5 0xc40028027004500860058020806300c402e402d801602bc30d8001005e18d401680351cd6210c09c832b05824cf483c402d809a0104102820c805301c40004017ac7a005c947401bb01e1d9432981932ec6128c40b8055034e20640df878903aa376c031895d00d601149a740138f42178cc054011819a000404580e10e061bec0c980bd0c5a006ca6680130021006ec6a82530036602a008c62d025e015a006c62f2dd500262cc80930b29001603f807d00ee001400485572eda128c32581ed102e5f9c0b785cd2ed6059c14b84531172002c0568011014a46f4888867523710026002807f001200cc00681690052554475285d0805349a40e5973e801b00240198005001a196401b85350e421be40748f811ce2172caa88051012d003629a8eb8801300242568633001a002c05f400d857e0034907817b11fe00fa004c2bf04aa02bc004802182f600fa004c255017d001603e807f00a6027c0028633001209543ef8073013602fc90a85d900d9002602980050c66027c01980a107720034004852b241d003600580ae80130024006802d007618dc622400d89261c6c6408099011d002644f88a1119624c44cf80a8800b01f403f87a5094600143ef980f0ca6064c3b287730f321b548a997431cea3534033823e800b014c01980050e460024006819d0042067437e87a10ed21b2c1da83b9079201d2010c03702ea05ac1c58079005207bc75c400d80fa0a1403f843d001a1e841c58060801b024404a80330d96028c5e1808d008d00263c383870f3900163d280530e6600cc04f84a30e220214002800b2dc500163d280770e66248401b88df011200140058011015a00248dd8f8f0072540c862816903ce4442002c0210f4a128c399871111be0b0c38d83b907a21ecc056892f116a003404e8005260a488c03d4089870e04ac1e9834e810b01f4131827f05020f4c1c3812b1dc5014e03b87330a6a014c182862f01ce3592029c08900fa021424c85350e4201dc03f873300160c6405b80531ac2148c11780a703ae063400340a78256001a044c07d00fe1f7c042c0731c3501d601f8bc3017d018605983d5002202b4658803e80b3003c05c8103102d012618981b6807b177401785e5006100be03a8000804b0c1465a849d0c5e1c842ce40218ef21df4020400d808203940308ebb008d001601e802f01123aec01240038006094400a400384a2000c12882250002088410e8225036a073452a8633001a3c64b39870f0975000e126824f101607340da83b10ece0014010865900061e62010c00527ba0934127880b021200844218632800b07340da83b10ece1e9c00285a52506) (ReplayFast.packedGroup 4 0x580050002001c01b808b001200cc00180650096020402f808d00b201ba001c00b0006001c05880148013002c0038003016a0052003c00b000a01a400086350006064c327806d000e02fc2ec8545001218bc9218025002e23dc36588bf010d00260058007017e001400080030c9e01b40348033271a00fa003c00b000a0004001864f00da064c034927d2bf2004401986fb0e06004c02186cb1236021a002c0090006001c316800b001a00cc00280bf001e237cbf380b100be01b403285d90a8a0f0400c400f80160052004c0030016006c00a4007800e000c91d800b001a00cc00280bf010201b42a285d9011a01bc00d80b10f9e0ee400c40078016000c12c819d0029001630a86272dd600ca001c00b003e002c00286f9000e000401780290bba3d8c09c8e6b0a9e210c064800306560b0402d86dd20f24cf4736822b040200ac0eb951f16cd001e0058005000e032c019400780160014003806d01061e3c057854901561e1499c88cf26222614043800f007a0022007c00b000e01b499c88cf010615249f680650092002602f82930101001e3c286f90bba04e4735854f1086032419580091d82013c32c87070ba10016002800b0102002c014802f011a01bc007801d005900160058005000e007400a4005801602bc05f80210066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36943 : (runProg 6 (evenMask 217) (s36943,get4 s36943 0) p36943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h62 h64 h78 h87 h88 h91 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s36943 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7098,(R u1 Z8 1)⟩,⟨Z720,(R Z4340 u91 91),Z7804,Z720⟩,⟨(R u88 Z1643 88),(R Z5327 u32 32),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2325,Z6294,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z173 68),Z3613,Z7248,(R u68 Z173 68)⟩,⟨(R Z914 u114 114),Z4556,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1857 68),(R Z5483 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2467 48),Z6534,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z398 1),Z3797,Z7435,(R u1 Z398 1)⟩,⟨Z1147,(R Z4981 u32 32),Z1147,Z1147⟩,⟨Z2003,Z5672,Z2003,Z2003⟩,⟨(R u117 Z2743 117),Z6749,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z618,Z4158,Z7589,Z618⟩,⟨Z1431,Z5140,Z1431,Z1431⟩,⟨Z2169,Z6061,Z2169,Z2169⟩,⟨(R u57 Z2955 57),Z6942,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,Z7139,(R u65 Z29 65)⟩,⟨Z739,Z4388,Z739,Z739⟩,⟨Z1712,Z5353,Z1712,Z1712⟩,⟨(R u62 Z2356 62),Z6334,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨Z225,Z3675,Z7280,Z225⟩,⟨Z970,Z4630,Z970,Z970⟩,⟨(R u117 Z1909 117),Z5534,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6557,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z465 u14 14),Z3854,Z7456,(R Z465 u14 14)⟩,⟨(R u57 Z1248 57),Z5021,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2025,(R Z5762 u114 114),Z2025,Z2025⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6812,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z638,(R (R Z4204 u32 32) u87 87),Z7701,Z638⟩,⟨Z1474,(R Z5197 u87 87),Z1474,Z1474⟩,⟨Z2190,Z6114,Z2190,Z2190⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7009,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3506,Z7177,(R u4 (R u1 Z90 1) 4)⟩,⟨Z755,(R Z4429 u32 32),Z755,Z755⟩,⟨Z1770,(R Z5403 u114 114),Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z6380,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z301,Z3722,Z7329,Z301⟩,⟨(R u68 Z1016 68),Z4909,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,(R Z5588 u32 32),Z1949,Z1949⟩,⟨Z2658,Z6622,Z2658,Z2658⟩⟩,⟨⟨Z523,(R Z4056 u87 87),Z7479,Z523⟩,⟨Z1313,(R Z5075 u32 32),Z1313,Z1313⟩,⟨(R Z2078 u112 112),Z5954,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2897 120),Z6878,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4252 u63 63) u87 87),Z7742,(R u78 Z688 78)⟩,⟨(R u62 Z1518 62),(R (R Z5229 u87 87) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2220,Z6174,Z2220,Z2220⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,Z7198,(R u4 Z157 4)⟩,⟨(R u65 Z840 65),(R (R Z4466 u32 32) u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R (R Z5438 u32 32) u91 91),Z1817,Z1817⟩,⟨(R Z2449 u112 112),Z6434,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3763,Z7392,(R u4 Z347 4)⟩,⟨(R Z1098 u24 24),Z4947,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1971,(R Z5617 u32 32),Z1971,Z1971⟩,⟨(R u53 Z2722 53),Z6676,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4118 u63 63),Z7525,(R u4 Z563 4)⟩,⟨Z1348,Z5105,Z1348,Z1348⟩,⟨Z2131,Z6008,Z2131,Z2131⟩,⟨(R u121 Z2931 121),Z6914,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4290 u114 114),Z7772,(R u78 Z704 78)⟩,⟨Z1582,(R Z5269 u87 87),Z1582,Z1582⟩,⟨(R u124 Z2278 124),Z6222,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3370,Z7072,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7120,(R u1 Z12 1)⟩,⟨Z724,(R Z4350 u91 91),Z7819,Z724⟩,⟨(R Z1655 u128 128),Z5331,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2336,Z6308,Z2336,Z2336⟩⟩,⟨⟨(R u1 Z180 1),Z3633,Z7253,(R u1 Z180 1)⟩,⟨Z922,Z4570,Z922,Z922⟩,⟨(R u68 Z1863 68),(R (R Z5502 u63 63) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6540,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7439,(R u65 Z421 65)⟩,⟨Z1155,(R Z4986 u32 32),Z1155,Z1155⟩,⟨Z2008,(R Z5686 u63 63),Z2008,Z2008⟩,⟨(R u117 Z2748 117),Z6761,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z622 u14 14),Z4169,Z7599,(R Z622 u14 14)⟩,⟨(R u124 Z1438 124),Z5152,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2175,Z6074,Z2175,Z2175⟩,⟨(R u121 Z2982 121),Z6964,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3477,Z7143,(R u65 Z33 65)⟩,⟨Z743,(R Z4400 u114 114),Z743,Z743⟩,⟨Z1735,Z5368,Z1735,Z1735⟩,⟨(R u62 Z2365 62),Z6342,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R Z250 u14 14),Z3684,Z7287,(R Z250 u14 14)⟩,⟨(R u4 Z984 4),(R Z4674 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5546,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2581,Z6570,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z473 78),Z3873,Z7461,(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),(R (R Z5046 u63 63) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2029,(R (R Z5778 u63 63) u114 114),Z2029,Z2029⟩,⟨(R u53 Z2818 53),Z6835,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z644,(R Z4214 u87 87),Z7718,Z644⟩,⟨Z1484,(R (R Z5207 u63 63) u87 87),Z1484,Z1484⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7018,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3534,Z7182,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u48 Z767 48),(R Z4434 u32 32),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1789,(R Z5420 u91 91),Z1789,Z1789⟩,⟨Z2419,Z6394,Z2419,Z2419⟩⟩,⟨⟨Z316,Z3727,Z7359,Z316⟩,⟨(R u53 Z1038 53),(R Z4921 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,(R Z5593 u32 32),Z1955,Z1955⟩,⟨(R Z2665 u123 123),Z6636,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z541,(R Z4064 u91 91),Z7486,Z541⟩,⟨Z1326,Z5079,Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6892,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4259,Z7750,(R u78 Z692 78)⟩,⟨(R u78 Z1529 78),(R (R Z5236 u32 32) u87 87),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2228,Z6193,Z2228,Z2228⟩,⟨Z3327,Z7046,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3583,Z7212,(R u68 Z161 68)⟩,⟨(R u65 Z851 65),Z4482,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5449 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2455 48),Z6494,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),Z3780,Z7402,(R u88 (R u68 Z366 68) 88)⟩,⟨(R u88 Z1104 88),(R Z4954 u91 91),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1975,(R (R Z5626 u32 32) u114 114),Z1975,Z1975⟩,⟨(R u53 Z2728 53),Z6694,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4126,Z7535,(R u68 Z577 68)⟩,⟨Z1355,Z5110,Z1355,Z1355⟩,⟨Z2149,Z6022,Z2149,Z2149⟩,⟨(R u121 Z2939 121),Z6923,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z708,(R Z4310 u63 63),Z7778,Z708⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5298 u87 87) u114 114),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,Z7124,(R u65 Z20 65)⟩,⟨Z731,(R Z4369 u32 32),Z7834,Z731⟩,⟨Z1680,(R Z5340 u32 32),Z1680,Z1680⟩,⟨Z2346,Z6314,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z206 65),Z3641,Z7261,(R u65 Z206 65)⟩,⟨Z940,(R Z4587 u63 63),Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z5512 u32 32),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u48 Z2476 48),Z6545,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u65 Z428 65),Z3823,Z7444,(R u65 Z428 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z4996 u114 114),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2013,(R Z5716 u63 63),Z2013,Z2013⟩,⟨(R u117 Z2752 117),Z6784,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4188 u63 63),Z7609,(R u78 Z628 78)⟩,⟨Z1450,(R Z5166 u114 114),Z1450,Z1450⟩,⟨Z2182,Z6085,Z2182,Z2182⟩,⟨(R u124 Z3092 124),Z6995,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,Z7158,(R u4 (R u1 Z38 1) 4)⟩,⟨Z747,(R Z4419 u63 63),Z747,Z747⟩,⟨Z1740,(R Z5376 u114 114),Z1740,Z1740⟩,⟨(R u78 Z2392 78),Z6362,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z264,Z3696,Z7297,Z264⟩,⟨(R u88 (R u68 Z1002 68) 88),(R Z4705 u63 63),(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨Z1931,Z5554,Z1931,Z1931⟩,⟨Z2618,Z6580,Z2618,Z2618⟩⟩,⟨⟨Z490,Z3877,Z7465,Z490⟩,⟨(R Z1282 u91 91),(R Z5059 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2053 u56 56),(R Z5802 u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6854,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4222 u87 87),Z7728,(R u78 Z680 78)⟩,⟨Z1496,(R (R Z5214 u87 87) u91 91),Z1496,Z1496⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7023,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3540,Z7189,(R u4 Z144 4)⟩,⟨(R u78 Z787 78),(R Z4440 u32 32),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1797,(R Z5426 u91 91),Z1797,Z1797⟩,⟨Z2441,Z6412,Z2441,Z2441⟩⟩,⟨⟨(R Z330 u87 87),Z3738,Z7367,(R Z330 u87 87)⟩,⟨(R u117 Z1058 117),(R Z4926 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z5600 u32 32),Z1962,Z1962⟩,⟨(R (R Z2691 u56 56) u60 60),Z6654,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z546,Z4076,Z7496,Z546⟩,⟨Z1336,(R (R Z5089 u32 32) u91 91),Z1336,Z1336⟩,⟨(R u121 Z2115 121),Z5986,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2918 57),Z6904,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4264 u32 32),Z7756,(R u78 Z696 78)⟩,⟨(R u78 Z1540 78),(R (R Z5242 u32 32) u87 87),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2239 u123 123),Z6198,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,Z7221,(R u68 Z165 68)⟩,⟨Z873,(R Z4492 u114 114),Z873,Z873⟩,⟨(R u4 Z1834 4),(R Z5459 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u48 Z2459 48),Z6502,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z373 68),Z3786,Z7413,(R u68 Z373 68)⟩,⟨(R u88 Z1114 88),(R (R Z4965 u63 63) u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1982,(R (R (R Z5642 u32 32) u63 63) u114 114),Z1982,Z1982⟩,⟨(R u53 Z2735 53),Z6721,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4132 u91 91),Z7553,(R u68 Z586 68)⟩,⟨Z1367,(R Z5117 u32 32),Z1367,Z1367⟩,⟨Z2155,Z6038,Z2155,Z2155⟩,⟨(R u121 Z2943 121),Z6929,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z712,(R Z4316 u91 91),Z7784,Z712⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R Z5314 u32 32) u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2310,Z6254,Z2310,Z2310⟩,⟨Z3384,Z7084,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7133,(R u65 Z25 65)⟩,⟨Z735,Z4376,Z7849,Z735⟩,⟨(R u65 Z1698 65),(R Z5344 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2350 48),Z6326,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3647,Z7269,(R u65 Z213 65)⟩,⟨(R Z966 u87 87),Z4604,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1900 117),(R (R Z5520 u32 32) u63 63),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6550,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z440,Z3837,Z7450,Z440⟩,⟨(R u88 (R Z1229 u87 87) 88),(R Z5011 u63 63),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2021,(R (R Z5742 u63 63) u114 114),Z2021,Z2021⟩,⟨(R u53 Z2760 53),Z6789,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4196 u87 87) u91 91),Z7624,(R u78 Z633 78)⟩,⟨(R Z1470 u61 61),(R (R Z5193 u87 87) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7002,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3498,Z7168,(R u68 (R u65 Z64 65) 68)⟩,⟨Z751,(R Z4424 u32 32),Z751,Z751⟩,⟨(R Z1762 u114 114),(R Z5389 u63 63),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2403 48),Z6370,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z277,Z3713,Z7302,Z277⟩,⟨(R u68 Z1010 68),Z4905,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,(R Z5572 u114 114),Z1939,Z1939⟩,⟨Z2634,Z6606,Z2634,Z2634⟩⟩,⟨⟨Z515,(R Z3922 u32 32),Z7471,Z515⟩,⟨Z1300,(R (R Z5067 u87 87) u114 114),Z1300,Z1300⟩,⟨(R u120 Z2062 120),(R (R Z5827 u63 63) u114 114),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2846 117),Z6866,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4234 u87 87),Z7736,(R u78 Z684 78)⟩,⟨Z1500,(R Z5224 u87 87),Z1500,Z1500⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨(R (R Z3259 u123 123) u128 128),Z7031,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3568,Z7194,(R u4 Z153 4)⟩,⟨(R Z809 u112 112),(R Z4449 u32 32),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1813,(R (R Z5433 u32 32) u91 91),Z1813,Z1813⟩,⟨Z2445,Z6422,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z335 4),Z3758,Z7384,(R u4 Z335 4)⟩,⟨(R Z1070 u87 87),(R Z4939 u32 32),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1966,(R Z5608 u32 32),Z1966,Z1966⟩,⟨(R u124 Z2700 124),Z6662,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4092,Z7512,(R u4 Z555 4)⟩,⟨Z1340,(R (R Z5101 u63 63) u91 91),Z1340,Z1340⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6909,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4276,Z7763,(R u78 Z700 78)⟩,⟨Z1564,(R (R Z5257 u63 63) u87 87),Z1564,Z1564⟩,⟨(R u48 Z2243 48),Z6210,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,Z7059,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,Z7238,(R u68 Z169 68)⟩,⟨Z888,Z4516,Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z5468 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2463 48),Z6512,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z387,Z3792,Z7419,Z387⟩,⟨(R u88 Z1118 88),Z4974,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1995,(R Z5662 u63 63),Z1995,Z1995⟩,⟨(R u117 Z2739 117),Z6731,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4146,Z7582,(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),(R (R Z5126 u32 32) u63 63),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2163,Z6050,Z2163,Z2163⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6937,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z716,(R Z4324 u91 91),Z7791,Z716⟩,⟨Z1635,(R Z5318 u91 91),Z1635,Z1635⟩,⟨(R Z2320 u61 61),Z6270,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3412,Z7092,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z7104,(R u1 Z9 1)⟩,⟨Z721,(R (R Z4346 u91 91) u114 114),Z7805,Z721⟩,⟨Z1644,Z5328,Z1644,Z1644⟩,⟨Z2328,Z6296,Z2328,Z2328⟩⟩,⟨⟨(R u68 Z174 68),Z3620,Z7250,(R u68 Z174 68)⟩,⟨(R Z915 u114 114),Z4560,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1859 68),(R (R Z5487 u63 63) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6536,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3799,Z7436,(R u1 Z402 1)⟩,⟨(R Z1151 u24 24),(R Z4982 u32 32),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2004,(R Z5674 u114 114),Z2004,Z2004⟩,⟨(R u117 Z2744 117),Z6755,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z619,Z4160,Z7591,Z619⟩,⟨(R u124 Z1433 124),(R Z5142 u114 114),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨(R u57 Z2956 57),Z6943,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,Z7140,(R u65 Z30 65)⟩,⟨Z740,Z4392,Z740,Z740⟩,⟨Z1718,Z5354,Z1718,Z1718⟩,⟨(R u48 Z2359 48),Z6336,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z228,Z3677,Z7281,Z228⟩,⟨(R u4 Z973 4),Z4632,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R Z5536 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2572,Z6561,Z2572,Z2572⟩⟩,⟨⟨(R Z466 u14 14),Z3861,Z7457,(R Z466 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5028 u63 63),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2026,Z5763,Z2026,Z2026⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6814,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z639,(R Z4206 u87 87),Z7702,Z639⟩,⟨Z1475,(R Z5198 u87 87),Z1475,Z1475⟩,⟨Z2194,Z6118,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7011,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,Z7178,(R u4 (R u1 Z91 1) 4)⟩,⟨Z756,(R Z4430 u32 32),Z756,Z756⟩,⟨Z1782,(R (R Z5407 u63 63) u114 114),Z1782,Z1782⟩,⟨Z2412,Z6382,Z2412,Z2412⟩⟩,⟨⟨Z302,Z3724,Z7350,Z302⟩,⟨Z1023,Z4911,Z1023,Z1023⟩,⟨Z1951,(R Z5589 u32 32),Z1951,Z1951⟩,⟨(R Z2660 u123 123),Z6630,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z526,Z4058,Z7480,Z526⟩,⟨Z1315,Z5076,Z1315,Z1315⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u120 (R u88 Z2898 88) 120),Z6884,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4254 u91 91),Z7745,(R u78 Z689 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5230 u87 87),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2222,Z6176,Z2222,Z2222⟩,⟨Z3321,Z7043,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3578,Z7199,(R u4 Z158 4)⟩,⟨(R u65 Z843 65),(R (R Z4468 u32 32) u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R (R Z5442 u32 32) u63 63) u91 91),Z1818,Z1818⟩,⟨(R Z2450 u112 112),Z6438,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3775,Z7398,(R u4 Z352 4)⟩,⟨(R Z1100 u24 24),(R Z4951 u63 63),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1972,(R (R Z5619 u32 32) u114 114),Z1972,Z1972⟩,⟨(R u53 Z2724 53),Z6678,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4120 u63 63),Z7527,(R u4 Z564 4)⟩,⟨Z1349,Z5106,Z1349,Z1349⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R u121 Z2932 121),Z6917,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z705,(R Z4292 u114 114),Z7773,Z705⟩,⟨Z1583,(R (R Z5276 u63 63) u87 87),Z1583,Z1583⟩,⟨(R u124 Z2282 124),Z6224,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3372,Z7073,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,Z7121,(R u1 Z15 1)⟩,⟨Z725,(R (R Z4366 u63 63) u91 91),Z7823,Z725⟩,⟨Z1659,Z5332,Z1659,Z1659⟩,⟨Z2342,Z6309,Z2342,Z2342⟩⟩,⟨⟨(R u1 Z186 1),Z3635,Z7254,(R u1 Z186 1)⟩,⟨Z928,Z4572,Z928,Z928⟩,⟨(R u68 Z1864 68),(R Z5509 u32 32),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u48 Z2472 48),Z6541,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z422 65),Z3806,Z7440,(R u65 Z422 65)⟩,⟨(R u88 Z1219 88),(R (R Z4990 u32 32) u63 63),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2010,(R (R Z5697 u63 63) u114 114),Z2010,Z2010⟩,⟨(R u117 Z2749 117),Z6773,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z623 u14 14),Z4170,Z7601,(R Z623 u14 14)⟩,⟨(R u124 Z1439 124),(R Z5156 u63 63),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2177,Z6078,Z2177,Z2177⟩,⟨(R u57 Z3013 57),Z6965,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3483,Z7148,(R u65 Z34 65)⟩,⟨Z744,Z4402,Z744,Z744⟩,⟨Z1736,(R Z5372 u63 63),Z1736,Z1736⟩,⟨Z2379,Z6350,Z2379,Z2379⟩⟩,⟨⟨(R Z254 u14 14),Z3686,Z7288,(R Z254 u14 14)⟩,⟨(R u4 Z986 4),(R Z4676 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1919,(R Z5550 u63 63),Z1919,Z1919⟩,⟨Z2582,Z6574,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z478 78),Z3874,Z7462,(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),(R Z5050 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R Z5782 u63 63),Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z6850,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,(R Z4216 u87 87),Z7719,Z645⟩,⟨Z1485,(R (R Z5208 u87 87) u91 91),Z1485,Z1485⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7019,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,Z7183,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4436 u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1790,(R Z5421 u91 91),Z1790,Z1790⟩,⟨Z2438,Z6406,Z2438,Z2438⟩⟩,⟨⟨Z322,Z3733,Z7364,Z322⟩,⟨(R u53 Z1041 53),(R (R Z4922 u87 87) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R (R Z5597 u32 32) u63 63),Z1957,Z1957⟩,⟨Z2666,Z6638,Z2666,Z2666⟩⟩,⟨⟨(R Z543 u91 91),Z4068,Z7491,(R Z543 u91 91)⟩,⟨Z1328,Z5080,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z5974,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6898,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4260,Z7751,(R u78 Z693 78)⟩,⟨(R u78 Z1532 78),(R (R Z5237 u32 32) u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2233,Z6194,Z2233,Z2233⟩,⟨Z3331,Z7047,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3585,Z7217,(R u68 Z162 68)⟩,⟨(R u65 Z854 65),Z4484,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),(R (R Z5453 u63 63) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2456 48),Z6496,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3782,Z7407,(R u68 Z367 68)⟩,⟨(R u88 Z1105 88),(R Z4955 u91 91),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1976,(R Z5627 u32 32),Z1976,Z1976⟩,⟨(R u53 Z2729 53),Z6702,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4127,Z7536,(R u68 Z580 68)⟩,⟨Z1358,(R Z5114 u63 63),Z1358,Z1358⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6924,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z709,(R Z4311 u63 63),Z7779,Z709⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R (R Z5302 u63 63) u87 87) u114 114),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨Z2296,Z6242,Z2296,Z2296⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z7125,(R u65 Z21 65)⟩,⟨Z732,(R Z4370 u32 32),Z7837,Z732⟩,⟨(R u65 Z1689 65),(R Z5341 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2347,Z6318,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z207 65),Z3642,Z7262,(R u65 Z207 65)⟩,⟨Z941,(R Z4588 u63 63),Z941,Z941⟩,⟨(R u53 Z1879 53),(R Z5513 u32 32),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2507,Z6546,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z430 65),Z3830,Z7447,(R u65 Z430 65)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z4997,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2014,(R Z5724 u63 63),Z2014,Z2014⟩,⟨Z2753,Z6785,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z629 78),(R Z4190 u87 87),Z7615,(R u78 Z629 78)⟩,⟨Z1453,(R Z5178 u114 114),Z1453,Z1453⟩,⟨Z2183,Z6086,Z2183,Z2183⟩,⟨(R u124 Z3093 124),Z6996,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,Z7159,(R u4 (R u1 Z39 1) 4)⟩,⟨Z748,(R Z4420 u63 63),Z748,Z748⟩,⟨Z1743,Z5377,Z1743,Z1743⟩,⟨(R (R Z2395 u112 112) u126 126),Z6364,(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z268 78),Z3708,Z7298,(R u78 Z268 78)⟩,⟨(R u68 Z1004 68),(R Z4706 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,(R Z5558 u63 63),Z1933,Z1933⟩,⟨Z2620,Z6592,Z2620,Z2620⟩⟩,⟨⟨Z493,Z3878,Z7468,Z493⟩,⟨Z1288,(R (R Z5060 u32 32) u87 87),Z1288,Z1288⟩,⟨Z2057,(R (R Z5806 u63 63) u114 114),Z2057,Z2057⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6858,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4224 u87 87),Z7733,(R u78 Z681 78)⟩,⟨Z1497,(R (R (R Z5221 u63 63) u87 87) u91 91),Z1497,Z1497⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7024,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3543,Z7191,(R u4 Z145 4)⟩,⟨Z790,(R (R Z4445 u32 32) u114 114),Z790,Z790⟩,⟨Z1802,(R (R Z5430 u63 63) u91 91),Z1802,Z1802⟩,⟨Z2442,Z6414,Z2442,Z2442⟩⟩,⟨⟨(R Z332 u87 87),Z3739,Z7372,(R Z332 u87 87)⟩,⟨(R u117 Z1059 117),(R (R Z4936 u63 63) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R (R Z5602 u32 32) u114 114),Z1963,Z1963⟩,⟨(R (R Z2692 u56 56) u60 60),Z6656,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z548 4),Z4084,Z7497,(R u4 Z548 4)⟩,⟨Z1337,(R Z5092 u91 91),Z1337,Z1337⟩,⟨(R u121 Z2117 121),Z5989,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2920 57),Z6906,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4266,Z7757,(R u78 Z697 78)⟩,⟨(R u78 Z1543 78),(R (R (R Z5246 u32 32) u63 63) u87 87),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2240 u123 123),Z6202,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3341,Z7051,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,Z7222,(R u68 Z166 68)⟩,⟨Z882,Z4496,Z882,Z882⟩,⟨(R u4 Z1836 4),(R (R Z5463 u63 63) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6506,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u88 (R u68 Z377 68) 88),Z3787,Z7414,(R u88 (R u68 Z377 68) 88)⟩,⟨(R u88 Z1115 88),(R Z4966 u32 32),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z1984,(R (R Z5646 u32 32) u63 63),Z1984,Z1984⟩,⟨(R (R u53 Z2736 53) u61 61),Z6722,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,Z7561,(R u68 Z587 68)⟩,⟨Z1394,(R Z5119 u32 32),Z1394,Z1394⟩,⟨Z2157,Z6042,Z2157,Z2157⟩,⟨(R u121 Z2944 121),Z6933,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,(R (R Z4318 u32 32) u91 91),Z7785,Z713⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5315 u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R Z2316 u61 61),Z6260,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,Z7086,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7134,(R u65 Z26 65)⟩,⟨Z736,Z4380,Z736,Z736⟩,⟨(R u65 Z1700 65),(R (R Z5346 u32 32) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6328,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩⟩,⟨⟨(R u65 Z214 65),Z3649,Z7274,(R u65 Z214 65)⟩,⟨(R Z967 u91 91),(R Z4620 u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z5523,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6552,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z3839,Z7453,(R Z461 u14 14)⟩,⟨Z1235,Z5013,Z1235,Z1235⟩,⟨Z2022,Z5753,Z2022,Z2022⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6790,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4198 u87 87),Z7688,(R u78 Z634 78)⟩,⟨(R Z1471 u61 61),(R Z5194 u87 87),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2187,Z6106,Z2187,Z2187⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7003,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3500,Z7170,(R u68 (R u65 Z65 65) 68)⟩,⟨Z752,(R Z4425 u32 32),Z752,Z752⟩,⟨(R Z1763 u114 114),(R Z5391 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2405 48),Z6372,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z281,Z3718,Z7303,Z281⟩,⟨(R u68 Z1012 68),(R Z4906 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R (R Z5576 u63 63) u114 114),Z1942,Z1942⟩,⟨Z2635,Z6610,Z2635,Z2635⟩⟩,⟨⟨Z517,Z4050,Z7474,Z517⟩,⟨Z1302,(R (R Z5072 u63 63) u87 87),Z1302,Z1302⟩,⟨(R u120 Z2066 120),(R Z5831 u63 63),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2891 120),Z6869,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4236 u87 87),Z7737,(R u78 Z685 78)⟩,⟨Z1505,(R Z5225 u87 87),Z1505,Z1505⟩,⟨Z2216,Z6158,Z2216,Z2216⟩,⟨(R (R Z3260 u123 123) u128 128),Z7038,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,Z7195,(R u4 Z154 4)⟩,⟨Z811,(R Z4450 u32 32),Z811,Z811⟩,⟨Z1814,(R (R Z5434 u32 32) u91 91),Z1814,Z1814⟩,⟨Z2446,Z6424,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z339 4),Z3759,Z7385,(R u4 Z339 4)⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨Z1967,(R Z5609 u32 32),Z1967,Z1967⟩,⟨(R u124 Z2701 124),Z6664,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4100 u114 114),Z7513,(R u4 Z557 4)⟩,⟨Z1344,(R Z5102 u32 32),Z1344,Z1344⟩,⟨(R u121 Z2125 121),Z6000,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6911,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4280,Z7766,(R u78 Z701 78)⟩,⟨Z1565,(R Z5259 u87 87),Z1565,Z1565⟩,⟨(R Z2266 u60 60),Z6212,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3601,Z7242,(R u68 Z170 68)⟩,⟨Z890,(R Z4532 u114 114),Z890,Z890⟩,⟨(R u68 Z1851 68),(R (R Z5472 u63 63) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6518,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3793,Z7420,(R u1 Z389 1)⟩,⟨Z1119,(R Z4978 u63 63),Z1119,Z1119⟩,⟨Z1998,Z5663,Z1998,Z1998⟩,⟨(R u117 Z2740 117),Z6740,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z595,Z4150,Z7584,Z595⟩,⟨(R (R Z1417 u32 32) u60 60),Z5128,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6938,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z717,(R Z4328 u91 91),Z7797,Z717⟩,⟨(R u88 Z1637 88),(R Z5319 u91 91),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2321 u61 61),Z6278,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,Z7093,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3422,Z7118,(R u1 Z10 1)⟩,⟨Z722,(R (R Z4348 u91 91) u114 114),Z7812,Z722⟩,⟨(R u88 Z1646 88),Z5329,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2332,Z6298,Z2332,Z2332⟩⟩,⟨⟨Z175,Z3621,Z7251,Z175⟩,⟨(R Z916 u114 114),(R Z4566 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1860 68),(R (R Z5494 u91 91) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2469 48),Z6537,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z415 65),Z3800,Z7437,(R u65 Z415 65)⟩,⟨(R Z1153 u24 24),(R Z4983 u32 32),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2005,Z5675,Z2005,Z2005⟩,⟨(R u117 Z2745 117),Z6758,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4165 u114 114),Z7594,(R Z620 u14 14)⟩,⟨(R u124 Z1435 124),Z5143,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2173,Z6064,Z2173,Z2173⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6946,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,Z7141,(R u65 Z31 65)⟩,⟨Z741,(R Z4397 u114 114),Z741,Z741⟩,⟨Z1729,(R Z5362 u63 63),Z1729,Z1729⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6338,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩⟩,⟨⟨Z244,Z3682,Z7283,Z244⟩,⟨(R u4 Z978 4),(R Z4648 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z5537,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2573,Z6562,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z467 78),Z3866,Z7458,(R u78 Z467 78)⟩,⟨(R u57 Z1254 57),(R Z5035 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2027,(R Z5767 u63 63),Z2027,Z2027⟩,⟨(R u117 Z2789 117),Z6815,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z640,(R Z4208 u87 87),Z7703,Z640⟩,⟨Z1476,(R Z5199 u87 87),Z1476,Z1476⟩,⟨Z2195,Z6126,Z2195,Z2195⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7013,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3530,Z7179,(R u4 (R u1 Z92 1) 4)⟩,⟨Z757,(R Z4432 u32 32),Z757,Z757⟩,⟨Z1787,(R Z5411 u63 63),Z1787,Z1787⟩,⟨Z2414,Z6386,Z2414,Z2414⟩⟩,⟨⟨Z303,Z3725,Z7353,Z303⟩,⟨(R u53 Z1027 53),(R Z4915 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,(R Z5590 u32 32),Z1952,Z1952⟩,⟨(R Z2661 u123 123),Z6632,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z532,Z4060,Z7483,Z532⟩,⟨Z1316,Z5077,Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z5962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z6886,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4256 u91 91),Z7748,(R u78 Z690 78)⟩,⟨Z1527,(R (R Z5234 u63 63) u87 87),Z1527,Z1527⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨Z3323,Z7044,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3579,Z7202,(R u68 Z159 68)⟩,⟨(R u65 Z845 65),Z4474,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5445 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2451 u112 112),Z6442,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3776,Z7400,(R u68 Z361 68)⟩,⟨Z1101,(R Z4952 u91 91),Z1101,Z1101⟩,⟨Z1973,(R Z5620 u32 32),Z1973,Z1973⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4122 u87 87),Z7528,(R u4 Z566 4)⟩,⟨Z1350,Z5107,Z1350,Z1350⟩,⟨Z2140,Z6014,Z2140,Z2140⟩,⟨(R u121 Z2933 121),Z6921,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z706,Z4294,Z7776,Z706⟩,⟨Z1589,(R (R Z5279 u87 87) u114 114),Z1589,Z1589⟩,⟨(R u124 Z2284 124),Z6226,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,Z7122,(R u1 Z17 1)⟩,⟨Z728,(R (R Z4367 u63 63) u91 91),Z7827,Z728⟩,⟨(R u1 Z1663 1),Z5335,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2344,Z6310,Z2344,Z2344⟩⟩,⟨⟨Z199,Z3637,Z7259,Z199⟩,⟨Z935,(R Z4585 u63 63),Z935,Z935⟩,⟨Z1865,(R Z5510 u32 32),Z1865,Z1865⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6542,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z424 65),Z3808,Z7441,(R u65 Z424 65)⟩,⟨(R u120 (R u88 Z1221 88) 120),Z4992,(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨Z2011,(R Z5701 u63 63),Z2011,Z2011⟩,⟨(R u117 Z2750 117),Z6780,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4172,Z7602,(R u78 Z626 78)⟩,⟨(R Z1441 u91 91),(R Z5159 u114 114),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2178,Z6080,Z2178,Z2178⟩,⟨(R u57 Z3014 57),Z6989,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z7149,(R u4 (R u1 Z36 1) 4)⟩,⟨Z745,Z4404,Z745,Z745⟩,⟨Z1738,Z5373,Z1738,Z1738⟩,⟨(R u78 Z2381 78),Z6358,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u78 Z262 78),Z3689,Z7290,(R u78 Z262 78)⟩,⟨(R u4 Z990 4),(R (R Z4690 u63 63) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5551,Z1924,Z1924⟩,⟨Z2585,Z6576,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z479 78),Z3875,Z7463,(R u78 Z479 78)⟩,⟨(R u121 Z1279 121),(R Z5057 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2032 48),Z5791,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2822 53),Z6852,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z651,(R Z4218 u87 87),Z7720,Z651⟩,⟨Z1487,(R (R (R Z5209 u32 32) u87 87) u91 91),Z1487,Z1487⟩,⟨Z2206,Z6138,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7020,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,Z7184,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z785 78),(R Z4437 u32 32),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1791,(R Z5422 u91 91),Z1791,Z1791⟩,⟨Z2439,Z6409,Z2439,Z2439⟩⟩,⟨⟨(R Z328 u87 87),Z3735,Z7365,(R Z328 u87 87)⟩,⟨(R u53 Z1043 53),(R Z4923 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,(R Z5598 u32 32),Z1959,Z1959⟩,⟨Z2670,Z6642,Z2670,Z2670⟩⟩,⟨⟨(R Z544 u91 91),(R Z4069 u32 32),Z7492,(R Z544 u91 91)⟩,⟨Z1330,(R Z5087 u63 63),Z1330,Z1330⟩,⟨(R u57 Z2102 57),Z5976,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z6901,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4261 u32 32),Z7754,(R u78 Z694 78)⟩,⟨(R u78 Z1534 78),(R (R Z5238 u32 32) u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2236 u123 123),Z6196,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3335,Z7048,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,Z7218,(R u68 Z163 68)⟩,⟨Z859,(R Z4490 u114 114),Z859,Z859⟩,⟨(R u4 Z1831 4),(R Z5455 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6498,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3783,Z7408,(R u68 Z371 68)⟩,⟨Z1108,(R Z4956 u91 91),Z1108,Z1108⟩,⟨Z1977,(R (R Z5631 u32 32) u63 63),Z1977,Z1977⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4128,Z7542,(R u68 Z581 68)⟩,⟨Z1363,(R Z5115 u32 32),Z1363,Z1363⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,⟨(R u121 Z2941 121),Z6926,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z710,(R Z4312 u63 63),Z7782,Z710⟩,⟨(R Z1602 u91 91),(R (R Z5306 u63 63) u87 87),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2299,Z6250,Z2299,Z2299⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,Z7126,(R u65 Z22 65)⟩,⟨Z733,(R Z4372 u32 32),Z7843,Z733⟩,⟨(R u65 Z1692 65),(R Z5342 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2348,Z6322,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z208 65),Z3644,Z7263,(R u65 Z208 65)⟩,⟨Z942,Z4592,Z942,Z942⟩,⟨(R u53 Z1885 53),(R (R Z5515 u32 32) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6548,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3833,Z7448,(R u65 Z431 65)⟩,⟨(R u120 (R u88 Z1226 88) 120),(R Z5001 u63 63),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z2016,Z5727,Z2016,Z2016⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6787,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4192 u87 87),Z7620,(R u78 Z631 78)⟩,⟨Z1459,(R (R Z5182 u63 63) u114 114),Z1459,Z1459⟩,⟨Z2184,Z6090,Z2184,Z2184⟩,⟨(R u124 Z3094 124),Z6997,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,Z7160,(R u68 (R u65 Z62 65) 68)⟩,⟨Z749,(R Z4421 u32 32),Z749,Z749⟩,⟨Z1760,(R Z5381 u63 63),Z1760,Z1760⟩,⟨Z2401,Z6366,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z269 78),Z3710,Z7299,(R u78 Z269 78)⟩,⟨(R u68 Z1006 68),(R Z4708 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z5561,Z1935,Z1935⟩,⟨Z2621,Z6596,Z2621,Z2621⟩⟩,⟨⟨Z512,Z3879,Z7469,Z512⟩,⟨Z1293,(R Z5064 u87 87),Z1293,Z1293⟩,⟨(R u120 Z2059 120),(R Z5810 u63 63),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2843 117),Z6860,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4230 u87 87) u114 114),Z7734,(R u78 Z682 78)⟩,⟨Z1498,(R (R Z5222 u32 32) u87 87),Z1498,Z1498⟩,⟨Z2213,Z6148,Z2213,Z2213⟩,⟨Z3257,Z7027,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3563,Z7192,(R u4 Z149 4)⟩,⟨(R u78 Z796 78),(R (R Z4446 u32 32) u114 114),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1803,(R (R Z5431 u32 32) u91 91),Z1803,Z1803⟩,⟨Z2443,Z6416,Z2443,Z2443⟩⟩,⟨⟨(R Z333 u87 87),Z3741,Z7380,(R Z333 u87 87)⟩,⟨(R u117 Z1067 117),(R Z4937 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1964,(R Z5603 u32 32),Z1964,Z1964⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6658,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4087,Z7498,(R u4 Z551 4)⟩,⟨Z1338,(R Z5094 u91 91),Z1338,Z1338⟩,⟨(R u121 Z2119 121),Z5990,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2921 57),Z6907,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4268,Z7759,(R u78 Z698 78)⟩,⟨(R Z1548 u126 126),(R Z5248 u87 87),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R Z2241 u123 123),Z6206,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,Z7223,(R u68 Z167 68)⟩,⟨Z885,(R Z4510 u63 63),Z885,Z885⟩,⟨(R u4 Z1837 4),(R Z5465 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u48 Z2461 48),Z6508,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u68 Z378 68),Z3789,Z7415,(R u68 Z378 68)⟩,⟨(R u88 Z1116 88),Z4967,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1986,Z5653,Z1986,Z1986⟩,⟨(R u117 Z2737 117),Z6725,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4136,Z7562,(R u68 Z589 68)⟩,⟨Z1396,(R (R Z5121 u32 32) u114 114),Z1396,Z1396⟩,⟨Z2159,Z6044,Z2159,Z2159⟩,⟨(R (R u121 Z2945 121) u123 123),Z6935,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z714,(R (R Z4320 u32 32) u91 91),Z7787,Z714⟩,⟨Z1633,(R Z5316 u91 91),Z1633,Z1633⟩,⟨(R Z2318 u61 61),Z6262,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,Z7087,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z7137,(R u65 Z27 65)⟩,⟨Z737,Z4382,Z737,Z737⟩,⟨(R u65 Z1703 65),(R Z5347 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2353,Z6330,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z218 65),Z3651,Z7275,(R u65 Z218 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4626 u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1905 117),Z5527,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6553,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z3840,Z7454,(R Z462 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5015 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2023,(R Z5755 u114 114),Z2023,Z2023⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6798,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4200 u87 87),Z7691,(R u78 Z635 78)⟩,⟨(R Z1472 u61 61),(R (R Z5195 u32 32) u87 87),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2188,Z6110,Z2188,Z2188⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7005,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3503,Z7173,Z88⟩,⟨Z753,(R Z4426 u32 32),Z753,Z753⟩,⟨(R Z1764 u114 114),Z5392,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u48 Z2406 48),Z6374,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z289,Z3719,Z7304,Z289⟩,⟨(R u88 (R u68 Z1013 68) 88),Z4907,(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨Z1945,(R Z5580 u63 63),Z1945,Z1945⟩,⟨Z2639,Z6614,Z2639,Z2639⟩⟩,⟨⟨Z518,Z4052,Z7475,Z518⟩,⟨Z1305,(R Z5073 u91 91),Z1305,Z1305⟩,⟨(R u120 Z2068 120),(R (R Z5856 u63 63) u114 114),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6870,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4250 u63 63) u87 87),Z7738,(R u78 Z686 78)⟩,⟨(R u62 Z1507 62),(R Z5226 u87 87),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨(R Z3263 u123 123),Z7039,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3574,Z7196,(R u4 Z155 4)⟩,⟨(R u1 Z814 1),(R Z4452 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,(R (R Z5435 u32 32) u91 91),Z1815,Z1815⟩,⟨Z2447,Z6426,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z341 4),Z3761,Z7388,(R u4 Z341 4)⟩,⟨Z1081,Z4943,Z1081,Z1081⟩,⟨Z1968,(R (R Z5611 u32 32) u114 114),Z1968,Z1968⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6666,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4101,Z7518,(R u4 Z560 4)⟩,⟨Z1346,Z5103,Z1346,Z1346⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6912,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4284,Z7769,(R u78 Z702 78)⟩,⟨Z1567,(R Z5263 u87 87),Z1567,Z1567⟩,⟨(R u124 Z2271 124),Z6214,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3602,Z7244,(R u68 Z171 68)⟩,⟨Z895,Z4536,Z895,Z895⟩,⟨(R u68 Z1853 68),(R (R Z5480 u63 63) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2465 48),Z6522,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3794,Z7421,(R u1 Z392 1)⟩,⟨Z1127,(R Z4979 u32 32),Z1127,Z1127⟩,⟨Z2001,Z5664,Z2001,Z2001⟩,⟨(R u117 Z2741 117),Z6744,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z599,Z4154,Z7585,Z599⟩,⟨(R (R Z1419 u32 32) u60 60),Z5130,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2166,Z6058,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6940,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z718,(R Z4332 u91 91),Z7799,Z718⟩,⟨Z1638,(R Z5322 u91 91),Z1638,Z1638⟩,⟨Z2322,Z6282,Z2322,Z2322⟩,⟨Z3415,Z7096,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3424,Z7119,(R u1 Z11 1)⟩,⟨Z723,(R Z4349 u91 91),Z7813,Z723⟩,⟨(R u88 Z1649 88),Z5330,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2334,Z6306,Z2334,Z2334⟩⟩,⟨⟨(R u1 Z176 1),Z3632,Z7252,(R u1 Z176 1)⟩,⟨Z917,(R Z4568 u114 114),Z917,Z917⟩,⟨(R u68 Z1862 68),(R (R (R Z5498 u63 63) u91 91) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6538,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3801,Z7438,(R u65 Z418 65)⟩,⟨(R Z1154 u24 24),(R (R Z4985 u32 32) u114 114),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2007,(R Z5679 u63 63),Z2007,Z2007⟩,⟨(R u117 Z2747 117),Z6760,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4166 u114 114),Z7595,(R Z621 u14 14)⟩,⟨(R u124 Z1436 124),(R Z5147 u63 63),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2174,Z6070,Z2174,Z2174⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6962,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7142,(R u65 Z32 65)⟩,⟨Z742,(R Z4398 u114 114),Z742,Z742⟩,⟨Z1734,Z5364,Z1734,Z1734⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6340,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩⟩,⟨⟨(R Z249 u14 14),Z3683,Z7284,(R Z249 u14 14)⟩,⟨(R u4 Z980 4),(R Z4673 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R Z5541 u63 63),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2576,Z6564,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z472 78),Z3868,Z7459,(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z5042 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2028,(R Z5774 u114 114),Z2028,Z2028⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨Z641,(R Z4212 u87 87),Z7708,Z641⟩,⟨Z1478,(R (R Z5202 u87 87) u114 114),Z1478,Z1478⟩,⟨Z2196,Z6129,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7014,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,Z7180,(R u68 (R u65 Z115 65) 68)⟩,⟨Z758,(R Z4433 u32 32),Z758,Z758⟩,⟨Z1788,(R Z5419 u91 91),Z1788,Z1788⟩,⟨Z2416,Z6390,Z2416,Z2416⟩⟩,⟨⟨Z307,Z3726,Z7358,Z307⟩,⟨(R u53 Z1032 53),(R Z4920 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R (R Z5592 u32 32) u114 114),Z1954,Z1954⟩,⟨(R Z2663 u123 123),Z6634,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4063 u91 91),Z7484,(R Z540 u91 91)⟩,⟨Z1317,Z5078,Z1317,Z1317⟩,⟨(R u57 Z2089 57),Z5966,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z6890,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R u78 Z691 78),Z4258,Z7749,(R u78 Z691 78)⟩,⟨Z1528,(R (R Z5235 u32 32) u87 87),Z1528,Z1528⟩,⟨Z2226,Z6182,Z2226,Z2226⟩,⟨Z3325,Z7045,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3582,Z7205,(R u68 Z160 68)⟩,⟨(R u65 Z849 65),Z4476,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5446 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2452 u112 112),Z6493,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3778,Z7401,(R u68 Z365 68)⟩,⟨(R u88 Z1103 88),(R (R Z4953 u32 32) u91 91),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1974,(R (R Z5624 u32 32) u63 63),Z1974,Z1974⟩,⟨(R u53 Z2726 53),Z6690,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4124 u87 87),Z7533,(R u68 Z574 68)⟩,⟨Z1351,(R Z5109 u114 114),Z1351,Z1351⟩,⟨Z2147,Z6018,Z2147,Z2147⟩,⟨(R u121 Z2934 121),Z6922,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z707,Z4296,Z7777,Z707⟩,⟨Z1595,(R (R Z5291 u63 63) u87 87),Z1595,Z1595⟩,⟨(R Z2290 u112 112),Z6234,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z7123,(R u1 Z18 1)⟩,⟨Z730,(R (R Z4368 u63 63) u91 91),Z7833,Z730⟩,⟨(R u1 Z1674 1),(R Z5339 u63 63),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z202 65),Z3639,Z7260,(R u65 Z202 65)⟩,⟨Z938,(R Z4586 u63 63),Z938,Z938⟩,⟨Z1871,(R Z5511 u32 32),Z1871,Z1871⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6544,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z427 65),Z3809,Z7442,(R u65 Z427 65)⟩,⟨(R u88 Z1222 88),Z4993,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2012,Z5712,Z2012,Z2012⟩,⟨(R u117 Z2751 117),Z6782,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4186 u63 63),Z7608,(R u78 Z627 78)⟩,⟨Z1447,(R Z5164 u63 63),Z1447,Z1447⟩,⟨Z2180,Z6082,Z2180,Z2180⟩,⟨(R u57 Z3015 57),Z6992,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,Z7155,(R u4 (R u1 Z37 1) 4)⟩,⟨Z746,(R Z4418 u63 63),Z746,Z746⟩,⟨Z1739,Z5374,Z1739,Z1739⟩,⟨(R u78 Z2383 78),Z6361,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z263 78),Z3691,Z7296,(R u78 Z263 78)⟩,⟨(R u68 Z999 68),(R (R Z4692 u63 63) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1929,(R Z5553 u114 114),Z1929,Z1929⟩,⟨Z2613,Z6578,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z485 78),Z3876,Z7464,(R u78 Z485 78)⟩,⟨(R u121 Z1280 121),(R (R Z5058 u87 87) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2045 48),(R Z5795 u63 63),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6853,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4220 u87 87),Z7727,(R u78 Z679 78)⟩,⟨Z1495,(R (R Z5211 u87 87) u91 91),Z1495,Z1495⟩,⟨Z2207,Z6140,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3173 62) 64),Z7022,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3539,Z7185,(R u4 Z143 4)⟩,⟨(R u78 Z786 78),(R Z4438 u32 32),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1796,(R (R Z5425 u91 91) u114 114),Z1796,Z1796⟩,⟨Z2440,Z6410,Z2440,Z2440⟩⟩,⟨⟨Z329,Z3737,Z7366,Z329⟩,⟨(R u117 Z1056 117),(R Z4925 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5599 u32 32),Z1961,Z1961⟩,⟨(R Z2690 u60 60),Z6646,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4072 u32 32),Z7495,(R Z545 u91 91)⟩,⟨Z1335,(R Z5088 u91 91),Z1335,Z1335⟩,⟨(R u121 Z2112 121),Z5978,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2917 57),Z6902,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4262 u32 32),Z7755,(R u78 Z695 78)⟩,⟨(R u78 Z1538 78),(R (R Z5239 u32 32) u87 87),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2238 u123 123),Z6197,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3337,Z7049,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,Z7220,(R u68 Z164 68)⟩,⟨Z864,(R Z4491 u114 114),Z864,Z864⟩,⟨(R u4 Z1833 4),(R Z5456 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u48 Z2458 48),Z6500,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),Z3784,Z7412,(R u88 (R u68 Z372 68) 88)⟩,⟨(R u88 Z1113 88),(R (R Z4960 u91 91) u114 114),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z1978,(R (R Z5638 u32 32) u114 114),Z1978,Z1978⟩,⟨(R u53 Z2732 53),Z6718,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4130 u91 91),Z7549,(R u68 Z583 68)⟩,⟨Z1364,(R Z5116 u32 32),Z1364,Z1364⟩,⟨Z2154,Z6036,Z2154,Z2154⟩,⟨(R u121 Z2942 121),Z6928,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z711,(R Z4314 u91 91),Z7783,Z711⟩,⟨(R Z1603 u87 87),(R Z5313 u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2308,Z6253,Z2308,Z2308⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,Z7128,(R u65 Z24 65)⟩,⟨Z734,Z4374,Z7844,Z734⟩,⟨(R u65 Z1694 65),(R Z5343 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2349 48),Z6324,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3645,Z7267,(R u65 Z212 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4600 u114 114),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u53 Z1891 53),(R Z5516 u32 32),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6549,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z436,Z3835,Z7449,Z436⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5007,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2018,(R Z5731 u63 63),Z2018,Z2018⟩,⟨(R u53 Z2759 53),Z6788,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4194 u87 87) u91 91),Z7623,(R u78 Z632 78)⟩,⟨(R Z1469 u61 61),(R Z5186 u63 63),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2185,Z6094,Z2185,Z2185⟩,⟨(R u124 Z3098 124),Z6998,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3496,Z7167,(R u68 (R u65 Z63 65) 68)⟩,⟨Z750,(R Z4422 u32 32),Z750,Z750⟩,⟨(R Z1761 u114 114),Z5382,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2402 48),Z6368,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3712,Z7301,(R u78 Z274 78)⟩,⟨(R u88 (R u68 Z1008 68) 88),(R Z4904 u87 87),(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨Z1937,(R Z5565 u63 63),Z1937,Z1937⟩,⟨Z2623,Z6602,Z2623,Z2623⟩⟩,⟨⟨Z514,Z3881,Z7470,Z514⟩,⟨Z1299,(R Z5065 u87 87),Z1299,Z1299⟩,⟨Z2060,(R Z5823 u114 114),Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z6863,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4232 u87 87) u114 114),Z7735,(R u78 Z683 78)⟩,⟨Z1499,(R Z5223 u87 87),Z1499,Z1499⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R (R Z3258 u123 123) u128 128),Z7028,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,Z7193,(R u4 Z152 4)⟩,⟨(R u78 Z798 78),(R (R Z4448 u32 32) u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1808,(R (R Z5432 u32 32) u91 91),Z1808,Z1808⟩,⟨Z2444,Z6418,Z2444,Z2444⟩⟩,⟨⟨Z334,Z3756,Z7383,Z334⟩,⟨(R u117 Z1069 117),Z4938,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,(R (R Z5607 u32 32) u63 63),Z1965,Z1965⟩,⟨(R u120 Z2698 120),Z6660,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4091,Z7499,(R u4 Z554 4)⟩,⟨Z1339,(R (R Z5096 u91 91) u114 114),Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z5994,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6908,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4272,Z7760,(R u78 Z699 78)⟩,⟨Z1553,(R Z5249 u87 87),Z1553,Z1553⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,Z7224,(R u68 Z168 68)⟩,⟨Z887,(R Z4512 u63 63),Z887,Z887⟩,⟨(R u4 Z1838 4),(R (R Z5467 u91 91) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6510,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),Z3791,Z7417,(R u88 (R u68 Z379 68) 88)⟩,⟨(R u88 Z1117 88),(R Z4973 u114 114),(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨Z1990,Z5654,Z1990,Z1990⟩,⟨(R u117 Z2738 117),Z6728,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,Z7578,(R u68 Z590 68)⟩,⟨Z1397,(R Z5122 u32 32),Z1397,Z1397⟩,⟨Z2161,Z6046,Z2161,Z2161⟩,⟨Z2946,Z6936,Z2946,Z2946⟩⟩,⟨⟨Z715,(R Z4322 u91 91),Z7788,Z715⟩,⟨(R u88 Z1634 88),(R Z5317 u91 91),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2319 u61 61),Z6266,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3390,Z7091,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,Z7138,(R u65 Z28 65)⟩,⟨Z738,Z4384,Z738,Z738⟩,⟨Z1706,(R (R Z5351 u32 32) u63 63),Z1706,Z1706⟩,⟨(R u62 Z2354 62),Z6332,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u65 Z219 65),Z3671,Z7278,(R u65 Z219 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4628 u114 114),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1907 117),(R Z5531 u63 63),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6554,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z464,Z3841,Z7455,Z464⟩,⟨(R u57 Z1242 57),(R Z5020 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,(R Z5760 u63 63),Z2024,Z2024⟩,⟨(R u53 Z2763 53),Z6802,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z637,(R (R Z4202 u32 32) u87 87),Z7699,Z637⟩,⟨(R Z1473 u61 61),(R Z5196 u87 87),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7006,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,Z7175,(R u4 (R u1 Z89 1) 4)⟩,⟨Z754,(R Z4428 u32 32),Z754,Z754⟩,⟨Z1765,(R Z5396 u63 63),Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6378,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z291,Z3721,Z7317,Z291⟩,⟨(R u88 (R u68 Z1015 68) 88),(R Z4908 u32 32),(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨Z1948,(R Z5587 u32 32),Z1948,Z1948⟩,⟨Z2649,Z6618,Z2649,Z2649⟩⟩,⟨⟨Z520,(R Z4055 u87 87),Z7476,Z520⟩,⟨Z1310,Z5074,Z1310,Z1310⟩,⟨(R u120 Z2072 120),Z5914,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6871,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4251 u63 63) u87 87),Z7739,(R u78 Z687 78)⟩,⟨(R u62 Z1509 62),(R Z5227 u87 87),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3575,Z7197,(R u4 Z156 4)⟩,⟨Z833,(R (R Z4465 u32 32) u63 63),Z833,Z833⟩,⟨Z1816,(R (R (R Z5437 u32 32) u91 91) u114 114),Z1816,Z1816⟩,⟨(R Z2448 u112 112),Z6428,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3762,Z7389,(R u4 Z345 4)⟩,⟨Z1093,(R Z4946 u114 114),Z1093,Z1093⟩,⟨Z1970,(R (R Z5616 u32 32) u63 63),Z1970,Z1970⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6674,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4104,Z7522,(R u4 Z561 4)⟩,⟨Z1347,Z5104,Z1347,Z1347⟩,⟨(R u121 Z2128 121),Z6006,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6913,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4289 u114 114),Z7771,(R u78 Z703 78)⟩,⟨Z1570,(R (R Z5267 u63 63) u87 87),Z1570,Z1570⟩,⟨(R u124 Z2276 124),Z6218,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3603,Z7245,(R u68 Z172 68)⟩,⟨(R Z913 u114 114),(R Z4552 u63 63),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1854 68),(R (R Z5482 u91 91) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6533,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3795,Z7434,(R u1 Z396 1)⟩,⟨Z1146,(R Z4980 u32 32),Z1146,Z1146⟩,⟨Z2002,(R Z5671 u63 63),Z2002,Z2002⟩,⟨(R u117 Z2742 117),Z6745,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z615,Z4156,Z7588,Z615⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5137 u63 63),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2167,Z6060,Z2167,Z2167⟩,⟨(R u57 Z2954 57),Z6941,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z719,(R Z4336 u91 91),Z7801,Z719⟩,⟨(R u88 Z1640 88),(R (R Z5326 u63 63) u91 91),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2323,Z6286,Z2323,Z2323⟩,⟨Z3417,Z7097,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36943 ok36943)
