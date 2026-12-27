import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9445881521099734106302) (lf 7010510428015306260502) (lf 90117)) (node (lf 1297089471455625232) (lf 1135009369605242938) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178124557991190806554) (lf 138550679928886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 16845635616) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646745) (lf 3260711) (lf 91270202834976) (lf 1646745)) (node (lf 2751782949) (lf 963886877550231636) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 14362001486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260004) (lf 15235317828) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1204243) (lf 3424599) (lf 7010609516003201613862) (lf 1204243)) (node (lf 8707709976289488437388) (lf 8264979109117012951084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 1144034160575987790) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 96766418878476) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 783720902088310828) (lf 114361826410556) (lf 50031738707979)) (node (lf 101716973740181) (lf 9371909855430677545006) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 1022399588314824718) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007221) (lf 107761669537806) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335431) (lf 3482023) (lf 8191201127926667378710) (lf 1335431)) (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 8486466144289054965814) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603743) (lf 124805576458276) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3424567) (lf 114359947362336) (lf 13624270987)) (node (lf 828759099802173604) (lf 1008923973335646294) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035937878814244998) (lf 125358687682646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 124808529248336) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801122323) (lf 3408225) (lf 1153043561538371622) (lf 46732801122323)) (node (lf 131404458762415) (lf 1026915279751987244) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412365) (lf 9371981933915436531796) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040730801) (lf 891789699013197836) (lf 16040730801) (lf 16040730801))) (node (node (lf 14698373275) (lf 1144008872278605868) (lf 122058542137406) (lf 14698373275)) (node (lf 34638441930775) (lf 9371783757939645825076) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 1022401787740766228) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023639) (lf 82473304375316) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1351813) (lf 3244303) (lf 122055857782806) (lf 1351813)) (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 119859250413626) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 1022425978875985968) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046280383705464964) (lf 3490115) (lf 792723701350400036) (lf 7527046280383705464964)) (node (lf 12550758539) (lf 1144034161046044762) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 138553901154406) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 5903597691702104670220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 3359083) (lf 891809490222497840) (lf 10256777027746147745798)) (node (lf 11879702701) (lf 9371954890327439704108) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 6936651389728249266190) (lf 974931) (lf 974931))) (node (node (lf 103364831641740) (lf 12080701492) (lf 17181474884) (lf 103364831641740)) (node (lf 105015642742935) (lf 1026919677798498356) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 1022405086409916438) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753999134904) (lf 101165002326036) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 335897) (lf 3195163) (lf 1153025968546758682) (lf 335897)) (node (lf 88859811120682653817520134) (lf 116557158711374) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 8265123232001670463546) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1022425979681292348) (lf 843875) (lf 843875))) (node (node (lf 2214731789) (lf 3440975) (lf 118758262374436) (lf 2214731789)) (node (lf 103915460059277) (lf 1144039658738401380) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 9371972922318135263308) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 6789095450437302304780) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 3375485) (lf 12348883000) (lf 5972893717)) (node (lf 12282388643) (lf 117659421818926) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1022401787203895308) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 7010510423617259749390) (lf 2056403) (lf 2056403))) (node (node (lf 14966841499) (lf 12214919222) (lf 17181573200) (lf 14966841499)) (node (lf 101717107974313) (lf 9371954894725486215220) (lf 101717107974313) (lf 101717107974313)) (node (lf 8265118743802991411352) (lf 1022425977399590938) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 14020088513050675347516) (lf 9932963860) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286731) (lf 2105599) (lf 7010555464011580047382) (lf 286731)) (node (lf 1843361) (lf 13690830855) (lf 1843361) (lf 1843361)) (node (lf 103916399648923) (lf 8265060179407863906358) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1022408385884373028) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1006739467) (lf 3408175) (lf 96767761055776) (lf 1006739467)) (node (lf 3288670245) (lf 1026937272199315540) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167501956) (lf 15435874382) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427989127239) (lf 1022435875957178438) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1812127763) (lf 3227993) (lf 104464745218086) (lf 1812127763)) (node (lf 34637904994319) (lf 117659287601196) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027648652) (lf 1035953265466703950) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927727) (lf 7969840193544191967244) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 11543814188) (lf 122058407919676) (lf 1269899)) (node (lf 101716973625493) (lf 9298194936729743179822) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547861) (lf 1153030365788028942) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1153025968278323222) (lf 1597579)) (node (lf 1351717) (lf 14630838362) (lf 1351717) (lf 1351717)) (node (lf 16980091067) (lf 9298140897932261146678) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 1022421580158320678) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155085) (lf 3309881) (lf 122056528871456) (lf 1155085)) (node (lf 3959791659) (lf 1035945571099918422) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 123159932829786) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 1022439175700070488) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 3375461) (lf 7010609521500759752752) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 8486457131592242069548) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 9371927891819419615318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248690353) (lf 1153035863212032012) (lf 17248690353) (lf 17248690353))) (node (node (lf 10403094669) (lf 837765197128482862) (lf 7674737355146901635140) (lf 10403094669)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 1022418280415428628) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783927) (lf 7969687075554907602964) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 188423) (lf 3195157) (lf 140747555536918) (lf 188423)) (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 138550948364346) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441489) (lf 1022439173015715888) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81605370723237347941498886) (lf 3293509) (lf 7010609514903689986084) (lf 81605370723237347941498886)) (node (lf 33538393350181) (lf 1026943869403299936) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 1008918473160114252) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 7305550241306580729868) (lf 1941707) (lf 1941707))) (node (node (lf 12282159251) (lf 3285391) (lf 122057602613296) (lf 12282159251)) (node (lf 11879686289) (lf 98967723868206) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 9372081016405773746266) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 8191029986742780477454) (lf 679987) (lf 679987))) (node (node (lf 14966595739) (lf 963869285229969460) (lf 1153035867104346182) (lf 14966595739)) (node (lf 9076653869361651925142) (lf 7896161325630509187124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 1022420479572934678) (lf 123709622509781) (lf 123709622509781)) (node (lf 140753864687800) (lf 8191201126827155750932) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 1187975) (lf 3211553) (lf 108861986488346) (lf 1187975)) (node (lf 127005338443943) (lf 119855827861582) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 9298185936127558189114) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 15235252284) (lf 1892579) (lf 1892579))) (node (node (lf 5436088337) (lf 3211601) (lf 17181212708) (lf 5436088337)) (node (lf 103915728511117) (lf 1144052852877934716) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 963886874261880910) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 7674566187574735667212) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893333) (lf 3473789) (lf 7305766440476973973564) (lf 10268893333)) (node (lf 6863008549520194945170) (lf 126455514972206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544182333624451366932) (lf 1022413881831981068) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 6936768483318561112078) (lf 1728691) (lf 1728691))) (node (node (lf 14966841487) (lf 1026920779524898870) (lf 14496366680) (lf 14966841487)) (node (lf 12416639129) (lf 102266795671606) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844703002650) (lf 1022439171539320858) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436585663037500) (lf 7231817313704694988822) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 548899) (lf 17249050849) (lf 7969822184643240591382) (lf 548899)) (node (lf 15100813457) (lf 638983) (lf 15100813457) (lf 15100813457)) (node (lf 9224218816401005428890) (lf 963870381587415094) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 1022421580024102948) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 2885902347) (lf 3244337) (lf 103364830920736) (lf 2885902347)) (node (lf 7046832169) (lf 1035944471588290644) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 119860995244116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 124807858159686) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161191059) (lf 3391835) (lf 891803992664358950) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 126455380754476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784527) (lf 1144052852273938510) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958119) (lf 104463000387596) (lf 1958119) (lf 1958119))) (node (node (lf 14698111123) (lf 94566926106668) (lf 107764890763326) (lf 14698111123)) (node (lf 6936804533563976614036) (lf 819754093462863924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65427317907527) (lf 1022425976594284558) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800679) (lf 118756785979406) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 891795196571336726) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135011022429913260) (lf 9371972910223507357750) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018337) (lf 1022435873809694758) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 7674593222366639472676) (lf 9887797121270329483268)) (node (lf 11745468587) (lf 1144031961552699399) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 139652607492186) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1859688) (lf 892971) (lf 892971))) (node (node (lf 14295408787) (lf 3408231) (lf 8191201142220318539824) (lf 14295408787)) (node (lf 8781505959783715618958) (lf 8486466138791496826924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 9371954913417183887446) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153052362329948336) (lf 9396092940) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12684894357) (lf 954858787440328750) (lf 7969930296323065118788) (lf 12684894357)) (node (lf 101717107957927) (lf 126455917625396) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1022431474555158548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001689) (lf 87970862596116) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1237127) (lf 3326229) (lf 96767358402586) (lf 1237127)) (node (lf 8412526040113556504708) (lf 963882479369502796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 1008908577555464250) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909264) (lf 1022425979412856888) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745239183) (lf 3260743) (lf 1153024869706203172) (lf 11745239183)) (node (lf 90673421238059478307651620) (lf 1144037459580928096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 8412670172889455689804) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 639588119879991308) (lf 1958091) (lf 1958091))) (node (node (lf 7896026202252887867526) (lf 3424627) (lf 7010609525898806263864) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 9371756733043346669614) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 9298194966416557129828) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 6493974567954688507918) (lf 2007267) (lf 2007267))) (node (node (lf 12819112079) (lf 1035926879402246196) (lf 13288407110) (lf 12819112079)) (node (lf 1515577) (lf 8043744285419708792884) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 15234940950) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 1153025968144105492) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1187973) (lf 3522851) (lf 122056126218266) (lf 1187973)) (node (lf 127005875298467) (lf 125353386082382) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 117661435084876) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430971941) (lf 124807187071036) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11879456911) (lf 3375445) (lf 7010555472807673069606) (lf 11879456911)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124496039062568972) (lf 981902372551442510) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2072813) (lf 7231862344203410636812) (lf 2072813) (lf 2072813))) (node (node (lf 10805780629) (lf 3383707) (lf 8191210156016643063868) (lf 10805780629)) (node (lf 31339638464533) (lf 963865983540903982) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 1022425976460066828) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 7305739393590442262542) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581619568782) (lf 12482723845) (lf 14899019870) (lf 999903581619568782)) (node (lf 1531963) (lf 112162400469046) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 1022413883174158368) (lf 122610245066955) (lf 122610245066955)) (node (lf 1139548161054703804) (lf 6125039690877872898070) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 7305757412386998288406) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 14227767303) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860085) (lf 8486457137089800208438) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357932668993614) (lf 1022435873675477028) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 11476770955) (lf 3473717) (lf 7969885240535582031904) (lf 11476770955)) (node (lf 12416524455) (lf 1144030862645379156) (lf 12416524455) (lf 12416524455)) (node (lf 127007083520195) (lf 138552693194836) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 15235416144) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 3539291) (lf 118758396592166) (lf 12013756563)) (node (lf 97318524510351) (lf 8265060173910305767468) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 9298140914424935563348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 7674737324360576057356) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627475) (lf 981879285692973100) (lf 114361960628286) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 9371765743541136310324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 16845488142) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 1153043559927758862) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 303109) (lf 3260685) (lf 1153035863883120662) (lf 303109)) (node (lf 95119098552483) (lf 15435874309) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738332016672) (lf 124805710676006) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552835723) (lf 3195197) (lf 7010555471708161441828) (lf 112711552835723)) (node (lf 11745452195) (lf 1026940570734198874) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 139653010145376) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 124809468772446) (lf 909355) (lf 909355))) (node (node (lf 7822230218758660702340) (lf 3228009) (lf 855780693203468336) (lf 7822230218758660702340)) (node (lf 11215841098488869093392) (lf 8486484153190006341676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 9298194958719975735382) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 1153002877996924942) (lf 958563) (lf 958563))) (node (node (lf 87971266199692) (lf 1144009971924451374) (lf 8191327254005001420868) (lf 87971266199692)) (node (lf 135802505339063) (lf 8043699249423435006004) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 1022439171136667668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 7010510426915794632724) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 335879) (lf 3277079) (lf 7305766421785276301338) (lf 335879)) (node (lf 56628003266595) (lf 1135019265209892940) (lf 56628003266595) (lf 56628003266595)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397715736690848) (lf 16845832248) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1140973581) (lf 3457357) (lf 107763145932836) (lf 1140973581)) (node (lf 103915728511147) (lf 1035953267681312868) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 9371927886321861476428) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 7010438364923710062604) (lf 2056395) (lf 2056395))) (node (node (lf 3825410071) (lf 3252619) (lf 104465953177656) (lf 3825410071)) (node (lf 12550840499) (lf 102266258800686) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 124805710831654) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1153009475066789902) (lf 2023651) (lf 2023651))) (node (node (lf 12819062935) (lf 1144013270459334708) (lf 118761215164496) (lf 12819062935)) (node (lf 1405154423445291048) (lf 8265123228703135580212) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14564368585) (lf 1022407285701640218) (lf 14564368585) (lf 14564368585)) (node (lf 2056379) (lf 114359142055956) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253521) (lf 3260709) (lf 7969732118148251156512) (lf 1253521)) (node (lf 8486322021408760414342) (lf 139646903238734) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 126457528238156) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 1022439173955239998) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940557) (lf 3490133) (lf 6936804525309719674918) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 7527091331768779194412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 1008926169741606990) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 91268860657676) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 3506559) (lf 7969885255928744820796) (lf 14563942553)) (node (lf 93091568025196665124454420) (lf 7896161322331974303790) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 16845471756) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 7969840194643703595022) (lf 7852433461) (lf 7852433461))) (node (node (lf 158331889188880) (lf 954865384510095418) (lf 158331889188880) (lf 158331889188880)) (node (lf 94905178124558541550665770) (lf 119858981978166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 1022425977802244128) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902398014) (lf 87970996813846) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099733975230) (lf 7305658333195195957270) (lf 90119)) (node (lf 1297089471455625232) (lf 1144016568994218042) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105016045559987) (lf 139650191573046) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 1022439171941974048) (lf 1826911) (lf 1826911))) (node (node (lf 1646761) (lf 3309863) (lf 7305703374689027883040) (lf 1646761)) (node (lf 3288670247) (lf 981901275925528660) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 14630469710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 16845930564) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1543675923) (lf 3490135) (lf 7674692302657953431590) (lf 1543675923)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1035951066443415630) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 8191147079233580695564) (lf 1957999) (lf 1957999))) (node (node (lf 1270046982567772170) (lf 810742499852582956) (lf 118759872987196) (lf 1270046982567772170)) (node (lf 103915996995749) (lf 8265123225404600696878) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098995421161226388) (lf 1022401787338113038) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 7674737325460087685134) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597575) (lf 3514795) (lf 7305766419586253045782) (lf 1597575)) (node (lf 12013854883) (lf 14362402902) (lf 12013854883) (lf 12013854883)) (node (lf 12685107381) (lf 9298122883533751631926) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 1022413883576811558) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11476885643) (lf 3473719) (lf 1153035864554209312) (lf 11476885643)) (node (lf 1400875) (lf 1026938371710943318) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 126458199326806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 140752723771472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801155093) (lf 3440993) (lf 140748629278758) (lf 46732801155093)) (node (lf 131403519221903) (lf 1135001672419491884) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523155985) (lf 9372081013107238862932) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248919761) (lf 114358605185036) (lf 17248919761) (lf 17248919761))) (node (node (lf 10805797013) (lf 1144008871808172039) (lf 12751536190) (lf 10805797013)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1022405086275698708) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023607) (lf 1153003977911222292) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1613957) (lf 3260687) (lf 10067181590) (lf 1613957)) (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 123157785346106) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 1022431476434206768) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1171471) (lf 3178821) (lf 6936804524210208047140) (lf 1171471)) (node (lf 6862972516324592599178) (lf 1144034161180262490) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 139653412798566) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 6124958620587021942796) (lf 1958125) (lf 1958125))) (node (node (lf 10256777044238889312262) (lf 3391851) (lf 114361021104176) (lf 10256777044238889312262)) (node (lf 11879702697) (lf 9298194935630231552044) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 8486529214475047567450) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7305586271203111387150) (lf 974899) (lf 974899))) (node (node (lf 10805797015) (lf 98964972617780) (lf 7969930297422576746566) (lf 10805797015)) (node (lf 135802505322647) (lf 1035926877187457076) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691760790363645214744) (lf 1022407285433204758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760913395896) (lf 7010609506107596963860) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 598041) (lf 3244315) (lf 7969876230037792391194) (lf 598041)) (node (lf 96218610196643) (lf 117656670355534) (lf 96218610196643) (lf 96218610196643)) (node (lf 8338874188302428700867) (lf 9298140900131284402234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 1022431477239513148) (lf 811075) (lf 811075))) (node (node (lf 3288473613) (lf 3457359) (lf 8191327236412815376420) (lf 3288473613)) (node (lf 103915728511141) (lf 1135033558995271782) (lf 103915728511141) (lf 103915728511141)) (node (lf 981896882577490058) (lf 9298194953222417596492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501029) (lf 8191048000041778364428) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825475609) (lf 3391869) (lf 999900279326097464) (lf 3825475609)) (node (lf 12282388627) (lf 119858445107246) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1022405085738827788) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 7305658328797149446158) (lf 2056371) (lf 2056371))) (node (node (lf 12819030159) (lf 100064484245558) (lf 1153043564356943952) (lf 12819030159)) (node (lf 101717107974297) (lf 9371972909123995729972) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 1022431474957811738) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756220) (lf 17181081620) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 548875) (lf 17249067233) (lf 96767089967126) (lf 548875)) (node (lf 15100813465) (lf 13691314252) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150620029098) (lf 8486421108292781178934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001999) (lf 1022413883442593828) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1812045835) (lf 3457327) (lf 7969822190140798730272) (lf 1812045835)) (node (lf 3825541157) (lf 1026937269984591879) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 16912449614) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 15235334214) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 3277145) (lf 8191210143922015158310) (lf 10134659219)) (node (lf 34637770743823) (lf 119858310889516) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784583) (lf 1135032458745249870) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 103363488743436) (lf 8523735119) (lf 8523735119))) (node (node (lf 1532059) (lf 11543085063) (lf 12617318460) (lf 1532059)) (node (lf 134702591025317) (lf 9371981913024715604014) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317923927) (lf 1022413881966198798) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443547829) (lf 114358739402766) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 3227913) (lf 107762206408726) (lf 1335443)) (node (lf 29140078338083) (lf 15033171973) (lf 29140078338083) (lf 29140078338083)) (node (lf 12685058221) (lf 9371927874227233570870) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479638) (lf 1022424878693253158) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 42334217707533) (lf 3326265) (lf 10738270240) (lf 42334217707533)) (node (lf 3154468899) (lf 1135024762768031830) (lf 3154468899) (lf 3154468899)) (node (lf 4899528773) (lf 125358956118106) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 124809066119256) (lf 893027) (lf 893027))) (node (node (lf 10182981059645284720644) (lf 3424613) (lf 7674692308155511570480) (lf 10182981059645284720644)) (node (lf 8781505959783715651750) (lf 9371900847131911159852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 8412724221582542372950) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140753462198480) (lf 118756651761676) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12684845205) (lf 11678031918) (lf 108864805060676) (lf 12684845205)) (node (lf 93696104703966975552176150) (lf 119858847760436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631447) (lf 1022420479438716948) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 1153006176934510612) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3227925) (lf 87971265249306) (lf 319495)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 139650460008506) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 124806381764656) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9961593105863934074886) (lf 3342661) (lf 7969840206738331500580) (lf 9961593105863934074886)) (node (lf 26941055082509) (lf 1035951068658057312) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819716) (lf 1035940071326990412) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941675) (lf 7674485122781442850828) (lf 1941675) (lf 1941675))) (node (node (lf 14429642899) (lf 3482023) (lf 11812012080) (lf 14429642899)) (node (lf 797232803100295312) (lf 7822230230848925761582) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586579) (lf 9371972933313251541088) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 1153003977508569102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805764239) (lf 963869285364187188) (lf 118760544075846) (lf 10805764239)) (node (lf 9076626847213796245654) (lf 8412670159695316156468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 1022425977131155478) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 7305766418486741418004) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253511) (lf 3244321) (lf 7969930273233320935450) (lf 1253511)) (node (lf 127005875314855) (lf 123154228576334) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926090784102505085681668) (lf 9372080998813587701818) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 16845865020) (lf 1859779) (lf 1859779))) (node (node (lf 5436219409) (lf 3244369) (lf 1153043561404153892) (lf 5436219409)) (node (lf 130304812916909) (lf 95669054717996) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386436) (lf 1035944469373550670) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 7969714092754625363980) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780631) (lf 3506557) (lf 7674701321951836094524) (lf 10805780631)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1022420478901846028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 7674638246268285353998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 855771900466610318) (lf 1035927978779656246) (lf 17181638744) (lf 855771900466610318)) (node (lf 12416622761) (lf 7527109351664846848054) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844702937114) (lf 124804905369626) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153060609606975724) (lf 84672461881366) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050849) (lf 101165136543766) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1105998) (lf 1335331) (lf 1335331)) (node (lf 9224227823600260169882) (lf 1135007169977630774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1022424878559035428) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5033385995) (lf 3260721) (lf 104464342564896) (lf 5033385995)) (node (lf 7046897705) (lf 1135023663256404052) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 123159530176596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 140752723689542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3440987) (lf 1153030367398641702) (lf 10403111059)) (node (lf 91277957943849737030778894) (lf 138550008840236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 8412679184486756958292) (lf 43435743043599) (lf 43435743043599)) (node (lf 2089199) (lf 8191210129628363997196) (lf 2089199) (lf 2089199))) (node (node (lf 12550627467) (lf 954857687928700972) (lf 8191237178713918963774) (lf 12550627467)) (node (lf 9002857885867424759972) (lf 7822239241346715402292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 972855591817641998) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1153030366324899862) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 9298194941127789690934) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 11140882470) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9731940491) (lf 3473723) (lf 747687705076613156) (lf 9731940491)) (node (lf 11611234467) (lf 1144031962157006934) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 125359358771296) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 2056296) (lf 909411) (lf 909411))) (node (node (lf 12147957909) (lf 3424615) (lf 7305766433879904206896) (lf 12147957909)) (node (lf 8781505959233624260750) (lf 9298122878036193493036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 8486529212276024311894) (lf 14027432137) (lf 14027432137)) (node (lf 140753461969072) (lf 17181016076) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 12684894349) (lf 981880385204600878) (lf 114362363281476) (lf 12684894349)) (node (lf 101717107957911) (lf 138550545711156) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1022435872601735188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001657) (lf 6936714443421567451156) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1368199) (lf 3162391) (lf 101165404979226) (lf 1368199)) (node (lf 8412526040113757855876) (lf 963882479503720524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5570650179) (lf 1026922976333381690) (lf 5570650179) (lf 5570650179)) (node (lf 1013431976446263456) (lf 1022431476971077688) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11745222795) (lf 3293511) (lf 7305766427282834440228) (lf 11745222795)) (node (lf 90673421238059478307651596) (lf 1144037459110920199) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 9371900864724097204300) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 6051198665889813790732) (lf 1958059) (lf 1958059))) (node (node (lf 1253401) (lf 3473779) (lf 7674692312553558081592) (lf 1253401)) (node (lf 3557187619) (lf 100067235512366) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 9371981942711529554020) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 7305631307199385174030) (lf 2007251) (lf 2007251))) (node (node (lf 14966595727) (lf 1144013269854748677) (lf 17181491270) (lf 14966595727)) (node (lf 31339772813353) (lf 8265105214304626065460) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 16845553686) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 107762072190996) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253509) (lf 3178789) (lf 17181130778) (lf 1253509)) (node (lf 127005875364007) (lf 126452763508814) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289283) (lf 119860458373196) (lf 117111747289283) (lf 117111747289283)) (node (lf 64328477483045) (lf 140752723607612) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 14026940559) (lf 3391829) (lf 96768163708966) (lf 14026940559)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1026938369496236110) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 7969732107153134878732) (lf 1941709) (lf 1941709))) (node (node (lf 12416393365) (lf 3408255) (lf 855787290273235004) (lf 12416393365)) (node (lf 33538661720085) (lf 1008901980485697582) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530389) (lf 1022431474018287628) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 8191183109130111352846) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581619536014) (lf 12483338298) (lf 17181687902) (lf 999903581619536014)) (node (lf 34638710399003) (lf 12214452278) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 1022418281220735008) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 6493974572352735019030) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 7674692293861860409366) (lf 1597573)) (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 9298113876334496874550) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 15235055652) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13624254603) (lf 3522869) (lf 108862389141536) (lf 13624254603)) (node (lf 11879653541) (lf 981902375437156438) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 139652204838996) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108012517094375590) (lf 16846028880) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 3162463) (lf 972868785957175334) (lf 14161240211)) (node (lf 105015240155303) (lf 8486421102795223040044) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 9371954912317672259668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 7969885229540465754124) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698111123) (lf 981879285827190828) (lf 8191291221909447508030) (lf 14698111123)) (node (lf 9002857885867424645268) (lf 102266661453876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1022439170734014478) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 565253) (lf 3326221) (lf 118757322850326) (lf 565253)) (node (lf 99517145063587) (lf 15436128358) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216672815) (lf 12482887738) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 140752723427366) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11611021453) (lf 3350935) (lf 7969786163542802956324) (lf 11611021453)) (node (lf 12550791339) (lf 1026940570868416602) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 126459138850916) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 140752723886174) (lf 811083) (lf 811083))) (node (node (lf 1237015) (lf 3260777) (lf 107763951239216) (lf 1237015)) (node (lf 1369121227842846736) (lf 9298140892434703007788) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101206729) (lf 9372081014206750490710) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 5682272792713718054926) (lf 958547) (lf 958547))) (node (node (lf 103364831690900) (lf 837768495663366196) (lf 972885278631592004) (lf 103364831690900)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 124804502716436) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 91269397528596) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 204817) (lf 3293463) (lf 104463939911706) (lf 204817)) (node (lf 56628540203047) (lf 1135019265344110668) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 8412679170193105797178) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214162190496) (lf 124806918635576) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 2214731791) (lf 3490125) (lf 1153029267752779812) (lf 2214731791)) (node (lf 97318390292621) (lf 1144039658134208517) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 8412724216084984234060) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 82472767504396) (lf 2056363) (lf 2056363))) (node (node (lf 5972893719) (lf 3449251) (lf 107764488110136) (lf 5972893719)) (node (lf 12148170915) (lf 112161863598126) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1022395190134030348) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 6493992582353198022670) (lf 2023635) (lf 2023635))) (node (node (lf 14966546583) (lf 837769595174993974) (lf 972891875701358672) (lf 14966546583)) (node (lf 11511025036863824265240) (lf 9298140896832749518900) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368537) (lf 1022408385213284378) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 1153035863748902932) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384593) (lf 3162407) (lf 90170691190816) (lf 1384593)) (node (lf 8486322024707362447494) (lf 139647037456462) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125907840344261) (lf 138552156323916) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879587985) (lf 3539285) (lf 7010591501604692099110) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 9371765739143089799212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1026940568519524430) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 7010555458514021908492) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139161) (lf 3539327) (lf 108864268189756) (lf 14564139161)) (node (lf 93091568025198314593222676) (lf 9298113871936450363438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098997070630109380) (lf 1022439170599796748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072821) (lf 103363622961166) (lf 2072821) (lf 2072821))) (node (node (lf 1297089471455625232) (lf 963872583764852794) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178124558541550665754) (lf 123157516910646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 1022431475360464928) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14093884496544365527102) (lf 720658410730946582) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 548871) (lf 9445881521099197104318) (lf 91269531746326) (lf 548871)) (node (lf 1319065) (lf 13690830853) (lf 1319065) (lf 1319065)) (node (lf 105016045559979) (lf 918834384776822838) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 124805308022816) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7379454317793767374980) (lf 3326247) (lf 7674638256163890004000) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 981901276059746388) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 15033172046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 124807723941956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3178841) (lf 103365233573926) (lf 1812111379)) (node (lf 34637904994343) (lf 11543363628) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697804) (lf 1135030259721961550) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735143) (lf 101164465455116) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270064574753816586) (lf 837764097616855084) (lf 8191327249606954909756) (lf 1270064574753816586)) (node (lf 103916265447589) (lf 9298140893534214635566) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070629994644) (lf 1022405085873045518) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980549845) (lf 108861181181966) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204363) (lf 3383707) (lf 104463671476246) (lf 1204363)) (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021045) (lf 8265123229802647207990) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070935) (lf 1022418281623388198) (lf 14967070935) (lf 14967070935))) (node (node (lf 13624369291) (lf 3227961) (lf 118757993938976) (lf 13624369291)) (node (lf 3154485291) (lf 1026938371845161046) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 138552827412566) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621353597059530792) (lf 15235481688) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10182836929063844724740) (lf 3490145) (lf 101166881374256) (lf 10182836929063844724740)) (node (lf 105015105872015) (lf 1144008871808450604) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412361) (lf 8412697199984778100822) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248919729) (lf 8191291194421656813580) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805797005) (lf 1144008872412823596) (lf 17181425726) (lf 10805797005)) (node (lf 34638307581975) (lf 12080234548) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1022407285298987028) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 7010456383720266088468) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 3326223) (lf 17181098006) (lf 1105927)) (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 125356808634426) (lf 12819292335) (lf 12819292335)) (node (lf 123710025113761) (lf 1022435874480783408) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961448974183116652550) (lf 3195205) (lf 101166076067876) (lf 9961448974183116652550)) (node (lf 1417261) (lf 1026943869269082208) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 139654889193596) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 6493893502061884063756) (lf 1941731) (lf 1941731))) (node (node (lf 12282175639) (lf 3457387) (lf 118759067680816) (lf 12282175639)) (node (lf 11879702673) (lf 9371981911925203976236) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 9371972930014716657754) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 7969669057857863204878) (lf 811091) (lf 811091))) (node (node (lf 10805797007) (lf 98965106835508) (lf 114362497499206) (lf 10805797007)) (node (lf 7010591510958326464662) (lf 1135006070466002996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 1022408384944848918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 135256306548920) (lf 7969840197942238478356) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 79791760605869320014184452) (lf 3277083) (lf 107762474844186) (lf 79791760605869320014184452)) (node (lf 100616656707747) (lf 117656804573262) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022435875286089788) (lf 811043) (lf 811043))) (node (node (lf 5435957261) (lf 3490127) (lf 122056797306916) (lf 5435957261)) (node (lf 97318390243469) (lf 1144040758250029158) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 6493974566855176880140) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 3416479) (lf 1153043562746331192) (lf 5972959257)) (node (lf 12550824099) (lf 123156980039726) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1022407284762116108) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 91268994875406) (lf 1859795) (lf 1859795))) (node (node (lf 14966513807) (lf 963870384741597238) (lf 140751447851088) (lf 14966513807)) (node (lf 12416639157) (lf 9298194940028278063156) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 15234973722) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711436586065690684) (lf 1153043560330412052) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 286739) (lf 17249067233) (lf 6936804516513626652694) (lf 286739)) (node (lf 15100813457) (lf 638981) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150620029082) (lf 9371864823832450269238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 1022418281489170468) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 2885787659) (lf 3178801) (lf 101165807632416) (lf 2885787659)) (node (lf 7046766629) (lf 1026937272333533268) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 17046683726) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 16845946950) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094675) (lf 3342681) (lf 1153025969352065062) (lf 10403094675)) (node (lf 34637770711055) (lf 123156845821996) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1144039658134208590) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 8191201122429109239820) (lf 8523735087) (lf 8523735087))) (node (node (lf 1794203) (lf 11543830572) (lf 17181409340) (lf 1794203)) (node (lf 134702591025301) (lf 9372080992216517935150) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 1022418280012775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 8191291195521168441358) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 3260681) (lf 7969885235038023893014) (lf 1597587)) (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091061) (lf 9298167919530025418806) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 1022425978204897318) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3359035) (lf 17181179936) (lf 9887652990688889487364)) (node (lf 3959808043) (lf 1135024762902249558) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 126458467762266) (lf 5436416071) (lf 5436416071)) (node (lf 1007725) (lf 15235530846) (lf 1007725) (lf 1007725))) (node (node (lf 10268876947) (lf 3457381) (lf 7969840213335401267248) (lf 10268876947)) (node (lf 8781442908838841073806) (lf 8043744281021662281772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632502259728) (lf 8486511197877514797142) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753462198448) (lf 972854492306014220) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 12684845197) (lf 11678048302) (lf 891820485338775620) (lf 12684845197)) (node (lf 93696104730988573316399126) (lf 123157382692916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1022424877485293588) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 6789122476433113088020) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 581639) (lf 3277077) (lf 91269800181786) (lf 581639)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298414) (lf 954865381221711930) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 141302345441441) (lf 1022420481854636088) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9731956875) (lf 3162439) (lf 103365099356196) (lf 9731956875)) (node (lf 33538393350157) (lf 1135030260460388448) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 1135019264605536332) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 78074720927756) (lf 1958115) (lf 1958115))) (node (node (lf 118209782145171) (lf 3359091) (lf 17181311024) (lf 118209782145171)) (node (lf 1466419) (lf 7896017207143898185774) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 9371981940512506298464) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 5903651735997144842254) (lf 2023669) (lf 2023669))) (node (node (lf 12819112087) (lf 981883683739484212) (lf 8191327255104513048646) (lf 12819112087)) (node (lf 9076653869361651826838) (lf 8486457135990288580660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1022431474689376278) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 104463537258516) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384583) (lf 3277089) (lf 114359544709146) (lf 1384583)) (node (lf 100617059360931) (lf 123154362794062) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681079912863791333380) (lf 13690847308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 1022439173821022268) (lf 1859747) (lf 1859747))) (node (node (lf 9731956877) (lf 3260753) (lf 6789194543922755797030) (lf 9731956877)) (node (lf 130304007577741) (lf 7527055302971760164908) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1135023662652096590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 87970325725196) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393367) (lf 3539325) (lf 7969849227131725791292) (lf 12416393367)) (node (lf 33538930286629) (lf 139649654702126) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308434414017740820) (lf 1022421578413490188) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 96766553096206) (lf 2007157) (lf 2007157))) (node (node (lf 999887088542466190) (lf 1035927978913873974) (lf 999917871512141912) (lf 999887088542466190)) (node (lf 12416622745) (lf 8264979114614571089974) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 1022407286104293408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345131196) (lf 1153006177068728342) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 2105569) (lf 828744801788035094) (lf 1138821)) (node (lf 2617548835) (lf 14227767301) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 1144014369366589494) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 1022425978070679588) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9597722763) (lf 3309873) (lf 7969876233336327274528) (lf 9597722763)) (node (lf 11342766245) (lf 1135023663390621780) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 125358553464916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 972891875365814352) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013723795) (lf 3473755) (lf 114360350015526) (lf 12013723795)) (node (lf 97318524510375) (lf 139649520484396) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 9298122900026426048596) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958063) (lf 855760901994168332) (lf 1958063) (lf 1958063))) (node (node (lf 14698111115) (lf 963864887183458348) (lf 108864402407486) (lf 14698111115)) (node (lf 9002857885867424759956) (lf 7896026217641687826484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1022435872199081998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 122055320911886) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 106501) (lf 3195149) (lf 7969930271034297679894) (lf 106501)) (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 9371981917422762115126) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 15235072038) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11610988683) (lf 3506491) (lf 1153012775078117412) (lf 11610988683)) (node (lf 12550774955) (lf 1008926172224684122) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 126458870415456) (lf 5973286981) (lf 5973286981)) (node (lf 1007727) (lf 2097379) (lf 1007727) (lf 1007727))) (node (node (lf 14295441557) (lf 3457383) (lf 104465416306736) (lf 14295441557)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 9298185951520720978006) (lf 15101206733) (lf 15101206733)) (node (lf 140753327751344) (lf 1153043559793541132) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 12684796045) (lf 1008901983103090734) (lf 936856481612562500) (lf 12684796045)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 15234924564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 7010501419716539875348) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1630343) (lf 3211543) (lf 7010609509406131847194) (lf 1630343)) (node (lf 1368103) (lf 1026932874287022156) (lf 1368103) (lf 1368103)) (node (lf 97322144410151951708749891) (lf 1135009369000886330) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1153045214564909216) (lf 1022435875017654328) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 783705509597364358) (lf 3342663) (lf 104464611000356) (lf 783705509597364358)) (node (lf 90673421238057828838834188) (lf 1144037459715145824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521091) (lf 8486466156383682871372) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 7010429357724455305228) (lf 1859787) (lf 1859787))) (node (node (lf 1677910037) (lf 3506547) (lf 103366441533496) (lf 1677910037)) (node (lf 3959873587) (lf 9297978763947629002798) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 9372081021903331885156) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 7674566188674247294990) (lf 2007219) (lf 2007219))) (node (node (lf 14966841505) (lf 1144013270325116980) (lf 1153043563685855302) (lf 14966841505)) (node (lf 31339772813337) (lf 9298122882434240004148) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 1022439171270885398) (lf 15101272277) (lf 15101272277)) (node (lf 2089211) (lf 1153029266679037972) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384581) (lf 3195173) (lf 6125057710773940551712) (lf 1384581)) (node (lf 6715398561535624495238) (lf 126452897726542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840311491) (lf 123158993305676) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 3424597) (lf 8191147093527231856678) (lf 10805715085)) (node (lf 130304812884109) (lf 810742496161595436) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 1135024762163740750) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 8191093036038052151308) (lf 1941677) (lf 1941677))) (node (node (lf 14563877013) (lf 3441023) (lf 107764756545596) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 1035923578652573742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 1022435872064864268) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 7010609502809062080526) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581216882830) (lf 12483354682) (lf 2097256) (lf 999903581216882830)) (node (lf 33539064487963) (lf 116560447045686) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245001371) (lf 1022420480244023328) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 6789122477532624715798) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 7969840199041750106134) (lf 1138823)) (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 9371900852629469298742) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321435) (lf 16845668388) (lf 15101321435) (lf 15101321435))) (node (node (lf 10403045515) (lf 3359031) (lf 891800694129475616) (lf 10403045515)) (node (lf 12416524453) (lf 981902375571374166) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 119861129461846) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1022439175163199568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 122056931524646) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 9371864818334892130348) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9371972926716181774420) (lf 1712209) (lf 1712209)) (node (lf 17248936145) (lf 108861046964236) (lf 17248936145) (lf 17248936145))) (node (node (lf 12550627467) (lf 1026915281966759980) (lf 1153035866567475262) (lf 12550627467)) (node (lf 1499191) (lf 837768491972378676) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 124804100063246) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 6789077440436839301140) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1155205) (lf 3162383) (lf 972859989864153110) (lf 1155205)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309487) (lf 116560715481146) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 1022420481317765168) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13758505101) (lf 3547567) (lf 96768029491236) (lf 13758505101)) (node (lf 11745452171) (lf 1135026961791287386) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 138553766936676) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 17181728872) (lf 811051) (lf 811051))) (node (node (lf 47832447000599) (lf 3309929) (lf 7969885249331675054128) (lf 47832447000599)) (node (lf 1369121227708629008) (lf 9371927868729675431980) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206673) (lf 8412724223781565628506) (lf 15101206673) (lf 15101206673)) (node (lf 958515) (lf 5903633721598635327502) (lf 958515) (lf 958515))) (node (node (lf 103364831690892) (lf 12080021509) (lf 122058944790596) (lf 103364831690892)) (node (lf 135802102669463) (lf 9371864822732938641460) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 140752723279892) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 7010555462912068419604) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 335889) (lf 3326231) (lf 8191210137324945391642) (lf 335889)) (node (lf 88858040197222780681601030) (lf 1144026464464650316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 9298122885732774887482) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1022421581634715708) (lf 1859683) (lf 1859683))) (node (node (lf 3288473615) (lf 3359055) (lf 7969885242734605287460) (lf 3288473615)) (node (lf 103915460059301) (lf 1144039658604183652) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 9298167931624653324364) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 8191029985643268849676) (lf 1663147) (lf 1663147))) (node (node (lf 2214797333) (lf 3187075) (lf 114361557975096) (lf 2214797333)) (node (lf 12148170899) (lf 11677581358) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1022398488668962828) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 90169483231246) (lf 2023603) (lf 2023603))) (node (node (lf 12819062927) (lf 12214255621) (lf 122059750096976) (lf 12819062927)) (node (lf 1405154423445192728) (lf 9371927873127721943092) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272265) (lf 1022418280818081818) (lf 15101272265) (lf 15101272265)) (node (lf 68727329366077) (lf 118757188632596) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1646737) (lf 3211559) (lf 7305658338692754096160) (lf 1646737)) (node (lf 8486322024707295297670) (lf 963886877416013908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 139651667968076) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 1022431477776384068) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14027071633) (lf 3359063) (lf 101166210285606) (lf 14027071633)) (node (lf 8707709976289488486540) (lf 102266124582956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1035947767908483150) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 7674638245168773726220) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269787) (lf 95666437472263) (lf 8191246184813662093372) (lf 1269787)) (node (lf 103916265447603) (lf 9371900848231422787630) (lf 103916265447603) (lf 103916265447603)) (node (lf 972894631594852500) (lf 124803965845516) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007269) (lf 104463134605326) (lf 2007269) (lf 2007269))) (node (node (lf 158336117121048) (lf 981886982274367546) (lf 158336117121048) (lf 158336117121048)) (node (lf 94905178124558541550600218) (lf 125356540198966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 1022435873407041568) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457101795695841518534718) (lf 7010501420816051503126) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 1153012774138593302) (lf 155659)) (node (lf 1319057) (lf 13691297868) (lf 1319057) (lf 1319057)) (node (lf 105016045559963) (lf 8043699250522946633782) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 140752723378208) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1138699) (lf 3457325) (lf 7969786161343779700768) (lf 1138699)) (node (lf 7046766631) (lf 1008922873824018516) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 15301640270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1022431477910601798) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3211609) (lf 7231979452087373643814) (lf 3422724115)) (node (lf 26941189316623) (lf 116559775957036) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1144037459110920270) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927759) (lf 7010609501709550452748) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269907) (lf 11543085061) (lf 972880880585080892) (lf 1269907)) (node (lf 103916265447573) (lf 9371972905825460846638) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1022407284896333838) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 891790798524825614) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335435) (lf 3178761) (lf 855766399552307222) (lf 1335435)) (node (lf 8338730055520019054755) (lf 14630821978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 8486484158687564480566) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 1022420480646676518) (lf 17114587355) (lf 17114587355))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 972865487422292000) (lf 7453250302387237781643)) (node (lf 3020251171) (lf 1035945570965700694) (lf 3020251171) (lf 3020251171)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353596925313064) (lf 16846094424) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 828759095439196208) (lf 10182981044251920580612)) (node (lf 131404458746023) (lf 7896161321232462676012) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395921) (lf 9298140915524447191126) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906513073) (lf 936825695286984716) (lf 15906513073) (lf 15906513073))) (node (node (lf 12684894363) (lf 810743599364210734) (lf 1153043563148984382) (lf 12684894363)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1022408384810631188) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 7305604288900155785236) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 122887) (lf 3178773) (lf 1153043560464629782) (lf 122887)) (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833775) (lf 126456320278586) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345490593) (lf 15235153968) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9961593089371192508422) (lf 3227973) (lf 828752498369429540) (lf 9961593089371192508422)) (node (lf 24741897609229) (lf 1026943867054456839) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 981896874993238092) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 7010402336126691033100) (lf 2056429) (lf 2056429))) (node (node (lf 14429659287) (lf 3506539) (lf 972874283515314224) (lf 14429659287)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 9371981937213971415130) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 82472901722126) (lf 811059) (lf 811059))) (node (node (lf 12819112091) (lf 954862085975212084) (lf 936857581124190278) (lf 12819112091)) (node (lf 9076653869361651925158) (lf 1144013269854961716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 1022418280549646358) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753998905528) (lf 103364025614356) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 1106053) (lf 3178785) (lf 7969885237237047148570) (lf 1106053)) (node (lf 100617059377319) (lf 119855693643854) (lf 100617059377319) (lf 100617059377319)) (node (lf 55530505183301) (lf 9371954898024021098554) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 12617277500) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3178833) (lf 11006705700) (lf 3288604689)) (node (lf 130304007577765) (lf 1144052852273938439) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9372081008709192351820) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 7305631306099873546252) (lf 7315693613) (lf 7315693613))) (node (node (lf 5973155865) (lf 3441021) (lf 7231979464182001549372) (lf 5973155865)) (node (lf 12550824083) (lf 125356003328046) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 1022408384273760268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 8191102044336818536462) (lf 1859763) (lf 1859763))) (node (node (lf 14966841495) (lf 1008906381015384118) (lf 122060286967896) (lf 14966841495)) (node (lf 12416639145) (lf 9372080995515052818484) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844703002698) (lf 16845586458) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020088513050675347516) (lf 6051225692985136201750) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 2105597) (lf 7674674279463350894614) (lf 548883)) (node (lf 15100813465) (lf 1089614) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150619963546) (lf 954863182198456374) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701903) (lf 1022420480512458788) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1812062219) (lf 3211569) (lf 7010609512704666730528) (lf 1812062219)) (node (lf 3825606697) (lf 1035944471454072916) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 117661971955796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1022439174492110918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3359067) (lf 107763280150566) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 125355869110316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61029271347279) (lf 1135033558256894030) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449731119) (lf 7305766414088694906892) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550627475) (lf 918828890909671468) (lf 999902478349353020) (lf 12550627475)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1022420479036063758) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1153035863346249742) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3293449) (lf 108861718052886) (lf 1597603)) (node (lf 55528894308389) (lf 15033491552) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091053) (lf 8486529194683838267446) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018385) (lf 1022431475763118118) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887797105876965343236) (lf 3391803) (lf 7010510435711887654948) (lf 9887797105876965343236)) (node (lf 3959775267) (lf 1144031962022789206) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 16846143582) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 3506533) (lf 103365904662576) (lf 12147925139)) (node (lf 8781505959783715651726) (lf 8265105209906579554348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 9298167937122211463254) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723101360) (lf 122055186694156) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10805747853) (lf 95666437734446) (lf 1153030369411907652) (lf 10805747853)) (node (lf 105015777091763) (lf 125356405981236) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 1022425976996937748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 7969714097152671875092) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1171591) (lf 3293461) (lf 747682207518474266) (lf 1171591)) (node (lf 8412526037914533249156) (lf 112159112151116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 963872580610670650) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 1022424879901212728) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 96216999387275) (lf 3227975) (lf 8191201135623248773156) (lf 96216999387275)) (node (lf 33538124849165) (lf 1144037459110920197) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 1144026463994495052) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 8190993956846249820172) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 3391859) (lf 1153043562209460272) (lf 14429905047)) (node (lf 3691421747) (lf 9297969756748374245422) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 9372081019704308629600) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 84671925010446) (lf 2056437) (lf 2056437))) (node (node (lf 14966595735) (lf 1026919680013271092) (lf 122059079008326) (lf 14966595735)) (node (lf 9076653868811560468630) (lf 9371900851529957670964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 1022435872735952918) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 855765300040679444) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646727) (lf 3326241) (lf 1153035864151556122) (lf 1646727)) (node (lf 127005338427555) (lf 125353251864654) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1130525564877914172) (lf 1876069) (lf 1876069))) (node (node (lf 10805715087) (lf 3342673) (lf 6936768496512700645414) (lf 10805715087)) (node (lf 103915460010125) (lf 9371729710346070769708) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386380) (lf 1144030862041055310) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941733) (lf 7010501415318493364236) (lf 1941733) (lf 1941733))) (node (node (lf 14563877015) (lf 3359103) (lf 104466221613116) (lf 14563877015)) (node (lf 33538930286613) (lf 918829986730311726) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486509076) (lf 1022424876948422668) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 8191147080333092323342) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581619568790) (lf 1144014369970962486) (lf 1153043564893814872) (lf 999903581619568790)) (node (lf 833265998702641304) (lf 9371783759039157452854) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 1022408385615937568) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975676) (lf 6051252714582900473878) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 7010609507207108591638) (lf 1204357)) (node (lf 2885984291) (lf 14228168788) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 7896161326730020814902) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 1022431475628900388) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10403029131) (lf 3424565) (lf 107762877497376) (lf 10403029131)) (node (lf 11879653543) (lf 1144030862511161428) (lf 11879653543) (lf 11879653543)) (node (lf 118210990497987) (lf 126458065109076) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720846502) (lf 1022435876628267088) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 3490139) (lf 1153035864956862502) (lf 14161207443)) (node (lf 105015240155307) (lf 918828887218683948) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465414) (lf 9371909876321398472788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 1153029266142167052) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 963864887317676076) (lf 1153030369009254462) (lf 14698373275)) (node (lf 9002839869819446395028) (lf 9297978767246163886132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 15234875406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 17181032462) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3244301) (lf 114359276273686) (lf 172037)) (node (lf 88255274414891845003001860) (lf 15301927012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 9372080996614564446262) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1022439172344627238) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13758472331) (lf 3522875) (lf 6789194542823244169252) (lf 13758472331)) (node (lf 11611234443) (lf 1008926172358901850) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 138553498501216) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 2097403) (lf 909387) (lf 909387))) (node (node (lf 14295670933) (lf 3178857) (lf 8191210149419573297200) (lf 14295670933)) (node (lf 11215841098488869093392) (lf 8265123224305089069100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 9371972927815693402198) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 81373390077966) (lf 974965) (lf 974965))) (node (node (lf 846764701211852940) (lf 1026916381478387758) (lf 118760409858116) (lf 846764701211852940)) (node (lf 105015777091735) (lf 918833285265195060) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 16845537300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985305) (lf 7231862348601457147924) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 139271) (lf 3227927) (lf 103364428267546) (lf 139271)) (node (lf 30239724199971) (lf 1035940073541779532) (lf 30239724199971) (lf 30239724199971)) (node (lf 13356277955) (lf 7896161328929044070458) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564843680) (lf 15235219512) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1187857) (lf 3375437) (lf 1153025969217847332) (lf 1187857)) (node (lf 97318390292645) (lf 1035953267547095140) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521035) (lf 9371909871923351961676) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 5903633720499123699724) (lf 1859755) (lf 1859755))) (node (node (lf 2214797335) (lf 3539315) (lf 8191201146618365050936) (lf 2214797335)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 9372081023002843512934) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 87970459942926) (lf 2056439) (lf 2056439))) (node (node (lf 10403111055) (lf 1144013269854748679) (lf 140750776762438) (lf 10403111055)) (node (lf 11511025036863824265240) (lf 9371909858729212428340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622493337) (lf 124804636934166) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056411) (lf 108861583835156) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646725) (lf 3227941) (lf 7305649331493499338784) (lf 1646725)) (node (lf 8486285992611741450374) (lf 138547525812302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377182403) (lf 125358016593996) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 15235268670) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456909) (lf 3473749) (lf 792724800862027814) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1144031961552699470) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 7674593209172499939340) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416458905) (lf 3473791) (lf 8191237177614407335996) (lf 12416458905)) (node (lf 93091568025198314593337364) (lf 1135002771931119662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 15234859020) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564533) (lf 7674692289463813898254) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 102263507501114) (lf 140752387375198) (lf 1318945)) (node (lf 32439015923739) (lf 117659958689846) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 1022424878290599968) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 7969714098252183502870) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 103364159832086) (lf 1204359)) (node (lf 12013838499) (lf 14362386518) (lf 12013838499) (lf 12013838499)) (node (lf 1423171021246464044) (lf 8265105215404137693238) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101321431) (lf 1022439172210409508) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3408183) (lf 1153030366995988512) (lf 11476787339)) (node (lf 12416589993) (lf 1008923973201428566) (lf 12416589993) (lf 12416589993)) (node (lf 963880284776317062) (lf 123159664394326) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273498697) (lf 1130525566220091472) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3375457) (lf 17181229094) (lf 1220629)) (node (lf 105015240155279) (lf 954857684640317484) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 9298194957620464107604) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936113) (lf 8191246158425383026700) (lf 17248936113) (lf 17248936113))) (node (node (lf 14698111115) (lf 1035922481221517356) (lf 118760007204926) (lf 14698111115)) (node (lf 34638441930791) (lf 7896044232040197341236) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 140752723230734) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 7969669061156398088212) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1220741) (lf 3211535) (lf 1153040261929697302) (lf 1220741)) (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325111) (lf 117660227125306) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738332016672) (lf 1022424879364341808) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 13758734477) (lf 3359043) (lf 8191147092427720228900) (lf 13758734477)) (node (lf 12550758563) (lf 1135026961925505114) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 139653278580836) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 5534662810227242549260) (lf 614443) (lf 614443))) (node (node (lf 10256632912558071889926) (lf 3342697) (lf 108863462883376) (lf 10256632912558071889926)) (node (lf 97318524526737) (lf 8486511174787770613804) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229187940496) (lf 9298167939321234718810) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 6124994650483552600078) (lf 974947) (lf 974947))) (node (node (lf 103364428988556) (lf 12080685108) (lf 13154189380) (lf 103364428988556)) (node (lf 105015642841255) (lf 954862082686828596) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 1022401787874983958) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753999134936) (lf 96766955749396) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 598033) (lf 3162395) (lf 855768598575562778) (lf 598033)) (node (lf 88859811084653856798556166) (lf 1144026464598868044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 9371909862027747311674) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1022424880169648188) (lf 827491) (lf 827491))) (node (node (lf 5435957263) (lf 3408207) (lf 114360215797796) (lf 5435957263)) (node (lf 95119232770189) (lf 1144039658134208519) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 8486529206778466173004) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 6125012663782550487052) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410069) (lf 3219847) (lf 122058139484216) (lf 3825410069)) (node (lf 12550856883) (lf 116559910174766) (lf 12550856883) (lf 12550856883)) (node (lf 8043744303020015894674) (lf 1022399588180606988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 6936723447322287325198) (lf 2056419) (lf 2056419))) (node (node (lf 14966546575) (lf 12214902838) (lf 13959495760) (lf 14966546575)) (node (lf 1405154423310975000) (lf 8412724202890844700724) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272217) (lf 1022420479841370138) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065756268) (lf 122055723565076) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1384601) (lf 3227943) (lf 7969741125347505913888) (lf 1384601)) (node (lf 1384489) (lf 963886874261880839) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 14227767374) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 1022435875822960708) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14027202705) (lf 3408215) (lf 828753597881057318) (lf 14027202705)) (node (lf 8707709974640019669132) (lf 837764093925867564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 1135026961187029070) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484269) (lf 7969786150348663422988) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707987) (lf 1105925) (lf 7969930291925018607676) (lf 50031738707987)) (node (lf 101716973740197) (lf 9298122879135705120814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109332) (lf 1022398488803180558) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007253) (lf 8191210130727875624974) (lf 2007253) (lf 2007253))) (node (node (lf 158336117121040) (lf 1026922978548154426) (lf 158336117121040) (lf 158336117121040)) (node (lf 94905178115550791936065562) (lf 126456051843126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 15235022880) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099734106334) (lf 6936723451720333836310) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p37274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10644c1536d89921efa9b5cc4508362c3a9b4c0fd01094d9e05d82fc9a4b12345384abb8c12349255ccabb157202129b2c6130c2a33ca562cac5159202129b1c875105120b64168127129221329b0c4af26bf171c94bc065252e242a297c0650a5e23ae475882aa6bb12e40b286350b8e14bc48488eb92b223aa9adc34901094d66027833290ef256443b4add95ba2b84042535781e602129aac17b01094d4e1a093518e2a0cba9a7d20f0ee21abc3ef52098fa648222c2c55508be127a2bec57d0ea61612999c7d70bfa17ec3689332a69b4cac2ff86df0aba156c15b934b856600c29a4c45f08ae15ea9a3c18b242b109c90a534586ce0d9496b4919916e22f448c53438fa210dc4925245a48a243a954c7d3255124064ad8900a683249c472533f82f60a7c99ec0ff01094cee45e88b6a567252c49a46c18d824acc4595339831a07ba957c7d1086e4aba4b7c96f115a1fde3e687f70e860fe299bc9210c754cd69258960a6671d6c40353318a8e18142f3532f92ca248246ec97111b94ade33092b6a65b1e4438287f4a6571b543b285fe8d1b123434652e78eaa0d942bd894388e600c2488c91112864b9a994c4db0a9e17fa96dc7d924061044902836506ce4b6a42fc95d10bd4c9e4369325a52e0192901c7d90dba0afc1609202a64721ac452c959114922a648e88a8a643151c2cb531f828a021298ec6f30e5525164a286c0a6371c4c3ff53198e2a0caa98bc7a70ffd4b663ec876906ca0d9c96c8600a6271f6498985faa62b1f640cb85fd0bf61b74989c7690825207e40f8962a6230d7c96152cb8f9e134437492caa61f0aec36f530da5ae1b7a985c18b25fd4c1e3809306a6130ad42139307817e0bf2982c971121d1fee3e687faa6071c2c3fd5299a48a2372492c7950ff120963e5896f12e6209440f896112224c0a411c82312490f7e032929907bd4c0e2f585e90d5e1cec3ef53018b7a165a97fc7d906be10fc20652ef8dd64bbc3fa52fd8aa2154c01852fb8fb2110c40352f98fb2068496945b78f5e053c1e745b18b6e1d6c2d852f78e1a1f343ca843b0fed4bd63e687df11124bce3e687910e0a1fda978c6610d211fa637487710fd14bbe44487e4a5db0a5434052eb8cd219b413b52e9a4221fd2973c5e70e8a1b024a0c82512821b02972c6c112c225c44a049179046245a971c6e925c318543e692df0fbe2584412890f12de48c296fc61509a61c2c3e687370e761fd492185e6a5bb259448852db89c24b6626f8030a5af137426c8030a487490c48852bda57a25d296ac66b0cda00c2969c5550c4a1802968c7930c2e1fd2967c96911b3252c46c52cd8e0249ba965c973103e24444b7882512c21f7c39d85e6a5931f343fb52c78fb24a92962c6670df649ba961c7af029e0f2295fc0bf05f52226950896e9043198445788b3103e20844448931128a0c4c95f8690a5831da42dc52bf8a261b0295ec95b12654aee156830ea573109c20552b7891a1a4295ac6c1122a4ace4a58944a56302fc17f52af86aa0fe2956c5430b294aae2aa87af0c4a053c2dc47f58f9a1fd2954c7850fd54a9e487897111ad4a960c58412a547243c950c97112c1222e4a5888aa53f09d438c8278a53b042c09c529b87ba019494cc8a7252f2524416529586c61dac08b83c8a527115c250529180820a5410d824e87370edc1f7439187221d541cd528f80a60a5c18d8274a51b2124945c95f10d14a262aa85faa50f03840fc52858222043c3b5528386b2102a8ffc357079116863d691fe8b3316642d0876aa50300fc0b98084a4ff086c126527d8f020e5293ac05524e949ee02982b1056609da93cc6670cd6120a93bc297052a0be293ac45d093d49ce8fe84a524e312fc26084fea4df1f6415a86dea4db014c14c8084a4d70ac4380926989b61b7a2d6c95f111d16a62d685a90ed5499e3c08398a4cb06bc0d98398a4c72594498487592be21d2930c29500a6086c13c525f86364976029829704f523364ae88cc8a6314c4042525b8412188432a5259904a495e4b087e6a4ab494c3f38961104a22b44a683f90d7a1d2a929c6ab0d621d2c1fc895112b622c2928c0790bc1251e46d86c11046251a927c48b033f150c2de85948337066c0cf8030a49b15543eb860109be1282925c971115949263e683550f2a100491287f6a48f48b431b524592e2247a921c81f12e5490629084cf09dd4806900860087fb1f3421c870d055a1fec91283fca43b197c3bb86e7243948fe0a785b2a47b0d641cc523b8b7a18da91cc6670cfd48de42b8959108148d63eb84db0bfd48ce09b81baa4631f3438584d30fea1d042f3522f898e1efa916d20b123d48ae23a8030a453199c23f8684a44f1dcc375841d0fc148863e69226a4331f34910882512c24864457881f12e6489e3fc87fb0e6e1aa43f0521987f61cf490c522592e6488e4b288aea4431f34456896f07f61d0c3fc521f86a20fe290ec2310cf5486e2908636a4330ff435887e0a42f1f344878911104a207c4b089730fbe1aa43fa5215856a103a909c7cd0e1a0a943fb92118d8225cc4b28942a41f1f3c2a285e6a41b115c25f877d0efe1212905c97112dd48263c287f0a40f208c4bc52058bfe1da420852038bfe48062ad855d006147fe334871904e61a728fec45d094d47ee3d48806a3f3182c267848d0a2d) (ReplayFast.packedGroup 6 0x1b5c9fc45c782c200ec2e353f98daa029c96a53f7878e079c1e55207838206ec04b80c091cb481c47253f5856203cc07c832d24c20bea9f9c45d09414fc63a887590f7d4fbe027805306594ae6334827325714fb63be86670d021f0414e93d8a7d71df43df53e98dce08c416853e786be10fc2db53e58f9e1f346a453e1a7c201542d853df8cda1b5c12782fa9aa3197c3308d50a7ab133c29085189a731e443c98d38a47f187c91f4d2f87d24f52682cd050c1e183467a4d059a0a185c697522fa3e2439433a91bc8cff1df4917867e8f934f7c3e453e3a12e19d483d53e18f4216c42d9845f09414f7e307860919fd1f2668286151a7d1f1e3e3874d0f914f7626184c708c54dbe2ee936ea7b705bc0b687c2a7b31efc3e0817b07dd4f5e3bf854f0ed54f561f38084a7a733042468ca4a7a31e8c1f387c0a78b01b4010824ea787014402983cea7831dfc2ec87bea7771e8c1f48145079122de1548437255e22dc45e93baa4b31f2c92c539da41624a2347c6610e121e64347532f8dc64a963b79263855a495e21c925692c74cbc4b1468f84b61a3a92bc70d12df1f2c4b750fb82be4a6a451c03f0086228a86bc76f0dc61f2c92b49358ede1b8c3f0c7cb0fc122b633492b88d2329043e58043273e3adc34893b7115a28cc4df89890dc61dbc9d989df216a27cc154841b126a42bc5249259255d42be3ce93a6926b0d549db898908360aa4021939f14661dbc37187cb08664f02456c69100864e7c51993b7131208c402090e891332264443c94b110d228e2ea857c8fcf00f402185350a111a4652087cb00864e7c01f80410d221d443348767114622b451989ab13e628ec4df86e30ede4ecc1cc839713be10541e8843506aa096c3cc87e7074e22844b348ad91461a445208043273e3adc3b987590f9628cc4d589f30dc610643f3896112e222b490f843308724f0a457c4d3241d228e03380750d224bac3348071007a01044d58a3b114626fc9d989110842277c1a5898904b6388c6b382cb1c11228e3488669147626ac033807525d601cc01f804106d6228c4ef83ef04b638946d383711c11228e021939f14661a4436b803d00823adc9ce90d6904308c44d046919482010c9cf803f00ce006402080751d6e208434887f321f628cc4d589f3137e197c38682ad08724ecc13a89df089a4ae43ca83551476096c88390af0cea1a3c498893512ca252c45788a3255e0e9c20a83d1072142d62118911807e01043c0923c8d231f2c021939f00ce006403a90b504ea4ae487d8a33135629244f989df1476197c371879d26360ab4384879904b6180c9d18627143e283c513848d09a624449318690a1f700fc02089bf0f024ee285ad3b3137d2086021939f00ce006403a92a504ea4ae441090b50fe601cc1b5807507de019c00c8275007e010422689ab13e6277c51d843904b643ea85ad0b5146543ee87d8fb906e242ba85ac9df135628ec12d806700ea006413a80412752262411890b490433adc4108a490f3a4c6c0ea93a69043019c03a8019254a09d495c8a4100864e7c75b93c514921f2c3ce93a7086628cc4d589f313be28ec50786e308320ab490f87090f32096c41047e38f961f8a90fc2ad243d4f1675b8a490f3a4e9c01f803d278a4f3e20381b8a5731e7c9d242d985b21b7a952c043273e4a94519430fa796095419a830ea54b29041b58eb72572435c21880411312107411890d0a1af01c403a834b06be262411890d708664a949e6c6d30e59435e020843f21ad4f2e388872ca7874e9c52452b994821b8c3d187730f963adc9e193a7149226ac95c89f308320ab41a8843927814a862a386130bd125be3f092a112dd4f269e4917291c7252c47153c98cea459a95cc35f056a4ae29e3c6130fe94f1601f803d03814f0e52084330dc61dcc3e589ab275227cc20c82ad06a24f061fc9259a4b222b22e3c5650b8d4efe1b4876aa7671e049d953bd8fa20ab421a83f8a77725ec97953a9807a01049d453b986b2108c1cc492d925a252c44c53b7807a01041a082b105f54ed63698730a76700fc020835707ca0e5a9d8c2311c1d4ebe1408e38a70b4e1403253ad86320c7c20953ab80ca4e1405853a9856a4e729d3c71310014e963888696a74718a498d4abd957a4e862a78582921f243c4b8891f0c6d4e7e333939e926724cc4ad88e0a73f1df433f539d884e0bfa9cdc94b12594e6630492eea72f23b44a4886c90572564415806490df23bc0fd88bb10dd4e5629688eb91d601929b1c06526c608ca9c9c92b12b6259a9c8c16d01094e3e18d8276a71b2414429c95d10a54dbe2ef808495fb05dc9b7494f92ca253c3a54af1a71a2bf420c8af0a71b106c20e8b9a905b20b4032537983f621269bc88568b8f171c0938907106b257c42445ad906a16b419e45c7896a171a9c5c065015a4e169ba8828840721ac1014d078206050267bcd070c0a181c3048cf69a0f4e1468386111a6134a6694860b1a0133c6306860f19e14e2665c938799524e163098c9e91232294448528ba51620d29c1c53d01094e06662843916d54dfe9bb8cc4986f1e443cc8c36972f0d441aa8b969143256c450537d8eee25464ad89510e9524264ac8908a6f7219c41ec95d10794de64ac886aa6ef312421b8c00a6eb257c41a5373829e0f2a9b8c17926df03ec04249838836)) (q (ReplayFast.packedGroup 6 0x1dc43c985bd28d218eaa39c76b28e3116c240546f8f4a1c5c3ff546d8e0202fc2825217a42e179c35786b70fbe22243fa546b8ef22542a31c77123f2485c2f3897328c551a6490891f103e482ca33c7df0d521fd2a32d20b0bce518e35b87f4a8af245c2f4469b8d2a1a6c361871925da515c13a54618a9e15eaa2fc8890fc1517638c8694a8b7087c125545991f225aaa2bc21b0d01515622b849ea8a7504c290940ba81625aa4a1c13706b6250c2c143fb8fc24cd41fd54518dca16f43ba8543289f11a42b384eb289b236447b544b8422196a84fc54d0af5033e15e80cf065d3d66851909f0a1a3d62462c8c508d951260b983eea88f4b742f354458f7e1e041f754438ee2504aa20c46b11760192a1fc8e312b150f637b87830fd550ee37c847b247150e64a78972a85311a4a1454378ef64fd2a1ac2b508214cde8fc9336a867108c2085431853e0fbaa17c2bb081550b6a1185eaa0ff41fc34590a6a85720a444a833aa5cf1b949735429a732494aa13c249072550964b992dd24a5508e95187e0a8431bac3f051f9a5ba207c8fc541f88d216f42a187750acd5076429881ca837134449d5245a48a18eaa0cc677282f159ca0ac8f9125d504e37487dea8231be43c4847f247125662908958a81f1ba49ef940da5461f7aa05c8230c6d4fd637e87eaa7bf151c9ebc4d10bcd4eb614d8252a7571dec3e053a389a6179a9ccc567271f23d4489535d89a217aa9a7c829112a0cf29a6c6e925e94cc630d92ef8aaa17e2973c4690ced238647092b192021652950c2a5125549ce22b84a2a4ab245c2f3525389a2483a926c36725cd492601a93aaa47f1f5c9a652318f964bba90fc7cb24a90cfe19f93f4a40b199c9ef52018f964e628fcc7cb269d341e3eb92008d5b1ab4929467f8cce19fa57ec0e926b91a363cb868c92e30154939496580aa49324afc7d92409257630a923092b710dc92449598e0e47e24abc7af247d25563eb93d692a71f649d6494d8fa2487a4a5c0491a0d25263ea93a2928b014c9c7493f853e2bf249ec7cd254124ee3e79330873705b41cd49398e024ac2492c7cd124919de32f8676824b00dc0924235807208d211bc039046d08ce01c823288db00ec236446b807611aa237c03b08dd02b601a80ac815f00d405740b1806a02c20a0c0490281050e0248142827f012409f4129806e04a2062c0470189032602380c8818f011c06340cb808e032a12fc04b04bd0986025826084bb012c12e412b806e04aa093c037024d1246026849089270134249448f809a123a24ac04d09291fe63e687f891e72594479483192e220c2417c971105d23f64b888fc913b25c444e40139292004a440c949110121e64a488789073252441c4927929224ea449c9491125210e4a4884291db252447648d19292234240dc9591035233e4ac8938918f2564463487f92b221fa42bc95910ad212e4ac884a917b25644674219917a086244dc8bd1135115649384549207249c48148f9924e23e246dc92711b524ae4a58944912f256c44b48f592b623d2465c95b125522ee45d88ca923b22ec49f490d91762432477c8bb11dd235645d88d49237247449e4895923a2252441c91d110520664af8818918b257c46248b992be22e2430c95f10c1205e4ae88169183257448d487b92ba21ea3a5c9570e9522fe4aa874a90e3254c3a54831929a1d2a22ac8c108a920be45f8454843321c410c406590620192414c82f00c9209e4148064903b209c0324013903a004a40dc81b0025206640c8012a81311a4372877509e202a417f82290cf54c0e3e6930287f31f441fc44018fa210021fdc7d107f50ffe3e883fe8fbf1f2c3ef47e58f961f923fec7cd0ff917ae3e785ea8bdf1f3c2f745e78f9e179a2f4c7cf0bd117b63e785ec8cf3197c33c467b8cbe19ea9f9c05527e54f7633593dca15f1f5485753a78faa4e9a9d2c66927494c2638093088fcf1bcc3f3458580aa161290ac7d924294d1e3ec9346a6a70ac49a9531b8faa4c6a98bc7d5262d4a7e029929ea5db199c976529d807e4a72949c05525254b4638592d0a5a71f5c96952898fae4a22941c7d9250549fe14a927e84eb014c13a427780a609da13cc05304f109f6029827c8947015425144a780aa129a250c0550941127e02a849e894b015425251fd80aa47f2401c7d5100520063ea8800900b1f5440247ff8faa1ffa403c7d5100d47ee3ea91fa84f7014c13d424d808209322fec7d70bf917ee3eb85fa88271f6420946018fae18022fcc7d70bf117fe3eb85fe8fdf1f4c3f742278cda089a231c66b08c5035602780d48d3b19a434e415180a20542060c03d018104e601f81388d03199c34046838cce1a0a34dc6690d351a6633486988d2f19a434b46958cd21a52125c0410495094e0208252849f0104127425180820942241c043090512060218480890f010c243448580861212244c0430911102e3ec840a881b1f64206440f8fb2103a208c7d90821489e3e592268d0b199c34247f18fa61fc23f6c7d30fd91fae3e987eaa7cb1f2c9f253298fae4ca29e2c0412789501e377939ea76f1bd49db532b8fae4caa975c05325d549e60219278a41b010c9064817902e004aa02c0a10dbd500e0328125106a20a2a00c4a30cd6117c3b553ff8ed604749fc53fd8dae0b0415f876b27f7155c2ac8030a7f3) (q (ReplayFast.packedGroup 6 0x587e36e82bf0582341a33bc4690ced518e2a2861528c5587614e8252ac37078420856198056093aaf8c8ad2796585c14b95f0ac2f1c44395561590862192b09c7a3079158463c98547242d5326a6493deac1f517c3fa47358a8e5832399c7350d861cca346c6610d1917ce3b485f32406104ab06c7df25464e8ab05c90f274558261a7879b1061581e26084a4a5b3180427092d8ac0b15542d753c78f264f1ab01c5f325b5080e4158202ac031e8ca7d55ff899e145aafed2f903421b7420954fb8fb253eaafdd20b265955be15982b72add57e699d897b259148a63c49228abef0a6c1a555f5852257ce0718337015a4dd444755f181fe0d2aaf7d2c90d720fe2af6c92b10e157ae9cd89148cef19dc27595e991b624baaf3c48d25a2185c4bb88e30a2d57969d195e3922e25ac3f255e1924618daaefc3570ed5577615483f8abb7182499655d9843609d2a3fc7692b4e51fc20855d789b6137c24155d588e6118aae9c75d0725574612486fb05f1573e90592c8ab9b0d740978394ab970c0417e823d056e00c2ae4c54f2951571e3ad87c4ab8b1e8c1f291feab87482c3fa55c18ee656fe20c87e0ab7b1a2c8fa55bb88fe160aadcc1972b6f155491a54c78df6531aa6dc7d929b556d63b887deab67054408bc117022a1daaad8c00f000e1434063848f2b5f235442255ad857209bc38c832aab57567c40e41298aca040c09445098d861b4428145018a121b24280486f81d221bc29455a986b60d841f755a786ca0afc20855a5824a0f5c454884e84bf1a2c12f55a389f614faad0c0e904052216345825f092a2354442559f90a604faacec0e1006a0124081882cab371b2c36e8504ab330e2409c55978f161a12acac8d510b9225638b8806867320a444a8338917711ac45d883aa88b132404180812889003609f800d04b9564e2a79591831a17ea5b8c58f16e1563e3a6875b0afd563636186d10a09562e0ac924890a322ec42854858da21b0ca425589896220aaac3c3572ab14b063d7814f258216da2bac6c90dba0be227ec7870fe10f3627a84fd0dbd0f161e6875d078915c62b885750ed5561653086151505560e028804f03e555460769550823304643b555818206049aabfc21f049d55f6092800701590ef63be868087670ef41d9876a90ef21dc41b80acaaf70414093557990aa55de41a8126aaeb040c093884710a6252aab9c3a3042a0982ab6c0892ad955c69ba883eaa3b0494a8e8140aadf0d74018556d818e55b441f4863821206140a0885710c555b69ba80ae8fef482c92587f6aad71d9c3ac83caaad31f44ab3892b116625dc3fb55678e7e1d1cab2d2c92ac748941fc5561856a50d4213835906ca0bf417f955f8536093aaaec78d026e556e1ca8399053a0932aacc7a3078d52fe30494beaaaf210442b8140aaab1f643e9955395e22ecc58984171891554604a80c0aa9f15542d94d198a8e150c68c554d88362c22aa5c60d0c2634f2aa4c6a92591551e9c986768e871d0c1fc554581ba036c8425543811e031aaa0c0e901be3d427dbc037007600e47db553f89723a82a9ece891c621a2c75546a79052246c353553ba11254e68a28635228554de9fd85b2aa6b04740185273897e49caa99c215046534ae172824c957734dc55d8d2aaa630c7c078834aaa5f1dbc97a552d808600f4281552b8f2a52b2a94d22d0c79549e37587e4aa4b1f641ac878108221b5c3b55523856a103aa86c35f2a1954862a1856aaa3f0494a8ec83510a9546e38687fcaa0b225c1bb4639aa0a18e2a8cc34f2985545e46e88d6a9bb0aeca6e5515851a4c92a89c77128415446206840f0eba1b4c40054e18dca5382a87c8391099543621e82bb0825542e26884f0a9db1e8ca76550984e60f3aa83c6e90fc9541647e891eaa071d0435b85e6aa030f94a7954ff92f225aca7ec7fb0ff21aa439b87dea9f70d7c3b554ed8f0253b233cc2310eee19e2a7cc6bf080153de20c894ca9eb1c343fd54f386ae49f2a78c7710fc553be1b08276a9db0f943e154bda97a0ffaa75c35707ca0e4aa74c2b105f9539e158832e8163038405854e584620dd2a71c79d0baa1efaa70c4690cf5537e1248398a9bb108c94154c188465302a6dc35927fa4a0aa53c137294d5366269870f0a35509e3c59426a95b1f7c44487f8900b4ff42084803900620143ae94aca9af1eac3b554d58f1648e2a3bc77d28ed534e35d85e691e723cc47f54d1812a00c2a67c6eb0fbd53363b99412a9970d3c3b994c2a9931ba4a1154c784921a02a62c79528f5530e330879912a153061ac840ca97f20943fc54bd8d7e17aa950c70f254152ee3c681370b0152e6160840ea96f1dcc3f154b58d561f7a993d32703f152ce12d910ca603150c98054b18dba0bf2a57c29904f552b6369840aa9571acc3fa54a98f1a04dc2bf54a78f1a0e52a52c58f239d528e239857aa94304dc0e0489191220cf2a4fc359072950d6213943485e30bc436f549d84921bec342549b8ee2504c9519252a933065c96d549789b651b2a4ac1972469524e21787f0a923150c2b3548f8f2616f43fc922d0c7552361ac876aa9171dc42de87e312c618ea475c8eb0a55522648b89790ff1521e371876f0fbd521605f8506a9070ad49415481857e51fe16092fca8fb08f417c547b8a8a518aa3cc4db0bf151de3cf869aa8eb) (ReplayFast.packedGroup 6 0x11c7cb5633897e58cab35c0ed2cd522563d28894a93b1e2ca4e576589824fca949c4bf252549fe020927eabf310dcafc92aeaec70aa421b83f8aec3198490892f2ae6f0d74b9b534ba5ae4d140c78410832302fc33384db247e141c36f8191032a11d49a554e9868253a2bafd33b12da1f8ab97c79d2e5d5d761038205010958ae92583f892731e2c12489392c560adc159803106ba04bc1cc575badd61a52bacc6150bd5246648c83feaeaf490c3fe57558d521ac4ab257538f5a1a729aac29f26a95d46241802901815d3e14d824a8b4f169c0a856fd89025bf4242574d8dfa1fc2ba5c08300fa0b94695802701815d26024815b1055535612594d504995d1e041807d0e2a0d2aa02c0f101aa5a94a02574589825d0e3cf86948193002c064528b8a22032a463c6f50e5d001601d88c7105600142355287a5164a1aba0c02309015cfe36186d305f15cf60118482ae77224c43657398f4216e208dc0f301a9029607c811a8147029405186deae6f0d6c018573581e614fab99c6e909a213aa9b4c16b26d15cc63d393a6ae5f202498d548d8fb25232b96c71b08962002b95d43524de5ca60c99727831e4b52b92c4cf09d55c8e3a9875b0f855c8633586690eca1d642d7971f89821282954c6f125510cc641e8853018e001c09f432986621b4c1944ecf9e263b3c18f8f02ae3b10fca60571b92f61feab8cc7732c1d5c5e96a920d08ae1dac1b28030ae2b25a49cd867aa85f0d7ca1757138cd6199c24256218ed217ccb105711856e029a4adc2ad12b55c3e3888694ae1b17fc0e485f8ae171c4439757098c4a4bbab83c18510be211aabcc1032af15c160e381d50bf956060aa9580ae074c9448585c4ae031bbc340411b89f6030208cc11b02315bfe04496fea4531be491456ff81b202bab7ec6f90d010b7e16f86deadf700ec2599324adf3130c04256bd811e5af2b7bc03501d25b260ab96c8adeb1ed43dd9284ade700b4b7943018a72120a17bc2f70d960c02b79c5a5093d5bc6aca8492addf0dac12755778b8655dc48356ed8982127ab1bc24b2c6e093ab2fd65f03f15b66b6c8124add7115c25f8480add3131c2f056e781ca13a405756e5811602bab71c15d07714de60ab9379028159de2a785fe90b722a442d557982aa55e4b3b56e187765b7e14c83eeadbb036427485112ad95b6e377872ca64707e499183dcadb320d443481f8adaf18ac857c809215d5b56261849e8773040c94643af87720ebc3b556d3888259aab68c54f0bf556260269588ad9f005c00f8084ad9b087c1b456cb802a0074042438b87160dfc3b556c980924c9ab63c4c901fa14fa498c94f12624bc2b62c37f049d0e3609c8381071a1daaabdc15d2af55b0e04c809b0dbd5b06264816f0b461782b5fc30d018958be14a962ead7b1434063482d806e20b2b5dc03d01ea0212b5cc45b090d0c8e18c83230dbd5ade2c7814089eb03e427a809b01815ad602584b10d1620a44418260ad6700a406a525180fa4942b58c281042a08dab57c29d0d015ab62a685cb0efe1602abac1552ae95aae0738202ad5314fcb53c6f30a0d5a9604f831901a94a360fd928d024d515625f9454ad470c7413b802701a95a8604780c4ad3f49dc4a283c904f15a7604e92d4ad1f1b5cb47569b87ca5672b4cc05100a655aab05c5452c155a5e6219695886e2feab49c051022659e60c492d49c1b59e47068e4d06e636a2b48c0db1b255a3e17f968105f95a366d181611bf9524e93b82788dff1bfc3a8949297871a2c5e1568b82aa59de081813eace71d643b381d103960f3a742d6731d0a12cc75053afacee4ebc710568986e654ca6d9c16502ba36cab43c041007a0bfab42c0e12d07022c05656818cce19b4aaf567f81d603746c9567d83a60ccab3dc373179559e6b3c8dab06da3692b3cc36f06e2383ab3bc28d050e3822b3ac03b0072384ab39c4bb096e39f29b1c21526c535ce07080e91ae555f64158827106e20d4abe5671806e00ec6d6566f87125672b36c04b008e3622b35c09501a959a6b348e4b050638e2b34c291050e388ab26c4c32c99599e08285c6accb2e9c5d784691745598e41e80c4acc3038404580ad251607eab2fd59f10cd5676333866d2b3937766ee8dd906e236826fbc6751bed59760ab8140acb701340248dcaacb3039c9a756578eb21d94334866b094216d2b2acdff2ca73a6431a8ea4a8331b9423494188bd318142a385e8a4f3199c335848527ea49e2b28c07100f603e407f9204ac97592c6f7564f923620a2b26c6690cd6167c251564b8d1637e2b24c3470e5958fe01f963eac8f1d643b386690cda0f241e5844504ed36ee7108dbb06e2396ab22c4c50909393e70686751c9d590e07c853eac831d643b386690cda01fc0bd827707954db63ac875126d9567614e824e9d530574143959c86a73a3c754858f1ba90aae1a0872c84b30aac12c822d06a60862b1fc10d012e4b52a63c78b298d4a5e94b85c0ac7b1b0c365832eac77088c1b45639a52258bcb1bc6fb247158d60b785a502a158ce22b8484ac630a6413c529d82d24a72b17c21b04954fd63c293f4a1df0c34877562d86ca0afc205562b8df211d434251318e020bfa786cf0d219e0b2c89856298f661ee43b556278e4e1c8436f562580a2013c0fa562389b617f2b10c1a12c3e104a96cc76925b1)))) (q (q (ReplayFast.packedGroup 6 0x4b22c02d32b300a17fac42c7ad2749620e0cb950cb103065cb114b738e1a2dcac3fc70d2b9f573c4b0587d903e1f8ac3dc44523fd49ae3eb871524d5559e92193a28e971af43a58951267625d4af746bd8d7a559a5b9c70b16e55d7ebaf894ca61f1c54987571d83165c72bb7c7152edd61e63a985b8b0ef16cc2d88557094161d60da8504b0e759ac0f65871817e06f2c37c297069547ee31391faa74f14cc24247a98f5211249d357bd8c4e110c0d097bcb0db1e9c31492fab0d710acc31586989b648d499598058ab61574c0286deb0cf01dc021803d00e25aa4a9658658e52140ac31c34105624c1a8fdc44923f56186262848899b71ba466d52458c0e4914c2a551f82060554a8f541da83a0502c2fc13b0b2d0f8e1ab813307c60e52c2ec4c70911251e4a39724b0b718a4403490f8a42181c48792528d0b010c0208684af535ea434058598886611ac2bc443268d615630388ae8e371c6c2258806a8531514a14585384360beac28c6f3309f136c282584d91ea159ac25c1730271608e0cb98228ab3198438384d3125505360a6855902394dce3d79372ae4f1d641af843f2f1a06749e19726b0931ebc9fe584783165302c22c0e70522080aabec0e52af9610e36a876aa43f0d543b8921eb0831e843c0835927fa50caa13c42b284d60feb9b876ab07b1dc43e5983b8a865f8290fc543243d60e640b8832aa9f17343d0954eb06f1844457491b8f461e041f287c48d47246c35158358cea11b2c19c03d007e06e2c18c4bb040560be2ef85cd02a1571e3a995c6a8670d64a19582d88d24642c15c4692e4960a60d0978cb04f0aecc12c441081d608e1ac978ab0431d543ae87c4b03f133c495581d90fe0982c0dc70f1255487e3cd921e8d3b014c02a869cb0331b7417d488184ba220442c581789a213bac0ac1970a6d604e2139498b023086c1e5580f843609dac06c4232931602e0cb97bea6f74dec0fd551faa3e04fac04c1050249601e01b803b0ad9239e30c88c111cd5f8633097e0af0b0d84bc253bf805a00bc9df5805857a0ae40185415a82a19eac01c26d2a89600627084df2e6e00c411e8392a9d71e04a755509888a5422bffc11f0ad55ff60de838f03715fee2b290a4ab3710ac05f959b260d5fe638888c6a63f07c40f780d1263d5fdeaf4950a917f159c47c88beafeb5cfc39757f3831a18742fd57f18aaa1daabf7c70712815fb61b18030afd7121428056c58dfa5b12bf4c61d2c465df40cd57e78c3a5f960c69622923324642f657e3aaa206e2bf0c79712a15de61ad9778afbf043409c57dd898e1202bedc82b2b415f6605a81bcaef30accbbc57d78d921b7417f57d5808200f417b44478e36111c8fd54df8f16537abe9c44129b93c168ae84e91e0949a63799268afa31eac9d257cf80fe01e41a557cd899e13c2be5c0f701815f260d482feaf8f1bb449557c5853e0d2abe1c23d05fd116622c84e2af8302fc0e054838842520abdfc5fb0bfa1da436e8410a4571e2c91557bd88261b4c36e88070eb61802bdbc77508d25edc2f6c5450bd95eee3d085b2a8134e6c46c94088bdb13442f657b9906224a2bdbd5eb0cf55ed636186d109fd5ece22c8486af63131c24257af91b213c2bd6c79f0d2d5eae0e080f7240d48ae37c923924561a02bd4c241006150be21e942eaf4f1164240578788825e1abd2c6810d0612fc22b86f909015e8e0ba8138af43015424e8030af3f0a6413b579d8da21802bcdd2b50bd954263d69508af3315142f6455f88c2157a989d3130dba17f2976d2ed04f15e5e9768276af2b062c207579383165e32915c24124555e460c5950caf1f45147df856522755e361af843f08255e2e15d84410825511e9e385470c26511c4b957898dea1cc2ae9c74d2ba551f6159947caf0f0aec9415785857209b411357838c3a5e06bbe819b0bf617f42ae84e100615dfe1388226aefb156c26f85f8aef7136c05f87010a0d4b3626d92ccaef308f41135777889a5dd60c5853786b250d2298c5370a615dce37a82b505f15dc638a82b106821bd4195929105f158ae4b086b92c550c3e18788acaedf0ac437a86deaabf065c1af8410a2631c04898955f05f950b6268942caedb1f1c3258732a8bf517c96453838a764e0abb1d5c1266a53daaeec351082e5772bb0c01310ca0612498c661126120163ec8804a49b1da492656d38f9a5d82abbc1612aed5ad614396b4871b05cc1c6528d82ba4a32af2c6072bc956960af95a4910b12c4442548f8c1a523a9fec7d927f9500602a9400abf31e54afc4939885624e2a48c77129214de60849378ab63037cad855e78e16579aab3c6b32acd50a63ba9428a40b1b1490256c786aa5d8a9b4c05126d15af606f96bcad6f056cb5b568985025a22b51c1572cc1096632f8258ac9303c4b51556d8dea5922a71c15d024d20be06c956c8253056c094425f850e097a332c80b29c5198e331882e8433199410c44558cc611522d3c16f0b4d5b1621684fc81db03b4b6956c1853a5b12b47c6412d81598e32596c6aa670a04a9956518d8a5942b20c6c52d1d56660b79640ab0f05ccacc554587ca561a346c7070d1934ae14d8d2aaa83037caa2494b81d655024a4c155129525163d38948911b0a5c4a2433b81ba0cecb31888caed72044a1b576990264aa2aecc2952bb15a9607896a4aecf) (q (ReplayFast.packedGroup 6 0x5fdca7059bb88d246f232cc6590acd622e3c9988ab3731e54ab359b78a8a5832cdad2e727261f8232cc2090cb166ce2a286072c195b660ae96d8b3631e54c7259af8e2a49a2cd6c9630fc566ae308960cb3531bcc98757578e1618543fa493d8c265d5c49e599589a66652cd2c77d33490b1e16384f0b34f14842679450b34b1c4c3ce999cac9f593c35259a3a4a657aca7059a18986128accfc7a10f89503637487410e6e50349eb52a9901e4aa2c87d2cb29fe1fe448b8741321d667637796db27d619fc395933fa67e1f02ccdc76f0fbe258c31e53678dea4d9acccd50f2b01665e23c857cb32b1c2ca2359938c4e5cbacc8c6f10fd7203c3f5598f8a42182c91d598d8a42182c272862d0ac216f48f391dd33174944ca35989831a48d2cc3c18d265166162c991d2b3071844a0759818a9e5fcacbfc81527d565f63c48680b2f71824a3d5979869e1de44a759778ff647e44b953639112510a2e4c5c90a9a255a43fc54d0b9616ca18ac29704420c5413a485785024d8a006c85710fe0032cbac08901895bd62ec96f502711fae3bd87eab2e7131c021804f01e24d52cb8c427304965be97384692fed19662dd85650cb165b626d9866b2d7096c6615969802621940c158258576062cc1253458de65e2c3b39345261d659e0c59232b1c7489c20e823131c6259acb2c18b28691e3621181370f1a527acb1c5470c224e8acb0c46532bf047c2c1595d8c225322ca9c17d037155be2158137293a654ca6f84772add656e081882cb2b313444955957962a08c45da595588322ed2ab6c3472ad911c626c8470a61f1f649875835896e60d2934c7d724d14a2e06f928aac231824b0855b1895a56c2c81c7933205619e3f39866a9af1f5ca6b54e18eea5382c57c791315d553e30d954eae4f1b5cb9352e78eea4b9abbfc3612efd19e637386788ccb1dfc33256c1843e5b024a1c75512855c5e02a9716b2a71bec2158137293a092417f94df08ee02d4b9b59518de61cb2ca7c15d105965365bf8b89091a2ddaca5c6e532811b0615686c1277965260508458b28f132429f46ab8a8a07fc3f086ab0d5e2544489920eb28b1aacae05943831a17f2bd2d5d92f4961be18d986e8f0f180c31b46f7885a1e1a342c6f70d0965062349724b27f25a446c9724b27b01e429f4947899e251ab92c5212e4964ee98298548cb313ac28e8658a77b0d549de5939831a07b2a8ec1032a3964de15683f8b0e30634c38593586821132c99c341118d64c60c685fe88af115c24145efa4464b742f7567d83aa59f2155c6f50e2a0aaac97c70b2f8d57fe29095feb25b147431b592b8c1252b2a7cc04b00920eb22f7d4f90bdd64a6371867ab03f1ba4c0f59258cbe1b94c9259278da2141ac92c7d10e1a0ab449547878f0e1fba458d8e31161484e2689212b247183c9815921898e160aa12d4250ff9559ec8286152acd647e2328582b22f645c5d94d0fa5924bcc3858d0eb23b0ac438a83410655646e2a685c92951646699d897b116a245c2a386130ffa1adc2f7591788562c4ac8ac7150659644e2a685c90b6216cc3a687ab25261602c88c5c90ca9643e30493d6b21b1874b68590b990a64263048c82a437183c90d59078c2e3272c82c70b0c2a1ff2c81c70b0c2e1ff2c7ec70d31f963961aa84372eaa1f84c7298e8b2030ac419658ff8d921b4439642e785ae0b9c36f58fd8e162ddac7dc10d2f4563e629a87328d2b515434c449b8f561c4424d8694917f197c23488be92b71c344ad58f78312034c0f858f5816e06240de58b3a7f64b5cc598030b1e702dc26e8504b1e31b6c19758ed8df24b5cc768030b1df1eac2d9416982d20542c76c47509fd63ae15a834aaf531bbc3c5c78b2f5163a6baa945eb1cf1514aa458e592c21ae492592aea9af19a4a6b55cf8dea1cb292cd25907f15526aa486ab0d66573c3ef58e3912e0dd2c33c6f330cd638614f928088e314cc23884feb1bf014402781eaaa0b54144b354d78aaa535ac6ec2a92bf155b614e973f2ad9534e4ba87fc83ff259c4b08951260a534a0fec1fd00b607fac6dd41311124b42c6cc16d02a1635e15698c0b1ab0aa420d9513266a0fe2c69c7d105525f1ac68c4db2e115f1e26797c6b19f185c64258cd8342189496c95fcaa931f2c4a7895112e6259caa4588d8f9e1fd44ba988d12e5632e93f83cab1930d441bc556588721c341569564b18f254448985e6a71f15ac9c785e6b18b1c2c64258c381860ccac60c70f099e2502c5fc7150fae1bccc34581b89a6606a424c84902854ac69588974b17b1b4c17e58bb8dde48e2c5cc6f505f562de13683c6b16b1da4bf684df0c015526aa487deb1675e8423a8462832b06542708600b1631bd417e57ef8cc25fbac57c70525e1495e20d82a90dd6495aa89c41b2a255d7e20c975eb15b121c265583db07a259ab24c2972c9162ae0cb9434b1531ebc2aa814f0c4a16cabf6c3612fd9629e0c6989eb14b5eccb5c8600b1471224262872ead0f1b7426f84e12d0e00c2c50c1a1313f189494457a98d0a5ea2c4ec3830ed5626e36e85feb133010401f8398aad31c2c2679568b12f1c34a2f575b8e225d6c91c5771888a5dc2c4ac489098a1caac49cfe323d615948e0589184b64bc2c47c615115d62364a892dd29a51d2e3e6874ab117184ca3d58898c26522449e58878e1a) (ReplayFast.packedGroup 6 0xe743ac8767078e07342f2465d8cd219ac2d284a28b6f1d6404987510f8a1b34362872f34ba690c662839d0cd219b403b84a90b9e131c26185b7111a073432e85e51c9d1976334866d111a6974b4c87590ece199c3a89681346634ac1ca810b03c664649fc45e5852659d46fb81630bca012c32e8e171c2a03a4345964e8cbb19d410a8e7d1cf603a4b5a45e59c1219d471545b78eb21d9c1e382550cd2521c4b492b31986329c95b8c8c86f75ca420943018aee691a12cc41d2761024ed2186c50d9a024c396872f198a1b5cb4d83e5102a1ef45da8259126a489c20a82f9162909665268a4904b232e41f28bb52d361b8c1e886d70d8a25a446c8301162a594417d8d2f015214cc646924118f90c064b3889712d24e6c3b786e30eca1d4420e82311c3219ec1bd811f0aca160464d42598cce19ac26283011a5d024e5268a490cce32fc14f8cc507ca22641a092eb0dc60f941e88bb516da4fa462599552b8219a4661896d04b225849258967112e25a43848a4714961dbc37187cb0ece19741a882ad129a0ffc1bb892b0866024c08285b7194e5f8422985e52ec1226619a83d134862ed458a841d11325c9c6255a5fae5210429b6c6cd0d8a1cac9b680ff1a5d69763ac87670cd219b41e4888d2ad537de6fb8decb4b706bc0d193f8b4b31b5c36282fb06820d1c9755a018daa1b14d005a498cda19acd245a57998612346465a5586a210641ba5a5386a220c2d28c6c50ea206cc3f85a4f84622c52d26c7590eca1d9c3af8751039a071c9ff5a4b8cd2330ad24c19b2655691e2639712b48b329c65c86051961690e3338cbeb48318146a25a3f835604c40da93f8b47b0be40da82fab477078c9fc5a398ece1d64c8c5a3783124fe2d1ac7590ece19a43368277323168ce333866d05c668c614d824cb45f1b3436b84452c8e072c19753e98d9a1b543b386c52e5522661a88777055208c49f4889906e968b670d86751d0168ae36a87650cce1b143358751098a131c282857f090d538e00394e2b4531a7c94d569d82265a729e6c6cb2799536e3c0989929b5689e0ae81f8b44b0b040ce978cb09316cc2da860309166122c57c0fb2f894d5e2649356a29f43ac8a782cb1e69612699692bd315d4f9e83d908905963bb250bc43f268e285a988d0ad23c218cc8f94a17803210fc988835f27ce0a643d793c303165e2c2098a170d9661243dc95f0abfb42b48f5863523c1285ebc599f704ed16a6412932c8033062c038803f007a005400c804327ce10fc988829906be57f40a787d92f16103420992eb04ee1b2c36986dd344a10a428396ad273e03540fa97430b521db45138a17145a281c52099c71465689603880150c3e03540fa5505aa0a1f82d11c5cb0f7d68868ee8f950a1a473acc2d9852089687e7c78515239168768f191d50a1a3e62a3cc55528f1686e9968c46ade74b7440f95e7a7ae1ceca0947a5899e579a38bc7170f4a1a72b1ac4c32de658d2bdec05100aa16e27ebc5891fad5e760d097bd0eba1da4bce5a198f462552d0bc5890b1e411ad0aca1714360212d09c15b10c55be602a96f8917f1dd445f58c384aa630a7e3d1751f8e15948c155e592e6488c4ba889712ee221c9cd86e705520d4420b8777046219e495782d106ea675c1bc867b096e0a4487d48d58f9e57943a2981a8193197c908406580ca20ac46a884101921242d08c41b0552683e21c9a0d8e1a25bab69c70505521bb4b695a0ba60a1d149d1521f886e487aafdd5fb12c164661e381d907951ae63098547323217bc20089730d721ff2a6bc96529ae4b4c27098b4b41313042515a078e7a1f8295bc797256d60fe3c087d70daa1384c1f58438fae610c300474b8a861e4c3a55a058f221ff23c5c55b0aba1b243c55a03a44a640aa35c54528d5680605b8506b3ff197c37192e51269605e3749816b3b7676c4b059fda8864e4ca705563a73619e24b7c96f33fa1cf4ab159fda5921cdc4b755ef8f2a57bacfdc6e50ede1f82458c35129ee10643b988b0b3f31e04aec827505320e4acfbc365057e104acfac2cb1ff967ce23b8582a56f1c1c95b59f18f26583ac74c5470c261e4c90b575989a65d62a44c097006117aea4485eaafe31b8ca9757558fae5fc2b15d75531d258ac3f057a58f02010401f8396a637062ca194d2999ee34a23c5c4e10f151a6e34d97a50d2d2036406931a928f197c4a3586d8e2661b242bc04b10ad4c76389931cb3df1bcc27f599b8dc61484ccd579daf3a201a95fc701257d67b620d8b14b3a7197cce954e98dea53a2c6bc7d131ad67ae10e82c2b36f1b8ccdb59e98de614d426d84feb3cf1cac39680ff0a7d679636e84feb3c704cc0e059e18412196a4b2d8a92556130c4b259df887210ec5f4545988d2510ca2c9490b3bb10e45b059dba4164bdacecc43b28bd675e16a80e305a14e5e4ab8c9c8a574e5c2955465a60a5192cead85524865d5aae1c9610e1a570ace9c6e72541626e0cb989b286567462679924b39f1c3444487faaa4316f4a9058e588366392ce6c4390ff50b1e35f82c6b397483c48b94fe8e871fec3fc86b90e856726156981ab38f521c4b388f512d223642a2846929365ccc3178566b38b508c457494788d21b944a359c38a6a196ace0c80d0c424c6acdfc54508d215b29e4d3c9219166f630a9302928f14844a357f788d2))) (q (ReplayFast.packedGroup 6 0x4994715452f82ca18d40748acf0a5d397e3b294a895fb010c333866b2e26120c49f856109ca2bf47154e3b9d421a2c7174e2b9bde1a2c70249ef8fda024c68d87590d9a1d9436b86670cd219ac0378051009e01545708ae515aa5c4c24186e30ede38ac3de85b5156629ec305848d0e6a38b47478ac313de4ca40f083329c5738ec75e4cd39d6a0a743de866d0cce0934b378cd30fd9384e371876f2e2a521a669c6d50eca199c33587510afe5c4c24384c528d91fb63f68cd31b5b0e14ace4d6f896e12f473f4d21b47e4a7268dc6690cda58c24d2ce7b0cea38523f6c7590ea21fb43df89a52cde334e7588667345a32fa4d2c7ed1d621d943b386670ea216044d283991936397c65f8cd31c2636b41b98bb499a719d470c85651b4926963b287ed0ea2160475880930daa199c36286690cda4984ace829d06d609344d287291a560d0474285031a36348460e8b7d19a6096c9f48e2e9a371b5436285031a3638ac6b78dac9c570b14b388d6f1c5639fc73e804b050e0584abe4d6faad6690a68dcd6f1aea15946ae49a58d8a19b4333829d049a1b5c17e80a90fda203cd2187650ea2160474993072c8e269468d56478cda199c14e824d0dae4c1c4079a4304523314cfe8c7c934b348c66986e3290e25a446c89a49d2720549f887ed8d9a1b143de87ed09921caa3f6c17b1d62024c36686c50cd219b433587510f7a1cac39687ed053e03fc13c96cf2d961a4401896f915ca38ee71d868b1d255666b94978a93df27bc572825b137155ae2348c7caa5b37dc7025525a7562db2410c6d70ece1b1420881a91041397e7328e5f0aca36aa4d0c7751341543636b876734bd4fa671584e91acd4eaecb58c02a6db312c21a8c028127024c3ac86cd0d8a203c5268a490e5a4db49d553cf8cce19b4d1853b19c2e35942748e12a6d337c41648df48127024c758535b998a4d5ecaa8c4a9ca3293401f86d70ece19b4335963f0822312c20d8b15025e02d40184e3f8d9a1b1439749a5a48233ba4d0c6e3336922462188cc515e239c2410c2ff134a2684b944787816a0bfa2f2cbb514921b3436a87670d8a655420e8c4b2e562c522dbc1e3078d10f65788cc487b3391c70d82cb1aed09663ac87510f89053614780e70679024e3ac8751198a024c3e287c1348616dc3948259029a13243ac87670cce19a466186a107b249fc21e43d980825a641ce82c50bca0dac1219647099205bc9b480851be637c406b889107b1179626487590ece199c948843d878e0f2c32e81cd2c9505363ac87510f8a13243e087290ece199c334866d029a093c128929104fe0b141e5865d1986292c523869f087a058cb2c8786829b08a43ac87510f8a13243e087290ede1b8c40a87670bca0e5420a893512d24e6c443867b08ca05323c3ce410d16388a21ece250d1639420a6c7670ea20e5420a82290eb2199c215927f162a05341e380a905aa0aa41528c4b087a2db20a6c0412d321d643b287670cce19b43a8824d24fe01fc1e383cb347268ec0a685830bc1179626496990eb21b543b386670cda05d41c783010bca093493f8b1500f60f1c1e596a90eb21d943b387512c7e549462581e7029e106cc219a451cd9179602086d70d8a0bf412180f9010909663ac80930ea21f142db84c90f821ca4d219699073a1d9c33482592f4a53ac1cb8175036217943c3808504fe0c04b3a8e4f27d237da3c3d6990eb21d9c03d80f901e64bac1e5810b346a4fe22f2c7670ea20e5c0ba97a509925a643c3808526ae03e409781ab27f109663ac875101261f042db87290bca1e1cd1780930eb21d443e085b70e5217943c387c50992690cb4c87670ebe19a412c82c5276e594404281530ba2176c0b79401348e596cb3a8e4f1bee382c14996590d3e330a3c3c267054109666629a430eb21d4404987c10b6e1ca412c85e52d3210c4a8697291c3620844ea42598dae1b1417c82588bcb1d6404987510b6e1f043949a430dae1b142f29a3d26b509665da8259162917963ac80930ea21f14acc952d0dae1b143ac875101261f042db87290f0e02a417d87672762179421892eb279e0f1a2f2c7590ea2024c3e085b70e5201d436b86c501520becb4c93b10bca10c23c3c75901261d443e285b709921f043949a43073a19a4336866b2ec21e1c251865d0b9655acd2382772cea393c6fb8e0b04fe058c71f57618eb2024c3a887c52b3254b63ac875101261f042db80fd0f8a1324394969914922ed404297271c1a0a8421881b334b14fa60b18e0b1c7f039c6618a4b3451382e70586751c7d4ec67068bb48f0f2ed43ac80930ea21f14acc87c1102a383465c875901261d443e285b709921f043949a430dae199c362866b0f0e0becd16889989f6120a3c3ccc534861d643a880930f82105449a896b10461f142db84c90e52147440a85bb2d321d9436b8767086222642c185e11aee00f407c81ad010a104c15083c10f0e16e244cc6670cd6010c24184fb0bcb5ca40dc45b7b4861d643a880930f8220543e296990d9a1b543b386670d8a19ac3979a5d02de16dc32e88990bca010cd23857709060e5c28280f7010a0d1c9add9571c352266333866d00820a6c9ad824c8bcb1b34362872f2d321b543b386690cda179414b827706820d1404297a513aa54b456889a114f208c452e85211c2d17967278e8534ba) (q (ReplayFast.packedGroup 6 0x4dd4b414e2b8cda19ac01e9488863b0a5c18e92ea9c530b2c705c08b01c602b26fbc0890159377e17d84309b775d24420452f820a14ba6c7c3730249179636a86c505d217926acc0d932e93486334866b2e3d27560258287104d2086028810b03960cfa3c3c7670ea268cc1ca96808d3f040ca0144358346042c21a45e589fe5542297c15d024910d602893f8885b32ac1188b0a87a71b5c3628786867f00fcd2d419d807e3482049c435085a067421980930d9a1b5c5b683d3067e0f56027805306650f4e36686d70cd24984b40832a867f0f4c21685e5067e067404986d70cce1b14334866d10420e7c2978e0f1c4e524c1ea452f885a2ed43338cbf0d3e10d40ce843316da0f4c29780930d9a1b5c36286690cda19ac218834106560bec13c81b5017e020c6c78dba90430f4c3338cbf085a1794049869f086a06742198b6d0a5e393421883410d9a1b5c33386c50cd219b4335832b05f609e405f80831cb6120c727469f833a10cc36b8767258d10d619f819d08661b5c3b3843518962934524837a885b0cfc0ce84330a5e1b5c3b397a5085a10d46258a4d06f510b65b6819d0866024c36686d70cd210b4930832b06824f3a216c52f0ece1d441cb839301261b3436a86c50cd219b421682790a26020c03d872f026e06d4b8988212d5110b629787670ea20e5cbd2819d08661b3436b8333009e38a21e9c80f1cf50cfe0498c02833b024c601819d16da0cfc52483fa867f199c65f842d198a0cfc1e9841518960d5449a896124960fe415483411629144e334866d052e09e21fdce0b00a61b3436b844126b2382a19fc0930a261a7c6fb8ddf07a610540ce86cd0dae199c334866d197e312c371876f06aa0cfc196827904fe392c6ce8d5907f50cfe1e985130ece14bc19f89d5176a38ac36b86cd27de38a6336866b01a604bc0184e0b8ece56626fbc33f07a6108c5da469f8ece14bc19f89d50a260f4c0ce80930eb2199c3a88bb51c5238ac65f8e0b0f8a1a7c6fb4e0b8a5e1d643338751197e382c18087c49bef0c040d88df693ab5e944ea4e2b8a5e024c3b387511c520e5a34fc0e7052214bc04987590ece199c3348751176a330c65f8a4714962924714869f0f8a0e5ca15830102c6393a714c6d70d9a4fbc3b287670cd219b43359261071e0cb419580d303c60774a9a4ddf885a331219fc513067e1b5c36693ef0ece2924acc8c4a9baf00fc336866b013a04340184799811657ca19fc3f106d61b5c289842d07a614bc04986c50cd210c419f87991986375c17d81b51b75375e36686d70cce19a4336866b24c2093c196832b1c72020c1d184a103c60c4a19fc3f106d610b41e984311042144c20a852f01261d6436686d50cce1b143348751198a32fc3b986e30f8a1cbc49a833f099225a49cd8dd704520bbc33d84652d51375e36b86670d8a19ac17d80bf1b1f120cd164821902a39ea3ccc52f1cb51bfe15492588a2706745b6442d87a610b433686ff0cce09441ea8e1a87a70674d25851307a639721eacbb5349e32fa1e9c52f1c9a1e643b3875107aa37241e997a5072a042c0e681e325aa37d46c7808702c6036c41080c487a70f4c5da43d587a614bc72680930ece199c334866d0ea201241d181591c4e09e413e832524be498413f8d8f1c7a0e4c73880dd13a62f8c34f942a87a714bc7268799012619a433683d307aa389c13e832524be49846c78e3d1c1e38346ac8ddf2c7e35ac16580892be53566047833a87ab14bc72683d5074637240ec81cd03c6377c6fa8d8f01b65a84410c83d0fdb219c0fc479980a2014c3f645138a5e199c36285130f32007c03593c513b2383409c920915d2107420c882114051e6628985e50dfe29245da8b15082e543462545e58bca3312289c52f0ece1d441ca87590d8a1f1418087f10a5e1d9c3a88395026e326c3338cbf072608a436a86c5198a67f4728850718f90c4e6e28dd70d16372a0cec0930cd219b4181827d033a1134a928e28833b024c18186d70ece0c4c0ce8411346619a4336827d0cce32fc9d58e09084650d4cab4313949a2924b94419d8606024c3349525033a105436686c51c561cb43348cc30f321c240498667197e0c0c336827d1ab22c54152880f198a24d4cff896911164acc18992f10a26323273dc52f1cbf1d643a887c09c571d9ccb2419d8dae1d9c336866b082206740cc8a4d149200c23f6cdc90746389a297c7ed0a5e397c71585d527e1397e40a852e9c77020404183ee9c57691c9f8452f8a5e1fb40498e2b0102020c1f786ff0ece199c336866b085a5b14aae84869c5714bc3f6880f24f1388e0d8857e99a738ec74349ef9c5637e2297ccc50d9a1b1429789ef0f7a1caa4f7c6670cd61fb429784c7090627bc02186cd0d8a14e49aa8afd8f7a1cb2297d3f10fda19a4949852e959f2b3c25e84bb1d2d2b3ea9f8eaa8a5f14bcd254891896212bc755452f93de334c3f680931a361d9436b86670d8a19ac3a8953d1d1612bc2978e3b0e521314b8984830afe139427d853905f64a041f588911c56059402693af15fa1a2c6be8e211c96038c5674afd9c12388c6b380e7159f0b2c92448918126346c36b8767034606c4208843d11221a2c713452f895e01340498d1b19a64ebc3f686cd0daa1d9c33386c50cd61d4428e872f053e2bf404083ef1cbe121c27285050a5e) (ReplayFast.packedGroup 6 0x68acc7981ad006204740a481fb1a3621acb3693af105538ae740833f2ca607dc0218a2f1c5653440dd4e2b8d8a3a049d5932b013a0f4c12c833f03ee010c36a86670cda19ac1a9807d2f8a38ac243850531e606a4018812f021638ec22281ea9c571b34740835300860cfc0fb87650dae52a40988e3b25aa3a3c71584451d730ccc1dd81ea9d1f1b5474080430dae534405343d380861b54333866b28da121c24193e900de04c4d1f83d325a9027612c8e81067e594c0fb80430ece19a402792f106a601f49f8953f1d1e4b5404a809d345606f41c38e3f063a3ae465a92051c5b01340258e2c9d735f14407895308613a3e740804325e2013cd2483532a7e55ac0c38093067e594c12c93ab265638fc18e93af2afa042c6d989cb03ca052c9c38e9d1d1e556c75c557d863a1d6436a87650ece199c335811d026204bc2438e3b28da54c41e7555d8daa199c362866b036a04c4aae5489a9123a2aab5c80927e155762828486aab703a4ac495a0aa7f20549f852059d024bc402793ab26562b3c19f965300861b543b286670cd651b424393e90ac252a409892d5012a4964902831d275e334ca9e80e902ca4d7a9d5c08300da0d4a995c6d50eca199c336866b049a093ca3694a9090d4bae02680451b2212fc1a94e5582ca058c72a5279851a080a57ac6c50ea21fc457a8e68a4b300e401a8d64a413011c19f8e810cd239e40fd830310ce21b441e92931d764c9401c8e172d7a385275dc27f25d64eba73cd37b2d413756074969090df143443749cb806e00e46d2435380861d9433386c50cd61d44b8984830afe63cc09892d4867f3a044e58dff067e496402780ef1baa3aec0b881b1035e482436287510fe2010cd2487590daa1d9c333866b1cf214141a98e3f090e020c18e81372a6238ec41083ce9cf3010c02781b12a1a05c407787590d9a1314327971324da074409b81cb03a659cc403809324f239e47368af126ed49666ea8258a413010c36a87650dae199c362866b05fa0bfcb20829b2952021424384c50a093aee6ea80430eca1d442bf9713173a68aa724c28f2b4937560bc804f008603bc263808504fe691c2b0830127d21934d2487590d9a1b54362866903a2072c0e98b9d100e1414949965b24f21ca47478dd51d7236e46bd8e491c3f12c407195249c0f09f4150433f867e365a701c31f2cd5272e19f89cb1c0d367e41c890a973b19b4335804f012a00c43b287670396071408e43538daa1d9433386c50cd61d441a949cb9d0208246cf804f0d9a010c3ac94d103a6072c99587ff24f23aea1a9d713090615fc0d78504867f3a045ce8e031d020cfcb8984c50cd24a4c90492590cd6199c037848701863a049d580430eb21d943b3875f0ea253440e793ff023a02dc96a433f9d02030c19f93ab0eca1d442bf86692526482492c80430daa199c362866b098e120c28281a506a51916750850d1d210d4e3b287670daa073c08e86c50a0a05e4333866d0cd663cca3681b300625574336806d0cce093c3ac876703aa4f0c1f78e0d13810cfe74086d50eca0cfcb8687650ea215fc322864b06a6180cb97927886a715843b287510afe191444c866925261d6436689cb06a606fc0e381c9031637546dc88071cf227d4abc843701250d4e03686670cda0d4c127842b04990d4e3b287510afe192c0298561275e0d4c0ea85cb2dad0d4e0238dd506a63a3c6dc8eb901b212c4a924de982aa547254ec6e708364a924e5c7650ea2030c02187590ece1d7ca6893fe932f022419d4645898a192c44c81c300a2199c335848309ca19a494980c300861b543b285ff27f2073c1a996ff106620f442f814b01b202240e780c300a24fe4080972f01266934cba84351bd239e421c8182886b183c9c343539ae214546bd433f9d0222640618043086a3a0418086692526199c33584c509062264322853506a61b543b285f90eb216d406186670cda0cfc0d8813700da2a8454e8aa52c82093c4e58607132e08c470f4645860219a494987650eb216d436a8645034617fc31581d5215d380e33492931bf2143428a8dfb1c06199c33584c50906139444c8d632dfe20dc42597130ac254fc6d181b92b02076c6e0553f9212226426297130ac2010c1808dfd095e54fc6e0858f02b6170aa9fc13101860144d1b92d4a9a3061cb3c4b219a162c8420d8c52973b3a045ce94d0a75706bc9d554d1a9a23a62a9ac7650ea215faa68c6670cd6131424184e5105e5342a92c15532b5534644c8d76a9270eec68d4b9d9bfe2e7474054899d4a163c6e8540388361f829f7c5430ad92e76061851d173a4eaa57fcb2308322bfa5cec6d50dae1d9c333866d0ea20694d2881b3035e10447348db527d251b4aad86670cda094470d837315eb2e745e2841b15e94fa63b286670cd61d442438483098e15fa9d5c6d50cce1b143358505090e120c0379a2b067f04c419f5359907a5af2978c66925254b1e3b796108c8f191c75148998cce19ac2628898a4f3024c3ac87650cd24a4c2dc8cf719e333c49c352599d3a1434747435386a649642c4858d1b95496674485931b9d492602881131c55482628885151d0d3a4eab880ac9cff130c32e4e7d8eb21d9402880550b6939ee02794d09cbb055c084965e8fdb214c3f64e5182164b52727c1e50b69375e0278dd69c9719a43359a089c7b))))) (q (q (q (ReplayFast.packedGroup 6 0x39c72340619d020cfc031806115ea22641cc4061867e2bfc0ae81f910d23a040309a470ac22bfc19f88352af60c049f484e5077256046bb8de5249237421dcd375106a538c057439980c60cfc07480e71c8504ae258820280c7018c740806106024fa42729a470ac20cfc0958d7701c20f5c74583b9073237921ebd2f11d010ee619f8e8100c2018c6bb80e106024fa4758812b02ba00dc2729a470ac212c41dc8d972dfe20dc9ba884b2b122754ac082931c6a3744a498e5687733a0403080631d6235dc0959a470ac20cfc021804f063a5a7471a8ea91ba10e66abd950f2dc904ae3628e8100c20c049f486d500c614143948dbc80c73a0403083011b6a018c09581ad1d020184d238561067e0e646e786331b2e3794756957b2c9a211c9ac8e8a87330cfc0ae812b035a03dc740889900c2691c2b084c70602010c3b28767009e025418e92d5020204740b7865d010a38b4745827f073220b425684b11d410e6619f815d1d020184d238561009e010c04a92d50202049c42788a932e619b43338d2b113203a41eb8e1706e2394a031ce8111320cfc03180e91d31018e09581ad1d022264030830127d2139419f83991b6236841dc8d7f10de211441e88ef10ce07ec031852925e214346d7486f9d02018418086692d7a4a4c6d743b98cda199c6958e8100c20c041cc8da5113236c409581ad1396131c19f80430eca1d9c0278095063a65cc96a8da71b520474025828102c619746d784ad2fb50e667408061348e158419f80430732013c04a92d502024a321ccc12b035a03dc33686671a563a0444c8061348e1584263833f00860e649aa83b910de27446df866d0cce34ac7408061060203dc02184c726aa04ac0d68ddd1132378c3b38751072e19a40b7865d010a0a5c6ed8de11bd614345e149d1820a4a32437c33f02ba3a040309a470ac2131c6c68d831b26361c6c0828b0cba364402684ad03390e6619f815d1d020184d23856100a201544e896e31d02018418093e909ca0cfc6e58d81095a21ba095c0f70cda199c6958e8111320184263804315fe04accb9839926a90ee619f815d1d020184d2385610771274619f8dd51d020184d2385612dc637321ccc05500a60114028833f1baa0574740806106021d443b383990cd23a2c5908e171cc637341b9951d13a212344e24b219d020184d238561095a386c6e88e3505025492095c33f15fe05747408061060219b43338d2b1396691c2b08e0d0256213442788a916420f5c6e786331c36395c756828b2c9a3a2c0268dd9895a4c926e7ce8111323a626b4c4b126490f5e7408899067e01740748dd51ca60c741eb8e2f073e380c73a4b219d020184d23856115fe0cfc0ae866d0cce34ac1808e0d025620d443481fc95ff3a0403083011b69224691b968a8b6f38b4a49965a833b041441640c385220a241478e212cde396a04ec0511ca1018619f8e8100861d643b287670ea2027426288992e2615fc09a8131112201440618aff00c2035c07380e1010a356c6b4831d053e16da030ce810086027444c87650ea21314b89857f026a04c44488aff073a19ac33680510062021c333848309ca0cfc334819d00c2059472a8d752cde0eec94980af1c3238c4a9e8837042a60720cece810086027444c87650ea21314b89857f026a04c44488aff00a252a40ce94d10cd619b4740804300a200c40438667098a120c27287650ea25c4c2bf8899067e19a49fc80f325260214322827f0cce07946e7929124b22c840268e8a9b9f1d643b383c72cde49647168b21904e20ac9ba886b015e07ec6ba86311af52bfe028969302a24fe40f29720833b014474084c52e2604c444c80432d2668ea061ce81013a1314b8987650ea215fc098866b0cda010c44880510062199c24194a9067e07dc061819d31e92246740809d098a5c4c3b287510afe52a4333866b0906226402186d70cda22440618aff04a24f14d1f913095ff0cfc3348e81098a595c939864507a6596c44c8d771d02226492c833f01b6199c33584c50906139404496ff106e20cc415883d1d760c0c06248919d02027426297130eca1d442bf8131026a3a0444c84c50cd2595c93986451aee365c19f80e1006a19a474084c52cae49ccb2d86670cd6120c2728899008619b402780f300620214043827f11212bd607380e11ad122461e9882726ea02bc6bb464591223a2425e8e9087a705940ab8dce86a7163c94b409d867e3a04b298acf27564cac04e8dd50c8a0d4c6ca8d8725d63a3a1a9c33f03ee38ac32d8e8127564cac04e83d300861d9433386c50cda19ac6ec81651b66055c4088e971c32373c085805100620d4cc7984bf090e3a24a549a3f0a1a3994a868b2115ea08c457f4dd98c8a0cfc74093ab265602746ea8acf2ca6010c9048eab275e0a3402994d11bb13aae74093ab26563aac023833f2ca6080a755c039139649640d48dd88c8b0cfc04e8dd51d024eac9958acf2ca636747558e21008e059401c81fb10ce21ac41e882b275e3aec029830306a6032c25f86449c571b343628e2b0e5d3a3e0b2803924f138ae74086d50eca199c362866b0ea238ac747806f2e26120cc3a857e9d1f38ac740809d04b2010c1a980811d1e55741c39a3f02713a3e362809d1d020d4c021833f1baa09649d5932b159e594c3b287670cda19ac9f48db31396) (ReplayFast.packedGroup 6 0x6340dc45298c2229e2289c7af0f020d5cbaa44bf88d24872236c7830d09115e3c0835731310f5e301844707ae29ec02a8603088e0f5c029804f00a211140f992c11566182c1048ad4886b014c02786dd0da20cca1ebc04f00a2180c1eb844503e6589421a8a650c26063453444358c1e185c1048aa087af015402980510c061ebc2dc8769088a0f3a1dcd61902710cde25f8456863f06641b3978a813f0c7c06a869309ba027c36f431f81e61304b5984a086270c1c19b425f897650aa0e2c0df2df50256372867680b7016c6e8405d9c8e03746cb405b80ba015c02d81af1bfd016e02e805700b606946ff405b80b6015c6ff405b8eca1d9c08e809500ba016c03084650cce19b43a881790366160c0e280df01ba3a6432584c90bc2161c7238d2b1b6a39a41898e1a838b08d46cb409584be365c3b3805d012a097c18f81b30ea219b43338d2b24ca037c74c8ea50cda01743338d2b0eca018423287510b02018c7258db500c211943338565038a3a447308e15134a59ea0e2c10303890c7e02b805b00c237f46d18d850aca040c06f81271bf6211c0318e4b10a65adc6fc425f80ba00f43b28767009e08d4a68811c812b015c04a8df11bfa368c07581031bf634846fc81c58b1e071204ac05d0eca1d9c0d2811d046a097c18f8d950b1e025218fc58701be03747218e451c96163c72040959b16364404a967e84bf391c06e8d7f020607146ca4235807a19b43358e7a838b017c03085652aed01766bb80e300ba391a04ec5652af1017604e805d04bd018e3ac876500c616d204ec05d1aee038c06c80e500ae37ec6c98e43063a38bc74b8dcd0eb21d943b381d11cea0f3c0e983a51d3a16cc2c68bf680bb02746bb80e501c6390c06c8d93063a38bc02780571bf6373402e80d70eb21b343b287670cd21d440e2807709863a84669823503a2534473a83cf03a6610c1d287bd1d3a16e43ff8cf7184d08d66bb80e501c6390c06c8d93063a38bc6e6806108ca1b5436285030cce19a47299a5d074630bc605867508d24ec460c9681026e1e1a0e2c31d1c5e013c0bc8dcd00c2199c334866b094207149aa80851ca6697414d83a31c2e3a846698675185d07167438dcd0eb21b343b286d70ece1d4400a80d52cfa1c6c0e28e9d0b72024cc218593086a298a04ec05d01ae018423286d5013901766bb805700ba08d43258dfe846b039402b8dfb0c9a3a8a02ecd7701ca015c3ac876500ba16d42d98d210c8e37ea02ecd7700ba08d41dc8ea5063e37421dcc06108ca0cfe36a86c50a0d0c7e31680e301b2015c02d805f00c2199c334831f1b0a37c46fc831d08a2163c4f7849319aa34cc4668469120a170218fc64f1d6908d66bb80e51d31025672580638982595a02ec6690cd6129a02bc05f01ae018407080db00c6015c6b98d5b063a35f46b38d211ae21144345805d1abe02546b08109046a124caca965c846b34846b8806108ca1b542c9858f1af635d4320809d89925aa204ac0611a4235c42288dd703be35746bd85932de2252202ec0e100ae018c6b98d7d01b6356c18e8d671a4235c43458095009e5a7402e409580c2199c3348041012a2b5a02ec05701c2018c06d8d5b063a359c6b98d7d1a4235c434586d70ece19a46b0805d1ad6104462383f303c635b204ac6751ac9017602b80e100c6036c6ad831d1ace35cc6be8d211ae21a2c03086670cd268cc6b286751975015e03180e900c2199c3368d2b00ae385c02e86751d410176074866d00c6199c69580571c2e375418e8e2f009e00f404a92d50202018423285e51cc6016c36b8767063e39d4205805d10e621e442682351b9a02746c78db0846b016c1d2959e80bb085402e80d70cce1d44b588235058a107420b80c12e9a31a218fc06300ae380c6ea405780ae018c12fc7590ea21ca43df405781b6015c6908d9100c2018c6ce866d0cce34ac6c38675007a035c33484c9063e360412f8d890d162b649aa9a5d1b1a0e8c617431f8992018406d80571a42364422880631b3a19b43338d2b1b0e19d401e805f01ae1d64334805102de021414b8d890d16342418f88c9306a11bc27285612c865a3c40688d31b36024c30b8492863f017c02e86a284bf014c289935534b9015e12f805686270dcca8e425f809e00f404a818725a908de3ca83550d71015e027803d012a4b54031831d0cda199c695805701ae1d643b38669067e0354181831f12a60f5c690825f03ca052411b871b1c12385470880930d16311c21b8bfe84bf040403086d50eca19a46df8dc31b8a372c189821508a2097c62385ff077221f211bc06107ae19d404a80d701aa018c027803d25aa0c743ac87650ece199c3348751013a07940a598430e36392c04982371b72369c2948dae846f02543ac80d701aa1c6c04987670ea21d94c2180610cea0c0c027803d25aa040418e86670cd208dc1b9846d1cda389c7308529a6ca1a2c6a1446d80c219d404a831d00be035c17480c109ca11b446488831c6a3a2c10a825e88db018423684511d1508de02d805d0cce0494423884d10be21e4b5882371bb638dc004936503090f5e03187291d790ee6030803b0cce19a410a8675103206046a1439988a2123a19fc66d00c6199c6958095009e00f496a810100c60c7402d805d01ae386c71a821501aa0c0c18f8e77074a0c06440813e80c7)) (q (ReplayFast.packedGroup 6 0x1dbc3b989c68b8300f42b185c1087226aa2e0c6f50ac617049d489a88b831c3421d85c113e517263c9860d2c1d170615a89df142e60a450f8899144d00f644088c91366281c01e899313221a0ccb685c1133100f601e85c90d0628cc371996d114610ec21c87e7139d228e2b189ae8fcf0ad44ef8a0f25c260a4513403d914601cc038807500ee00f435486e3138e68542b1807300e201d403b86830fce26dc5378ac50c1e1fec4b99223131e4ea44ff403d807a270c970996d139900f601e80410ee627dc4e48973103e1f8420a97d730cd27de0218563007e1e4c3c889f72d5a26c45308a8f2ec64b84334871113f24b3454149f7803601dc24f8aa713d71c44ba149b39192220450380410086228cacb87810fb600f44f5842b2faa5f5cc328690935f26bc97089b293d7264c2e0884513222666970899893cf0ab4d0648c9910223242e48781007e01049dc86eb13ce21144e749e78dd6106c1549a0f12a5279621c896e93c7106c4b749cf93ee4b844fe48c9910201cc038807500ee68544df803f0086489c4b0920b2d5a23224e3c9c70d06273a4eac60d0fe927463b88615338927262b1988725921c2c4d748819102277c2b189c9276627444b0924b135627cc4c789be939327444b0920b139127460219407290e28ca4e4c0191191267e37a93a8932b19744c4498f887253da440c563110226aa4a9c5631355220644092f712e6207ca21996d140d228e37986f5131d220644087950ee2158c4d58a27137e10ec1a798e6910322043c087950ee2158c01f8041135627cc21d9887247a25cc20a987c91030d5421b87950ee2639c513480d869e213a37ec7710dd2508c929465d88d221ba2f7c6f30d21158e9db8563276617bc406898913be1bf432e8a4111461fae3ca98e48cbb26242b185ef007a010c2368a330cba5b14503888108d20b3c4078f168cbb158c9d989df0cba27cc406898913a2637237ec7750ee228cc2368a408ac7010c4df93b70ac6501c5194563931208c42b18a4111021bf43f548818bde01040218a0708d2203c86d4563931208c432f85ef101a01cc038807500ee107449a896912ce25849cd8897241648742b189df07ae4ae444045638ef21f343ca834f1062158c1bc486fa44e4e4c90e45ef8bde254c4e48a41133e2654437499f932a4ecc4cf8935082a50bc9db8af0933f01d4039807100ee0f5c406896124164cb495c93b7133d2656021803f2d5a01d4039807100ee0f5c40692b9132a4cb455392d114e526569d98973103e26524e4c9530bde4ecc03a807300e201dc1eb880d138e2a4c9db8993244e2584905932d25722a3a4a9d2a90b9117be2f786478c8e28ca451d0b513e521be021940712a51e1602495248cef19dc55145ef80e601c403a80770bde228cd0a46a38f3e1efa2f7c9c9007e010c2e496ad0efe17bc4f3857d0b0616ec2a0880d13ca18343c987150d465d0c4f5932d12ea24042ca848d13c51a8e00d8077093d17be516880d008600fcb56877f0d4627544b9897925ba208ca4385ef10de1e142c18a270a824f5c50345ef8efe00fc0218abd008600fcb568aab101a4b74a0d8a590a8e00fc01e80430afa14042dd851d0c7e07dcc19817d0316280421b83550bdd27564068043007e5ab4351880d0f2a1fd44e8c70b141d272e3b794129393172445189c9008600fcb5689612416272c40686a3101a1e543fa932d0e1629ca4e5c715008600fcb56801b00ee127cba149c9808600fcb568961241620344f292d113c526963bf85d5102a1efa4cad227137d254e9db899c922315948de48d3a44e1f8420d89ba9193283c9688a1e9153184ca64489989a2511a440d32d147521f630788738e16583a341c04100861e2434147858a9e00fc02187850b0521be40793f4909f197c9be484b859a42fa422c03f00864e8240cc6e9285920365248783889642ba37fd0972ff63ec235cc70105f51a169f190aa8cbb109448845e5891a4ab22e4c07700e601d40389a148b831b8c375899c8a531bac37f444781120364749997487af17041eb8085007e180c2e48447029e14a434299132b0914a61eb80850036111c95592b90941111e2e485c107ae021430184470a5219742f246a38d46298c3068a6a8d47183c30b8a9e8cbb180c32e959314c1197630186172b2629f22e4c5c107ae02143018447152e29e42e48529155e2b04305854f2fe62b422e4c3d7010a180c2238a790b822a5c2e48ad10c0e629c56045c187ae021400d8603088e170432e92b909424aac3428a7915a2181c56046858d0a2ad43078a668cbb180c2e6865c8d271dd4a0c46858c121854535465d8f5e053c2d998770ed254222e0c3d7010a010c30184470b82197434285290d2629e4560860b33d22b42349c0430c1a185c53399e914d51a1652e8617149d19de56e861714dd1976301844714a2180c29497e5153517061eb80850b82191e02194068bcb2a6c30b8a668a53179430985288bcb197455745c18c8e180c22383d7010a17042f28a9b0cbb185453146478c06111c1eb8085257217043e685e514c62a8c55384cf08d21b949db89950c8e5fbc494921d27662722323c2a3055260a44fd45e58c06111c1eb80850b82185c53784690c1a29ac9db89910082010c9d98815138608c486d45c1807e00f45578529158229e43058ad10412) (q (ReplayFast.packedGroup 6 0x549aa4191802a06425e1c0152e2d2c8600a949895ff0054b0f419b802a066a57ac0152d2517ce00a85f295bb0054ae54ad7802a5202568c01528fd2b1600a92d895830054b014805802a201255ec0152a6d2ad600a93fa928700544a14aaf802a4ff2555c015240d2a9e00a93fe954700549fc4a9f802a34ba54ec01526dd2a6e00a9370927f005449f4a97802a480a549c015247d2a3e00a924c9513005496d4a83802a4b5a53ec01525f929e600a92d494e700546834a6f802a49b2018c0150061021600a808486a7056c1a94a6b9e02450c274913a94cf13a476d4a6384b62972530c765323e018252ed2b7257a640a52cc423072529462ad8555094d293e38587930c161fd4916998e94930054264933c8e6b181439a469b8e221a6a520c775338d1aae3e586aa935f01344d74a3b8f9e51aa499c9332bb10c4e06e831294670d64a6d48578072215a516c6e53055289e3168d28943f1dd4cdb42c78d620b1a507c587331924f63c9893c940f1824c874a018f9e67224ffc77331c527f63b899c493f71dc4cd941c5808e07124fcc77334a927de37594028d2f1b4434b49658c4a25924f9c775337d27a6372996e93cf1b94bfb49e58dca5eda4efc60d28e9002e0aa800a873312ac1cc49db88865e72238c6f308e10f8e3c083e293ab1e04a4f49cf8f0252324e6c7812b990e4e3c08392930b15344c249c98ee2639a0ffc7cf03fd271e3c0926493871f2cc0f49bf8f9a64ba4ddc7732ebd26de364968693671f3cc0d49b18dde5d6a442c8152ed904961438884815f182490b4043851e5aaa005c103024900162748005106e02bc001800b008526be0748dd893575f2c27a80992c4d26a640f922306a2570435883f8934f676ca09499f8df61e2423f9229045208fc1bc995f0173005423f855325fa4b5c05c8506933b00543bf9727344a062cb0099f725f9266600a962086f7005436b837a8f571eac34e49958a9a172c348499388d246ca4c8c74d0ea616d24c4ceed214213a484b498580aa01442e589838f4216d24c0c05500a21554b9c497d835e15f24a9d2532bd64b9a499c0150e2a49843cf82ab2c5e49fc3c0999c872f1e041cb48d3802a4a5498640738de627ac45686691d6e4f2cb0b8073062a49d4b1348d1859a382a464c2830092056c25e83389087036c73c448f90862344063800b091d228e33a8565179511be22884ab08dd0e0614c817307020fba440c03501ca20a242dc29d07125864ac34845806a036440e4811aeca589a3f8c3e72ab11fbe3d187c48fcf24cc28b47db878a53bc1e4477ba32a3df428691988d231dfc2bf4683896612ec8d64677850a0e8c1ee885b0285191e1848307221117be7b68f65060a3df2168c7a10efe688a0cec41705520d4411887770dce25a44b389612736221c44b924b243a0b44ceb9a5506f20ffc25b828f02be06722e0c0dd01c63b322c0c701056e02e417d456f807254522b4c15b0281158e2b7873b0ad113f640a98f888db005423644e7802a4cfa236d3550f81119e37783bc88af0f2444683ca872b0054028939085ab466478884e9232101de01484dd31e659142834075802a04dc3c083952b9a1da44a140738de61c44038c5330e55010e01d84e90966510200ac04300e2191c3b7801514925cbc03984571012180c37a89450c4e262450f8a2708365322021c9f3216a010a039d99110121a42021c043137d01c6cc88a4080876644520801505aa292402194071466115ccc888090d221bd4039807100ea01dc4ca9a1488af664400a8a49140e20242f742d58efe005416a8a4900ea20243ce93d885ab0b54212c8090f510c3e3bb94e485ab00545244041b2964a9cc2a403384b64ada00dc77b10221fba00ac0151482006c20a803e8037203c01989530e1a01044df801b084a27ccc6e93b313bd01062368a330066010411890d105aa10a44f942d58de2254c01982a50e1a10e4aee806711661e44445830f1475019e1a89564806700cc00a8a41007f1bc401ec77b0fe100ce00a8a41085e262200dc6f109f9006620c843913cd005e3c989d4802b010ca0389530b0226242c0801511021a0c00b803d0dd200fc021801b138e2a2420e922712c2482c00c87932d5a2a8a00cd2f713d21c343f9807300e201d403b960f003219da00dc01b083a26fa00dc2a50e1a00f43e6893533fe25a4267939b0036139c90e89c2803724d44b48887007a0a9437482d5046226fa00bc03d0dd2005c0198985003627fa019c98324c5006e32f870d0dd21f3415288d324ae25a44dd939b110e24ac20e8231243a139c16a4017807a1ba42b1803312fa269c4c089b713521074913823105521fac1a8896912ce4e6c4438897243a19e4ceb9a5506f2119c14990fa802b158c4d58581007a005485a86e90e1a005c4ce89ff054a106c4f240179102160401e8015216a005c4c4876f0cbe1e0437492570036105422b89db108a1e5421d921313f9006e3b79257054a1c343c087cd33fe134442289fc802f158c4d8899315122a744fc401580ce005c00a801b2f51160601f80410b821e042c08421247916062e086f5110216044f98043293a00f4374856314664a944d545818f021f6c0398071007e0104021807500ee1054c4c83910ed21a443de85813429170601e86e90b82254c3f39763137d1f9e4cf89f28d07) (ReplayFast.packedGroup 6 0x19843cb85bd0a863aee246894f11fe4ab2755c22304f1128ea008d4109452cde3f98b2d166d370e1a8835517312f4e0ab8dc2966f2f4c59b4b2d9d5618243068b2c9d572cf43028b3498431e543c8879318413aa607880849d47014402983c49d430894161802506d1010e0b180429d3b16ecc264db9843e09425ecd94b08d236e25e9c613165d2f465e986090c1a2f425e9cbd90c262f4a74bcbe117ba18145eb4e938eea1de45f1484b9e1a212c16482cf1e05212e4258ef48cef05642c78676925b0c3c496921c9d1f0b3c744c675161d3a063d0887e9cf70b2c7844e798f421efa451c37311450f5636586c307a939de01d8039006a3bc21d3c795074d289e67b8a269a8300b4017836899e3020c03f85e0944f33c45138d409ceb11a449788f90ac539b64ba8a2a97df19d425b86a697432fbc1a78ba09ccb1344c924e618d5e1cec2f34e558ee61064cd84e53a19245441b88fc29ca359ac0f54e45aa8a49fc70a4e4389be13840184e4186b6093271bc61f0ca938c651d891294b30d6452c4e2f8f020f943e04e2b8c4e564a713c18d2ced362626f8d8892c718f44b187e49c331dac2bd846500c12b4656894a89c2f01e41f74e1586ae0f941cb4e11849a0e4a0ccc36703321032384c709312123367e48371219d21ee2a284d108d25384cd1874b125e18bc46d84ea8e9711a4a0b94e089231f3cbcd42618ef20d443a540118d161a9449b88cd10f6124400882609c171ba4af1941a9c13501c65f499d887e2672701c1f103ea08140a84dfba80e31da6fcd40719792b462118ad09be318343048d269bd764842bf4de3870a092a088d6770bfe044409c4de1853e0a7417b4ddd81f60b8cafb49a982b617149c685688d6f10644d446b38d6e1accc634ddbb3be2d4c21b8b5891775b9c27488ba830b04240c24dd98cce1df43b54dd59b4a1824a2b4dcf8c1236943fc87fb122e540a180c6fb0779097e1ab8392801b0a4412f40098506003442080c5000e0024180457782ea15dcb744dc381b24dec6ac4dbf8872546a6d8c29b07251aee3ca8da5122e18243e685450bce1adc35d87fd32f225ca6d2cda512f225ac30494fc9b4b36c4cc889790c1236926d8d9910c1225e45158cc09b53167c3154da5a6061fec4928da49b4f1e7c4f5848b0f7e16ec2ca4da5b1fa4ae46094a3182764c024f8c79f27964ae44f893d894571c14d024995826e2652512c295301d28560998396940b5b0c060426b84d662124f8c297274910862ea89a50eb652a2124c4210a6e0ad41ac94df0df60924be449bd8f9e656227dc4fb016e35ca479c7b11b9913b678e8ef90d163cc20c8c61b147223cc50e8a2b007200ec0c88a25332228fc2768a05130e291c3c8997b1c262854a088a30930f20244a244edb32228fc6d388d711b24c144b495e70c0e28320c8c8f3143a28ac6e78a0d006a00ec0c88a051b86133c3748521146213b446c8969130e26f450a498780761ba45068521006a133c27688d912d256d20c8c7d70f4225fc01c803b006e51e43018623148e4cb4709897512e628c447a881f0df227c450a87710ac6533c2dd898727d6525c38e819091e723cc5188dc31b9d23ce6e78a2b11e6291c306932d1b4a28324f8c9bd282228124dec54f12fe1ba4a0987e50ee626f4c4d8d7b13e2106c4c34da592ee238c4ba89591b622812479c7971b4a2814b978603141a12346d487710a86067c47998069b6324043cb860b091a067c6d4d4111429369601d86e9141a5c94a8b89588c37373c30d8da9142a1dc46d888f711e24e6c9828da5146236fc50e9837141936fe3d085cd32fd36a66d48dbf140936a62688da91b4e285446b88d90baa4c144b48dd5299a26f26eac0372952646c09b8541143a15f47ee85e724e63f5a6d2c03900761b8c6d24dbf902a175410499c28c37186ccc08a249b5f0a741f749dd8a7a512a30dcdcf147225fc50a8a250ee2186c4de89dd13e22c8450684151b5e37524eec771083236fc44b896729e1186e4bf8d3313e2277450e87a10aaa186c998977d1b1127763b887cb0cc200e401d80370f2e150c9f788f711e223d49cd883112ce0d341aa89f713ba261c1f29427325228c26ead7e7140936be3748daf259e1f826e7d991147d19fe33f9470841b14f41a487328417082c10680849b9b4a14bd14dcb8ee622a2531c43b14c5370e01c803b1c2536fe01c8037083263226dec03900761ddc33d4db9abd248726d8c545300d36be01a803b2f9936a63b88545300e23dc46c8da7806a00ec374950a9b4b1dbc33d4da3987210645d14da18212060a6cec3a32a3d21e6b44837310f221340054d9b8f2e1234383861109a6151c47085169b2b056c0b08fa0802b0054a6843fb802a0fea6c9c0152e51363e00a9a4c9b1b0054a864d8b802a69225cec0151739362600a983e9b0f0054bae4d85802a5be26c1c01529ad360600a99a49aff0054cce4d7d802a4d126bdc0152add35d600a98b29ae70054c764d71802a5fb26b6c0153199359e00a98b49acb0054c024d61802a62fa6afc0152fd1357600a98689ab70054c094d43802a6102699c015301934be00a97269a530054c004d21802a5e82684c0152455341e00a97aa99ab005498f4531802a14c2669c0152f0131a600a9782985f00549c14c27802a4d2a49cc0151271306600a97369817)))) (q (q (ReplayFast.packedGroup 6 0xacc17d4e9b8d86649a4a5c94b1d35002606e8008a63f2c3420e8baca61b49641b4822506594bf607b846ca5e30b2cb514b858f020e1c3e04647a1be2e147ec45ef81e211b20b4c6470bde05a489a52a794c24a9a1c1c38328b5477e0ac91dea5d7025c06052db89ba029a08bc11729f6054296cc049205d4b5e36286d509fd0e461c8927ca2872a0c23992789c8358b40cc9142872339041c84169861a43ca08ec7670eca0472085c10b02d14b568ba92cda31619d486652c180de01ac2f052bd847a00c28efc3a3001139660248e58a35326bc8d48202a24f131cbd350c786b60e5a85bc16f02250bae8d491de85b30bac16c428b8516431c85b828d224d191e32385ee87bf058c1ef52ad8d8a1b5c17f42eda5220f2a16dc2db05da1b7a955c6c50dae0bf2954c6c929614a5e36198bc9f5b29f494b484990923eb2178c4c309490b7616e82f0a54f15c428048d386c2234a6a9c65f0cc2354a952c2a10656087412852978f1267cc01850f9883a2c0a20bcaf1082e2c4a806cb8f083a2bda179d00d22a20e9487c42df85e60b7a94ac6c930314a3665d8ca1190e366c6555279806229f423151a9896e12c48d4515da7a6322a5c2c37122b92dfe0dc82e903752dde5bb8b7f1712366c5c2526d988e317462a8d9b18c5499606d8f8aa46f013402580471ec5480eb40829b05c6516c3b54ee9ac6e55fc91b4ee59dca3ba28e3d1c7095646d272cc04d1cb13eb69018f9b02b23eb2145d0c705153b960738ee49dd33b9407580e31dd1482602492089da700dc01c80351da5498e4258b02a4b3088c1df83688d0712b43414a618ea2298287ec3a1074a43f292bc6cb33c9047608e8a78a49b19ac9df4f3f80923cfa91fc0e9306126be07481fb10d621b441589af0d05400e02490029297039c4a54e9b9d36252a7cec515024921260ae8f9c83f3055c42481f89d3703ac74d50c785220a2414790c1218d0a2e860828aa47b058c99152399b72094491bc66d0ed5430613f963921d90a2e145829321812b1e5638202a2c30b24587436d86da2eba873c1930061400e026804b20053cfe02580471e7d431687390c5051a4582873c28b0526439a902c049240948b60298297010948ae1b88feea427011c9c25209808e3d1a903cc19023948160238f3c9f1f03a47c748bb896622ea901c15f02ba05547fa4ea9809e3aa28f2d6cb0181417e82f8d6920b1475e2c18deb2e7a0212842c3a307b53dae7b591e5096247227b5c4bb095a475a7aac0d901ca3daa7a8c29b053e0e4277ec78107d61f12772cee501c203a477e4ee59dca03948424ec59d8a3d4406c8ee49d83480c7aa80e501be3b027aacee901b23d52901c0e101d2036c7654fed84760e5a7a5cfed20723d2cb5e90329c5f1e8c7174f9d82c6055c7ce4f9f8d162dd27c7c0db1f1d252eaa0894b1ed53d0e14d829f072d3b1607080db1d893be61d0951e9d3f30843fe40b381663a7a759c6c70db21412753c9350ede551a74fc18903711a7638c869c9b6f05746db4799851e1e6274dc0dd1ea93a5e755926124cd3a368ef863523d13a0e0298de69cd70fac0424e59808e3d0a70ec0dd01c63b02700d455093e117e22f858286a701241a94de7983200c410d92669b6f05840aa8ff69b33055c0b28f9e9af30b2c5874d69809a35a2089c11302a12f463ad87c093db376c5b646fb8df64e7a43fcbd11d2d05ae0b58eaf1c0218cc74d47d38d160e8c4f645a78c5a289a0b5c16b0fae1f543168a271d5d05ae75b816b0fa6169c0e581c31cd606cc0d88e831d5e36dc7598d791b32379c2d287bd01ca022c28880c71d1a396477c884082d705ac3b087572f7a169c43f8e1d0b9e3a0e757862f1d4d387607d84150ec624fc042834705360e4caaa47d38fa63ada43fc6cf0d8e1cba3e9c7d3082a1d5c3b085b90b66130c0b597bd0ec61b3c3638e1d10fe1ef4b5d927d0e5e0d1caaa4e1d8fa606bc43fc6c70db214143ab87610b7216cc26197bd0d9e1d3c43f96eb0e5e48e47418d791d662a6c14d83471d1e38723e9c7570ec216e42d984c32f7a1d8c36786c70fb21f4c75b8e6b0f7a1cbc54d829b068e10c40d8839682d71d843ab816b02f216ca2d3c5a71d3d43fe303860f1961169e2d386070c1e1f543eb8cb08b4f3a7c3eb99090faa32321e1c3c30b4d0e6628696bd2b5e0e6287bc2e52f9543b687b90ed05220a0c87f50eda1ee43b41439126a1ef0a14149828f21ed0ede1db98d890a3022445d446f90a211ba032c0470a1a12b403251ad9b0a51725cfc29704e92d365cf8bd708722d328a1d4b9006137562a28dd480130c1c0044f4d811602247a64f8189d23e0287dd9990159436e8f08f3309d24702868da1d0a22142c7c447ff8ffe0754400400589660012239c473006142fe37582a50f96134c38790bf125624544b493a30e76533a85fc7450e7258324dfc60f0e161ba420d82a924621f9439f89bf12d142d65418463006127c64f895f09faf106c15486eb340e0fe26bfc77d1afd36064048d809f431dcc9a649e38552278a7b2d24b24160d5421b95ee905f1e04c4e4311910e222c4de82d3105e0c42798c6eb34213c76154841b2bf13c5e3c9860d0ff13c3625e82932e053c2610e824a9e071d543b4857a9df30a4c01b815f2b113bd607c84c52b453bc62c781032aed3b360bc85e09d7b) (q (ReplayFast.packedGroup 6 0x1eac20483110b351cee1a1834501091af64448dce8b37173c2e887ab0b350c462e785d1013e1eac20484150d7a0c4417191bd08ce29144fa89ad265e28da35ec343068a361404289eb148a28a49e98a3c862310542e785d1013e1eac20493f908620cd41888771336253c44b0920b0d7a320c39d8bf88d7b51046e7843916b90c461b58415195e645ca168b6b0a8a182415486bd1b9e36943868977122e623c2f386af06214fe66248c4125df510461d47ab8f4218944c091bd0f5510262e58409193546f61a3834901091eae2aa87ab0861027e4c3809e8f57362497745f98dd214844b1409f8f4217e404f862503424be44c08ac5285d027e2fc87ab013e10a42cdc5cb0b3631fa730c7e51cc21f8a2cdc4150b963244a208c98813f17e421485f90f56027c50b824997e6322c641990b2989027e3d585f9142e172c20a85bb013e166ca2b933d0492508a2cdc5f9084e1eac30785cb013e17e450b87a10b764fe445689eb0b3e166cb7589cf280e46f4b179665245e1de465e945318ed027e2fc8427013d508e5fd8cb719522eb43ca8615069e1aaaa0cc60f283232bc65695fb29e1027e2fc87ab0b96105404f933da67a2c343758cb6813f027c50b93f98c1e1c2c20a93f9084650629fcccaf195a4fe45855419b11e244c48b896b29e230046608bb30f2a19841a78a3a8f57172c64d85f9085232e4204ccc5284632c204fc6f30f4227ac38887ab2796027c2cd87b708114e660f9840703d943fe20a90fe813f1bcc3ec87a1115a27ac38887ab2796167c2d2859b0e5e35f43db876b0a72027c20181f4a1ff331465890ff28322c526a2c7cd0f2250e49964b3d8e2a0344a73490f921e2cf267dccc708d233ea66cd58d0e5d243ec2a890f122e339c4b594f0967b35246a28cd9167a53c2680cd491aaa1dd49cc4a419a0234446678a411a19517649a86e3140225a29ccc54527326152704c4451c1117e6cc885f8a8af32a463a8c8519661854a1445f98bf2172c20a98a70a5714aca25cc99192231fca20d2df0fc62584982920b12b950bebaa87b731fd14ae20a852b196e32a4a788961260a623c642452b882a16ec2958caf18821dc4a7899b112c22fe49058c830e7743fc981932d087232b495c8b628a571514304942f0ee253c439d86fd266e259c4b080e911ea4c142b5856730aa689c259852aa85f322c48799d527f631ec3c8851d0de65c2c660542d88664ddc704c14f2b8917e6cc88cb90b96326c20a8cc529e225a446c94231962155431298d10bf231f48938c8d32963822a11c41529e2258498298551919480638287912401265e1848996a82f1b8c00c52cfa44a36fa5eec6e3161d06764b4819d2ac52cf6967994a923f119c3be9407070651ca39dc6092806505c48f873b0e6e5192437d42317ba2cf44378d44a84715142b388f111ea4c144b39855126a3432a0cc6eb13f9505ecd694038c1218daa00d69719714ece7fc8fb120f64ecc84641258a1604929b6d36d0a094ffeb7f95711ab117be02785eea6db1364bf54321862e0c8436f4ff18f42139a551c0510296078c5514f4b903a3e8c41e88531e9605044a481091f5527b66ed936d13d9124e22884ab09253cf679e83071fe14ff693f842b25214fee303960a9acf06546b353f98f2248c2431c08b10c54d966b883c8800b03940024077816e01da6c7c1d11b1d360e3128d829d4f52bc9b245598f9e15626e1c6e31d4d2e866e18ba09b3303ecafb493380a624ca422c04710890c4e141831285030a04ab9415d82ba36626f1c29d1bc50dee3b3837a93b7189c4ed48c980722322273c4c909cd4fd604096f499ab111466a49438ed2250a006c0eb00194fa63b995049acb1f5c6b24d5d8fae3572694c7811a512f0e3ec8bc2984f1b7461353d99e6a0b2c87553d38c124efe3c8947a9db367d476c533da67a4ee665c8c850c2a32a29dbc04d008e3e129d9c3711bd14b6602692d8a62f18a498b47a78f4e616a9d8c77d0f814ea60e881b8a1831e8486087c08c8f191c9d445b9af6258cc2ab85b8a75751c4b7585b8a7533f646f49036a74307ac2d181f0a70b1d34c3c51659fca4e148b250c18f421d4c90685b885174304145522ba4563e6a204c7d908114c36986844c881310246c9876a9fdf3b5c1658feea72343fc9c853938c1e642a9c8d90b191906160478184a71b0e841cf9004a47b0a3c91e53878efe1f0294dc4ad25354e161b890ea9edb37c46a44b3781b6039c7b64b2d966e2cb45a053838f1256ea9bed1dd1e5e13a48de4abb9576552cd208d4aa6f755440de4201ae7608021e3d62f28b60f1a1e1c1f1078607b29b8c0df01b23c929b7c16302ae404a9b2d5d904fa0d6c1c94fc182ba3f02721ce432ced4d66a7d8ad72f1909161228300a6ab436c8688c6ca6974d2c8e25265a296499478050d1a1a2687cd0e4e0784a2381a991c23926453d560718f549d8b08247664e1d9c3a3b127d1c15d02ae3e8a9a5c5151f154d162648500a4cb44bc85e8e8f2275471e60c92668cfb3c2433e86de9ed73dac7c7820295e303a4932441795e2105c5d951a9961e2c0c5828b071612669c58649af935e080c8d491c6a67f088413a533d996e321465489fd19251aae3b886aa954f1d443b38765154d38760738e1ca6574cac0dd5331817a081c0de532b837202fc21853238e02) (ReplayFast.packedGroup 6 0x506c2688917288e3694382870d26ee330495c8b6a8c0b18147b64417a95204dc91987690aa615440e09267012e4af211bc5470f26504465e8417026e48cc0be950126ee08dc6004417882e2eccc31835116d6213c4ba8dbe813f2adc04f8c3f1882312cb08988b0ede30f462287dd1c16504461c47dd9896310461f96110ee62e6c3b78c450a8e18343c9946511ae622c61e87dd280e50442328c3909a213c405494a0813f027c564d183212218c444cc62b2311027e20d809f1962329ccaa8b150c0a151ca638cbf0ede1b8cb068c8c813f106420d809f193a2c2c5d5860d0f26531c655876f0dc6521ca568961087210dc9058b6317f24cb4564409f8836027c44c8d47191e65ec3ca891b17ed351ec74988b0ede2c1c681d4c71929226620d8d03026e2264a80879517ed340e20d87931133182491994a9026e05f42a985512a022094a5f81891bb64d0c2198de7323a2bda04fc60908322ea4c74988b0ede2e9c5d794111b46226450392cb0e1a10dc04f8b4925722e3a680c62b23e52b2695c8cac956f2adc64f8ca92712151c65c8793196e63a4c4594650ede324c4b08cb32a0e504463a4ab79546327c6548c43197232dcc74988b08361dbc6498b0d1af632ca551ccb7188610645d648118e3a2042398c6c90da21cc22c0c58122852a1e903914294830d6c7f64201879a1cc20a6c14d01ce08024dac71d2f69247e013978501a9243e282871d0dbd0cfe0308465017e0cfa444c975112e25dc9cd823106f34874cb0837890df13d4408c7230dbd1f4e81990490d16401a3d5d1d523ee1a2c8904683896212dc8d546478de663cc4a145a38e2a1cb22cec7050e162dcc2d08d028b371324397452b8a5642240718eec8a57039c0708f0085d71a0c175450989925cd21bdc4c90e65098e131832c8623131c9a2424980c212dc2558e90813f2eacaed8bb081271ebcc3d4043b322024c2e5809f0daa1d9433387a1082a010c5668a872f7a2b2430186e314da27f4b848ab68087027c6c5809300c2173c2e597130ba210542c3801506f61ef440482491bca3ac472b84b70526010c030803b00b637440248646808739fc745804d0622018475884b700761b343628e470e5e010cb318dfe849300543369a010b3609221bdc09f002a362c04986cd0b0e4c5c6f2850906f616742d181d500b637449bc8dfe8a1314242cf852a8127027c36a9709012516763a887a10b9e1eac2f7846d25fa03ec2ce47ab8d9a1b14396459d954607b2049c987013e19a42c380930b46167c2ce87bd0f56014cb4c8e351ba23a2c75887d31cad1eaeb2d805b00c200ec00a8dd11d163ac472b8de509560a4c323c1590c470424a0e459d9d6a027a284c09f00c21d443d085cf0b0e005428485ef1fe2365c74c8de507323a2a049c09f01264e4c756452b8f42027c3b297bd00c21d442e785090bde3fc497e8d971d3235dcb6e8eac8a13027c04985cb082a14aa124c33f340206d408e409fb32214242dc859d084e172c1248c930b96092428485b90f4215542ce89cf0b9e027cadc87d70c4632dc5868bad18ea1974659462388ce0a6c48f45b98c465cba2cec5cf0ba2027c12485cb0b72167464945b9882a0d0417191bd136a119c56689f515aa4cbc564459d849214243d084310f02144cbaa834d0b3a310c586940131a916761248cb68a1366442e885cf013e10542e585090c5209241884599a6765c6a284d991013e0924b9785cf0ba2172c20a8311945e46f499e4249849210a418842498622628412444098a8a4e3a124c31130da0c442138423013e062c2cc99f72e9e119c2e785d1081203ec91688ad0b96285c0d9841504921ca4392936d0a110926188809f0b32173c2e8840901f648b445685cb142e07dc20a85bb0b3a180c2cf8249115a331464d93371a8e16968e995bd223d16762138423031667dcba784670b9e174407d922d115a1e842e58a17036610542dd962508da1d543b684130d961b4c36e872b2d5211941248415198a21bc64d45998b9e174404f840901f648b445687a10b960c4450b81b30846105422081cd03aa377423385b90b321ca428085098b4a14222ccc409039a1e842e5809f0ba2075418884411bba119c2dc842701f6173c50b834b00da48b420288ad0fb206cc2369385102214042338415049214262138c9b21fe2902204c3110316173c2e8809f0fb210243db871f0e4a14249d08ea906865012284c18b0fb21e8420184410ed616642ce940503d91026188842303161f6404f85cb0f4210246e687550a121eac9d045098622108c3ec87a10b9610246e697a3005a027c015929d036a285c94788ad0c8e1422124d44b08460922284c8ad0efa172cbd8876d0b9e10542dd8c9b09424e14284890f14811026188818b013e1e842e78409274217bc3aa87abad4a104a204c409013e0c442e785cb0ba2285c0c581b901ee48b44568647884610542d2d44b04931054a0c8248881317442e78311031606e43d0809f084e11042c385cb142e03dc1a5806d25fa1db4211943127620a6c13f922d080a1f6420a85bb193659ac20484650076169498885a30b3e21243238f3f27661a0c0748f4a8b4b03dc29f87210799142637985bb0c0633143f1896b104618dc28e85090e55166e028859d0b4a052c85a440990de34046884311930e664404f85d10b9e))) (q (ReplayFast.packedGroup 6 0x3fc68dc91ed0cea438a7f6c4bd0962472a7c8c15b02ce3fd273dc16302ae4042733ce67219639ec8964f6d9eda3e427ebd1eb208a163c8e94e5d81d239723abc7570ec60f227b6cf8b0c6a3d5a058d28701613d7683f90989e971d3c3ab87c49e7f1d6c2bd4f2382ca4c9a239c70125524c1c28382b7056611ca127c6fb049d18c631891a09e03208ccc74eff98421fd2779c79f0d2d3bb61b087a31bb13aa63b98771179d3a463d187da948f291c7764e8d8962470a73fc7812bbd39ae74690aa9ccf399c77f82cf2175399e16682c91de537762b28ef08c63467c318909289db00d42768a389a3f05647fb4d0198421fe25e5c7710ede1dcc5e54ced8e2a359260dcc212959262e676898b16f52fbe11d839297bb1bac5ee4af18726574c3b48d890bfd2b2636f96c333d5262e68a8c1b14c6347a49bc299267d24768cf91990c6a424a131c2b904c5000648e898b00024e2449b4a1d9966324c2348c749317000448e8dff1d4a18c449bc62b1d5924766c580009173197c3e883512f724872429cff92136163c8524001807e000233bc35707ca53ac3d198ca813f2c1c20d8c3c8003027c59080008c671dfca304417847e119a1fbd2710b090ebe15c99ae8677488c40f8fd68003000404f8c9f197232dc19d83af319e46221d7d1831972310c64f8c8507ee500421c8b65075e4ae465a848d22f6515425384a522ea501c01780831966093496643f7990a327c8b7990303ce25cc80f881f0b1e24d48bd8cb328aa501a1d7ccb9190a1c2c7338c430fa2327c3c9818d30e20ebc82b8c7519261ba43b885430fc225a44b389c307ee254219dccb71886327c551841b161a105c6498771298e32cc371818d30e206f40dd8c75190a02a408f84cf08d213c4a2693ee8003027c5908000825b0fb4735411187da0fac455400db0420e4a000c12d013e00048c190910c6a4604088918c800304b404f8001141a0444001c003143a18c431991d880074294854862f2141000604f812d2aa622e400086f3309e06340dd8d612cd619da000c8b92bfa027c09695532b921e040c681bd0376214caa8812f0eb617c43e2891b2b0e042c23381eb2352113418187151aca1c9448e8e8d2a720cec16480030002438486f81650019247684482c920f50cee746953905920a4419d8f5c9173027c09695530f0222e40c681bd09ea17fc3ad87be917304b4088809e915714e42998084911f0204c9e41118fae06340de81bb09ea03e440e85ff09b614ccae3928102e60fac08848538bfe1b2436884e12f961cba40ec71d111d19de48d810b07bb11340f5433d85365352096c09f164204b2175c039008e0bb2096c12d141a027c17584db0da204b42fa95fd0dea06f477a964309521304155872d2cd60b949db90ad23d63e5c8fa91c121d2059406d803b051a4c9a176c28d17dd0bae04f812d031a17fc09fc75b0ea61efa096c98b025a027c669802b0da21f5c0c683af037617ec19e813902e6571a096c98b013e17c42fa860309b61b4437a87d70bc60ebc0de81bb025a4294825813f118e42841a0940505ca12e445c90ab1eae481483d8ff901be061401c828d02b6217c40e413fa14a1474b218ef50c7a22e4260939f12423fe44f5909b103e163c8ae9487194104b62fa81bd017606ec1d785f109be138426d86d10dba1bd43eb82ed0e520d1c1a0940505ca22e474681eb08ce1134bd9839d0f4635c43b587b926de43149fb812d2efe47f40c892d905d62bc4993412d936e2234080812d2d9e1a1c25486a5126e247442988ab027e0f7480942ed8be2136c36886f5058a1f5c2ba88c72c863bd445c84a909824e7c4f592d910b606449b782ed24c243b4b2c9145201644fc892867721e528fe307860d1901262e51f809f0dea2b24549898b03752b260c6809e948f18d47914a3f875e027a510c2b3006128768ee863523cd28462de9458941b42b48f5863123e5262e38e871f13150ebe2a786910fae06340de83af2ced22e694e87811171262e46386d12e7e17fc2ae95872b8d0bb6c1087a312360bb21d7c6d10dea1dfc2bd8ef50e5e0d04a0283af1173042c1d9c3b30fdd0ebe0f5844d075e1fba44cc77f29450cf637a947d047a0d04a0294eb2eee07c211bc62b144e462204fc09f046e32a465c8cb718ea4b8c642409f9592289c11b809f0c560cf2447c723083d0cf63ec91e7215247cc0b2863523ba1ca438e8723229247c40738291097a0cf444c841f81f2281219ec3f1058a0ad49379773067a0bf404d888f2c863bd427188b90106501c01796ef083d22667978035059a262c9a74237944e226411b809f1bba32da11bca271132027c5138d010c56479c85481650c6a47743949149261247c40738291097a08dc6588cc5148e292c58a8a11191908de25e829101ce059451f8a0d1616327420e85bd175608dc6484a0d852228345108b09143a3204508d0bf28552836b088df10ede283450886a6947f039c51f8a43264d37c696f96109bcf1c2c3b7960e9bbb377464f8cb9161a10746f3988b1951379e5d699671925377605f8d47831606f255bcbab083a2c2a427c53703c2520a11bc18b15a1027e04f823718911816a0d89171b4908de55b809f0c0a08dc44c46059be2181469d4237995e4f9411b8ca48fbb1e8c9f54237998a1e4c3ee8c7b046e322ccea8c988fbb) (q (ReplayFast.packedGroup 6 0x4343af8e1902711e1602d806108ca39c46d58e0f1b923f1c14687849b8b1d9c93386d70d8a0be4aa94dc193ea270420c8a4487a70f4c6e04d91809a011c6c84d938846364c036806b07dd101e3ac87671b26101c9e14db39b665a326b1cded1bea358c7478e049b8337f40ad8dc09a37012c0248dc495930bbc6f14289acd20a441448d1b2d36388216fc2df159137be5858b0733aa2c12475c0df11d527be17295f687bb59ac1ee4829810a126c13c42819bde370402d80610076596c414888313de0a026e3cdc71be605646e04dc782ae058c6e345ab8f5e39fc2d591fe8b4758f42d150fd85720d2a2b4c8590ad123ae28688eaa18f67ac86382c2a1cf1b2c1108afaa11729f42bf42018e2608021e4d33d07913e463ec92bd0e4a1b7a16cc71f05b139ee9d392069a3f3e4473d8d1f21153da693884a09c83439c720430986123da2464c169226a442486a91a3204a3df48cf80dd1191436606a93989fab00dc01d8fd4a187110415d93509f83586c205439f88762d7a179c39f05e6405c1d1910084fb3f0413e4fff8d964ed257dd3cb04f92bbe5778afb04b62d122dac5b5066e15ea1d0c293051a430a1cfc2f307420e7c7ff508d8f42172c9505013807600e486c4fc18442614a27bc4f708b13ec687e938d2025265e50e91b6851f45548978f7b1e160a3c4cb415f82be058c7e0415fa11a057c7d84685a7ce1a145875053aff209f27a7cf4f20a5243e37987d909ba0b04487518f8ed216d2867c54d0b693a268c790cf22ee212c7444309860a0c227afd1511ebe44a26dbd10122520c1c7ba415d82ba36da84ac4bd096e42528d9d90108990bd617082f50dbd46c6bc582bb0652508c7554abd8b62015455e45b38e9a1d4c2d9505181be1444aa149119fbe24448f34feb98fe31bc64d8c9125c632627ecd1d91fb215948d94fe19fc247a42b291be9e9f3fac7a79051237241328a9d1351efa456481291b92211393e72785ae9f5f053c0a383ee9f3742944d48ff89f0b4d2c28585111f0936de6db8faf02b63e6a895d1532256476c25b91b0a2a712e48a94fb3806e00e47d94f9182ca3e428a9c4b3097646ea895c4b5097a46d2881c5d10b9e021280dd39127713d0602480471e813dde8a9901b2256440c7bb4f5f9eea405c8dc910086130c247af5457a8ae2c5294fc299253d440e8dc9102a90712e42e25481888642ba8c2c54f0afd43be8c2858f20413da68778f689c2f01ec70b547f82f617825e6ca63179951ee23382e32db54a66cc7929912b151e622691a6a66f068499b45e58f2e1792a3ac58f206d22263bb8888a87f50fc4b44e319c6222ba5f2ca6317c9166621c8599326d51ce54b9828a8d74cb49688c88a897512c662546193762d8a974c7cd0e1a0a9497448eb895a23aaa2ec6ef0e5550ee3be943a8b1316242c9901ca8b3151c2a28c8e913f227c5ad545795ee10ec575544da89a18543098c80a89b641c641489f98fa10ec5f843ad84b610ec3828661069e1e4ca1c894f1262227c2c983ac986b1e5c3cd8c34a5431dfc3e25211854a134c3e792a10e821d149089904a543134c3e793a32ace245439f92a0a8972dac21d8c00a8731c3421d834f2986534a383c6eb2541141629a86f30a09146e383848d11c64acc28d98c3256d50be3748b02a85b1c64ba154238e320cbaa0cc46918894fe6a7695c50b76617a9f7c43717e54ede22298029a8b19846a253a18f26184ca124d578f024e8261bc357072d07ce61b8d391aad044e0f9811303e14ece13497aca763184c37e53a1825a1f0a9c9c16d2b654e3e54e87bea71310dc5fc5385861a53629b1d36325a140668be91790b1a406237dc6fb28ed4dbe3b88773174d02e638080b8a6db197ca2e502f8b1a162481753658eba1f0a6bed345280e00bc21ac4811c761f1a1fdc3fb088266a421a8d7ca6b3105ca03847500614ad626992b532c520663b98818a68b119c3ed87c6a67f1544a51533787f60c7c220930f33ee4cda99ed79f079d4cde27084df086a00c298bc60308664c5296dc77331d14b3e3ba8094a59b07a4c804e198eb238623d6c7110f5a231c260970e8df7515437d4bdf8ee61dbc5ef4d2f9a5e4d6295ec2bb31d54a1e8d484fea4eb1e6c1aa8950a4e71c541a09788929b10e4967894ca2af1e4c69648cd919a455a919c1f1073607b2903c4db2d4d47b615f8365044d43b63b490eca3bf00bcb6a51c38ae2141a8dcc0dd23bd43d6184830d21e946ae6218cb908722d928d4c6c90da21caa8ccc75d0f81451651391f297a31d4c5e84d799af244a2892c76f31d143fe83f935088bf6684939845e9d473a8c9b24faf82ba36dc7d74011850e0042876cad7082517ce2f985fea1c70a741e24e198ea21d9c3b28e188fb70a74125427b8fb609ea86fcca5187e10645d4409f813e32626bcd3c9219235e478345ad81c60a3c2d650cb843a68c285dc4c528e1234626297a68b5b0b342d688d09c93041472450b58d921b4439750a1857a4b6a84dd45524ea5a9a66cc6f319b142663d18e7e9d8f038c06e8ec69c930dbc7245091a52e231a83fc6cb0da61cba83dc1052e0e6022825d0f705ca009cba7452f820a5c1c2975049830a5854aa14a3f947e329c3058c8ca06703dc16d8a04a02308e41134df780ae375cb1f8d971bee35da7fbca7d294600c266dc6e319b5) (ReplayFast.packedGroup 6 0x302a002c6d5002a0184232805d00d201bc01e80050c965aa401e800500ba192c02d801500a201bc33381af14c23b342c38e691ba236d46f4836b06e64f1470d405d80b6001403180c3021a068c02e8561002a0154144804f00c23a2c6cb8e991aee1144428405d807a005402a804f00de001402e8060821b00f400a806f000a1d643b28a61037e3b340e497bc8187018401e801500aa013c0378005035e0694530805d9d9a37947458d971d32161c1cc405b807a010c00a806f0186001202bc41b0a5100f600a805500a200140308645007a06bc7528e8b1ba237746da403d8eca1d4403084650af6005436a86c50a0e39f402a80512912294a00ac05b00ba1ca400a800500b603f4264864b00c2119436a803d035e5aa201ec01500ae00f402d80050c961d9c93e811d07bd017672f803d800a00540bc805b01fa132404280570d8a00f436b87bd025a24fc086401584b24fc402d8729000a005402b80610cd219b41ef966f053a5a6c0df8d872c622e7425496692cda3a946f28db500ba0584416410d853a3634094405b80ae001403084650eb21b5c3b386670d8a19a4336810d02f238fc07d8e8502be08d43c38d2b05364f3c4108d85058a016cb2d969f0ade3a6472b8d771ba213a4ac5423582be015c3b3839300c211943338e691cae3ac470d9a2d06d9047603084650eb21d943af86670cda1d441288ee9255602d40d781a514f20474530814b19e1057e255810c82530be4145410d84b2015c002875f1c3238fc7528e691d62005408681bf2cde4ab418e410d80c21d9c333866d1a5606bc4e38e1b114636d2031c2090009015e0318043000a1d643668751021a1f0432681b3034e06c46c58d8f00ae201c5138eac80af1d643af8056821b12ac03140c3836229847624063800a018423287590ea2018c3e293f11b5a06cc7589a2d0e521b5c33386c505f60f645874063800a06c471f800500c2119496b875f1c3268cc33381b31d4a3ac474c8d771b6a68b4274856519a1015e0e981cf154d0016259805706d60014029856f00aa0924022805100b60f4a02bc0c309660014029856f00aa01446e3968100ae09242b78dc71be60a046f6405780aa0924030803b008a014402d9326800b018c25980c3046a018401d84650ece199c336815f02ea00141c98d2b05364f3c52482c51d0a06f46eb8dff1d62395c6cb8df71d82058c1499212800b3ad4061872901865a0411a86c5007a018c0af84b300c2363402b81bd2c82101c08695532f4639347388e63074235ac2b081630009015e11a80c302be018c362803d1b1a0184b4084b3007619a4336866b0b6e172c09899a1006204a405a95531bea39347078e7100ae058c17645b780c21194742803b253a016c6ff8dd1218a5b222b7c56f05260a1c712456f9cb60a1471c415f9d6a030c39484b301861e1c11a8e0d0ece018423287590dae1b14334866d1d0a4b5c0dd8d0703824924162969f1c36057c71a805b10ad12ce03184ab8f7a3ad219fc0f723c9030e11a8767018612cc255927d0726018423286670cda0cfcd00812f049a01b453c44ab8186199c33684ab067e0942259c0630d9a1b1457e428baaa639ca061c0c314c204dc0618a61046a199c336828b095708d41efc6d70d8a0be403084650cce39a47238eb11c3668b48b043d380c200ec1ef428b84a24f149558131016a29e2061c0631d6a1ef4030803b0cce12ac145836b1bfe391c7588e5700ae030c25b83d28517018401d84650ea20a2c94e805b1bfe3ac46e884b72d9112ae11a80630f7a01843b3866724fa59947348e5706de36d21efcdff07be395a1e9c3df143228d42348a08863b01843338eb11c363a3c6bb428980c212ac2598e86846b19a4335806300866684030803b1bfe3a2c02b804d09563ad43de8e571d620a4c0b1932680871734021406380c60962094cd91063a38b2031c061007619a4336812902e659bc14482350356375c6d583e52c6259b40d48af500b6018c1e98e4b0c8a101c9d79326846b08d40de81292cde0e1c3af8e19253a05cc09c81010512018c72585b70c8a0f4c02d8ea51c363ac46e88e8b0ade2164b5b4235851204a4b37806108ca199c0da8eb5106a1ca411a8ded2a5a4da458742358cd219b409481b50dae1d9c2088eb5051220d450e83e52c6204bc11a966d2cde4ebc030803b08ca015c7588d6f1e463a9250ece690d8a00f4aa948358dae06d4b3786c50e520be23c2cc43161a106c65b4407a55a01843338d62851337fc56781292cde54fc030803b0cce015cb2a8ea51c363ac40b2828d0cea2b1a094cdff1d6a0a2450e8db3080e07046d98a1d0512015c030803b08ca1d643b2875f0cce19a433687512492018c72585b70c8a1e1414e8ee92d3634ac1b596312cd204a23c2ca1d1d6a1ca450e82891d6a36cc203924900c6392c322878503161b1401e8dc4880f66440d68dad00ae101c41a8729150120d6030803b0cd219b41b583e52c622bd49d780631a36392c3228129904e20d40308ea51b6a04a46e8428983763ad450e87291bfe19b40dc8ac900ae54d403084650cce3a946da8de51c8e3ac425a8565020a0a24d168a8b329d364e221862a943b5954a9f953500c2119496b8667143920b6082856510592a0636b86c52b3a377a203c4071b25294e030866714a62a042348aa49b57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eaccc88bb305122e8c9718ba48cb31e54c9545cd8cb217342a287710a0a0a241ee8bbd17ae1ba4cd58bc68cb317342b082890cb2501c355806f2e811aae2b085cd0cb2116c3d18289280e119423383dd0a8a1dc440a86ab0ebe35f42dd97dd0ace00b401788f504125e8c125896700f61f8420a8aaa8d57158432c845b0f461d7414494072dd627ac1ee8505102a09141068a9d0f8e38ec10586550c066594355445b8dde119ca03877d0512205475b93eb27da5f7422d93d100462a74106945a8cb30f741448c7d07ba1dc428288150dd21b5c37e87e912d2259c46c86591a6e6574686465991ea180c268854508d219644f946d7994e32fc36b88498c22323236bd253122623d4cd1837313e517361ee8cb08a0b173440a82091c6d13f63748bcb0fc10f763ce99c08513082414443bd82ee50c21d6c0f713dd0a2627e88150a6a46a428280f70de613fc39587150cb61754144806d00465ec423382e506950a2627e88150a6a46a428280f70cb6177c2ee922d0cae2a7460582890f464f443aa93f6851313f429a88150cb6177c2ee91bd2352141437984ff0baa03dc54e829b077a1214017802d181609fc91685cd0cae1b5c94984650e561c5438186d3263a186cbb5862d305e357c144878126364bf41ee81ad2ba50a26b3592370c0604e44248c1d089a30546d5841505120eb45ee89fd178a2f545d58bb5174a27445d34bd5869e24b411883a3216242cc91f9074978b2c2c5838b0513a22c524feccbf19762d9c6508a63190d0a264248c2b075a2f741448bab174a27f45d3428990920a2491543ada7ca2f1465e8ca519322dac6608cc50eea34641d64bc597aa2f9c5a78be5178930ae7fa9015247e403a60ec1eb1b3a062c0d689ed2aa6405a60ac603086611346d5841518022f745e58dad183a30544fe8c2a9b5b3084a2f4d9d83d6062c0d689ed2aa6454472991011b3a3f0a6d5d31b031604e40dd4da1832e390a6cbc043333d3646b1887c491230fcc6d043a5874a2244b5f44098ee21022340c7872b0e1a02383c7cb0e0d363eb7593ab0b9e16c2204c4d30811363612384668d5b1e5c356442f885e00fa6c5c7a1128506860d094728d831f443604d77a74a58bcb80451981b603a428c4d6fa57225924abc5cd0412255a6b5c5551b124b4a2b8c61718d9116e3d18815280e37649f5845b0ae25f72498c43b0f2a625a481c7a10efe237e2a687668d5b123433087d10a8e134c4a789312bda237c9c286ac8bd3245c41189030bd218ec31b8e5d2641359e2de93fa958f0d6c5634d63878a0ca44f64d2b82ae092218ec31d1411346e4fa8a4508362632510c793278e184c2a392b08e9f1d3c3b0857e89f30adc51044f389f213cc36f448f81be143424743bf877e1d9a675cc4108362c2a66bc6eb285d3346cf68c4a986b547c7f24ba1aa8a2894a754b9da8e237625bad6c7163d2bf657e8cb0967b4cb46754afd8dfa31f257dc41917552bd638592108ed71bd43b54a8b8f2a1c34545439f873e2fd2355cba126ae1aac37e835319ad2b3e9c48c40958f08f41c9467f8cfe37624abc61f12ae1da43d7814f088a63dc5634ac988722d8a563cab504da0f3a553c7a1156a215a545c43b284908d62a2823528491bb637286ed161d162680c858921dd16ae12d8bf2800b00142d54201800a080216cc00505b12a060028f9085eb001417a490f800a243a53cc0052725298600291c294a700148194a35800a42621d7c005075d287600299ae85b7001416d441f800a107a408c005102128660028e7e94130014b1442df800a0b7a40ec00510390c86002832090df0014437467d800a19f2502c0052b65045e002811685bb001416e48d3800a234a417c005105d278e0028a04939f00146e648f3800a23ca4d5c0051355268600299a885cf00141734513800a144a4aac0053431250e002975491cf00149fa48d1800a4c3a45cc00524d5028e00280a2914700149344899800a5dba43dc0052809215e00289ce90a30014b614323800a0c8a08cc00502310e2e002838a871b00141c64835800a589a416c00529f5208600296008ae300142b843cd800a0f32403c00512a91e1e00292848ed7001493746df800a1b7a3b3c0050ed51d963d08d568ebf1bac3748b1c8eb31854457924333791d4664c988f19151d2e3ca94388daf1bccb0b41ff83fe1f8236ac8e70a591b3636586d30e551b1638a99328d6b2d8c21d8bf888ef11dc12646b3805200bc26f8a728cdb00dc19c466b88322682334c4bd1b75199e63b92e3190d1936b168e408c8b1bbc39745f386ae0f2a2dbc70b0e0a2dd22ccc7730ede2eba2b7ce832ef114a612490c8876700141d944f7800a0d64b1489d489d31d549b2432f865e111498644b398424b22257cb9f15f512ae5cf905288a31c342cc44078be64c4a1efc77711710f663b48d6687a70c5487343a18aa222621c0c3411679024e0a7809281870204061406182b2018202dc5cf00b50db604d84f686a71e4c61a431d87620e0217dc71927650bb627988d085170b5c8654289aece3daa140c2f724c9096611a988c80cb037c032424980720bb211ac6b50d65057e3ba887a825312bc1a9411d86ba250a086c0e72479030e04191ac80c71bac4f14061850a421202ec4af1de1016e2d98e78807b1dd43a540118962004200ac0ff0992) (ReplayFast.packedGroup 6 0x20244f585a908660754340801f149a18ac4e2898512e6120440f9407290e377c55c8a0714a912163a085470ff24b2c638401f83aa1a04219805513d6180c379862b03c226144cd80bf003e501c28184cd090a1b8ca4389612416271456a8ac314f627ec54c448580d601a4036806f15c22ae4ce58a8c803f2614035801f004601bc24284670efa531c1148139036e105417184271b2e1cbc1e887030e2a22c43fd897325ba207c73094f1150922c64ec8a03116226e24cdca4d133625cc4e2d32d260629d24cdca1b103e1dc48fc94cf13351a064e284db2e121a024e2c43300aa27ac011806f138a1204a038ddf0c06189452f8a7114ea2aa45488a57334e2b6252fca7b15662a6452f99a715c129c699697f112f22a3452a8a711e022a926efcad51596324c66d8ae58ee24bd24e2c43300aa27ac301898503c228bc02a8a0b138a2b9453d8ab3091a14848e249c5a9fe014441188db2682271453a8aa90e16148490d94752bfd2716374932d1f4225cc40f9507082a06ec0de8137015249044e24681831a1f5c0358021004601bc379949709b66624cc384ff0ea61d6c2f084852dfa1f143408de3037537464c28dd08b5320546e2880f101216a40fb805513d6180c5178a3d149a4cb44bb88e31bbe18945098a231bca25646e88a0a9bdb0d7c9e14de5945e293451189df1435377e02a89eb0c56261451e8a2f145229349e98a1a8b5301544f598df031a28f40be8603145216a45264ddd80a6013c38a83329baf0154028875d231d2ba64c28aad159a014ca0d8abf031a29dcb3b89591de62b8a407c8151b8a180c02a880f159a20244f58ae915c64cb44bb88e31b9a2a544c28aad1ba2296c4ac8a769ba3661c3154dcd95d201544f58ae30f222b343018dcd155a29dccea8625157d37369968975120216f42f28a769b8f0114101815702ca371a6e4c9851445371e02a804f00a240d47a2850d205937165098055009e36826ddc04f00a20824c9c498194ca2604534469d8f3e1a722f9c3e50be536d6a0587e49b67065cb684dad8dd264fcada4dab8c0e4e8a6d0cf853441366e0de98fb0381306639286de945b03e4060494788d22fc239fc78118321d9a36bc027183204b45f74633a342447418291488b731de4c1d4447888e366c2dc8a452aa618b420a818d33264d6c39f862521be322c36b8c7b1b5a1054aa985b9148a063436b96770dba251cc5880bb1dea651c31949478b721054aa98a45031a1b5c4478347149246f426286328e7f06346cd9553082a251cb68873e928f1f5c05a82b709c220d4c58473f8b721cfccc9935b031a588c63d9553148a322c64c860f0e16366c28e8415128e4ddc60087950ffa25dc46c8a2d197a105ca0382ed14e5251e0c6962318f6291435987d10f460f646d09771197a2dac15689469b431f5c20b8dd90aba00c26cdd9932aa616e439f8da11b564e046cd4dab8da264ca6cdc5b92aa6525c6cd98a726b6322c307870b21be640c4bb88e32bfe122c4f5915c9b4316e4aa99497191636846d599309b5b293c64c4dab9b56153c2aa855b0b72554ca4b97dd191631ec86f8c99334e37e26d5c54f0aaa15042dc873f031a4d6c64590df193236ac2de83f320d536ae3e88bb321be32641a88793320616f43bc89751d2a25426d0c5211b3716e463d473f8b72312236bc4db0e0202fca4b8d9b152516e639f93570dae10642dc8e2b187916e66e086d708321cfc9ab8da1154630ec6d58da31b0216e462299a721bd1cfe36b84190ee6554c1628c3b1b56368c18584479b422a8a185c6e90e161f2c307941312d2258446c88e3241649049ea93030fea111c185873f318136ae6e09553082a136c38080bf292e366c0c68a929b43105430e82092fe60634c8681bb0aba5e8c6cec8150ca9366e3909296975f424c0d28f108daf1b5c5da8ba933262eaa36bcba517522eac3eb8bb32aa610543f9870b0c422a8c36b860f169222e444c94e91b46133405486e90a4213bc46b88d9241625a43fa873728252ea65d28b9b1766554c20a86211546181c5d4995525c24b8c38586e317462ebcc318b49087265dca088ba697532ecc3108aa31b362ea430388090c5247ca6cdc9c109a618845518df112762ed448b896b290e36045d74d7d85e21efa356c2ad0d59357e37793ec98571514268944e983b22cc4bb87428b6b15342da495d922a25dc4ae495b816e42823a6c77f0bb204fc6f5424f849e1f6a237c74d1e7d049e23781268197256c0654949808615da3f6c7ed1291305602185e097cb05b4b704bd582e636ba1d2c0d907492f1651f8c9f319e32e24fec60918951ad635a8cb09177022c45d49efa89a32c43088ca68ebf278c37797508d571d7c21386aa850b0a14143916293a311e4280418f86ce063ca1a475f884e309c05f82b522624b14984872128d91b5e5d689d1176a2e3c97b8979104625cc40f860f13821d7c36b8b9b17466594a09836506ce36849b749d1975a2ed43af8b9b056a60a23afc60f0e1a10e415687fb12ee25cc4bc881f10461b5c5d194130e72270a36bd8d1330e525c5d48ba70a3a48ea321d07120da190c83946218c420f745da46218c422e9ccc88bb30a0a0a245d48ba326c62e92355c18b2b4d18863558bb510161884cc08bab041251bc92d99110cae2ec42dd8ba90a3a366c5d246abb302)) (q (ReplayFast.packedGroup 6 0x263600e8a48930b00744cf4075803a01d2236c01d08d9139e00e84e6930300746c4497f803a361a3c5c01d0f1524fe00e8d82927b00746c04939803a35ea45bc01d1ae922d600e8d7291630074bd4488b803a35c2407c01d136d201600e8d6c8f5300746b247a5803a358238bc01d1ab91c2600e8d5a8def00746a146c1803a34ca34ec01d1a511a6600e8d088d1f007466a4531803a14c2340c01d19a5187e00e8c688be7007461745eb803a309a2d8c01d1271169600e8c0a8abf00744cc451f803a2c82281c01d15fd066e00e819a8903007456e4401803a2b5a1ebc01d15890f5600e8ac0874f007440243a5803a2ad208ec01d02390cc600e8aae8587007454f4215803a2a7206dc01d1535036600e893e8197007454b40c7803a2a4a042c01d151d01be00e8a8880db0074541406b803a29f2034c01d14e5015600e9280806300740184051803a0212027c01d084628ca022c6f31146157c36f40239e664ffc7cb401f82ae059481f401d803a0114511861f009e007c00e802300aa01442d8864b03d9011600e806907aa284c30b804525a225cc96e8a1b0c3a22bc514406980a2008c02781ed07aa284c30b801d003e192c327805500a247bcd0b91d480a728b40dc404587aa0074022801f142614d45058a4525c666045144045aed20072010d2470fe90076cc88a45003a0f540228021138239544f040218042011400e8a2f138228f44fa89e1069e0f543c887050ee6008c00f851d00a6282c509860f0fea35144b989790a82207c4119235244e28a44c69611280650d451185bb1bad014e4f0802307aa013c036934d134e10cc4d692150be646c2022c0450f4627d421f8dec808b008451e83d5003a27041a8877307e23704035806900a6013c036806f0e0a1e44033962b135a10cc19483d7068248c44c6402180aa27aa00ec481018e007401083d5086637746ed402180421c0c00e80c707aa007c52289f513c2018c3ca898d259225cc40f872108560362010c01d018e0f5452289e1019628f401092f3085625cc40f804501b357449838a371396282a022c3d513c2032c0108a3d0fe6007c394834113c2014c22694b3135900764f080c707aa1fcc00e82b1089a376c16286d300a6011402780510f2a25fc4d689f50e1a4bdc1aa897712ea032c44592b3114228f4347825b0e1212c495d8f6120020e9c06e829102b24d3a065c05500a61a6200ec01d13c2031c1ea80219a3626344fa88b71479007600e8021018e1a7416140c780460f5402a805306b250d4a1994c10da61b7415d8433018e59dc522898d135a286c37587712b6a4bd44b08a3d24165d4c97b89e0818f008ca1982bb06b250d41ea87f3148a26344d68a29203642fc50940238196031c301817d07aa007c28e8055031a062c30f8a13145227d4511870b2eb2134c49e8915086e10e447189e1135a145c2d080228197031c301817d07aa06340c589f5145228bc06d891712f201549968dcf268628f421c89e10b4226b2063c0cb03ee068c10a81c700aa013c0288baf1f9a468481291951efa022406c810302aa164c28a9557018d085606581a3034a0f54029804f00a208240c68a2f1452182488e90411f2a3cbc7ef80890749032e0c589f5031a05f406588b5122e0f5451480dbaeb2284a065d58308660f5400f8053009e014451480cb0662100406d8215223a41047ca90a902ae00243949148842b140c1ea40db88020f5437b943d278a140c02a8053009e014488e90411f2a473c85490e502ae036c01c82152d6a47c2200c3d50f2a0d5420086bf0bd6140e30a860914d90cc62198331159a37542818dc915290cc65178dcf0c122092065c62d0a3e0f5402780511f2e42b48f9904501b618540ab81fb10ce20f406583308a3f0f5400f805500a219242d88a230a071e4cc4443d5949a20241ea83dd149912063d1851e88531b9461543d5949a0f54cc88a4487ab251402a83d515421c5c5658a6d091a474a1eac94507aa1c5c554805500a616921eac01f07aa0144822805523a6164c28e858f0c6e248440f85870e2e01a4037853f282212021eac587258201540288fd6873308c4874401b8852006a00fca13003e140c1cc804f1f2e0154340830d135a1c541ea872a8d1b1bac9704681a33a14348cb45f380d201b495e8ddd069516a632f86c08a3f014c02885f2803f140c02a804f003e180c868972f14f6147c53686090c1a260228fc6032e5e29ec2828a650c2636ec534401f80aa27ac281801f0f52112c5098399147a278412d89ac803f007c5264399809e3e5c02a80532226143488b4023891a28f200fc50300aa014c02789eb003e43443d58a74803f1fcc2818023286e0a241cc801f1b9a2a5200fc7f30512007a1ccc2891ba1008e02a89eb0fe610cc4e2897712e6238c96e80230732664452d8dcd15d22a521ccc023332229dc282802300aa27accc88d39155a296c571861b086627144bb92b30f4a1a3495b851f050e1874385862d0a06015402782091eb23e3c55f9425152a17546e3402380aa27ac21989c512e6207c28183990412141402a89eb0046196c2ea97dd280e120602a948723a62a946928ad88733140c3f9839903aa1a021ccc04f1f2e0154011806f0c5607842c38985090241cc8e991e107324702281c06b00d20154011806d00de37143018815101e) (q (ReplayFast.packedGroup 6 0x48637a94088027004c625408d88d21ddc33789151226245c9cd88f512d653842b6837309f9010626a84d7102d004e00d8013042e1ddc020867102422584046842f2b7e339a046c12112c223c446b8013008219d410b822f0ce200e41a8801b058a1ddc33784d10466326c2a2950b13e62a442b384eb01ca0dcc25e8123104e4dd4b4180ad011a2462091c42f15cd048664d82170026006c0208c7d09a24c1433a822d0ce200e41a882c50eee19bc32f87cf0a8a494c2f6883102fe060409081230b22162c33184290ace23dc47a88d912ce542c11980e52d062b9cc1c41238242085c009801b008231f498285ed030205fc1a887770cbe1f3c2a2883124a6134433a822d0ce200e4162866f024610a42b384bb11ee23d446c89672a1608cc072968315ce20dc45e881b0cc6142c34484948247085c00980410ce219d463e930524a60484268866f024613ac46c896904663312091c013097a085c020822f00720d441f8877702be048c548816711f6226c9ad837682bf18bc2e2890511821864291970315a614145584121885e006a020cc7d0242010435f86b1042e0d4400d82c50eee326c32f87cf0a8a11a40af89e529c2279ccd1883114fa24bc2c588db11f213ac54880e5120e520a020ca75042e0d443bb865f0f9e048402088308243006c10b89290242538464d4233883213f2090c0ab085e339a055c41921ad010663e80130cbe1f3c26886e51282326c234815f29c2279ccd1803d125e12f42c588db09d6039428786d4803731f400d8c9b0a8a004c10b877709a21b9423480410c5a2c54118865d097e279ccd1803d125e00d405586030b76236c47c84eb1522048428e82ae824310f46358ae706a20f7c496858b1e1901060908b4100822c92090c6e50462057c65c401b98fa326c3728217162a19741188cc502be006c65c409584ba220c4404059884e5dca009cc9b18fa151410b87770cbe1f3c26884690dca27a44a992e70d260254494892f097218bc98288f90bda27cc548808b024201645698013121621942e2858b34a6060a02cc21725ce24bc47c89f3024227a449493050bda022c23485450eee2a44465896712a61a4c26880950c5e147425c85bb0c06039401a86e50cbe1f3c02c8233244e0abc5738013272a219415342af90261942119d2e7125e23e44f9812113d224a498285ed011615143bb8a910d26134404a84b901ca00d4b418837106620ac42f89a3085e2b9c335818280b3085c973892f11f227cc09089e912524c142f6808b08d215144a9869309a21ddc04a862f0972039401a86e50cbe1f3c02c801310ca08ccb418837107623bc296850f0a16060c4a08455055e206a119c7cf0cbe151426884690dca27a44a982170eee02549738929125e1a4c25c862f11f24c142f6808b13e6048402c801310ca232c4b3851d244e0a9c16389410e0608cc68842c78bda0aa40c142a7a60a17b426887cf058d004e072803511da20e429680ad0a1e142c4a08455054e004a10bc66f0cbe1f3c5de8bcf09a21b947498545151e18b4378821713d24b9c349809501ca24a449784b9260a23e42f689f31522022c0829809108e213442f88ed107202b429682c78a1e060c1548940842f2ef45478bcf042e25a4a21999117cd085e5e786e508d213449cd88d929c213aca85828d01ca12ec474808d058e21dc10b48e9979e11a437288d92a16134427580e50a3a4e6ca7086f10c5a19bc74989d313ae197c4de87030a1e14b49ca823311d22f9c9ba8a9111e223d498289672f321f8416796829523151423489f302c2159a378c6e5179e11a426889d313ae197c92989532852668c48a8913122e0a3425e88d911ea25ac275950b13e614740728161104e21d410b89bd0e0608cca438be68467204c378872a842f085c1638232951f2ef45e78be100822f1a077c1f503de03bc06a4a8d8582064c20741958aaa065400e445988b2138c230857a84cb09948084a898a8619843cb8eba950f30243078c04950b0accbe14a8392fe173cc1044818052009405a848094fb1dd4a0a856694f703640db4a77876a097a53ac5451935286692a8da4920f38f448343a5874a2862539c29521c529c693d8a2505fd0f861f0824304bd28663d78a1894db30f421c8b5e94d3189c9994a659202179252fc5210e16008252dc78702711af635e948694af063451e4965831a259252ac7110a761caa351c78106b20cc498d459f93d61e7c3c086a30f82167c678925107da3612106c20d0b4a573a526c14f2a11292621f9346948b1c34ce6473f8f0e612a00ec01d0e7d1b5e00e86d68d5700743554957803a255a0d0c01d034128f600e8d6a89f3007427c4a37803a2a9a359c01d0d65193600e864c802b007400a4765803a1d92519c01d1aad20a600e8828945f00748454a29803a440a511c01d271d286e00e9358942700748764407803a101a505c01d19d9280e00e98e08223007408849fb803a3fda4fac01d150d04b600e812c8003007400048ab803a22aa2c0c01d0b0111ce00e847293c30074578473b803a1cea323c01d0c8d276600e91bc87b300741ec49cb803a390a4e2c01d25f9270600e91c69373007469748d3803a234a4dbc01d24f126b600e8fac933f00748a1420b803a082a4cec01d1afd266e00e8ad089f7007427d40b9803a02e24ccc01d1339) (ReplayFast.packedGroup 6 0x186c332853708225efc1af81af0886073422081d10412016433795d91e9e406c32191492312457c7248fde8cdf05dc6d74665834a0dba30dc61b06dd190e820911d0746457a30dc1a52a450bfe17f91888b4704e40df436f856a62c2191c79f24c10bfe7ef836f22bd0b860c98a370001080e0c5841083bf0e24a24412b8efe1d9c2b987c4825305ccbef41158de6043e263928681cb039494d40138026338200fc209003d040625398ac814b0364c5797470665007e40a865b0a7a14ec1618655332204b400f8eb70512141409f8691014a0a7c41787270e420e5425282e7312a04041ee861d03c20174170818b13d9040600f88150cb6029439087271d6e0a245bf841f0371029640a86550c06007c05281df03ca2054c7f813f0d22045475b82890c5a05747f1810f214a42248558ff90522040c2e390970daa0404377852b064659aa087c81523d6205432d851d051218b432181052cce043c821914b237e039cb7593790b1e4742087c4bd021e402c89d89a92dd6163c89f410f8522039c08091c0814b20549e6801f0cb614f429d82c3027e1a4408a810f0149045614480370076186c7e996eb13d5043e40a865b0a7a14ec1618655003e141431681db02da079c1ee8a6f02a24c640b48115082627b47e68f7d2126416c8cf81611085029640a813f0d2247d440a80a505220a3414390bd126643ca052d20902ba205432d82890a0a18b40528b370202043cb0386872c9e12f425b91b6821f2cdc0ae862d25b21a0c8f5989326bd0406b7586d525b219bc7f686a6814b0574852920521123d5c25e80dd2e064d7c42996eb0dfd007e0b988150412196c29e853b025a029409c810f0202009450185f3053a119c14486d52fbe04fc16187d114de22b430d85050caa581c9e6810b04fe18b41ee87e701aa07ac2268411036a38748fa801f212a214c7cd40a585122054104865b0a7a14ec16181730be60a742338a6f115a186c28286552c0e664450193cd027e04b431685610efe1994052857a815b1bd417f40a5890600a405287150b450296085900304fe05cc6d780d5014a06d40d58e1d015a04a4358812b22823e1c8188f2104064442358cf2d228e3e4c81e911b04070c1c5e9412b82ca4d82094d0a7213a04a47fd40ad9c3a007c09580ad1dae04a477540ad9c3a04ac1018f4d0159080e7f98129210d02b670e80ad05963fbc0949078815b12c4afa80ad0d6220dc09488cf1eba1a92095cee720ee420c7a9907d1e9a0b2c18395f4803f400c00f812b097a0594101412b9e3640b486e913d25e2419a00fc4b1003e080a052c27f2ada029470e81bd0316554c4f6844d22e6423c8b4916d02ca04aa417c9eb115a205475b85050a7a14ec161849f062a117441a48278a76205439d85df0f8d206e32f866119bd205e0a48030902749745cf91df13d5200e4e281b88fa305cc50197df0fa11f9e38a99911d6e04b43f382e1053e0a649e685a3865a07a498c42e1a892168c0dd81b905c2200c4d584312aa2430a401c899016a138a170c1bb03720b8438a8029005e58c45168341323a07a419645a38316077c0f085a326a610c468347e7825a664417d89eb2892127c1558aab00520304218818b03710bb639586f5315d0b9e233829d280e205475b96db28ba03fc29d82ed106a04b41738f088fa363fc2ff47cf93da51e23bbc7930a8e51944b087e50d521abca234033891a1f9c019475f8862554c8c646f18916288236bc05b02591b56c3087328d7f1c9419040ab8cbe1dcc1a887d10a8620c405546b19e7a3fca344cbdd30fe1f9233ed10b226e0c1c7bf44638ab6118a335ce7529c1198e3c087be8ca31f4493a41958fae06520afd86b02bd193601786d68c8f1e846c744f78fb213da30cc3f126fd11ce05f84728bdb1c74437435d86ba191a2e2c82f240512563c484948927110c24942e18d960b8210bc445042d120621584808b23032c4af458b89b25752132c2b304c9030e03e80c28adb1e842e88081028e61da296c2f71d11148e17b8d788a1f01ac4fa450b9cf6614226bc7cf256905360b1814c89ab19f412941178fb2045a256c7b711e509262ec85db00a103860708248893b355400d8d4880bb46548cf90251f9a46442b2805c892b11f4c5d449390060724a88448f8eaa466223bcfb108ed055e0ab842888ef44247d890250746456222ac1b9070e06f221ec4ad091d10bea268c8c8853042402480e92b550fee18d888d24be28940158a772f450c8e38a83230e590f7e14d80da873700bc23b42e18da60b844f143778992192c76642c785ea1d7a157d6a510690a5eb5b9595052d0a9e3d085e0852f163c2494273852e036a002c3e50009097648e81e1000508ce30780210e6e514a117d09f2526433a116c6252c09085e38c82730b422934199849d01a6222a0ccd2c9262e1fd20c0c29f073505fe2ae803082cf0664326401b80260a2400d415f817e647494881208037664464d801b290e3312091c18b07f5006e00d8c8c82430d0415898b8811b0d04158844531724a44c8e401b92c24c142f1901b115d004e64d801b002631f426882b5084e04842f6817d286a0d7c046842f198904860908914811b006c0098c7d042e151404685ed02fa50d43bb84690246159c2dd856d084e19bcc108e131c760dcc24491748247109c15a84d111ee)))) (q (q (ReplayFast.packedGroup 6 0xacc22398b111da59ac8c4917b231644147bd8515002101a63eb85330e461ca40348719010201a404183ef0a06650a410ca3f193d168ecc88d051a75140e3eb808109be138444588bd141215742fb85a280d36644040808307de1f5c26284c10e521ecc3dc88fb00d210c498a819706be208428183b51022089c22b40698fae4a54c5c806908c613e247dc08101060fbc03e81b3035a1a0448f92328e33207417c82b30d0114b63158a270a59193661a904688c30f9411e842b29e5115e230855d0c990c9e3159144847b04dc1f288fb071e27341f18e2f101208f412187a30dea0d5c48d857724a217846c289eb064e115c1a0871914e22e84c8c81cd0379115e4f584c911f608f4928824307ca1e8c37a8357073a166c85a84810e2a00c406a827708c64fdc5138da1223a47c400891ce864f1e8cb0983cb08ae2894193859a8fa305c43e848fb87ca10ac12f48f9b32232da3a3d991195d18461b0981084cb0d841324569a52e1d7a26bc3510f9625d44b98951103e65120ffc5470e1e184426b87390e8e07fa21ec43d2b6215a2383c4d3244e25a44b09a0b0e0d027ecc8809e879b1c5493983cd29d123de38a873b0e59230e3d188c28e2f1c5437987170c5523cecc88cd119891d7ecc8875e91df66446524717831a1c5a476c4450655098e38a873b04c50b3e47682cf1df60b2477742cf859e0b3485c48eda19244a41658f0691d31fe44b9881f2a0e549c58c4033947e329c63e8033191923866388b1715da2c6c57c8a63163900ce6018cc30a42133c3878032806b479c7ca90411e5e00d48f848df80d6007246dcca717ee10dc61f48d7ac5e4e92465c7872d9a1d9a461d38727820b0a460ca6512e920365958b25166a4a645a24639999e31bc6388ce50c1616f431c85e480ff1e8c041807f07ce1f146cb85e08e9f695c653467982de2812229c4332e62053c0e1989f08a6611c23582090362073c8c691f320e60fcc4fe940088d72b3c65844538296051c168813884671484385823285eb1d3c17a43638c163af212bc95506c60d844e542318586365a10cc14f1d01010638682a504621b9c32f87cd069e1e5421d87fd0d7625dc4ba897b273626f449588a1101a36f433c921d08a653e42a584b708d6230c0208257043122f64458954913710dcb639225124922363e6920b295620c21bcc2311196225c1bc4883959231023d7c7af11bd220600d8cbe90ef3c148ad486f8312034c4ad45598c2a1562034c02b004a046403448658f96133c97287e88d23092434848538f4228f2427c1bb037a4a74c3948438f5e250a33ec1892fb10c261848db685eb06ec0dc81b505ea15f207cc0f90cf90db61c294af044d0bd61b682f48d33273434c483b85d25f1238cc2e50679126605b899e86fb1e041be876684df1c64a1697ad093209bc01848378356000241ac12f036d15662ac8977265919a61ad8bee806b0a4401a80e30cd23562417c6cf31e11936270803087ab5dd4355430b937e0c2a1d3cb6d074e2d4c3ca92c90e162d721d3c3a707aa183c5ae43d596ca0e9c1ea8b610a6b185c5ae43d5874e053c5ae86152a9e2d8a1d3d30316b90e6e123849500a10c160aa85a0840700fc1828fff06b2080a182c359104e062c20892bd01ee06f2078c359104e03c4a9892bd250501ee03d803081f343d47b383051edd01ee1cd94d4807f00fc1f6813313a900fe29a80f907d6571c03d9495007d064e5b38aeb16da2dac5b486e72a5d00fe07c83eb0a6a1e04ccf83590fce22b40c982bb0f8e20241c982431236007c6c6803f0663289c1708331191632046468c83258e321a198c331193a329c6528bdd25c10cc641a833116da331485f8cb0866351ac4b9881f074e0cc45b3948716d50e9e5fe948718010cc621d8a63198232b465d8bdd0ede1962170cbfb19722d9465a8c8514c6327a03dc0f90a6a007c041807b0a7d064e29a83eb0f8e202400f808300f619341ac92830822071c17040f98a6a0d643c087d901f21e8419883a71b161d9c2ab88ab0fb2064c3d0882f0f7d03e62f9853506b20f54b9780f901fe4af49418411038e000207cc3d52e5e17cc455853506b2602c07c977324ce119c5138001263604dc4e386cb0da6212c58798a3245d03e61ea883b11560e2407c8051098a501c41b93cd263503e607e80f9031606da41dc3d52e5e17cc29a883b01fa000241dc35907260f54455853500a213143e39407106f1f64c0588372eea093241bc02f004e0874417c4e310210f562f98359106e0144262940710660f54bc38fc1109e0d2c15f882f1c2120de29a83590f021f6407e883307aa1d9c3ce8000906b2bac57b8b15160a298c58848338c56364c857482f86b21f6450493cd1f811f9e14c8295072514d629a84c906b2062c41787e701f2081c0db482f82ea04dc37b85e08a6b0d643ec864b0a6a4c6c0c59965037a1b2c369841e904f0a7c6d847e7825a49f23e8c17500011a7e14d95308b43012401b869e85070a441419122842f085c52685a105720af41b18d208e4f16c464a40af8f2202ba36ad5fb28850b9e3778715102a0b9cb6d88270e5512362a18959091a16f447046b192ce25d4a33431b91e223d4905896728cd007e40a801f0f8d0c5618d986f062a5764056466586c262da30dcb9d091114de7df8fbb060e3cda1b7c36f056a) (q (ReplayFast.packedGroup 6 0x664468a408db32201a40c687d70f661ee43de843101d61cfc0468a092fe6662414b42d99c2e38ec29f42978bfe137c270888b1c2e38ec29f90b501b22dfa055c66110c90236cc882970ab601a4218855d09f21da43dc87b30fae1ef4075873f031a1a0404681b905de089c14c8be5246607bc192966a811b664414b8069031a17f43688681004e5f942ad84310aba13e42aa87690f7a1ee43d980eb03ee05dc0d98209040e093c8fd82c3082e023406a80ab07760ed407740abb322133421884150d2e089c8fe810104520b8c28e80ab086646ac16c863902d22e345be99fd170d0b66536999108660b6430685bd13be03e4ca691cc85b310cc0b48b6081570b641758c9301562dcc18092f322ae4b22180c9772736538465940abb32235346338d4f1a62352c5f0879701550bae16c82eb06020c2468e8a0f1a190c26cc8945119de348c305999a860366445eb8c5f1a6e34ec5c086e32ec50bae1758c3f147e32045b08ca133a23072175c60d0f2654a43fc42d998ea31bc638948f0c710a5ecc8855b00d210c42ae84f90aaa1da43dc87b30fae1ef4075873f031a17c4408889905b2231ca4b871105d606e414b81cf03aa19bc51283ce85d713e417780bb016a0c040188101044e0b0ca57417381c64e2a075d9910862153c8c281ab036a05cc07585ff04ae50c494a42dba33e46442b28fcc852f0b64c5c424f9b5e5b7c113423981ce3f8414889ae845b032ccfb84070826137c270811986ce00c2075c7d717aa1e1c12b958680d31ef4404881501d662a403484df0ab65c34000406981d61ef4c5481190e4a1c7c1f48069102a20243eb87b30f7208e444588bd1412296c2ae8031045a228c36f85f70002036407d81bf0182412c20b977f020108b63de8809102a03ac08c82390fae222c504855d006262a427c82b9045908e6c5487250e3e1f5c01284e10dbe13e415e822db15e0002112c49704590466cc8811901d61ef4c54818d0f72202440a806920fe557c22383e707d20e743eb87b304ae25fc2548225039e07540e98f4126a2296c12786870e225d0c3d688d7114651547d982391f8e31bc14b8fc52af2407214bcd9523164604897852702a5093ecc887b90f661f5c07583e9031a095c52d806920fe04643de822503aa074c0e7955f088e0f9c4bf98a9216a093c2ad85fe849f129c83f935104ae1ef485a87b30bfe1da41e78a2508ce3ecc08084e5049e45ec8c0901f1ef6163c21e424f9e82461c7e2912d22fe40747bc917902aa0a444754239a35645ba112d0b50bf9046607587bd3152202440a800081d701a440a88090f7a03ac08c8197216a164210ec4bb097a3a320b6cf3b1fce0bac7f441538522593a08cce3b1c2e50c438f829f150203640b6829700dd03ae03487d70f661ee40758787023238ec0a980d90375054e2ae90b50bfd03ae0a98e1700d203ac38a8a1d043a009c11299330181089611c821d01d61c540a98e3b102a20243eb87bd044a50c439280d9049e05b436f82978bea17dc00098ef27c10896a74871500d21914ad6832b2c3a0a647558224849f38ec70b8a0314f508e610e802702a603ac50e8e3b1c2e205440487d70f661ef411c872501b20c841a097cb062a22b49f9822d000108e6404821d02a603ac38a8069216a231c322961d044a1da419781dd03d21802112c81510121ecc3dc87bd1286089cb6f8177000108760a980eb0e2a38ec3eb83691412156c22b80310dbe1c940698585065a27acb1840ebb322054c2238e3b00d220243eb87b30f721ef422689ed22d645cc8b684b9043a44a40758291044a0da450489430ab629e480b804902b608e445188c70c8a120c3ed852922cd08e6388929f0b0a44048b4868b1472593a112d17322d638ec70b802f004e089411c871101aa52bc2508f7522020c248b4850d1f3d08e645186450182120cb0e8522844b009c8b99129052245ac075916d097238ec70b82c50dea231c17c82390e2203543378bd524c20e547a0815d1f860c24336421db322202422684470f7a27b48b6806922d6054c71d8e170fae50c438f872514060364be2816d0dbe3f0c8479017101e040c31a84172bae171c8b341539c2e01a483f829f02a6087415990fc82a76644034907f286205b40a98e3b01b21b74369844710121f5c3d987b90f7a04642ae8a09044a11344f68ea122d645b482a908f058a0b6c31a96611e0d089636e86cb06420c640f5421d853e385c3eb83691412156c27c8031057a0d2a034c18d0a3e1c743918069049e140c38c87b90f661f5c1128a790dbe1ca440487bd0a2a153c2ae855b1086087411082b92dfa127c22689ed22ce45cc8b69017220241548b4868b02120a5a421c4f900621f6c15e809908ce5bf422689ed0a45145640a80690a06385c28a4719b322147c2234515b31214fa112c5030e461f5c38e824f0dbe1ee46c5822525a64be46a0819a8a071ef4c548069058603f440a88090f7a0002127c069102a20243dc87bd09b6137c270853f01fa385c4458843000101a639487d70f661ee404184c51c76501c034824f0a2a1b742ba85ed0a05145604084c5098214cc3eb8e3b031a095c391871d0dbe118c2ff87d70aba13e409c881d037d093e3eb961d049e3ba415985f1102101a6cc88e3b073a1314a0384c101061c7439480692d825874948824f3156) (ReplayFast.packedGroup 6 0x624c25a9576808f1e0451994450f8500d65a98bf317f242fc57b40338c4e189400040078f721ecc0198141000e040401a87bd0c4e10acae48001008e362c0e081bb06b602ec0cd8225025905064048007020200d401987b30f7a10acbbe81950001001e01987bd2b92001a062c71f0e4a294a003c101006a00cc3d987b90f7a20240238007031a1a0401385fd2c4606e427a97cb2169001e3de87b90f6600cc01a81011012011c3608006808f1f5c1c38787071a155400040078f7a1ecc0198035020220241f2836b0fae08740f381e9089a0574312818d02fe0c0c38b8001103a0df41c2855d0ab617c423386bf090e252c895800719261bfc7f081fb10ce21ac41e88cf008e1614528868704de1a940438291051a03147ad40479f6e396411c978e800f44ac7db894b02ba54ec7358f6d0522011c415932502a6210442c86872d420314253816d000e16840a08fa90b1e3e9a10ec7b90f6600cc01a810110120f943eb8625031a05fc53c81eb2cd61c5caa84101806a00cc1f583ed0f7a187430f8653004e14c40808a2d02ff063422a4101806600d41f2861d0f721ecc3eb861f314e29e440598152ef24ce42268325327102363eb817f00390176013802b0add00d601a86cb0da61b7402e82b3018e0724340405d806a1b7436986cb00660fac1f287d70f661ee43de97092e1a5c1453c854f0ab6157c0c6897f0bfa1ea431381d3315e24dc4f6907f0a665bb485d881d011a0e1c02e408d837e0e2416788c8806b0234ca1880900661ecc046977d0fae1a04013801d0bee1e2c1f683eb2b52201c26d98a50da213343dc83e5128629e40fb85e30f7a03bc080851d0c9e03f429f84c1263612a4ba28035070e0e240d78575044e3a9c181824f18de324c04f8589052e0874674424f849e0a043c2858918e231646988b2f2da634b2140c2c725b20a0416d85bf060a407c82b88631e150c162df8c711cee328c1828a3f1e5d0c1616680e3161e0ce435092ce85b7460c8db8f2b23d23a3c870424f87ca093c46d82c78b7a399c5878ff128a2182c58b424f87ca1e142c48c592d2a34c201ac6d101fa14fcba284a90982147426686c9006a06fca3e84f4806b4c6c1b58415070a06cc1b6842b1cee0c0c01a824f1fc2500496c978f052224441638f2b20763f740718304858f0a446ca85bd18e2168c5ee95b512d2236427784eb01c611a4353424f9926325451f922e806b07dc01a8c6f19260a5c5ee87e512c20874607924b189a2dd4677421d8bf2182c3078d16806b0b6c0e88e591fc25e3c2e08035052250ac51f8d95132d040685a80ef80661ecc046977d0fae1a04013801d0bee1e2c26d87b907ca0fb41f595a9128629e4403802b0f7a0364394810104de62bc07798153269023601987b3011a05a62f88980811b00cc31381d3039e075431281c907d61f5c3de970d102225fc0468769045a0f949a889ed043a271caec88ad14a21dec812919f232a05a45b8421d87ca08b49a889ed0952156c2ae967730a2029c01888b102025ae434388ad043639dc78890252346482489a919f1eaa056c0a9408d8e3e3062034c06913be5532034c619291e23ba019c069011a27a43b4855f080a10fc019817703aa093c340403380d202344f4855f087e385c0c687692f16109cbe285550aba0edc3dc87b30fae153c39f87bd1c761014219854113b610540dc858513ea03b42fe86030c3a27ac40894af043a228c36f82c70dc210a40198d0112e6207c17083070fca262a019c03305c10c1ea9d8f6d060e14dc88c8565221d10a621484b912c2482c1d3421d887e10cc4ed8703043a10a425c896712c2482c2598b51171610f45ab44b9a96e53c45a5443d8f96532a214c60110ca16443d684b90ef20d3c6a2421d887e276c10e849711d6171c27c8a6311dd0c6657b843d06320c245318314843b252c21482e12a7639ac7b6821d05220c1c29b8305200910a621482e093eb13842f890d888531dcc3e5815d0bc61b4438e871f0bfa39aca9d81e9043a0a447b683070fc614dc840904d1c66401488a911912c200dc04784292c12684a4f4c08d0fae01a4504840313cf06341164193b322064a198d99106611276cc8849c93cb66449ad4447b322111a4ebd991175107cecc881f293ab66446874751b3221d423c2d9910f09274ecc88fea939766449c049bdb322512a30cd9910c3126becc890de931766444c549abb322554a4d4d9911545268ecc8915c92f76644995495fb32249b24add99116ed2556cc898fc92a7664468c4941b3223542497d9911a711f26cc887c8924b66449f2491fb322341248ed991172d2466cc893769217664465e4907b3222c4a482d99118f523eecc88a4291db664461948ebb322300246bd991185122f6cc88c2290cb66445c44843b3222daa3d6d991169d1e5ecc88c548e47664467a4697b32234fa336d99118b918e6cc88c628c6b66446934601b3222dea2fad9911859171ecc88cc08b2366445aa4529b322304a293d99118c91456cc88c488a07664466e44f9b322322a25cd99117191286cc88c6a892f66446624483b322339a21ed991168d10c6cc88cfe880f66442184395b3222f6a1b4d99117650cbecc88ccc865b66446714321b3222cea18cd99116650c56cc88b22861366445a14301b322342a175d9911a690a5ecc88c9881d7))) (q (ReplayFast.packedGroup 6 0x1b4283414b831a5724b6896770f6205a20a1c7b7127d05060c68256827327ac3cf877f0b96176470096d5026e4932092c7110dde1e24c5d997d2bb25f4434a41178f8a001c3df4105b1e622d2077c77d0fdd0396a1d877d046102b6056903b205e4102056c0ad23ce164c8e540ada05e529201dc043007647aa051d72f144d008e1038022812b40dc533902a8047082401140619b462412011c061215e028c04a81a3036201842bb802301ca02b40fa810b253a0d5caac94eb1c5e086c392823d067902b601180a3012a3b3467883770aee18ac0d8851f035e068c3eb8171280e03bc056814b020a1ec438f872502d21b7a082cbd123525c32056c7d713c202b4256875e81df050c14589e081cb008c05180951d9a130c2bb81af06ee068c0d880610b76047c0e981cb01de501c4f596a52c92103c07287d7095a27841148105078a11dc5fe866b17e904161e2850118e2041423b8c0d0c1a3022082c3c508ee4684838918907e62faa072d2d9144e410479791cf23e247748af847709da0a4c0ac80e481df3b3426183770a02436c638998523e5008e05180950aee06bc1bb8cf1034606c43de940723521b3442d80ad06960c0c01181d30bfa4512011d0db0045028e04a8ecd06ee068c0d88061215e03bc0e781d30146130c678837b13d641fc87f87b1081e09ec6b1915281df01840d88095215e06bc1bb81a3216a17f40a040a38f7a1cca04ac095101202543de87b1049217640b88137035e068c0d880610aee501c07781cf03a604141ef827313b20f1405183c508ee403447541058aee501c09881370ae615e4082811705ee26ac28f8832822f045c539921531621b6c4654105a80e041414a8a7306523d7c4f6934702710416a0382a10a460414315851f04ae27b2082d82704ce20bcb1d876681df15dc04a94070f7a09242ec81370ae615e42b081af034606c403085fb01de0414c1394e90e2a4a9417d826713564984296410580c206c40d181af0ac215e42b981370bb2092404a80ef0aee501c3de87b1020a45bc2b981a30bf615dca0381370af206bc0928295027248544f683c503960a3a09cc295247236e43ec87f113d90496a03852c820b041417b89ab081e1b74b54907e820b17ec14a8117242a04248388f2f229218cc082915e822f555491c40ef8bf615dca0387bd0f6205c41ef827313b21cec394850102b6059c97f8117089e028c0b0937d113e464c8cd905d11763c4a051c2f325aa2ff204ac1370ae615e40d781a30362018404a80a30bf64512051c061036206bc2bc8137012a463438c862a812b17643ce8493100211b42b44061836215dc0d780a3025604e41b5813706ee3b3467884a9098627ac1fd806108c253a4bbb4061866a071c0e881d5039a10cc1a58303062e054c2f197050d0246a4077821302ba025409293ff1ab221dc420883f107a2294430816d02b201840c288450526413a0b6d0372dba40aa092cedb024a3bdc7938f190b263e72092d28b01be14444209049114a3b840308ede812b140404a8ec91d863b4475f8ecb0b26049204ace591e8e02546388f811f1502562c98f711f0e3e0c7b18159052602520aec3031cb24df40ae8f731d9e3d247b38f8d02b20a1404ac3a3012905769b893ff1dba3b8c7928f1f0a1a41220a9ca271e5e3e549be93fe827304ac05181c703aa15dc0a9986f280e22b409c8cf106865b440ad92ff02b90586596887f083a169c47c415dada20cc20adc9ab046d04e6051812b03aa054c0b8834b0492110409c89ab00561a0411b415382e206bc2bb89d9068e050c056814ba80e17641dc414389921b6c36685d9095904ae0ea972e81470754b9780a28213169c4d440a3821206bc0e381d103aa15dc0a085790ae604dc098812b0d9e1b4c3688e9b252e1c44053994705e21ccc4db87b10f7a569ca0382492472028a095c1710aee07540e381af0212050409881370ae615e451381d102861324b54966304921b6426e84d932a201b43d887bd04c6569c095888b0899050e399850126fa1ec4a0388c70e5e1b1c91c92628283289c1bb87330f7a08dc83891491e5e16b48af4109838e0754b8296d10d921b442cd8ecc820b0b343cc40e79136235a051c77f0ece4964150409dae7e573a03ac6f3026e529c03a876306ba02dc38e80a3037d023e3ec818b0cf207b2023c175131900ee31687a1008e04ec2c3815b011e07dcafe87c70f7e1e044c8920d098200ec29f809d14063f8cc499574813b1bcc09f87c71d6e63fc07393cb1ed200b41c6403ba38203cc07f8e1700760e74094809d1fc5039e8a680e70fda3f8a047c04702761e842c387c70f7e1d543c089910b661df490690ad03a607240ea808f0077056c02491f523823e5c839914d097a00ec06e810905225072047c17702b604ec06c9431095213041ce83cf234a050c948885510b22174430890d0b86023c8fa91c11f2e43a414681c4811f3f648368f8b0362023c4489180808f1f1c02390ad23d605940829045029e051c6d796df28623ebc874911f229a47d413f80390096039c25e9326820b1e843314047a08a052c0a3814f039e070c0e681cb008e161c8f591f320e646947cb91e10c5e4144420845312123f8c0b0948282031ccca1887c6808f1e842c380fd05a2011c09c87bf0ea61df42d7963323d641cc7f181052382) (q (ReplayFast.packedGroup 6 0x2c546588561113a4c141a6841501862f8c56f8adb19c21dcc9ae87e127ae4fa44b489670e82152c2a49575110e225c1d5837504aa08ac98c9969066a022c04882d281872ed43aa809d014b0f446cb409d869a27fa044c18b2f161d740344013802631bc6488c9b27ae1c6c31494588027004c034c8092e59004e65886fd002501960c584410459017e3ae875508821c5415d98bb1aee1bbc976933711a2652419940378dd61722008c72b098a679a005d1650c99002610483d102f2002400580fd099200540288a6f04fe0a743de87bb0f6a0b0c096801100460ddc2b08eb7215e119c9e688ad14f24c6401b806500d210540d3840708be08b450983f10826160c1a6846500be515c044862b229d022643f892d1575017e801805f2012409c8008ffd1db2408c3458af7161e2bbc1848b3f167219cc338865880bf3b4c02f8fa51f723ef47da8ed51f963f3c34582cb011612c45988af7027a05ca02fc1032aea0554ac08847109a217c41c805f2266434c7878e2920b1017e4938593013a017c044913921e21a2c352409da0be35a40c1808b1e29022676380e303a63c4a034d79514f227b44d584a322e63f0c80b8f0722520ce470f916880cb0ddc2b080230366069477a845f081e27b44d58fc3202e459c9e491690206055409340378f7a002c00a93cd01fa05e42648051053a55b40d998b8802300243de97310016010c26480fd058604b40bc80510f6a1eec14e8a6f002a3adc9e6809d0022155cbca924c8023059c1b6400b8f7a002c2e780d90e65002e0bc80090f7a1ccc07d85a5006e1b0c17680890dea1eec14f8d8513d6176475b80110f6a002c0fb806518e230e43af83e50cf20d4c5f88c7d18de10dc8cb9029291e164c3c288e90a0501960bc80090f7a1ccc07d85a5006e1b0c17680890dea1eec26398bb053e36144f585d923521b3475b87b50016008c0fb806501861d7c1f280dd014a46341148785013e67f40348c4481bb06cc86d40c391e632fc49a896711ea329c64d941f19710196005849702f200243de873301f6169401b86c305da022437a87bb098e62ec14f8d8513d646a43668eb700221ed401180650452030c1f28919014a06cc16a40a5853e03ec2d28e9724ce02943b480d327ba0072061c9ab080e462c8ba867512150226bc894dd2861019614f806504a626ac20390cc80cb0f9448c82d52e96435202dc9cb0a2900de3de800b064e00243de873301f616943959747268e1c540bc829f1b0a27ac2ec84c723523adc00887b50f76002c01181f7031a118c01b8415036610ac86d99310bfa0fbc6388c3918de31d43b48603039e0f3ca45825509060cbc19689cb14b900de2f1918d088e0dac71782851d4e19e47e8902920c25de40aa808d010e41ea008c7bd0e661bcc07d810f0b49002e8578009840e00243de918d0086008c0e681b303a205e40ea81a700160a7c14e8cf1229a1584b6880a31f32411c7f293d91e6a022406e90fa801701446c284c9098e0c449aa40098f7a00243c0836b082a074410381d5039a071c008812b006e008c09680830992131c26183e5089a030c74b83031faa434402d8cf719121f4c0058283229a0d0451f87848017002c7ed8fab1e72037c824400b9bd205540058593109a47247c481c5235d016e8908f99208e3f948fb87ab23c64754143815500c900de004820703aa073436b4011afa65dd498d98af279900263de8009002203ec8a640118f7a00240bc801128624532008c1cd03aa1ef420a81d1073a0ed49858449088e0b0c02d84c909860424868912123ee00448ea4009840e0cd40e8817903aa07343da80370046058422380f5073a11241da81091fca3e64823912102aa002207ac66f2dbe03d20b0c335082a0dbc21f8443301619bcb6f81611fca411c89090eb059221e201bc1d5039a05e43da87bb082a07442c385cb00b628a453782c3053a03d43ec84433016296c80d803681eb10544d5973f0ffe46ca01bc0d903a25d9c8a68fe523ee3e6401b81cd058619bc1b94037852200dc07e80f5039a478c79a904709760224166815502e50dce7f2904721d60dcc6f4436d93560db40e8991508990db698c89ed22dd0cf63c086630f82132409641df853a077a19cc04b009244045f2901686535f9cbf143178f9a18342dc8e6c8347068c41b43078f3621c2109c2a90425093e928824e860b20543d181f485f712f425a8dc285e71df408b42db833648d2167c70b2bfd0b1e045852e85430d249b3420f826e083c2eb81c1295202d414042938dea24e409b878113b2566c2408281051e02ec8eb82432fe90a3e10481c081871e7c06187be850b38bc4f6420d8e221bd43cf8815003e295410687c0850304dc2a885530ade01aa042c7d91206172c1688085016e243a13dc9d71755098e87b89c6849f33c41a5423da73e5154a3b423985620f32118c5432a91089632f876f0ca10876309877684371dc418d856a842710dcd0192ae81031ce4a5a4079810201e42e88764840725b4a9341fb8d8a3bd4a7441f58efa0a2475b940708ce4fac26389a50f82116ca38838a83971e7c3e041c98d6e25cc20c8743266a48820e1c6090c1a18d20cac2ad08721c343fb4185a5ba207c730417788321dcc1a886ac82e3530439f81b882db4c7c47c415d8eaa1efa01ac03511d50566211820282a7) (ReplayFast.packedGroup 6 0x18343098c09028a301a006c2b10dea0d0417c824328fa120415087a11452003413c991d322a07a40f18abc801b1e0424d88ad025a0032149c9b1144908ae2158781041204dc149867d045637aa1bbc3050ced0dd65d190f912090dc63c082412e010db64ec909086534b34c8e43259b2e18aa191c71310121e743ff428b851641fa15bc75d0ec6010c33c400d8f8a0c8c006405d805e01720edc1db0cad0ace36d82b705660e92164c55b00610ae626d8701018d09b6108801f042a192c1a38732844f1c4462341458c3a014e104805281a35b54ae34053b14e014c0a28681004e034408d9938828b1a0415c80530fae66040c697f303de07b43a987690eb60c94113814504da273c6ce426daef20e3c1644145831a06e40dd82ef0651014e3eb80530c3e0634bf987530ed21d6c40a86570caa132433c84450d1e09b43f8405380a6034640a865680a7187c02980270056192408d97f301a20edc5e840538c3e1954013811b01a207642fe86dd0bf61da4b1196d10c3e00ac1db880b004e014c1e08145044e0db494e838f0cd217ca1b6c1b903760bbc5164053889a042c34080270e12065cc40805286a7302460f94c91849094e20c8252868b0d04c804339af665ae42ff43359c2e0b64197925f0e650cce4a38bfc865f22b4b0b87330dea61ba196c8ef0b8e13e44ac8904863f06e45bf97ca84cb0994028430d836e378402a4309a34207bc10483092512406c38987a686130c2444a830d204a16342c9919f05e24652186c30914d2327c640860719390c268128a270d6620842c68593233e5b548ca430793a61c9c583430393de10ba176c407135645c216ad121234e0c347cc42d3831e1904bd187330ba6175c4ec423fab6a259c47a856282a702fc2398131030e06fa05cc0bf0e0202e4914847f026208fc0a9404b8096012480342cd884600fa165cbe91896310461d8c3d0f2a518a164c209031a1874bf3937b03d90afe2b0819c85771254377805132fa0a6c39742918f460954c2483bb1e960eca143cf092c5e4c62142ccb1188239545fc4283882a1c620c9d48116da210c0c5828306b25dd498d8423308e5c7437b8aeb0d961b4c15f82c1007e67e42198b5316c21bac45681930f2a14d46c684670c8a52b41d68d990ee220d403d8b5e8507210ca408b490ee60a0c21983a712e6207ca67941315d61aac5ad4283a9022db4421934715d61074913896124160e9c1418b61142e201435a944116b90a0ea408b6d25a22d72071cfff0cb65e34209816f01c50a06366931a834f104c20581a7141904661b2811884ff291c795427b956e0e52137c5cb123500ce30e803280ff1df403f42698c1612320b0c7d502c1034610480d084a7111c13d422b88560a02107c42b041d0456264811484033a043234013af22004a0f8c0f7107507162a8858a834b137c23141838eaa234a0b9c4331ac505c657e8496808b1d8402241618de608020aac61515e904f63e6874a820b1be4120810482570d5418341278b965722091c17d04ad043e71798830ebd041e2de951f020e4c04b6c890101d25782084c6b10f9622344a889610101040e0c6885281fb16f430685430f26086c3b886b11202165c08189df28d248ec07492d109ae5b6207ad93b12c102e6914823f01724e0a068c61d01a1038e1b3815081bf1a641c840dd92aa1ff2068c18d03e1030e3c988bc815b042c0db40a582ea361200dccb1003634742e6849c813b190408d81f08123220465840898eaa1d744e784e880cb3f2481088cd1bd1017e5ee87de802701940c5978b0eba65c43ec97d30ed21d54c128123088267dc02f9239215e022440a8091144e18ac00987bd0cf207bc0d890e523423f7c8af904106e23be2009c18b088267dc18f8091215e022440a80650c56380c069803101a265c40919551002623bc3ec82bb2f161d743aa809d2632364413489eb04de4d243e2897f02e1027638a87d906862a043e2845d14f202b2048c0890882062cbc587690eba1d54cfb98250e2a0aec18f87d90086024404e80d30062348422e8d910dbe1c9498c409db04a010c0c5978b0fb20aec220812333ee65c4be9805f01121d543ae876901220cdc781871526a20ccc1a283430e4a20a44f187c5040a05c2048c7151c9e27ac6c8833281131104009818b2f161d74cb887d92fa61da43aa812333ee017c91c8369120e0e64485406989f266543a340138112004c032982532e25f4c091818b2f161104cfb805f0ed20d343aa841500d232ac3b78bdd17f2320c3ca887280d32f74333841500d20244a208ba481231dbc20a809118da2c1445489ff014a3202048c7951bcd01a63b7841515ee2fc45c786fd33f601a45fa4089802601943f9901b0a0a5132034c37912cd004ecb898252fa6048c0c5978b088267dc02f80650eba1c54009860325f632c44248ca7162a01a40618be280d365c4009871503165e2c3ae860325f60194658844133ee5f4c091834d304a017c4248ca7162a01a44b388970eaa029420a830f1a1a181c2828d4a8027004c4b08069b2e26094be9812303165e2c22099f700be2f7420a87e480274c14091818b2f1601943ae801300d232c49ef8c7c80274c14032982532e25f4c091818b2f161104cfb805f0eba1d5420a82bb07e2004c0448ca7014a024457b8b99013a30c2048cca717ba))))) (q (q (q (ReplayFast.packedGroup 6 0xbec0f682f910650bee0c793db02a20be63df82878b960a1a166c5dd003d0b1e33f9406858318b40dc8a0d129206f215fc5450c12286212cc25913f50a1e0c58427031e5dd4bd181ba850b064c5ac428196b20a945804259826228ba122c75d0ed226042ff423fa0de428c79482c71fb5067e4d1819e8457665427c4217842e285c02d420f828a1d1a100ccbf13ca312c1008b6d26da3232100c5e30e2a0d0405895ce83d3178c3c18c4b14962ed458a8cbf01220afc91340b19012072440a809318962ed41a889e503c625ac411896124964c144b3889712d223640f48cbf01220d0438a88c70a3a406c2b086e3058a52f46da863d05f60594058805d1c16605c2e18d9f2d0902c61588341058a1c5427280bf30c61ae405893fd06523cba0f4c2b106821c54a0384670efa191423282290a3a27e4b9983d100ba618c279832520363aba0f1d487197e078ca6389e5296e2ed20f1c8f32a4e2c52049c609012625cc96581e3103e06148fc805d290e61ac04f941126d5024e30488151b9e4cb40f48c47086e2ffc049825328823222049c3e5012611846518b11083608720f4cdcf257208040f492b9086e083c5fb9611043a1dbc20d8bfd298e2bda107c437257200349f7868d15ed08066e781e904a651049f741e997d21e54bab8c3a83c725cc965818500ba1054c3189aa8393202440a81918e8e32c400981911882094c5d58351050a4ae465681c920364cb20e4c7470ee625d44b98897103e489ca789413126a2c2c648805d130a32aa0c8cca90e8e31040e4986b19d62c2c0c88973103e544c49a8c91282232aa0c8ccb103222b3cc918c82832332c495c83e5195a024c0c841c999523104658805d039232aca638b0b137e320a0e4cc4119621dbc1858c828323169c996412b858a0dac95c881507a2001c1f383e9032207240a388fb0b8e1d1c4ba89730cc21e449119791135604ac1a895dd2bca28ec219890b052e501c233847d0e760a1a0e4d2b9083a0724bc8812a8393489c4b0920b12ce225c20e82c506a227e4187822908ce32ec65995db0859051e47c85c72bb61d1a095cc47188214549008c42824b23bca0d8746824723bc2de8296820f133c268843080c31544b6a405d80ba2412006c42b00190176636805d332631cc083879d290224f4404972d1872018463b936d16b5041e02e8107130e31c2083c05d02461dbc083412380ba664c639854730b230e43e5893d215e109463b844b17e2197c3718b5b18da2804095405d80ba31f2083c93d18ed0176091810703c625cc40f805d120a1c241ba94b72a4e2bca091c1070d820172083c7f300ba072421f818b00262414083842306b24c6cbba95a7058267e451b88ad11c21bac63992e118d9041e02e81c9087e004c0f18973103e07a4cb28769069a109c15a82a102464b742198905290e08046398107041e31dc12c8495024a501c122848525260924028814713050806100890483d30dd40f4421b859a0a02091c21b0ae2048a10dcc750c1e31b20f1c05d039210fc2198013032608fc97b81e318e2141454341c980ba062c00987f30456086c44f8603142e4c4c0e4422b8456041c02e8013310e064a083c05d0f2a1e4c0838bf08457241402e818b298225cc40f820100ba4854a60822a847f017400994f5032508ae482837528422c0a10dc90500ba062c90a94c106ea004c0c9870d0fe6227c5d18cd7142e1dcccf88c70841f31bc639988f18d908063b98ba2820f285c638405d820e0174091c50518e1017602e8c6f020e0514100405d820e05143c9812300ba30e44828c7316b6184c6df89732446263c3108f31160610ac10783e10be608aa100c905311631ca0e4cc710c2631ca091c123020e0514639412398da134c385805d020e255ca238c70820f048c219805d073a24140e48c6f04020dac1ab83e5258631c43c9854318ea16f44ef860d0212041c10d4201839201846378c39024610e402e8905174631d45ad8351021231c410b896503d104263b887930a86183408441c980ba048c2198141039201840f4c90518e6510463641c9828224141ab83e5294e4b0c6398415043a31c2091c05d024631c410081c907ca07a42e580ee83d32414637835707ca509c3be940701de11946cb85bb2a02047c66b823e8393241461c81e9039108060f4812318e2017448282010a2631d463b86bd18e508064828c39039307245d141e98c06048c638805d1872241463a86090c1e053c10081e91996085c6638b6f0a2626ec5db41e9920a5fc46fd4123824607a43068cc883d330e4482805d0f261fe44b9833b0b0e07a42308b0283d3241461c81c9176e048e4828c390e16017403186170392640c4b9881f0b0e0be46f88b0300ba241461c81c908c207a41298bb90246486217ccbbb08c22c6213cc77f0a9e1f5c3cf8139022d07a64828c6f00c253c202ecbf11872241402e8e55174501765f8805d0842017461c843706aa1e543c089050f9a31bc3b8850518e21fac2a18b03041a531c40d8c79129e1c144b987fd0c06184c0298c7280bb30e413c843706aa1e54482805d18de1dc44e48c732a92150c0818c7080bb241402e81e91e39017609b84370f2a241463a8b03298e017463b876f0dc61964a568c730c061a0213cc42b160630e45f88437120a105437582a912de07a63858c6c83c7) (ReplayFast.packedGroup 6 0x11c02287d102f2070405f815a80db18b402384db008a1f440bc818d0375011e02390ae803b2734678801d24fa0d6c036804502f2070405f80b701bd011667885e11156131ccf7401d99e21bcc09985770bc222acbda925709fe46a423898f3008a1b643d8801c81e714cc4e840e3a8aa426c2998500813b02fc99140578e2620243ce972f00ae011c3c0844b0646079c0f080f3013a04dc2ec80e300ba06e44e2995081c720243ce8781013a176409b832301c6200c28e873281c720243ce84e507ba1e042ec81370b760dacb9786030c6e248496e80e30372590c39940e389ce271411f8fdb2072506c6f4409d90120f74389809d09ca031204ec8090f3a0c8ca40805d013a10ac07140f39012011c3ce866281db33ac3a34047ae5e1e7440483dd0e26664c419832303c203b4ca8931d01fe14cc02387c7140625ea023d951002a4e1c678804712f503b61ee83230896015c3ce880908921c4c076877f270e4f043df8e1705b2169439940ed818a1f1c16c95fc818b662c67892510e661cac37a834a80af5cbc301893d101211241ee8713332610cca40844b03ce078406289a901e60174076813d0dc21bd402b8c5918c2149c5ac8bed18a20a043cd81fe827b27acb0b84c133cd03ce03980ed98862d94642870f195223e464f8bad02ee32d2062d48107ba310c3c0832310125204b97879d127a0f7438999930faa031402e86f300e635f404e80ed026e07143a681b910a202f408e850f0cc604b41cb823b049103b6215880933261c4c1ee893d0f3a5cbc062805d01c72e14379879d127a20241ee80770372198c08a824f28fe431c0b0409d8de61e74404871326620272062c60300ae1bd421581bd0176027619e872a80af13943c2809d018a015c65940c58e7a0d541a985f480af23e43b7805729922cba04ec4e519f21a5c69e8c251706133c3878cdb0b51023e3a3946117550226004848e805b2adc3a3402ba6fa0172010d48100410096a408815004900860c5801300b21f6418180210f7a1ed40bd87bb0012086c012802d1066027433c8e3b1b5e023ca1881ef0bc21cccb3598ff05b2212c379840314c100860c5801300b21f6401097cf011220543d887b70e4a1ca438f8833049e21ec2ec89b9011e09cc10388ad05760cc2010c02b102a00844cc843f2f260d7c678925127761b2c369859b00a1008601588150b76004c0c9802105c232e464f8ca913d61c34378402180b2004c04e85bb00b20c0c0098035004223bc03484968043004c0c98021196242fc64640218dd6004c0c980590e1a1e5421d952b246200843b9851d20fe4c6c13d8155174900ae0098059004a00ac016809d96162bdca2b8b0516122c542a399b8811300944198059005a004c4098089115a038c06283308113004c02c8025049e17643bf802d031602743ae83670bde380a015c059004a00b410d818b0112501c6af873301da1d7429c802a81130164012802d011203cc02c8025005a58d44f5815081e7123c0128833031604f401581ed01e64c420a8c013004a0164016833080570dec012809d01c6031402c802d0026086c0ae816f2c6a01440a889eb0056381a0aec13d004a289c419809d01c6031402c80130436062c0f6966b01aa009c128914e827b0dec012809d01c6031402c802d00263b34004877f03960cc208cc31917ba258a062c059005a004c10d818b280e357c23384c71066031439980ed1dea504476682c081db15dc77a96630371038e02c8025005a004c04486ef2be20b82062d74f0d3e366401583c28113009402c8013043605b40c98089018a01cc02e409d80b2009401680130316104c36e83d3279a027436640c5997223e464f8bad17f632d46548bdf0c26151c09e409d802600940c987d9055e20cc51382d4811332e447c8c9f175a372c654402d80262664bc9824f27990096009821b031601641448209004a266421f9793344a1e8c1af99f70d9657c41e4929d003e027418f80e2804b08240c58059005a042c00f81b9051260bc012831f145a1cca016c2090436062c06289dd0a7a385c04486cd005902260dc80f70e6500b610486570baa0a2402e87d901125e8c7e0802d036a5f7486d40c584120a24009821b03160164076955101aa06e401280c5003d03b6104818b03d607b400f860308660164076841505120174009821b032624942ea82150c821ccc14d832f08ce006c3868e9f12ee25cc40f84fd128223bc4c5831927420a94be3843081db0824144821b0316351c0dd80c1004a0264208875d02ba03162ea97a280b3109c15a82a114920164282881504da0564009818b0cfa65940dd80d50eba042c0f682d302b90166c2b8a49084e0f549a399650ed20be40ea80591066079c14389831a8e1da43ae8755031e109c3ec80b502322f0c22e94070ed61f1406296c12e7d0166524996505f207549a3977503160ad421382a105f638ec18680ed03da48cc0c0829d00b10bee3ae8755268e0ad421386f505f60bf40769821050e023a17dc75d0eaa004c15a842705421bd43ec871f068e21ecc108a29011d0756213818b2b4e4d1cbba820503aa0dbc0e6872903a20d1c1de89d9251e2a0cc1084c3144e008c17f86431b422e4217cca4932ca4d1cbba842705f207541b783bd091d0be69a3818b0dea2924cb2875d2eea357cab080ed0eaa)) (q (ReplayFast.packedGroup 6 0x6ec9e6873311560a7495f99510e2a04440d1813f0232028cbdd81cd034d06ee37980d90a661cac8d4946d2e8d04660808073001a283410281a30f8e07dc39993cd32a2147445581110e2a0a7423392bf0146062c0c98411082a06cc8a780570231068e3aa875d0f7d028e02b81ee80ab015c08097e50de600343bf80a3141a081410387bf05a2230c3ae875b2b1e11bc51387c71c4606bc08581a303be11e406c80552ada212c47b93cd28ae1044226830881470404bf286f3001a172c2ed81150042028c0ea8539118623dc0dd41d580ae176c2e59311040e0224011897f0e66230c47b81f08203015c00681d52b2607ac9888205040e1ccc1688a2703ae230c080808904920084011834303e30d1c7a181ef889a27b41764101918652a408041eb83aa1dfc0f585d9098a04fc2bd41eb83aa564c006853f040e28342e580a323e5075602b81d5203647ca0f0c057064d075e5e88009027d07560c698a72b2217f43a9875b2352662c3df41bb80ae1f3a0ccc0571789060602b901a82ef138426d831f31fd01be037844682db015c646415f8e120162072c05716d9037e2a0944312ce3a74ae340c78e2a0d12055c0b902bd003602b80c70026310c06f8cb901ca2c3400692b9196a4bcc0bb8972801b015c0728b0d018e02ac0098c43195232e447c8bfb1caa2eb4a63800d1966449464f40e580ae031c0098c4301be32e447c98c500c5037e02b80ab195232e447c80c701be310ca0092b9196a039458686eb0552156464240e580ae05b465c80df280210cc0558ca911f2031c64280e525c60172072c057323a099c1c0986302be0394a1d862b12fe1a3a0b6c05701be500421980ab195223e4063871502fa06240c3816d0682539c80d81d72b8a2eb44d4881900ba286c0af416d81be310c58682a90f0a05f447c816d03020ffa0b6c057015632a406f8c432802031c65c92b9196a1984382817d11f22c3437582a90e9212442698c8481bf004c06340ab80ae02ac5d68cb911f2031c0098c4301be39545fd40df81562eb4063801318860d440c687a500ba26a447c81412572324c6b78cb50fd260f464f40ab80ae1f5c65c88f9018e608c621818d0f4a214c02e86e901be50040a08a3503760f9495c8c930ab62c343c280d1196a3214154859d0155037e02b88f9018e06343d2805d0dd232e406f81412572324c5728cb481bf015c0c68853018e608c6218bfb06aa05b4649814b0556037a0b6c057197206344298c9f0f2623e43b88230818f05b4c5380570332031c1704199833206840b6419980ae23e465c8b651886075402b8b6518860ab465c80c7196a1e44330870d11f205b4642819913522eb44c7894d1166180c4e197e500b9066602b816d018e06340dd885305c1031e02b816d031a2d9465c88f90e2206648d58c43055a078437a82b9027a017464280070dd255a420a8447139a1a7406341e180ae06646218b65197223e40eacf31161906660b68709161a0754659865f00ae23e43758b65054a05b40c68cb90e1a1f2c0f0896912c224ac90584cd03324b4c3c98c9e83c323e40b692270d822eb20eac79f115a0754233971d2bb107563be8d76838f03a43e041bb8a2611820b6c05702da0fc48d58ca916ca015c65c88f91e622c340bb8973337a32120bbc8f9103e1adc5d694c7290e32ca0b6c177050a015c3d088f91972310c38680590d46285c586816d175a2fec37587730f2a67620bbc1770376310c02c8b0c82ef05dc02b83f1235623e464f8ca916ca1e4c2a386130e1a1ff44ba897325ba488c9ef898f00ba2eb40e387850b621184659822517f5071e40f9223055a23e49de83f917f61cf423089f7161906ee02b8177058a0a1438688f918861bac0c581bb082a05b4b8e95a706b267e445682e0837705dc6548c9f0c261e4c47c81bb2e322eb20ddc1773116324c0c7c0210316266a0c0d33b040505ee09b8e4482ef015c65c416188ce1f6cccf415daa0e4a8c9eb415b90de04720a8c78902a10556098813504ca00c20a8d8bb28aa5c3a02bc809128a015a094cc7f19222e9c583870716bd043e0ac81c70ded03fe61e8a1f1889003e3b89963122623d42a385bd0ace102448b896b122a238c26999830e6a53c4a4392451ace1aa420c8519344e1494b6c8869001e231207bc6e9179652b2074c7bd0095037e3c28bfb193e310c5868c85042632e2043c8f904d223ba036c0f72f8a1c5415584452aa23ae2025c04b0e66015c14f91a901be501c75b87bb0f6a01b40bd800933de017486d80f7138a5d2c5118d85010e239c1f28a7923c247d48e090ad21d2411496c80e91a55021e14f81bb063e2dfc0f88087064e178c08783ef14f20dac85690731fc63e8c83d404b81be3adc3dd87b502f6002426480150bc2453431685f307ce0fac14c829d23ea47048568a79139e012a036c17b0012037c03684c9002a17848a6862d0be60f9c1f58299053a47d48e090ad216e04a4025c04b1f6e12dc7d1984480db037c036805780ae42ba06fc7b502f6131c2f0828903ea6172036c733053e46a43dd87b502f667bc02e90db01ee4bac05a90f7035a06a45118d85008e463419381a51382111a00ec62d008e00743de811528fd011e28f8020803b18b400e804700da037c07f89ab017e4aa4beb831107be366a07fc62d046d037e316801d00da) (q (ReplayFast.packedGroup 6 0x2463d0871500ca267403c8090801305dc0048126802300340dd8da5122e1d42004c011038e00240dd800d0e8e23bc1b48609142e085c28a85c709f20d44330879105a238c414b41c780f6004c13241778022161c0f0413f824a0172004c12700120564717807a824f00340dd80110e8e369448b81e109f26154168829680131e0400881e10f421efc00487c08247004c0dd88ef1316507c5278300821f04fc0258bd081bb1e8c3be81c70fb9021e05f99890ab6142a039d9871c4e1b2436880730f8e1764cf340739c4e1b44364818d0282661c04395c9001201ca043ce3b33cd01ce09b81768023037414b807300ba00441b481bb001613e42cf85c70f22040c04340dd80e600441b487d703760034093854f11de28d4360807b09f209e419688e5320501cecc3818d052e00441b486c10a2a06ec00695b70f4a588c47781231086180c2cf87931b7e13e446085c680230984162836b0ebe00440d088ea8023065c13082c506d60034039805d01ba242c377877d280e043c4f8822d2cee1b44008422d873a07ca039c34f073a065c0dd95b90f4a4ca403988ef04ca0a5c18b85c681bb0984006805d01ba24a446e822d052e2f6427c422d832e0b44b3b86c9056503761a781bb0f2a065c130836b001a12fc14b82d10efe0a0c2a7823f111208b4009843301b909861b581bb001a241c37a800b09f2189438588ef002e25dc47182a10566661c3558297088e145402d826085670034137832c85431bd40068715117204f4196426f8e2204f212cc42b05660a82128d56709f10906385870519f9089612f81b5186d087e65d93bf192902c602c8815001a1824058821f265a25cc40f8185290e094c622421f99762ec4623941716d108660dd81d7022a28440804207a9360402087ceb70efa119c37787a105a20b1c3e0821f06fe5abc1254071915604cc0dc40658e2a1bcc0388064809f1e84087804e83f3662426d86f307ed075637981d506ae0f949b98e09029e141433b825f07c627343f3940701de11ec1208a2500a222dc4bf89eb0312033410381ec83ab0d5c1f29373056610ac15092771452246a00ccbc916f2006462b41d38c5a18fc0fb8000834b489c58f40c38f2a030a075c5e312a6151407540db902e3a8a06cc0bf085604dcbe0815301e603ec1a380d901b61a4403a9722825f1bd4097842b031a069400081af150a1a0440781d30bfe5c4416441a5825e04cc0ea842b004615dc2f080e9037a130c56380b5034a00c20eac781026e153c6f589390b06575c713417b8ff653d42db405f9796017a06bc6e9140e1e4ca568c4119d61dbc57d80b3a98e32aa03dc91904a2075200ac3e907ce1dfc37988ab31e601ec00387bd04b20054059805108f2132c84f897081671bccc79933f111618b405e8eb319b21ebc07d81eb000501ee37988c30e5602f4ac640678462019c0a08603043209b2033c05b0462050415a84e50f461dfcb79892100ce172c0a785b504de1e8c0a785cb219e161c1ce877f280e03bc23e9293058622b43888d7701ae0d241d886450f5e147431e81f91ba5019e316823102820ad4219806712360f941ab84612b8a04dc0bd83970bb2176c0a486ef06e236341cd807b12fe02ca033c05b281a019ca078e0b0ee6275a033c225187e075c4d7806716c10ad6441829484b31dfc12c42ad855a0a52157c23101262462156c16d037642fc0d141f3852e13e42e381f3010d015e02b8ea8842f015c10b420180ae08020f1c05703c5064602b8190854f015c192429f80ae0c0a14dc057060d0a6602b82ca80b7015c02d401b80ae006a048c05701210a5602b8cb0850f015c479428180ae203213dc0570e9d09ce02b88da84e3015c235426d80ae169a0f9c05703e505ce02b817282e3015c0b8423780ae08da134c05713a5099e02b86b484cb015c4de425180ae186211fc057147d000602b80008477015c6a9423180ae27b2112c0571699084e02b8a26840f015c6d4420380ae5dda0ffc057124907d602b8cc283e3015c60141ef80ae11320f5c0570c55077e02b8c4a83af015c65341d580ae12820ddc057092d06a602b8bc6834f015c5da41a380ae2c5208cc0571a19045602b8cbe8203015c64d408980ae33ba032c6f311ed0156a798357186e4ff41e5401584e222b2005c119001617440d3400b8202046408a8055054e30540058733279a654429c833d260e1c543af818b109e0224208400b823200340058009002a4c42005c1010232045439d86f313b257c4005925d00aa17842c38c15054e5f943e0848f0f021df49d680650ebe062c8f6840d0bd6073486096a7035e46340c0837280cb015c427818b089a27b44d5916e8017040408c811500aa00340d193110a720b0c032848f0016178491693728017015c3d1800d03464c440328721133a040408c81150a720b0c2478e2f073a5f940b781750ba20f2c51392910015069e02b81012fca4512032c05702025f9437993cb00ca15b48a2406580ae040408c8115001a068c988853905860154bf286f30bc2305445588f71c5e123c9e68587029e285c4278d9b26e64c1c0d4901b052a26ac03241a38202046408a8055040a081c04480091d9a4dcc0a78a171c5e48b48609951290a1d7a08cc101001a283410387c703761ccc29982c300ae0404bf2901b0202003450682050f8e) (ReplayFast.packedGroup 6 0x297c006408d8ac201c4001c91b011a000c00284610eb6001c053927f0c2255140e681d92ff9029e9288005011a000c230839d0eb6037400596b90ed201740038e152f0a2854011834b0bc21a142648877021a29aa046c003000a11841ce875b01ba002cb5c855b0ed201741b580070d0202340cd8457018a404c70a94eb142a06c448d92510bc2029486284a90992262443b816307b6229c05387251416093a053d07f1dca029c99281e525b103766788efc818b093467895c680070014230875b0ed2002c00387d7103a089493f95450796073400181e70d01000e3ad8769001a009c060925127ee000a005c005000e1f5c37984db0d8201dc06287a3146a156c285808d015e08941d7800a818b662437980770d82001400387690eb6156c285808d075e07bc057800f021606340d78e50815f5ec4ae340718ac20014003940708ce0dc41238063010e0174a1d847505b6066c2ae95c7020a13ec7668070810f501c232856100121394b7589eb010e23bc65180890ee24d343018433262a09ca043c009001a18340434091a80e022e2ad97dd2b8d022647786d51945021e0048c21001a15842de81f30ee20c6ca4840798f2e14a444d831480e7156c2ae9471033613ec0dc4063800a119c1238371280e1bbc00387d70f4628d4077855b0aba131cbee808d03363b3427d807131e5015e3c083e51236365c2dd97ff29e50136c54818d0285012ea4b871d0571003e37987d7000e136c1cb9207001726d416f400982da002c0dd800d001201740079987052a078c4b0930512d2504408a876f0dc6197c0ef8a010e6a36ac07281d70a82172ca54804a801f002402e800b03760034080816d001e634414a80f503c5003e0b681bb02021dc4006800900ba002c0ef87cb03ae08fc2de800f052a06340fc89eb03ea09ec54485e520d20fd4c3e88fe8013002c0dd8009052a078c2688961260a01340808181241d0136004829509a200340dd800b03c62584982893b03ae172c2a6896911b21ba40ef818102da4f5cb92874508ca635ca0394bb01ca012e10081e8801306ec374800b03be001400680090296629c0a08279034e05b40eb81f5287e5702004c1bb001a0404a21896911b205b46d6994b08ca0022005c00d00160a54025805d00ae25a4026816c80af012c02e800b052a06ec002941328861dcc080814b034d013626781bb0dd2004c0c987cb11b25c942329407022a674c38481a28097002c14a81bb0f9600340fc98d10d82661c0d0816d13d6075c0d3810100ae07c40fa834f06c5002e0c58013032600342f1805900161bdc13682ac8017004c0c985e300b2068c15281bb0dd600340d3841d244e25a446a816c8013501c08a4005809a086c00487c7001600143128073009a167c0c680630bfe47f427086d10d92091402587d70e5a1cac03c841f04c604bc5bf4079a3d6063483985e31e6605fc04581cf208a3f5cd0940638c4a043a025c10f24690026026878100160014312818d00e6021c004805d09b648d43d280450eb6081409993db1ca206e2004c04d00160014312807309ca662c00494c728ba1ccc38a824e8013002c002862500e61394cc5808719e2012c2dd8063009a167c3018009001a01e420a8089158e086415584ab1bb608cc8868b5d0b56322203cc6e909ca36d4a83852112c201e4905821927de686a044c415013e0a1c1c88771184208cc08f831b2a423202043c06300160014039804d0b3e18940c686030012003421981ef00ca1c543d2805d3316517403c95072886027a03cc05d12c2482c680821880c738bc026c00b000a1894039804d00c61d7c03280dd00f2021c02e4079801600143128073009a018c3af806501ba111437a84470c06002400684e504de541c4b0920b086605ec10c4065855607ba031c04d0866002c002862500e6180c004800d087e01e402e80650dd2018ccb2875d1abe4dbc60d821880f3043ca4a40638026064c026843f0016001431280730c06002400684e500ca017ca038079005e5f7421a405f80be018c4b04065809a10fc00580050c4a01cc45683350f8e4944cc5832e809b00140c6804d082a01ba026c00513ce0132031d20b00c60194140407980160014312807308ce4d14678824a80cb0a9437487cb0476630408c81a90cba0222031d32d28d6328a026c75f0dea463400580050c4a01cc3018009001a018ccc4993100ba1b4426f86e9027a51ec253989523a6470402698ff055647d48d480c505d20b8c28e91eb1e6643a44b1816501c1018e00580050c4a01cc087404f982e19745ca4005800a0b440f0403baa0e382c4b08295188206545b140058012060401d805d000a081c14a4005807601740c08009000a09a4a4d81908077078475b800d01220014009806500f21d7c01d8238800b00240f0800b1d6e013c5b1828516be064c5ae8759288210cc118800504a5013e006800903c21e840c0804f00c64dbc09382b514da10e42a28c3b01fe02bc113899c824f4dbca7a8973103e1f8c3ef82530d5e310415f8c3c80c71c3400481e10302013c031800b0b3e38bca63823102f625cc40f9487043e32aa031c00d001206043af8e2f04620a6401a80630f2a37ba027c7a100b2285c02780351abe4dbc3ca843b17ba52b2048c18103c2002414a810102da22bc48b896b01220394156805903c5)))) (q (q (ReplayFast.packedGroup 6 0xf1a019c96124162f2c0198a7f1a262f24593819d18ad00ce006860d31b62cf200cc009003229b40614031802e1ba400684e5003a00140038009032e00c401c87a30d82620c1af803317964bfc0c984150e1a172464740338fae00ca01cc031032e005c374801d0012004c0c9839f007225cc40f87e50fbe020420a87372f7e4dbc63f86032eea133c9748b068073030c97b8c168063005c002800700121e346d989e70506180c00984332a0e673c0c9401791de005c00e800502960a5a00bc01d031a00c400b8009001a139400e807b018625dc471829704f20cb200bc009001a139400e801303261c3400b897711c600e438488eb120e0da414b834f0efe153c1418889065a242c01ec79f02a100e60cb803184ae0a5a00ec005000e0074024818d006200f402e803900960024044800c80970024006860d0f261dc43748109295a1ac41a68433120228c4b09403d800a012c0d0840680731584002800709ca00e404888ef0ee201dc6504039801a1394018818d000a00743d18561000e1f5c00480390dde501c233877d1bb20bcc4d8807f1dda013c2e2882d070616ec92897dd224e131c301889905ba00a460a80d52f2e1c0c0b781730ff625cc4bc881f1046510c90d8722807301f46504031801a08fc00280070ac200743d1818d00be501c018805d00e611a4037800d073a1f5c00487cd01061e4c2de8543283e22fc349803d11e223d41a6828d007223f449180710b2a4c0431d81d320c612c40ab4083800a001c2b0801d0f46063402f940700620174039807d88d200344778dad190101ce0068009031a001402f9407000e158400e87a30062017402492ff12163284527810918a60d445e0406f800a001c2b0801d0f46063402f9407006201740248009001a01bcbdf844700fa01cc307860d19e501f6004877500ee11a448f917680ef11a406f406f800a001c2b0801d0f46063402f940700620174024860300de45d423480738ab60014003800901a2242c4f594f112c2482c9968cba80631f5c00286f309b648d4b1189b500ee1da42ad855d0dbe00c411093f680bf0634002801d0f4601242b08007009e017c91a87a500961d4c3b4855b015e35dc2338a2527ed017e2b08005000e022c00285612dd627ac02e8007003a1e8c0c6804f0c0601243eb8009001a017c3aa836106be111c039846705e633c492889cf2fba131ca2d802912fe17840fd81b702de223c748827701aa0b942198f7702f614844b984f9103e53c2039d85d3041017eb7589eb000a001c02787d70c36376403e80832f66121c014802f27ee09dc22288992c2603040e781bc809f1f5c1ec86b32c46121c019c0911bb100760c68005000e1584027855b00e602bc00e977b00650076024805f088e00140038561009e156c03980af001a101c00e803380ba017c039804f0ab601242b08005000e002406880a513d6029c61080c4803b158426d96a72c4600747e381af0065017e00280070ac2013c2ad8073015e1da40cb9435010e01742af84330012004c0c9805f0dba1044068808d082a27ac610868880bf004c0c98005000e1584027855b00e602bc3b48197286a021c02e8049001a17f430180d1011a27ac02f4087832e1f5c26d96a733de032c2f64073809e1d6c3a980490ac2001400387d700120034a03846701220bcc26d943b003a33c44e78ecd082a01cc20b840709aa35dcc4087031842180c77f897512e6240440f94f1033e23ba027c04f3312021c02e40c5833203dc27c404f8012013ccc4805d014a029c27c944312c2482c64080c39e2e0032053c00d149e648c4bb897311b2207cca5944305d50296004800d00f61dc4a2186e912d225ac46c8823012a663cca0830b18b502569f78c3a80e31ec43db8766809f15840028007001200340cb949500ba013c1eb83653042180c6788013032609d438688ad1dfe25d44b988f5103e510c091404f802601c420a8197286a0034a4a805d0092158400481930e1a02343b886e9134e17245fe804f15ed0236004800d11de022652784f880e3525402e81970ac2002400697bf081a180c0098433032653d44ba897311ea240440f94430246030c477924f13d50126002800700e20124211931b14b200fc1454049801a08fc00287d7011a28d42b08071001601743c08007001201244f5879f115a26043b380dd0446045c1a682750b76494405288990722105404480c3014e01e2044c00d288608cc084896118223d94627404980921f5c0468a350ac201c4005805d0f0200243e68c21018a1dd4372846901c208a404a8767069a045c2dd88bf0a86022204ac05d0fae28d40068561000a001c3ae87b12ba60e5c86281b1036a06ac08585ff1cd609fc19c809523fa1a0c9f196f71325012600287d7011a28d4006856100e2002c02e8781000e002439498613316045cc10878f0f3e066406287750dca11a40c680e1045200e41cb95d3218a042c0d881b50a5617fc8df91b720ca40ac68f91fd0d0616f4024862281c3384c33d807b273a2752046c0e1011a01c42b0800b2d721d6c02e86dd02d217dca19819933760312070c08d00e21584005855b00ba001400399430c061b0406889eb01c203160068009018a16f41758c5b19e61dc418540e1811a01c42b0800b00ba0014003877508d2037c0f940c580122ff43ca8c87014f) (q (ReplayFast.packedGroup 6 0x39bc1768573077d00ee014800d0062003c004803d000626ac20381c303d600ea01bc031007a00a44d58407000e000c004800d001e070c0f58e6f006e00ee17889a322f900de4f592b900c204e2014c029000e00142ec85db0f7a16ec01e80370d8a176c2ec89d900721424b219353018e048422292910df6498201cc2b1282202ac05f80e311564afc04e9291133e64540c38131275100de4ec86f50062000c004800d001e070c002800703d600ac01c80bf01c6336401b89eb0a3a046c0f7827d01f2256a01bc0030012003400781c30062016c4aa87fb12f2208c00380e319b227ac0e2851d0a72256c0aa863f12be0ff40fb99528057000c004800d001e070c018805b12aa1fec4b992dd027d00a600385d90bb616ec01880030012003400781c30052062402480370076276405a81eb093e27ac49789d512f2208c02281d1019a02840dc85772d4e5aa40154045816a000c004800d001e070cb88992d216900ee01b800f0062001c2ed85d9009200f40018009001a070c20389ab009e0174025803b008a11140738320809f062405b98f5004606fa025c05d007601140474037801e00c400385db0bb201240018009001a003c0e18036809310cc02d873b057a034c9a8403d8062003c0038137007a10cc0e3805b2b8a246c2308e151c8a1c549db816f029217644d6839b0e76033a01ec03d000e04dc00780050efe000c004800d009210ac022805d2822012c3d887bd009e290402c805504d639140ec814908be073424c81b880b300140068003000e00240078031007a0124022805d00961ef43bf805902b6047415b81ef03120a9c1844059800e04dc002800d000600240078031007a0124215804500ba012c3de87b1009e29042ec9411082a36949a081c30efe0e5c9fe82a7115a380403c81c50e16134c02c851d1346145a02cc6f331e605ac46f404f8bb604dc455824906ba02f475992a6809704dca54958f332e571c77e812d022225fc05e825d0371012601e8007026e000c004800d001e0014022805d00ea1ef41f58001332e25fa022cda5122e049201ec003001e1d1a01dc6390c0a19b2018c00f0062004c42140318012003c4778793000601644838747001a070c003870d054a1fd44bb897325ba049402e94111216197c37389b309f1003e003800500060024006800f006201641368c9d03922d8c58587930e1a1fd44b9881f244e2eac09b842309ee100498d4031801a00c402e800f00060024002826d193a072400c80d7007500c60078007000600c467580d90067094c6204031800e0014a08800f000600240e48b6318824cbc655401983920ad2007c005000e1dfc0018009001a003c02e8031003a00cc11880150fde176c2ec8039043a006201cc41500ea26ac4ec8152806700cc001800d0012182401bc1eb234100ce001800d001200c400e8007001e0174a0886090efe10cc0f78da51b9e0e7400a89730fde207c2dd948719421e4c2f44031801a00240018007001e0174a08805917ba00c42198dcf12e6063c40f85990fbd00c6007805d000e000c01083a1282201645ee8009002626640b39847032610542cc8931043a2fda007c009001a1824a0692cb0fea1c34503932d001e00c40098b688063000c002800d0012281c00780210fb210cc304940d09ca001c3bf89eb0f3e22b401e87c5066e00c42be8541063900c60ae9217082a2a34b16806b10ae1662007c0070006003400e8066800f000c004800d000e0174007826d006651649658031281a485c996876d0ede325c64a879f136100ce006800304da003c003805d001200146488c9d03922d8ca2187932b8500c600686092935003e004800d000e01744778089052d001e0018009001a001c47782970e8e1e4ccea84f8800f003c0038003003b0024002800d01260722007c00700060024006800f14da016c3b882b52c220066cee8c3e801f000c10980070012003c0018009001a005c00c8c91190603f464e40198006003410980091b4a373ca2c891712e636ac8fc8c7e802f310461d87591879003e4aa87fb12e64b74005c0090ea21d1a003c013000607ac0108059000e0d64211891b007e4c6c83f80f1104e4af407d80bd031602b40f6400780060164003800b000600240078c8331163202007c771001a000c004870b001e3274585802d006d003ec4592e10dd62c22005c003001201a447740078006084c02c8129052d000e00487cd000a001c00e800300ba136ccc3800b07e21b040d0949531021aac4d082850a82156c0688603073e53d44f5897512e6262c40f800f002e2f245e68b92802f489c3b98af72a322ca2007c1a5177d002e002800300ba661c26d800733121da42ae8017008a05e40ba818d0f4a25ec0dc800b001e285477a8104802f001400395c68007002400b803100060064141950712c2482c0a0959304f2180c6808eff0e16025200cc00302960012001c031002e00740018033088e0064a834033800600c400b86e9003a00cc00cc96124160062019d4870fca340c04f40198012006404a92d1191d006600680c3324633a2001c7d7003228d40318002803300143d18031002e1ba400e80070fae111ca83896124160064222866500664d4c44c80d309be036a019c005003a005c3748031088e541c4b0920b00324ae43d18007001200cc23380ef19e2) (ReplayFast.packedGroup 6 0x13443748505015200343b8801b17ee2bdc3098015298e245419997ae8037000428285e3001601741aa8795086e513411a40198002002c02e84d1001a10842828be9187e30f43098015151624545ac88d905ce50642784013801600040a28001001a108400981010a0a0a7c0b84013800200342108505102a01743c081450436004c3a388ef01d613443c98613002a244c48b890112f2369c2e38a2b08664fe403d40138002003440a821b028a1084282829f002630fc61e93b11881004e000800d0842141400984d128b2179c37e8917191e25ac4bc8793126a36fc64a82e716bd004e000800d0842141440a8c9d1922487c7178bf880231bb43e688ef09f2241c4859903099e1c2c15480c8801b00043108007800e0dac009800d068200143af400d8002001c38a800b00ba004c00c8445257205140ff8011003600343b994cd12d22584959801d188232b4641824106a219843c889c331a620c41518b0b0a820cac15586c504aa192495b9396803b003400e92e300021414640401d8ee60074454400d800205143a384f932c6003200dc0010022001c38a800b00ba006422292b9028a245448b896b299a20543a3810709f2171c9e6800d0c2a146a008c001028a0042003c001028a001c008c00100320dac182801f0baa006a003c00700210036000850511dd001e000814500320dac3c9800d082a4c2c0038547003a016c128401d800205141b58019082a4c2c96d80078066001a006c001028a003400e82b50002051400c836b05120c1400f85d500ba16ec64887790a86008427e896712c223d49058567320633ea010c20f0001007610e822a801b00042c3800c803300042828815003e175408780190042014c0cb8641235217fa00cc0010006006400e8505003e175407485df059a20541b58407058a0aac4ec81ef046244d4849814d22b100760008505003e175407485df059a0dac442814513b20084203401980020824000801f06d617546cd8505008e177c166881500320aac4ec81ef2cd61ccc32081128033000400f881506d61414023875e802f082400040158a8e179a008c0110002141414488ef190201740a292e319390046000850503ad003e1a48214801b0514012400b85120002004c1450001001640a8000800718b4000c00100061e8435180090032002c00281c916c6003c000800302be2c2c3758bab005a1dcc4988a1717f1002e007800b0002000c0af8009001a18245038dcf00ba25cc412808523f206140be8b07083a1bdc5d3400f8016006400080030012003400981930f421a8c50b815f0fb21d1c1b4890711d6182435d8041052e242c3bf85cb12060d940b0400b8002000c0048019001a057c50b80130326099c21d86090069000e0018001132a002c00080030206005464887710022003c004818118822fe43f5952b16161b8c05940158002000c081800b001a004400486091b9e005c4b9833b103e47e4a43829a8023001400080030206003c004800d055e09c2007c0030f02000428983e5211a1fbc6cb85d10b9e003c00883e506ae0e4c3c087a1029e38249b982930ced002e00180010f42295c00540118002246c02181d4801f09641f08050801700240018001001a1d1c27c84d3001601ec15f8995052d002e27c87470002002448d85cb00160a5c489854525be23d402b400380020024002800f0032004421981c700b6085c0a385c712e64b74005877f0a9a172c8468291323a000a008c00d001200746d293410032003c3e480010022053c3d080290b96423486780150916017416784f8805300340048da5122e002a00ec019001e1d1a008c019001e1d1c0078011001e0004004877f0a9a172c846801d0f2a1e4401588ec803b000484685cb0a9a1dfc00e8029005722b4b6f81350afd00760048019001e1f243fc89751142000484683d1003a247409d83a911d500a600085cb0efe1e84117401d801e145200cd8a70001003e00098a7001e094c002801d00520d440158019011d00ae004800d0c1251042288b5c805300240068bab169218240c289731489003e0078001001200140068b9b0ee600a4620804d31a22fa402e8c3b0f2a1ba443e4029a5de0022007c009000a003422389ab1882182400780b1188e1e44996997b259630f4a08805c801f0024223801d16b21c340068c410c1226ac37a841500021e8438889eb0936122c61d92e325c2134c4ae805d0dc6238c05f8c450a2e119c3be80b90d361474093814f0e5e0db421982d707d24eec3ab8182800f111c3a34003920e04ac1b44001807a00c40018007005200ac0078001006e53a40fd897c801f00ac38a8029007a00c40038003080e003c09081b3036a06b417a400f800600ac01e8031080e1b140f580290012003400781c3000e1dfc177803b01a600e422c8eaf113100e60698341015600e40e881dd026a06e201dc6f526a6031c2229291047a4982015c031001e016c014803d0006002400681c3000e07ac4aa87fb12e64b740158407027e1dfc05f80f301c600ec022863080771dfc1028e2312fe27642a995c7053a02742c0402b805200f40038001040a00ec0158153017e03cc4ec404583de00543f7403b800600c401bc9ab046d00a601e803100060024006800f03860014003877f0f6217640148407135600dc02d803b13d622b40f58e010146))) (q (ReplayFast.packedGroup 4 0x1e000800d0026105400183e306ae002c00280072f96209c013809701320cfc2f9974728ba09344e3806d04bd001e002873300020034009841500060f8c002878127a217ca001c00b000a004404d800309ea5f2c398400380220054002806500220014009841500060d04c8e89330ae9000e00b8011002a002c00282310002000c0038145058a026c36490932cd6138c0fe8f7d005e21a443684af10ea224c8849533062643541729134802b000436886d90d92002c002800d2eea056410889e280230014006821b0002001475b800d0842006c00a807b003207bc173889900210066000807b00360b34282801900221bbc11e84a513464652008c0010a2a1414005801100b9006600088eb001a108414b80051d6e0b34005805d002610543c094c7041a2264244890b0b8e3a9c00c8842803700040028eb7001a1084166800b00ba004c20a8781050e04040f894c7041a2264244811503ea080c1188ea701ca0066234825b220d005600a801d0036006200ec001028a09c200dc001000a3adc0068421059a002c02e8013028a33aca638899091232ac101982c803300040068421028a324200ac0010016017437480051d6e003421085050152004c26880190036027c64794c71132184c00a8c9516be399448a401b8002004c20d800b00ba) (q (ReplayFast.packedGroup 3 0x44099873b000600142828047004606f40ed8377046207bc8d2401180023d441058d06801f000c005805d000a0044000800533c100260008007000a00341a38009026617cccf08001000e0d1c0074011898e436a004c00100261054001828e800f00040018013082a0034008853b000e0bdc12185f30416678a003c001002610540068011007e000c005805d050e1414210809f0012001ca269253122623d400a81c10c96007a00ac0010a76003429e812d0a0a1474005805d000a1e0408f813313e601440e58d8d003e16ec9464011800a1cca003c0ed0025000e0008013082a003400183e3000e0f8405d82cd00a1) (ReplayFast.packedGroup 1 0x20024003800b000a004c20a800d000614f429d80110266280c2f9848f104d000e000800533c20004003800f001a004c20a800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37274 : (runProg 6 (evenMask 217) (s37274,get4 s37274 0) p37274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h103 h110 h116 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3259,Z7218,(R u1 Z4 1)⟩,⟨(R (R Z783 u15 15) u32 32),Z4414,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1473,(R (R Z5441 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2347,(R (R Z6336 u46 46) u110 110),Z2347,Z2347⟩⟩,⟨⟨(R u68 Z172 68),Z3503,(R (R Z7419 u46 46) u110 110),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),Z4556,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1760,Z1760⟩,⟨(R Z2608 u116 116),(R (R Z6614 u46 46) u110 110),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z387,Z3719,Z7588,Z387⟩,⟨Z1128,Z5108,Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z5731 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2789 117),(R (R Z6825 u46 46) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,Z4122,(R (R Z7755 u46 46) u110 110),Z619⟩,⟨Z1317,Z5284,Z1317,Z1317⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7012 u46 46) u110 110),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3335,Z7254,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4435 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1531,Z5476,Z1531,Z1531⟩,⟨(R u79 Z2437 79),(R Z6394 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u65 Z214 65),Z3575,(R (R Z7475 u46 46) u110 110),(R u65 Z214 65)⟩,⟨(R Z1018 u116 116),Z4596,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1814 u103 103),(R (R Z5619 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,(R Z6666 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z450,Z3759,(R Z7631 u64 64),Z450⟩,⟨Z1164,(R Z5142 u103 103),Z1164,Z1164⟩,⟨Z2032,Z5782,Z2032,Z2032⟩,⟨(R u120 Z2895 120),(R Z6867 u116 116),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u79 Z641 79),Z4186,(R (R Z7791 u46 46) u110 110),(R u79 Z641 79)⟩,⟨Z1347,Z5339,Z1347,Z1347⟩,⟨Z2221,Z6106,Z2221,Z2221⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7049 u46 46) u110 110),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3385,(R (R Z7287 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z899,(R (R Z4462 u32 32) u96 96),Z899,Z899⟩,⟨(R u79 Z1593 79),(R (R Z5513 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2485,Z6466,Z2485,Z2485⟩⟩,⟨⟨Z277,Z3629,(R Z7510 u116 116),Z277⟩,⟨(R u117 Z1069 117),Z4646,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6716,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3801,(R Z7671 u116 116),(R Z515 u15 15)⟩,⟨(R u120 Z1212 120),Z5177,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6907,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4264 u32 32) u96 96),(R (R (R Z7814 u46 46) u64 64) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1384,(R Z5367 u103 103),Z1384,Z1384⟩,⟨Z2264,Z6174,Z2264,Z2264⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7124 u46 46) u110 110),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3443,(R Z7369 u64 64),(R u4 Z155 4)⟩,⟨Z941,(R Z4514 u103 103),Z941,Z941⟩,⟨(R u65 Z1703 65),Z5559,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6542,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3683,(R (R Z7557 u46 46) u110 110),(R u4 Z345 4)⟩,⟨Z1110,Z4692,Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z5697,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,Z6768,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z561 4),Z3873,(R (R (R Z7728 u46 46) u110 110) u116 116),(R u4 Z561 4)⟩,⟨(R u121 Z1276 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨(R u121 Z2940 121),Z6962,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4320 u32 32) u96 96),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u79 Z747 79)⟩,⟨Z1422,Z5402,Z1422,Z1422⟩,⟨Z2290,Z6266,Z2290,Z2290⟩,⟨(R Z3180 u64 64),(R (R (R Z7168 u46 46) u110 110) u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 (R u120 Z3295 120) 124),Z7229,(R u1 Z13 1)⟩,⟨(R u79 (R u78 Z788 78) 79),(R (R Z4423 u32 32) u96 96),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1479,Z5447,Z1479,Z1479⟩,⟨Z2404,Z6350,Z2404,Z2404⟩⟩,⟨⟨(R u1 Z176 1),Z3538,(R (R Z7430 u46 46) u110 110),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z4566,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1764,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1764,Z1764⟩,⟨Z2621,Z6634,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z398 1),Z3727,(R (R Z7601 u46 46) u110 110),(R u1 Z398 1)⟩,⟨Z1137,(R (R Z5118 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z1976 u110 110),(R Z5738 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2819 53),Z6843,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4138 u32 32) u96 96),(R (R Z7763 u46 46) u110 110),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1328,Z5305,Z1328,Z1328⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨(R u121 Z2980 121),(R Z7021 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R Z7264 u64 64),(R u65 Z30 65)⟩,⟨Z864,(R (R Z4440 u32 32) u96 96),Z864,Z864⟩,⟨(R u78 Z1536 78),Z5486,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u79 Z2446 79),Z6414,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨Z228,Z3586,(R (R Z7483 u46 46) u110 110),Z228⟩,⟨(R u53 Z1032 53),Z4604,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,(R (R Z5625 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6678,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,Z3775,Z7643,Z464⟩,⟨Z1176,Z5152,Z1176,Z1176⟩,⟨Z2052,Z5795,Z2052,Z2052⟩,⟨(R u120 Z2905 120),(R Z6873 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z683 78),Z4198,Z7797,(R u78 Z683 78)⟩,⟨Z1364,(R (R Z5343 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2226,Z6126,Z2226,Z2226⟩,⟨(R u121 Z3038 121),Z7063,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3413,(R (R Z7292 u64 64) u116 116),(R u4 (R u1 Z90 1) 4)⟩,⟨Z908,(R (R Z4466 u32 32) u96 96),Z908,Z908⟩,⟨(R u79 Z1598 79),(R (R Z5519 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2497,Z6482,Z2497,Z2497⟩⟩,⟨⟨Z304,Z3639,Z7522,Z304⟩,⟨Z1087,Z4652,Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z5656 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6724,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3823,(R (R Z7682 u46 46) u110 110),(R u79 Z531 79)⟩,⟨(R u120 Z1224 120),(R (R Z5195 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),Z5837,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z6914,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4278,(R Z7822 u64 64),(R u79 Z735 79)⟩,⟨Z1390,Z5373,Z1390,Z1390⟩,⟨Z2269,Z6194,Z2269,Z2269⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7134,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,(R (R Z7379 u46 46) u110 110),(R u68 Z160 68)⟩,⟨Z950,(R Z4524 u103 103),Z950,Z950⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6554 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3690,(R (R (R Z7563 u46 46) u64 64) u110 110),(R u4 Z352 4)⟩,⟨Z1116,Z4732,Z1116,Z1116⟩,⟨Z1937,(R Z5708 u103 103),Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6787,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,Z7734,(R u68 Z574 68)⟩,⟨Z1282,(R (R Z5242 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2158 u46 46),Z5982,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2944 121),Z6972,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4346,(R (R (R Z7844 u46 46) u110 110) u116 116),(R u79 Z751 79)⟩,⟨(R u124 Z1430 124),(R (R Z5418 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2318 u46 46),Z6282,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7180,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z3302 124),Z7243,(R u1 Z17 1)⟩,⟨(R u78 Z799 78),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1498,(R Z5455 u103 103),Z1498,Z1498⟩,⟨Z2412,Z6366,Z2412,Z2412⟩⟩,⟨⟨(R u1 Z192 1),Z3547,(R (R Z7449 u46 46) u110 110),(R u1 Z192 1)⟩,⟨(R u4 Z989 4),Z4572,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,(R (R Z5609 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2639,(R Z6646 u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z422 65),Z3735,(R Z7616 u116 116),(R u65 Z422 65)⟩,⟨Z1153,(R (R Z5122 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1986,(R Z5752 u103 103),Z1986,Z1986⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6852 u46 46) u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4146 u103 103),(R (R Z7772 u46 46) u110 110),(R u78 Z632 78)⟩,⟨Z1335,(R Z5316 u103 103),Z1335,Z1335⟩,⟨Z2206,Z6074,Z2206,Z2206⟩,⟨(R u57 Z3010 57),(R (R Z7027 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R Z7276 u116 116),(R u65 Z34 65)⟩,⟨Z882,(R (R Z4445 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1548 u96 96),Z5498,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2461,Z6430,Z2461,Z2461⟩⟩,⟨⟨(R Z254 u14 14),Z3593,Z7495,(R Z254 u14 14)⟩,⟨(R u117 Z1053 117),Z4619,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z6694 u46 46) u110 110) u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z473 78),Z3786,Z7649,(R u78 Z473 78)⟩,⟨Z1180,Z5160,Z1180,Z1180⟩,⟨Z2067,Z5801,Z2067,Z2067⟩,⟨(R u120 Z2909 120),(R (R (R Z6879 u46 46) u110 110) u116 116),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u78 Z690 78),Z4214,Z7803,(R u78 Z690 78)⟩,⟨Z1369,(R (R Z5347 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2237,Z6146,Z2237,Z2237⟩,⟨(R u124 Z3084 124),(R (R Z7078 u46 46) u110 110),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3420,(R (R Z7339 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z915,Z4478,Z915,Z915⟩,⟨(R u1 Z1663 1),(R Z5535 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u110 110),Z6506,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u79 Z315 79),Z3647,(R Z7530 u64 64),(R u79 Z315 79)⟩,⟨Z1098,Z4670,Z1098,Z1098⟩,⟨(R u53 Z1879 53),Z5666,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z6729 u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z543,Z3837,Z7688,Z543⟩,⟨(R u57 Z1242 57),Z5207,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z5855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2932 121),Z6934,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4296,(R (R (R Z7828 u46 46) u110 110) u116 116),(R u79 Z739 79)⟩,⟨Z1394,Z5382,Z1394,Z1394⟩,⟨(R u124 Z2278 124),(R (R Z6218 u46 46) u110 110),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3486,(R (R Z7392 u46 46) u110 110),(R u68 Z164 68)⟩,⟨Z958,(R Z4532 u103 103),Z958,Z958⟩,⟨Z1739,(R (R Z5589 u32 32) u96 96),Z1739,Z1739⟩,⟨Z2573,(R Z6562 u116 116),Z2573,Z2573⟩⟩,⟨⟨(R u68 Z366 68),Z3707,Z7569,(R u68 Z366 68)⟩,⟨Z1120,(R (R Z5075 u32 32) u96 96),Z1120,Z1120⟩,⟨(R Z1949 u46 46),(R Z5717 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6798,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3881,Z7738,(R u68 Z583 68)⟩,⟨Z1302,(R Z5259 u103 103),Z1302,Z1302⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨(R u57 Z2952 57),Z6985,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4369 u32 32) u96 96),(R (R (R Z7849 u46 46) u110 110) u116 116),(R u79 Z755 79)⟩,⟨Z1447,(R (R Z5431 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2332,Z6302,Z2332,Z2332⟩,⟨(R Z3209 u110 110),Z7189,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,Z7250,(R u65 Z22 65)⟩,⟨Z833,(R (R Z4431 u32 32) u96 96),Z833,Z833⟩,⟨Z1507,Z5468,Z1507,Z1507⟩,⟨(R Z2426 u15 15),Z6382,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u65 Z207 65),Z3568,Z7469,(R u65 Z207 65)⟩,⟨(R u68 Z1004 68),Z4588,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1794,(R (R Z5615 u32 32) u96 96),Z1794,Z1794⟩,⟨(R Z2662 u116 116),(R (R Z6658 u46 46) u110 110),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3741,(R (R Z7623 u46 46) u110 110),(R u65 Z430 65)⟩,⟨Z1158,Z5131,Z1158,Z1158⟩,⟨Z2001,Z5766,Z2001,Z2001⟩,⟨(R u117 Z2845 117),Z6863,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4158,(R (R Z7783 u46 46) u110 110),(R u79 Z637 79)⟩,⟨Z1339,Z5326,Z1339,Z1339⟩,⟨Z2216,(R (R Z6088 u46 46) u110 110),Z2216,Z2216⟩,⟨(R u57 Z3014 57),(R Z7035 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,(R Z7282 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z891,(R (R Z4449 u32 32) u96 96),Z891,Z891⟩,⟨Z1568,(R (R Z5509 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2476 u46 46),(R Z6442 u116 116),(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨Z264,Z3599,Z7503,Z264⟩,⟨(R u117 Z1062 117),Z4626,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),(R (R Z5637 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z6702 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z490,Z3795,(R Z7658 u116 116),Z490⟩,⟨(R Z1205 u56 56),Z5167,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2072 120),Z5809,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2916 57),(R Z6900 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4252,Z7809,(R (R u78 Z700 78) u110 110)⟩,⟨Z1374,Z5355,Z1374,Z1374⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R u124 Z3091 124),Z7098,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3427,Z7363,(R u4 Z146 4)⟩,⟨Z930,Z4506,Z930,Z930⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2505,(R (R Z6520 u46 46) u110 110),Z2505,Z2505⟩⟩,⟨⟨(R u4 Z335 4),Z3675,(R (R Z7542 u46 46) u110 110),(R u4 Z335 4)⟩,⟨Z1104,Z4676,Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z5686,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6755,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3854,(R (R Z7701 u46 46) u110 110),(R u4 Z554 4)⟩,⟨(R u121 Z1268 121),(R (R Z5222 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5903,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z6945 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4312,(R (R Z7833 u46 46) u110 110),(R u79 Z743 79)⟩,⟨(R (R Z1416 u32 32) u60 60),Z5390,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u124 Z2282 124),Z6238,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7159 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3493,Z7406,(R u68 Z168 68)⟩,⟨Z967,(R Z4550 u103 103),Z967,Z967⟩,⟨Z1749,(R (R Z5593 u32 32) u96 96),Z1749,Z1749⟩,⟨Z2582,Z6590,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z373 68),Z3713,Z7578,(R u68 Z373 68)⟩,⟨Z1124,Z5090,Z1124,Z1124⟩,⟨Z1962,(R Z5725 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2785 117),(R (R Z6814 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3885,Z7749,(R u68 Z590 68)⟩,⟨Z1313,Z5268,Z1313,Z1313⟩,⟨Z2178,(R (R Z6016 u46 46) u110 110),Z2178,Z2178⟩,⟨(R u57 Z2956 57),Z6996,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4382,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1469,(R (R Z5435 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2342 u110 110),Z6322,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3234 u64 64),(R (R Z7198 u46 46) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3260,Z7220,(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4420,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1474,(R (R Z5442 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2401,Z6338,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z173 68),Z3505,Z7427,(R u68 Z173 68)⟩,⟨(R u4 Z976 4),Z4558,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1761,Z1761⟩,⟨(R Z2610 u116 116),(R (R Z6616 u46 46) u110 110),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3722,Z7591,(R u1 Z389 1)⟩,⟨Z1129,(R (R Z5115 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1973,(R Z5733 u103 103),Z1973,Z1973⟩,⟨Z2806,Z6826,Z2806,Z2806⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4126,(R (R Z7759 u46 46) u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨Z1319,Z5285,Z1319,Z1319⟩,⟨(R Z2187 u110 110),Z6038,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2977 121),Z7016,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,Z7258,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4436 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1532 78),Z5479,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2439,Z6402,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z218 65),Z3577,(R Z7478 u64 64),(R u65 Z218 65)⟩,⟨Z1023,Z4598,Z1023,Z1023⟩,⟨Z1815,(R (R Z5620 u32 32) u96 96),Z1815,Z1815⟩,⟨(R Z2690 u60 60),(R Z6670 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z456,Z3760,(R (R Z7632 u64 64) u116 116),Z456⟩,⟨Z1165,(R Z5146 u103 103),Z1165,Z1165⟩,⟨Z2034,Z5788,Z2034,Z2034⟩,⟨(R u120 Z2899 120),(R (R Z6870 u46 46) u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u78 Z679 78),Z4187,(R (R (R Z7792 u46 46) u110 110) u116 116),(R u78 Z679 78)⟩,⟨Z1349,(R (R Z5340 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2222,Z6110,Z2222,Z2222⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7052 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3386,(R (R (R Z7288 u46 46) u110 110) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z901,(R (R Z4463 u32 32) u96 96),Z901,Z901⟩,⟨(R u79 Z1595 79),(R (R Z5514 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2488,Z6470,Z2488,Z2488⟩⟩,⟨⟨Z281,Z3632,Z7512,Z281⟩,⟨Z1070,Z4648,Z1070,Z1070⟩,⟨(R u68 Z1853 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z6718,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3803,(R (R Z7674 u46 46) u110 110),(R Z518 u15 15)⟩,⟨(R u120 Z1215 120),Z5185,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2086 57),Z5823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z6910,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4270 u103 103),Z7818,(R u79 Z732 79)⟩,⟨Z1386,(R Z5368 u103 103),Z1386,Z1386⟩,⟨(R Z2266 u60 60),Z6178,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3101 124),Z7128,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3445,Z7372,(R u4 Z156 4)⟩,⟨Z944,(R Z4518 u103 103),Z944,Z944⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6546,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3684,Z7558,(R u4 Z346 4)⟩,⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R Z1919 u103 103),Z5700,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2758 53),Z6776,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,(R Z7730 u116 116),(R u4 Z563 4)⟩,⟨(R u121 Z1277 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨(R u121 Z2941 121),Z6964,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4326 u103 103),(R Z7841 u64 64),(R u79 Z748 79)⟩,⟨Z1423,Z5407,Z1423,Z1423⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7169 u46 46) u64 64) u110 110),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3296 124),(R (R Z7234 u46 46) u110 110),(R u1 Z14 1)⟩,⟨(R u79 Z791 79),(R (R Z4424 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1495,Z5449,Z1495,Z1495⟩,⟨Z2406,Z6354,Z2406,Z2406⟩⟩,⟨⟨(R u1 Z180 1),Z3540,Z7439,(R u1 Z180 1)⟩,⟨(R u4 Z984 4),Z4567,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1765,Z1765⟩,⟨Z2623,(R (R Z6638 u46 46) u110 110),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),Z3729,Z7602,(R u65 Z415 65)⟩,⟨Z1143,(R (R Z5119 u32 32) u96 96),Z1143,Z1143⟩,⟨Z1982,(R Z5741 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2820 53),(R (R Z6844 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4139 u32 32) u96 96),(R (R (R Z7764 u46 46) u110 110) u116 116),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1329,Z5306,Z1329,Z1329⟩,⟨Z2195,Z6054,Z2195,Z2195⟩,⟨(R u121 Z2981 121),(R (R Z7023 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R (R Z7268 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z869,(R (R Z4441 u32 32) u96 96),Z869,Z869⟩,⟨(R u78 Z1543 78),Z5487,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2448 u103 103),Z6418,(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨Z244,Z3587,(R (R (R Z7484 u46 46) u110 110) u116 116),Z244⟩,⟨(R u53 Z1036 53),Z4614,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1822 4),(R (R Z5626 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R Z6682 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3778,Z7646,(R Z466 u14 14)⟩,⟨Z1177,Z5156,Z1177,Z1177⟩,⟨(R Z2053 u56 56),Z5796,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z6874 u46 46) u110 110),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4202 u32 32) u96 96),(R (R Z7799 u46 46) u110 110),(R u78 Z684 78)⟩,⟨Z1365,(R (R Z5344 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2228,Z6130,Z2228,Z2228⟩,⟨(R u121 Z3039 121),(R Z7067 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3415,(R (R Z7303 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z911,(R (R Z4467 u32 32) u96 96),Z911,Z911⟩,⟨(R u79 Z1599 79),(R (R Z5520 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2498,(R Z6486 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R Z306 u15 15),Z3641,Z7526,(R Z306 u15 15)⟩,⟨Z1088,Z4656,Z1088,Z1088⟩,⟨(R Z1865 u116 116),(R Z5658 u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2741 117),Z6725,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3830,(R (R (R Z7683 u46 46) u110 110) u116 116),(R u79 Z532 79)⟩,⟨(R Z1229 u96 96),Z5198,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2102 57),Z5842,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z6916 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4280,(R (R Z7823 u46 46) u110 110),(R u79 Z736 79)⟩,⟨Z1391,Z5376,Z1391,Z1391⟩,⟨(R u124 Z2271 124),Z6206,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7138,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,Z7383,(R u68 Z161 68)⟩,⟨Z952,(R Z4526 u103 103),Z952,Z952⟩,⟨Z1734,Z5586,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6556 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3691,(R Z7565 u64 64),(R u4 Z353 4)⟩,⟨Z1117,(R (R Z5060 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z1945 u46 46),(R Z5712 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),Z6788,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3878,Z7735,(R u68 Z577 68)⟩,⟨Z1288,(R (R Z5245 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2159 u46 46),Z5990,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2945 121),Z6976,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4350,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u79 Z752 79)⟩,⟨(R u124 Z1435 124),Z5419,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2319 u46 46),(R Z6286 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3205 u110 110),(R (R Z7184 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3304 120),(R (R Z7244 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z4428 u32 32) u96 96) u103 103),Z811,Z811⟩,⟨Z1499,(R Z5462 u103 103),Z1499,Z1499⟩,⟨Z2413,Z6370,Z2413,Z2413⟩⟩,⟨⟨(R u1 Z193 1),Z3548,(R (R Z7457 u46 46) u110 110),(R u1 Z193 1)⟩,⟨(R u4 Z990 4),Z4582,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,(R (R Z5610 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2658,(R Z6650 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z3737,(R Z7617 u64 64),(R u65 Z424 65)⟩,⟨Z1155,(R (R Z5125 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1990,Z5755,Z1990,Z1990⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6853,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z633 78),Z4150,Z7773,(R u78 Z633 78)⟩,⟨Z1336,Z5317,Z1336,Z1336⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨(R u57 Z3011 57),(R Z7029 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7277 u64 64),Z35⟩,⟨Z885,(R (R Z4446 u32 32) u96 96),Z885,Z885⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2463,(R (R Z6433 u46 46) u110 110),Z2463,Z2463⟩⟩,⟨⟨(R u78 Z256 78),Z3594,(R Z7499 u116 116),(R u78 Z256 78)⟩,⟨(R u117 Z1056 117),Z4620,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R (R (R Z6696 u46 46) u110 110) u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3787,Z7653,(R u78 Z478 78)⟩,⟨Z1181,Z5163,Z1181,Z1181⟩,⟨(R u120 Z2068 120),Z5802,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u78 Z692 78),Z4222,(R (R Z7804 u46 46) u110 110),(R u78 Z692 78)⟩,⟨Z1370,(R (R Z5350 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨(R u124 Z3085 124),Z7085,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3422,(R (R Z7349 u46 46) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z916,Z4480,Z916,Z916⟩,⟨(R u1 Z1677 1),(R Z5536 u103 103),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2502 u110 110),Z6510,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u79 Z321 79),Z3649,Z7532,(R u79 Z321 79)⟩,⟨Z1100,Z4671,Z1100,Z1100⟩,⟨(R u53 Z1885 53),Z5671,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z6734,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z546,Z3839,Z7691,Z546⟩,⟨(R u57 Z1244 57),(R (R Z5209 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z5856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2933 121),Z6939,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4309,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u79 Z740 79)⟩,⟨Z1396,Z5383,Z1396,Z1396⟩,⟨Z2279,(R (R Z6220 u46 46) u110 110),Z2279,Z2279⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7148 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u68 Z165 68)⟩,⟨Z961,(R Z4534 u103 103),Z961,Z961⟩,⟨Z1743,(R (R Z5590 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2575,(R Z6566 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u68 Z367 68),Z3708,(R (R Z7574 u46 46) u110 110),(R u68 Z367 68)⟩,⟨Z1121,Z5076,Z1121,Z1121⟩,⟨Z1951,(R Z5719 u103 103),Z1951,Z1951⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6801,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,(R Z7739 u116 116),(R u68 Z586 68)⟩,⟨Z1305,(R Z5261 u103 103),Z1305,Z1305⟩,⟨Z2166,Z6006,Z2166,Z2166⟩,⟨(R u57 Z2953 57),Z6989,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4370 u32 32) u96 96),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u79 Z756 79)⟩,⟨Z1450,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1450,Z1450⟩,⟨Z2334,Z6306,Z2334,Z2334⟩,⟨Z3211,Z7190,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7251,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4432 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,Z5471,Z1509,Z1509⟩,⟨Z2428,(R (R Z6386 u46 46) u110 110),Z2428,Z2428⟩⟩,⟨⟨(R u65 Z208 65),Z3570,(R (R Z7470 u46 46) u110 110),(R u65 Z208 65)⟩,⟨(R u68 Z1008 68),Z4590,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1799,(R (R Z5616 u32 32) u96 96),Z1799,Z1799⟩,⟨(R Z2663 u116 116),(R (R Z6660 u46 46) u110 110),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3750,(R Z7625 u116 116),(R u65 Z431 65)⟩,⟨Z1160,Z5133,Z1160,Z1160⟩,⟨Z2003,Z5773,Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z6864,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z638 79),Z4160,Z7784,(R u79 Z638 79)⟩,⟨Z1340,(R (R Z5327 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2217,Z6090,Z2217,Z2217⟩,⟨(R u57 Z3015 57),Z7038,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3380,(R (R Z7283 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z892,(R (R Z4450 u32 32) u96 96),Z892,Z892⟩,⟨Z1571,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6446 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z3613,Z7507,(R u78 Z268 78)⟩,⟨(R u117 Z1064 117),Z4628,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),(R (R Z5638 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z6706 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z493,Z3797,(R (R Z7663 u46 46) u110 110),Z493⟩,⟨(R (R Z1207 u32 32) u56 56),Z5170,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u120 Z2073 120),Z5816,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2917 57),Z6901,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4258,(R Z7810 u116 116),(R (R u78 Z701 78) u110 110)⟩,⟨Z1375,Z5356,Z1375,Z1375⟩,⟨Z2242,(R Z6162 u116 116),Z2242,Z2242⟩,⟨(R u124 Z3094 124),(R (R Z7103 u46 46) u110 110),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3428,(R (R Z7366 u46 46) u110 110),(R u4 Z152 4)⟩,⟨Z935,Z4508,Z935,Z935⟩,⟨(R u65 Z1694 65),Z5553,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u110 110),(R Z6526 u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u4 Z339 4),Z3677,(R Z7545 u64 64),(R u4 Z339 4)⟩,⟨Z1105,Z4689,Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z5687,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),(R (R Z6760 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3861,(R (R Z7708 u46 46) u110 110),(R u4 Z555 4)⟩,⟨(R u121 Z1270 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z6947,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4314,(R Z7835 u116 116),(R u79 Z744 79)⟩,⟨(R Z1418 u60 60),Z5395,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2284 124),Z6242,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3158,(R Z7162 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3498,(R (R Z7407 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z968,(R Z4552 u103 103),Z968,Z968⟩,⟨Z1750,(R (R Z5596 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2585,Z6602,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z377 68),Z3715,Z7579,(R u68 Z377 68)⟩,⟨Z1125,Z5101,Z1125,Z1125⟩,⟨Z1963,(R Z5726 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2786 117),Z6820,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,(R (R Z7750 u46 46) u110 110),(R u68 Z592 68)⟩,⟨Z1314,Z5275,Z1314,Z1314⟩,⟨(R Z2183 u110 110),Z6018,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6997 u46 46) u110 110),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4386,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1470,(R (R Z5436 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z6326,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7200 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3261,(R (R Z7223 u46 46) u110 110),(R u1 Z11 1)⟩,⟨(R u79 (R u78 Z785 78) 79),(R (R Z4421 u32 32) u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1475,(R Z5443 u103 103),Z1475,Z1475⟩,⟨Z2402,(R Z6342 u116 116),Z2402,Z2402⟩⟩,⟨⟨(R u68 Z174 68),Z3506,Z7428,(R u68 Z174 68)⟩,⟨(R u4 Z978 4),Z4560,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1762,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1762,Z1762⟩,⟨Z2611,(R Z6622 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z392 1),Z3725,(R (R Z7593 u46 46) u110 110),(R u1 Z392 1)⟩,⟨Z1134,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1134,Z1134⟩,⟨(R Z1974 u110 110),(R Z5736 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2817 53),(R (R Z6835 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4134,Z7760,(R (R Z621 u14 14) u15 15)⟩,⟨Z1325,Z5290,Z1325,Z1325⟩,⟨(R Z2188 u110 110),Z6042,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2978 121),(R (R Z7018 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,(R (R Z7261 u46 46) u110 110),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4437 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1533,Z5481,Z1533,Z1533⟩,⟨(R u79 Z2440 79),Z6406,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3583,(R (R Z7479 u46 46) u110 110),(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),Z4600,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1816 u103 103),(R (R Z5623 u32 32) u96 96),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z6674 u46 46) u110 110),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R Z461 u14 14),Z3762,(R (R Z7639 u46 46) u110 110),(R Z461 u14 14)⟩,⟨Z1172,(R Z5147 u103 103),Z1172,Z1172⟩,⟨Z2035,Z5790,Z2035,Z2035⟩,⟨(R u120 Z2900 120),Z6871,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u78 Z680 78),Z4188,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u78 Z680 78)⟩,⟨Z1358,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1358,Z1358⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7059,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z88,Z3390,(R (R (R Z7289 u46 46) u64 64) u110 110),Z88⟩,⟨Z903,(R (R Z4464 u32 32) u96 96),Z903,Z903⟩,⟨(R u79 Z1596 79),(R (R Z5515 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2489,Z6474,Z2489,Z2489⟩⟩,⟨⟨(R Z302 u15 15),Z3633,(R (R Z7518 u46 46) u110 110),(R Z302 u15 15)⟩,⟨Z1076,Z4650,Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6719,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3806,(R (R Z7678 u46 46) u110 110),(R u79 Z525 79)⟩,⟨(R u120 Z1218 120),Z5186,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2089 57),Z5827,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),Z6912,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4272 u103 103),(R (R Z7819 u46 46) u110 110),(R u79 Z733 79)⟩,⟨Z1388,(R Z5371 u103 103),Z1388,Z1388⟩,⟨(R Z2267 u60 60),Z6182,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7132,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3446,(R (R Z7373 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z945,(R Z4520 u103 103),Z945,Z945⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6550,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3686,(R (R Z7561 u46 46) u110 110),(R u4 Z347 4)⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6781,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R Z7731 u64 64),(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R (R Z6967 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4334,(R (R Z7842 u64 64) u116 116),(R u79 Z749 79)⟩,⟨(R u124 Z1424 124),Z5410,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2313,(R (R Z6278 u46 46) u110 110),Z2313,Z2313⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7171 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3298 120),Z7238,(R u1 Z15 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1496,Z5453,Z1496,Z1496⟩,⟨Z2407,Z6358,Z2407,Z2407⟩⟩,⟨⟨(R u1 Z181 1),Z3545,(R (R Z7440 u46 46) u110 110),(R u1 Z181 1)⟩,⟨(R u4 Z986 4),Z4568,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1782,Z1782⟩,⟨Z2634,(R (R Z6640 u46 46) u110 110),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z418 65),Z3732,(R Z7604 u64 64),(R u65 Z418 65)⟩,⟨Z1146,(R (R Z5120 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1984,(R Z5742 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z6845,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4140 u32 32) u96 96),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1330,Z5312,Z1330,Z1330⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u121 Z2982 121),Z7024,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,Z7273,(R u65 Z32 65)⟩,⟨Z873,(R (R Z4442 u32 32) u96 96),Z873,Z873⟩,⟨(R u78 Z1545 78),Z5492,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2454,Z6422,Z2454,Z2454⟩⟩,⟨⟨(R Z249 u14 14),Z3589,(R (R (R Z7485 u46 46) u64 64) u110 110),(R Z249 u14 14)⟩,⟨(R u53 Z1038 53),Z4616,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2723 53),(R (R Z6690 u46 46) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3780,Z7647,(R u78 Z467 78)⟩,⟨Z1178,Z5157,Z1178,Z1178⟩,⟨(R Z2055 u56 56),Z5797,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z6876 u116 116),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4204 u32 32) u96 96),(R Z7801 u116 116),(R u78 Z686 78)⟩,⟨Z1367,(R (R Z5345 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2232,Z6138,Z2232,Z2232⟩,⟨(R u121 Z3040 121),Z7071,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3417,(R (R Z7328 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z913,(R (R Z4468 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1601 u96 96),(R Z5532 u103 103),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2499,Z6494,Z2499,Z2499⟩⟩,⟨⟨(R u79 Z309 79),Z3642,(R (R Z7527 u46 46) u110 110),(R u79 Z309 79)⟩,⟨Z1090,Z4668,Z1090,Z1090⟩,⟨Z1871,(R Z5661 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R (R Z6727 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z535,Z3833,(R (R (R Z7684 u46 46) u64 64) u110 110),Z535⟩,⟨Z1235,Z5199,Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z5846,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2930 121),Z6917,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4282,Z7824,(R u79 Z737 79)⟩,⟨Z1392,Z5377,Z1392,Z1392⟩,⟨(R u124 Z2274 124),Z6210,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7141 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,(R (R Z7384 u46 46) u110 110),(R u68 Z162 68)⟩,⟨Z954,(R Z4528 u103 103),Z954,Z954⟩,⟨Z1735,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6558,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3692,Z7567,(R u68 Z361 68)⟩,⟨Z1118,Z5061,Z1118,Z1118⟩,⟨Z1947,(R Z5715 u103 103),Z1947,Z1947⟩,⟨(R u53 Z2763 53),(R (R Z6789 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,Z7736,(R u68 Z580 68)⟩,⟨Z1299,(R (R Z5246 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2161 u46 46),Z5994,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2946,(R (R Z6978 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z753 79),Z4352,(R Z7846 u116 116),(R u79 Z753 79)⟩,⟨(R u124 Z1436 124),Z5424,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2320 u46 46),Z6294,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3206,(R Z7187 u64 64),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u120 Z3307 120) 124),(R Z7246 u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z4429 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1500,(R Z5463 u103 103),Z1500,Z1500⟩,⟨Z2415,Z6374,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z202 65),Z3550,Z7463,(R u65 Z202 65)⟩,⟨(R u68 Z999 68),Z4584,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R (R Z5611 u32 32) u96 96),Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z6653,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3738,(R (R Z7619 u46 46) u110 110),(R u65 Z427 65)⟩,⟨Z1156,(R (R Z5126 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1995,Z5759,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6854 u116 116),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u78 Z634 78),Z4154,(R (R Z7778 u46 46) u110 110),(R u78 Z634 78)⟩,⟨Z1337,Z5318,Z1337,Z1337⟩,⟨Z2210,Z6082,Z2210,Z2210⟩,⟨(R u57 Z3012 57),(R (R Z7031 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,Z7278,(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,(R (R Z4447 u32 32) u96 96),Z887,Z887⟩,⟨Z1564,Z5502,Z1564,Z1564⟩,⟨Z2472,(R (R Z6434 u46 46) u110 110),Z2472,Z2472⟩⟩,⟨⟨(R u78 Z262 78),Z3595,(R Z7500 u64 64),(R u78 Z262 78)⟩,⟨(R u117 Z1058 117),Z4622,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),(R (R Z5633 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2727 53),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3789,(R (R Z7656 u46 46) u110 110),(R u78 Z479 78)⟩,⟨Z1182,Z5164,Z1182,Z1182⟩,⟨(R u120 Z2070 120),Z5805,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z6882 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R u78 Z695 78),Z4228,(R Z7806 u116 116),(R u78 Z695 78)⟩,⟨Z1372,(R (R Z5351 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2239,(R (R Z6154 u46 46) u110 110),Z2239,Z2239⟩,⟨(R u124 Z3088 124),Z7086,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3424,Z7353,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,Z4492,Z917,Z917⟩,⟨Z1680,(R Z5540 u103 103),Z1680,Z1680⟩,⟨(R Z2503 u110 110),Z6514,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R Z330 u103 103),Z3651,(R (R Z7535 u46 46) u110 110),(R Z330 u103 103)⟩,⟨Z1101,Z4672,Z1101,Z1101⟩,⟨(R u53 Z1888 53),Z5675,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),Z6739,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3840,(R (R Z7693 u46 46) u110 110),(R u4 Z548 4)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z5862,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z6940,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4310,(R Z7831 u64 64),(R u79 Z741 79)⟩,⟨Z1397,Z5388,Z1397,Z1397⟩,⟨(R u124 Z2280 124),Z6222,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7151 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,Z7398,(R u68 Z166 68)⟩,⟨Z964,(R Z4536 u103 103),Z964,Z964⟩,⟨Z1744,(R (R Z5591 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2576,Z6578,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z371 68),Z3710,Z7575,(R u68 Z371 68)⟩,⟨Z1122,(R Z5077 u103 103),Z1122,Z1122⟩,⟨Z1954,(R Z5723 u103 103),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6803,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3883,(R (R Z7744 u46 46) u110 110),(R u68 Z587 68)⟩,⟨Z1310,(R Z5263 u103 103),Z1310,Z1310⟩,⟨Z2176,Z6010,Z2176,Z2176⟩,⟨(R u57 Z2954 57),Z6992,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4372 u32 32) u96 96),(R (R (R (R Z7851 u46 46) u64 64) u110 110) u116 116),(R u79 Z757 79)⟩,⟨Z1453,(R (R Z5433 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2336,Z6310,Z2336,Z2336⟩,⟨(R Z3232 u64 64),Z7191,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,Z7252,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z4433 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,Z5472,Z1518,Z1518⟩,⟨(R u79 Z2431 79),(R (R Z6388 u46 46) u110 110),(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3572,(R Z7472 u116 116),(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),Z4592,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R (R Z5617 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2665,Z6662,Z2665,Z2665⟩⟩,⟨⟨Z436,Z3756,(R (R Z7627 u46 46) u110 110),Z436⟩,⟨Z1161,Z5137,Z1161,Z1161⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨(R u120 Z2893 120),(R (R Z6865 u46 46) u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u79 Z639 79),Z4166,(R Z7786 u64 64),(R u79 Z639 79)⟩,⟨Z1341,(R Z5329 u103 103),Z1341,Z1341⟩,⟨Z2219,(R Z6094 u116 116),Z2219,Z2219⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7042,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3382,(R Z7285 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z895,(R (R Z4452 u32 32) u96 96),Z895,Z895⟩,⟨Z1590,(R (R Z5511 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),Z6454,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z3620,(R (R Z7508 u46 46) u110 110),(R u78 Z269 78)⟩,⟨(R u117 Z1065 117),Z4642,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R (R Z5641 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R (R Z6710 u64 64) u116 116),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z503,Z3799,Z7668,Z503⟩,⟨(R (R Z1208 u32 32) u56 56),Z5171,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 Z2076 120),Z5817,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2918 57),Z6902,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4261 u32 32) u96 96),(R (R Z7812 u46 46) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1377,Z5362,Z1377,Z1377⟩,⟨Z2243,(R Z6166 u64 64),Z2243,Z2243⟩,⟨(R u124 Z3097 124),Z7109,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3430,Z7367,(R u4 Z153 4)⟩,⟨Z938,Z4510,Z938,Z938⟩,⟨(R u65 Z1698 65),Z5557,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6534,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z340 4),Z3680,Z7547,(R u4 Z340 4)⟩,⟨Z1107,Z4690,Z1107,Z1107⟩,⟨(R u117 Z1907 117),Z5691,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6761,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,(R (R Z7719 u46 46) u110 110),(R u4 Z557 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R (R Z6955 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4317 u32 32) u96 96),(R (R Z7837 u46 46) u110 110),(R u79 Z745 79)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5396,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2285 124),Z6250,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3176,(R (R Z7163 u46 46) u110 110),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3500,Z7416,(R u68 Z170 68)⟩,⟨Z969,Z4554,Z969,Z969⟩,⟨Z1752,(R (R Z5597 u32 32) u96 96),Z1752,Z1752⟩,⟨Z2605,Z6606,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z378 68),Z3716,(R (R Z7584 u46 46) u110 110),(R u68 Z378 68)⟩,⟨Z1126,(R (R Z5102 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1966,(R Z5727 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2787 117),Z6823,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z599,Z3907,Z7751,Z599⟩,⟨Z1315,Z5276,Z1315,Z1315⟩,⟨(R Z2184 u110 110),(R Z6022 u116 116),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7005 u46 46) u110 110),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4390,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1471,(R (R Z5437 u32 32) u96 96),Z1471,Z1471⟩,⟨(R Z2345 u110 110),Z6330,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3237,Z7206,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R Z7226 u64 64),(R u1 Z12 1)⟩,⟨(R u79 (R u78 Z786 78) 79),(R (R Z4422 u32 32) u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1476,Z5446,Z1476,Z1476⟩,⟨Z2403,(R Z6346 u64 64),Z2403,Z2403⟩⟩,⟨⟨Z175,Z3531,Z7429,Z175⟩,⟨(R u4 Z980 4),Z4564,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1763,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1763,Z1763⟩,⟨Z2613,Z6630,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z395 1),Z3726,Z7597,(R u1 Z395 1)⟩,⟨Z1135,(R (R Z5117 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1975 u110 110),(R Z5737 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2818 53),Z6839,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4137 u32 32) u96 96),(R Z7761 u116 116),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1326,Z5302,Z1326,Z1326⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7020 u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R Z7263 u116 116),(R u65 Z29 65)⟩,⟨Z859,(R (R Z4438 u32 32) u96 96),Z859,Z859⟩,⟨(R u78 Z1534 78),Z5483,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u79 Z2443 79),Z6410,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨Z225,Z3585,(R Z7481 u116 116),Z225⟩,⟨(R u53 Z1030 53),Z4602,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1817 u103 103),(R (R Z5624 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z6676 u46 46) u110 110),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R Z462 u14 14),Z3763,(R Z7641 u116 116),(R Z462 u14 14)⟩,⟨Z1173,Z5148,Z1173,Z1173⟩,⟨Z2045,Z5794,Z2045,Z2045⟩,⟨(R u120 Z2901 120),(R Z6872 u116 116),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z681 78),Z4190,(R Z7795 u64 64),(R u78 Z681 78)⟩,⟨Z1363,(R (R Z5342 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2225,Z6118,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7061,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3412,(R Z7291 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z905,(R (R Z4465 u32 32) u96 96),Z905,Z905⟩,⟨Z1597,(R (R Z5516 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2490,(R (R Z6478 u46 46) u110 110),Z2490,Z2490⟩⟩,⟨⟨(R Z303 u15 15),Z3635,(R Z7520 u116 116),(R Z303 u15 15)⟩,⟨Z1082,Z4651,Z1082,Z1082⟩,⟨(R u68 Z1859 68),(R Z5655 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6722,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3808,(R Z7680 u116 116),(R u79 Z526 79)⟩,⟨(R u120 Z1221 120),Z5192,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2095 57),Z5831,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R (R Z6913 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4274,(R Z7821 u116 116),(R u79 Z734 79)⟩,⟨Z1389,(R Z5372 u103 103),Z1389,Z1389⟩,⟨(R Z2268 u60 60),Z6190,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7133 u46 46) u110 110),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3469,Z7378,(R u68 Z159 68)⟩,⟨Z948,(R Z4522 u103 103),Z948,Z948⟩,⟨Z1724,Z5571,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6553 u46 46) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3689,(R (R (R Z7562 u46 46) u110 110) u116 116),(R u4 Z351 4)⟩,⟨Z1115,Z4731,Z1115,Z1115⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6786,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,Z7733,(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),Z5978,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2943 121),Z6968,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4342,(R (R Z7843 u46 46) u110 110),(R u79 Z750 79)⟩,⟨(R u124 Z1429 124),Z5417,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2316 u46 46),(R (R Z6280 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3183 u46 46),Z7174,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 (R u120 Z3301 120) 124),Z7242,(R u1 Z16 1)⟩,⟨(R u78 Z797 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1497,(R Z5454 u103 103),Z1497,Z1497⟩,⟨Z2409,Z6362,Z2409,Z2409⟩⟩,⟨⟨(R u1 Z186 1),Z3546,Z7444,(R u1 Z186 1)⟩,⟨(R u4 Z987 4),Z4570,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,(R (R Z5608 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2635,Z6642,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R (R Z7608 u46 46) u110 110),(R u65 Z421 65)⟩,⟨Z1151,(R (R Z5121 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1985,(R Z5745 u103 103),Z1985,Z1985⟩,⟨(R u53 Z2822 53),Z6849,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4142,(R Z7766 u116 116),(R u78 Z631 78)⟩,⟨Z1331,(R (R Z5314 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨Z2999,(R Z7026 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R (R Z7274 u46 46) u110 110),(R u65 Z33 65)⟩,⟨Z879,(R (R Z4444 u32 32) u96 96),Z879,Z879⟩,⟨(R u78 Z1546 78),Z5494,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2459,Z6426,Z2459,Z2459⟩⟩,⟨⟨(R Z250 u14 14),Z3591,Z7492,(R Z250 u14 14)⟩,⟨(R u53 Z1041 53),Z4618,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z6692 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3782,(R (R Z7648 u46 46) u110 110),(R u78 Z472 78)⟩,⟨Z1179,Z5158,Z1179,Z1179⟩,⟨(R Z2056 u56 56),Z5800,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z6878 u46 46) u110 110),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4210 u103 103),(R Z7802 u64 64),(R u78 Z689 78)⟩,⟨Z1368,(R (R Z5346 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2236,Z6142,Z2236,Z2236⟩,⟨(R u121 Z3041 121),Z7077,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3418,(R Z7330 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,(R Z4470 u103 103),Z914,Z914⟩,⟨Z1659,(R Z5533 u103 103),Z1659,Z1659⟩,⟨Z2500,Z6502,Z2500,Z2500⟩⟩,⟨⟨Z310,Z3645,Z7528,Z310⟩,⟨Z1093,Z4669,Z1093,Z1093⟩,⟨(R u53 Z1874 53),(R Z5662 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6728,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3835,(R Z7686 u64 64),(R u79 Z538 79)⟩,⟨(R u57 Z1239 57),Z5206,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z5852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2931 121),(R (R Z6928 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4290,(R (R Z7827 u46 46) u110 110),(R u79 Z738 79)⟩,⟨Z1393,Z5381,Z1393,Z1393⟩,⟨(R u124 Z2276 124),Z6214,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7143 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3475,(R Z7387 u64 64),(R u68 Z163 68)⟩,⟨Z956,(R Z4530 u103 103),Z956,Z956⟩,⟨Z1736,(R (R Z5588 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2560,Z6560,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z365 68),Z3696,Z7568,(R u68 Z365 68)⟩,⟨Z1119,Z5072,Z1119,Z1119⟩,⟨(R Z1948 u46 46),(R Z5716 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6797,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,(R (R Z7737 u46 46) u110 110),(R u68 Z581 68)⟩,⟨Z1300,(R Z5247 u103 103),Z1300,Z1300⟩,⟨(R Z2162 u46 46),Z5998,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),Z6979,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4368,(R Z7847 u64 64),(R u79 Z754 79)⟩,⟨(R Z1441 u96 96),Z5430,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,Z6298,Z2321,Z2321⟩,⟨(R Z3207 u110 110),Z7188,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7248,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4430 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1505,Z5464,Z1505,Z1505⟩,⟨Z2418,Z6378,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z206 65),Z3566,(R (R Z7464 u46 46) u110 110),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z4586,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1793,(R (R Z5612 u32 32) u96 96),Z1793,Z1793⟩,⟨(R Z2661 u116 116),Z6654,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3739,(R Z7622 u64 64),(R u65 Z428 65)⟩,⟨Z1157,(R Z5127 u103 103),Z1157,Z1157⟩,⟨Z1998,Z5760,Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R Z6862 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4156,(R Z7781 u64 64),(R u78 Z635 78)⟩,⟨Z1338,Z5325,Z1338,Z1338⟩,⟨Z2212,(R (R Z6086 u46 46) u110 110),Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,(R (R Z7279 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z888,(R (R Z4448 u32 32) u96 96),Z888,Z888⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z6438,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z3596,Z7501,(R u78 Z263 78)⟩,⟨(R u117 Z1059 117),Z4624,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),(R (R Z5636 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3793,Z7657,(R u78 Z485 78)⟩,⟨(R Z1203 u32 32),Z5165,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2071,Z5806,Z2071,Z2071⟩,⟨(R u57 Z2914 57),(R (R Z6897 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4230,(R (R Z7808 u46 46) u110 110),(R u78 Z699 78)⟩,⟨Z1373,(R Z5352 u103 103),Z1373,Z1373⟩,⟨Z2240,(R (R Z6156 u46 46) u110 110),Z2240,Z2240⟩,⟨(R u124 Z3090 124),Z7087,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3425,(R (R Z7358 u46 46) u110 110),(R u4 Z144 4)⟩,⟨Z928,Z4496,Z928,Z928⟩,⟨(R u65 Z1689 65),Z5542,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u110 110),(R (R Z6518 u46 46) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z334,Z3671,(R Z7538 u64 64),Z334⟩,⟨Z1103,Z4674,Z1103,Z1103⟩,⟨(R u53 Z1891 53),Z5679,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),Z6749,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3841,Z7694,(R u4 Z551 4)⟩,⟨(R u121 Z1265 121),Z5221,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),(R (R Z6942 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4311,(R (R Z7832 u64 64) u116 116),(R u79 Z742 79)⟩,⟨(R Z1415 u32 32),Z5389,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2281,(R Z6226 u116 116),Z2281,Z2281⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7154 u46 46) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3491,Z7404,(R u68 Z167 68)⟩,⟨Z966,(R Z4548 u103 103),Z966,Z966⟩,⟨Z1746,(R (R Z5592 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2581,(R (R Z6586 u46 46) u110 110),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z372 68),Z3712,(R Z7576 u116 116),(R u68 Z372 68)⟩,⟨Z1123,(R (R Z5089 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1957,(R Z5724 u103 103),Z1957,Z1957⟩,⟨(R u117 Z2784 117),Z6812,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,Z7745,(R u68 Z589 68)⟩,⟨Z1311,(R Z5266 u103 103),Z1311,Z1311⟩,⟨Z2177,(R (R Z6014 u46 46) u110 110),Z2177,Z2177⟩,⟨(R u57 Z2955 57),Z6995,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,(R Z4378 u103 103),(R (R Z7852 u64 64) u116 116),Z758⟩,⟨Z1464,(R (R Z5434 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z7197,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R (R Z7253 u46 46) u110 110),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4434 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5474,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u79 Z2434 79),Z6390,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u65 Z213 65),Z3574,(R Z7473 u64 64),(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),Z4594,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1813 u103 103),(R (R Z5618 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2669,Z6664,Z2669,Z2669⟩⟩,⟨⟨Z440,Z3758,(R (R (R Z7629 u46 46) u64 64) u110 110),Z440⟩,⟨Z1163,(R Z5138 u103 103),Z1163,Z1163⟩,⟨Z2031,Z5781,Z2031,Z2031⟩,⟨(R u120 Z2894 120),Z6866,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u79 Z640 79),Z4170,(R (R Z7787 u46 46) u110 110),(R u79 Z640 79)⟩,⟨Z1346,Z5331,Z1346,Z1346⟩,⟨Z2220,(R Z6098 u64 64),Z2220,Z2220⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7048,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3384,(R Z7286 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z897,(R (R Z4461 u32 32) u96 96),Z897,Z897⟩,⟨(R u79 Z1591 79),(R (R Z5512 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2479 u64 64),Z6462,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u78 Z274 78),Z3621,Z7509,(R u78 Z274 78)⟩,⟨(R u117 Z1067 117),Z4644,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z6714,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3800,(R (R Z7669 u46 46) u110 110),(R Z514 u15 15)⟩,⟨Z1211,Z5173,Z1211,Z1211⟩,⟨(R Z2078 u103 103),Z5821,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2920 57),Z6904,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4262 u32 32) u96 96),(R (R (R Z7813 u46 46) u110 110) u116 116),(R (R u78 Z703 78) u110 110)⟩,⟨Z1378,(R Z5363 u103 103),Z1378,Z1378⟩,⟨Z2255,Z6170,Z2255,Z2255⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7114 u46 46) u110 110),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3441,(R Z7368 u116 116),(R u4 Z154 4)⟩,⟨Z940,Z4512,Z940,Z940⟩,⟨(R u65 Z1700 65),Z5558,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6538,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3682,(R (R Z7553 u46 46) u110 110),(R u4 Z341 4)⟩,⟨Z1108,Z4691,Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z5693,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z6766,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R (R Z7727 u46 46) u110 110),(R u4 Z560 4)⟩,⟨(R u121 Z1274 121),(R (R Z5237 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2131,Z5962,Z2131,Z2131⟩,⟨(R u121 Z2939 121),Z6961,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4318 u32 32) u96 96),(R (R (R Z7838 u46 46) u110 110) u116 116),(R u79 Z746 79)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5397,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2287 124),Z6254,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7167 u46 46) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3501,Z7418,(R u68 Z171 68)⟩,⟨Z970,Z4555,Z970,Z970⟩,⟨Z1755,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1755,Z1755⟩,⟨(R Z2607 u116 116),Z6610,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u68 Z379 68),Z3718,(R Z7586 u116 116),(R u68 Z379 68)⟩,⟨Z1127,(R Z5104 u103 103),Z1127,Z1127⟩,⟨(R Z1971 u110 110),(R Z5730 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2788 117),Z6824,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z618,(R (R Z3922 u32 32) u96 96),Z7754,Z618⟩,⟨Z1316,Z5283,Z1316,Z1316⟩,⟨(R Z2185 u110 110),Z6030,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7006,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4398,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1472,(R (R Z5438 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2346 u110 110),(R (R Z6334 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3258,Z7217,Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37274 ok37274)
